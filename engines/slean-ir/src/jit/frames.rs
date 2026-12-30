//! spec 015 FR11: what Windows has to know of the frame of a function that's compiled just in time, so that a panic or an exception gets through it: its
//! `UNWIND_INFO`, and the `RUNTIME_FUNCTION` that says where the function and that are, as numbers of 32 bits from one address. Both lie behind
//! the function's code, in the same block. (They were in pages of their own once, somewhere in the 4 GiB behind the code. Where many threads had reserved their stacks there
//! was no room there, and the function had no code: an `@[extern]` without a wrapper then didn't run at all.)

use super::{Begins, ModuleError};
use cranelift_codegen::Context;
use cranelift_codegen::isa::unwind::UnwindInfo;
use cranelift_codegen::isa::{CallConv, TargetIsa};
use cranelift_module::{FuncId, Module, ModuleReloc};

/// `RUNTIME_FUNCTION`: where the function begins and ends, and where its `UNWIND_INFO` is, behind the address that it's told with.
const ENTRY: usize = 12;

/// Whether code of `isa` is just in time and for Windows.
pub(super) fn are_told(isa: &dyn TargetIsa) -> bool {
    isa.name() == "x64"
        && isa.default_call_conv() == CallConv::WindowsFastcall
        && !isa.flags().is_pic()
}

/// Where the entry of a function is whose code has `len` bytes, behind its beginning.
pub(super) fn behind(len: usize) -> usize {
    len.next_multiple_of(4)
}

/// Compiles `ctx`'s function as `func` of `module`, with what the system has to know of it behind its code.
pub(super) fn define(
    module: &mut dyn Module,
    func: FuncId,
    ctx: &mut Context,
) -> Result<Begins, ModuleError> {
    ctx.compile(module.isa(), &mut Default::default())?;
    let code = ctx.compiled_code().expect("it was compiled");
    let info = code.create_unwind_info(module.isa());
    let mut bytes = code.code_buffer().to_vec();
    if let Some(UnwindInfo::WindowsX64(info)) = info.map_err(ModuleError::Compilation)? {
        let (len, entry) = (bytes.len(), behind(bytes.len()));
        bytes.resize(entry + ENTRY + info.emit_size(), super::places::NOTHING);
        // (fits: no function has 4 GiB)
        for (k, at) in [0, len, entry + ENTRY].into_iter().enumerate() {
            bytes[entry + 4 * k..][..4].copy_from_slice(&(at as u32).to_le_bytes());
        }
        info.emit(&mut bytes[entry + ENTRY..]);
    }
    let of = |r| ModuleReloc::from_mach_reloc(r, &ctx.func, func);
    let linked: Vec<_> = code.buffer.relocs().iter().map(of).collect();
    let align = module
        .isa()
        .symbol_alignment()
        .max(code.buffer.min_alignment.into());
    module.define_function_bytes(func, align, &bytes, &linked)?;
    Ok(Begins(0))
}

/// Tells the system of the function whose code is at `code`, for as long as the process runs, with the entry `at` bytes behind.
#[cfg(windows)]
pub(super) fn tell(code: *const u8, at: usize) -> Result<(), String> {
    use windows_sys::Win32::System::Diagnostics::Debug::RtlAddFunctionTable;
    // SAFETY: the function's own block, which `define` wrote and nobody gives back.
    match unsafe { RtlAddFunctionTable(code.add(at).cast(), 1, code.addr() as u64) } {
        true => Ok(()),
        false => Err("the system has no memory for a function's unwind information".into()),
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;
    use cranelift_codegen::ir::{AbiParam, InstBuilder as _, UserFuncName, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::{Linkage, default_libcall_names};
    use windows_sys::Win32::System::Diagnostics::Debug::RtlLookupFunctionEntry;
    use windows_sys::Win32::System::Memory::{MEM_RESERVE, PAGE_NOACCESS, VirtualAlloc};

    /// spec 015 FR11: a panic gets through each function that's compiled just in time, wherever its code lies: also with a hundred stacks of 1 GiB reserved,
    /// among which nothing else has room.
    #[test]
    fn a_panic_gets_through_compiled_code_wherever_it_lies() {
        extern "C-unwind" fn at_7_it_panics(x: u64) {
            if x == 7 {
                std::panic::resume_unwind(Box::new(x));
            }
        }
        for size in 0..100 {
            // SAFETY: address space that nobody uses.
            unsafe { VirtualAlloc(std::ptr::null(), 1 << 30, MEM_RESERVE, PAGE_NOACCESS) };
            let isa = super::super::host_isa(false).unwrap();
            assert!(are_told(&*isa));
            let mut module = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
            // a function that calls the first of its arguments with each of its next, and gives their sum: so it keeps some in registers that it has to put back
            let mut ctx = module.make_context();
            let mut fctx = FunctionBuilderContext::new();
            let word = AbiParam::new(types::I64);
            let mut calls = module.make_signature();
            calls.params.push(word);
            ctx.func.signature = module.make_signature();
            ctx.func.signature.params = vec![word; 4];
            ctx.func.signature.returns = vec![word];
            let sig = &ctx.func.signature;
            let func = module.declare_function("f", Linkage::Local, sig).unwrap();
            ctx.func.name = UserFuncName::user(0, func.as_u32());
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            let args = b.block_params(entry).to_vec();
            let calls = b.import_signature(calls);
            // (of another length each time)
            for _ in 0..=size % 9 {
                for x in &args[1..] {
                    b.ins().call_indirect(calls, args[0], &[*x]);
                }
            }
            let sum = b.ins().iadd(args[1], args[2]);
            let sum = b.ins().iadd(sum, args[3]);
            b.ins().return_(&[sum]);
            b.seal_all_blocks();
            b.finalize(module.target_config());
            super::super::define_code(&mut module, func, &mut ctx, "f").unwrap();
            let len = ctx.compiled_code().unwrap().code_buffer().len();
            module.finalize_definitions().unwrap();
            let code = module.get_finalized_function(func);
            tell(code, behind(len)).unwrap();
            // SAFETY: the function that was made above, of this signature.
            let f = unsafe {
                type F = extern "C-unwind" fn(extern "C-unwind" fn(u64), u64, u64, u64) -> u64;
                std::mem::transmute::<*const u8, F>(code)
            };
            assert_eq!(f(at_7_it_panics, 1, 2, 3), 6);
            let gets_out = std::panic::catch_unwind(|| f(at_7_it_panics, 1, 2, 7));
            assert!(gets_out.is_err());
            let mut base = 0;
            // SAFETY: an address in the function; whoever tells the system gives the entry and what it's counted from.
            let entry = unsafe {
                RtlLookupFunctionEntry(code.addr() as u64 + 1, &mut base, std::ptr::null_mut())
            };
            assert_eq!(
                (base, entry.addr()),
                (code.addr() as u64, code.addr() + behind(len))
            );
        }
    }
}
