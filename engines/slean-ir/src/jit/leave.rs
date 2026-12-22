//! spec 015 FR89: interpreter errors pass over code compiled just in time.
//!
//! An interpreter error goes back through the interpreter's frames to its `catch` as a value (FR29), and compiled
//! code has none to give back. So where the error meets that code, in the entry point it called
//! ([`super::rt`]), the error leaves it ([`leave`]): it goes on where the interpreter entered compiled code
//! ([`enter`]), which returns it.
//!
//! Nothing more runs in the frames passed over, and what they used of the stack is used again. So all of them
//! must be of code compiled here: such a frame holds references to objects, which are not given up, and
//! nothing else. Each is found by its frame pointer, as the one that called it, and known by the address it is
//! returned to. Anything else on the way, a function of Lean's library that slean has in Rust and that calls a
//! closure, may hold a lock, or an object that it must put back: the error then ends the process.

use super::*;
use crate::interp::{IResult, InterpError};
use slean_base::sync::{OnceLock, RwLock};
use std::collections::BTreeMap;
use std::ffi::c_void;

/// Where each function compiled just in time starts, and its end.
fn code() -> &'static RwLock<BTreeMap<usize, usize>> {
    static C: OnceLock<RwLock<BTreeMap<usize, usize>>> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// Notes a function compiled just in time, of `len` bytes at `start`: its code stays as long as the process.
pub(super) fn note_code(start: usize, len: usize) {
    code().write().unwrap().insert(start, start + len);
}

/// The function by which the interpreter enters compiled code of one number of parameters, itself compiled
/// just in time.
struct Door {
    /// Calls the function given first with the arguments in the array, and puts its result where the last says: 0,
    /// or the error that left it: 1.
    enter: unsafe extern "C" fn(*mut c_void, *mut Obj, *mut usize) -> u8,
    /// Where the call in it returns to.
    returns: usize,
    /// Where an error goes on, its address in the first register of a result.
    caught: usize,
    /// How far below the door's frame pointer the stack pointer is at the call.
    depth: usize,
}

/// The doors made, by number of parameters; the last for all that take an array.
static DOORS: [OnceLock<Option<Door>>; abi::LEAN_CLOSURE_MAX_ARGS + 2] =
    [const { OnceLock::new() }; abi::LEAN_CLOSURE_MAX_ARGS + 2];

/// `f(args)`, as [`interp::curry`], for the interpreter and a function `f` compiled just in time: the error that
/// its code meets is returned.
///
/// # Safety
/// `f` is such a function's boxed version, or its own entry if it takes and returns objects only, of
/// `args.len()` parameters, `args` as it takes them.
pub(crate) unsafe fn enter(f: *mut c_void, args: &mut [Obj]) -> IResult<Obj> {
    let door = &DOORS[args.len().min(DOORS.len() - 1)];
    let Some(door) = door.get_or_init(|| build(args.len()).ok()) else {
        // SAFETY: the caller's.
        return Ok(unsafe { interp::curry(f, args) });
    };
    let mut out = 0;
    // SAFETY: the caller's function and arguments; an error comes as `leave` gives it.
    unsafe {
        match (door.enter)(f, args.as_mut_ptr(), &mut out) {
            0 => Ok(out as Obj),
            _ => Err(Box::from_raw(out as *mut InterpError)),
        }
    }
}

/// Raises the error `e` that an entry point of compiled code met: takes it to where the interpreter entered that
/// code, if only code compiled here lies between, else as [`interp::reraise`]. `frame` is the frame of the code
/// that called the entry point, which calls this last, with nothing alive that must be dropped.
pub(super) fn leave(e: Box<InterpError>, frame: usize) -> ! {
    // SAFETY: the frame of running code compiled here.
    let Some((door, frame)) = (unsafe { way_out(frame) }) else {
        interp::reraise(e)
    };
    // SAFETY: the door is entered, as its frame is on the stack, and none of the frames below it is
    // entered again.
    unsafe { go_on(door.caught, frame - door.depth, frame, Box::into_raw(e)) }
}

/// The door through which the code whose frame is `frame` was entered, and the door's own frame.
///
/// # Safety
/// `frame` is the frame of running code compiled here.
unsafe fn way_out(mut frame: usize) -> Option<(&'static Door, usize)> {
    let code = code().read().unwrap();
    loop {
        // SAFETY: the frame of code compiled here (the caller's, then one that `code` knows), which keeps a frame pointer:
        // at it is its caller's, and then where it returns to.
        let [caller, returns] = unsafe { *(frame as *const [usize; 2]) };
        let returns = unsigned(returns);
        let mut doors = DOORS.iter().filter_map(|d| d.get()?.as_ref());
        if let Some(door) = doors.find(|d| d.returns == returns) {
            return Some((door, caller));
        }
        let (_, &end) = code.range(..returns).next_back()?;
        if returns > end || caller <= frame {
            return None;
        }
        frame = caller;
    }
}

/// `address`, where a function returns to, without the signature that code on Apple's processors puts into it.
fn unsigned(address: usize) -> usize {
    #[cfg(target_arch = "aarch64")]
    {
        let plain: usize;
        // SAFETY: `xpaclri`, which takes the signature out of x30, or does nothing on a processor that has none.
        unsafe {
            core::arch::asm!(
                "mov x30, {address}",
                "hint #7",
                "mov {address}, x30",
                address = inout(reg) address => plain,
                out("x30") _,
                options(nomem, nostack, preserves_flags)
            );
        }
        plain
    }
    #[cfg(not(target_arch = "aarch64"))]
    address
}

/// Goes on at `to` with the stack and frame pointers `stack` and `frame`, and `error` as the first word of a
/// result.
///
/// # Safety
/// `to` is where the function whose frame that is takes an error of the call it is in.
unsafe fn go_on(to: usize, stack: usize, frame: usize, error: *mut InterpError) -> ! {
    // SAFETY: the caller's.
    unsafe {
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!(
            "mov rsp, {stack}",
            "mov rbp, {frame}",
            "jmp {to}",
            stack = in(reg) stack,
            frame = in(reg) frame,
            to = in(reg) to,
            in("rax") error,
            in("rdx") 0usize,
            options(noreturn)
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!(
            "mov sp, {stack}",
            "mov x29, {frame}",
            "br {to}",
            stack = in(reg) stack,
            frame = in(reg) frame,
            to = in(reg) to,
            in("x0") error,
            in("x1") 0usize,
            options(noreturn)
        );
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        unreachable!("no door is built here: {to} {stack} {frame} {error:?}")
    }
}

/// Makes the door for functions of `n` parameters: two functions, `call`, which calls the function given, and the
/// door itself, which calls that one and takes its errors. (Cranelift lets a caller take the errors of a
/// function of its `tail` convention only.)
fn build(n: usize) -> Result<Door, String> {
    if !cfg!(any(target_arch = "x86_64", target_arch = "aarch64")) {
        return Err("no way out of compiled code on this processor".into());
    }
    let text = |e: cranelift_module::ModuleError| e.to_string();
    let builder = JITBuilder::with_isa(host_isa(false)?, default_libcall_names());
    let mut module = JITModule::new(builder);
    let signature = |m: &JITModule, params: &[ir::Type], result: ir::Type| {
        let mut sig = m.make_signature();
        sig.params = params.iter().map(|&t| AbiParam::new(t)).collect();
        sig.returns = vec![AbiParam::new(result)];
        sig
    };
    use types::{I8, I64};
    let takes_array = n > abi::LEAN_CLOSURE_MAX_ARGS;
    let its = signature(&module, &vec![I64; if takes_array { 1 } else { n }], I64);
    let mut call_sig = signature(&module, &[I64, I64], I64);
    call_sig.call_conv = CallConv::Tail;
    let door_sig = signature(&module, &[I64, I64, I64], I8);
    let declared = |m: &mut JITModule, name: &str, sig: &ir::Signature| {
        m.declare_function(name, Linkage::Local, sig).map_err(text)
    };
    let call = declared(&mut module, "slean_jit_call", &call_sig)?;
    let door = declared(&mut module, "slean_jit_door", &door_sig)?;
    let mut fctx = FunctionBuilderContext::new();
    let mut made = Vec::new();
    for (id, sig) in [(call, call_sig.clone()), (door, door_sig)] {
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let callee = (id == door).then(|| module.declare_func_in_func(call, &mut ctx.func));
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        match callee {
            None => {
                let its = b.import_signature(its.clone());
                let args: Vec<ir::Value> = match takes_array {
                    true => vec![params[1]],
                    false => (0..n as i32)
                        .map(|i| b.ins().load(I64, NOTRAP, params[1], 8 * i))
                        .collect(),
                };
                let c = b.ins().call_indirect(its, params[0], &args);
                let r = b.inst_results(c)[0];
                b.ins().return_(&[r]);
            }
            Some(call) => {
                let ends = [0i64, 1].map(|error| (error, b.create_block()));
                let sig = b.import_signature(call_sig.clone());
                let pool = &mut b.func.dfg.value_lists;
                let returned = ir::BlockCall::new(ends[0].1, [ir::BlockArg::TryCallRet(0)], pool);
                let caught = ir::BlockCall::new(ends[1].1, [ir::BlockArg::TryCallExn(0)], pool);
                let caught = [ir::ExceptionTableItem::Default(caught)];
                let table = ir::ExceptionTableData::new(sig, returned, caught);
                let table = b.func.dfg.exception_tables.push(table);
                b.ins().try_call(call, &params[..2], table);
                for (error, block) in ends {
                    let word = b.append_block_param(block, I64);
                    b.switch_to_block(block);
                    b.ins().store(NOTRAP, word, params[2], 0);
                    let error = b.ins().iconst(I8, error);
                    b.ins().return_(&[error]);
                }
            }
        }
        b.seal_all_blocks();
        b.finalize(module.target_config());
        far_references(&mut ctx.func);
        module.define_function(id, &mut ctx).map_err(text)?;
        made.push((id, ctx));
    }
    module.finalize_definitions().map_err(text)?;
    let at = |id| module.get_finalized_function(id) as usize;
    let [(_, call_ctx), (_, door_ctx)] = &made[..] else {
        unreachable!("two functions")
    };
    let code = |ctx: &Context| ctx.compiled_code().map(|c| c.code_buffer().len());
    note_code(at(call), code(call_ctx).unwrap_or(0));
    let compiled = door_ctx.compiled_code().ok_or("the door has no code")?;
    let site = compiled.buffer.call_sites().next();
    let site = site.ok_or("the door calls nothing")?;
    let [cranelift_codegen::MachExceptionHandler::Default(caught)] = site.exception_handlers else {
        return Err("the door takes no error".into());
    };
    let depth = site.frame_offset.ok_or("the door's frame is unknown")?;
    let door = Door {
        // SAFETY: the function made above, of this signature in the platform's convention.
        enter: unsafe { std::mem::transmute::<usize, _>(at(door)) },
        returns: at(door) + site.ret_addr as usize,
        caught: at(door) + caught.as_offset() as usize,
        depth: depth as usize,
    };
    let mut unwind = Vec::new();
    for (id, ctx) in &made {
        unwind.extend(unwind_info(module.isa(), *id, ctx)?);
    }
    register_unwind(&module, &mut unwind)?;
    // The code stays as long as the process.
    std::mem::forget(module);
    Ok(door)
}
