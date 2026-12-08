//! Native code for IR declarations with Cranelift (milestone I2).
//!
//! Each declaration becomes a function with the C ABI that Lean's C backend gives it
//! (`src/Lean/Compiler/LCNF/EmitC.lean`, Lean v4.36.0): parameters of their C types with `void`
//! parameters omitted, a `lean_object**` array for boxed functions of more than 16 parameters,
//! and the IR's `_boxed` declarations for closures and the boxed ABI. Compiled functions call
//! functions with native code (Lean's compiled libraries, or functions compiled here) directly
//! and reach functions that only the interpreter can run through a trampoline, so a module can be
//! compiled on its own. The fast paths of `lean.h` (reference counting, boxing, constructor
//! fields) are inlined; everything else calls the runtime.
//!
//! [`Jit`] compiles into the running process and registers the functions under their C
//! symbols, where the interpreter's native lookup finds them.

use std::collections::HashMap;
use std::ffi::c_void;
use std::sync::Arc;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, UserFuncName,
    condcodes::IntCC, types,
};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

use crate::abi::{self, Obj};
use crate::code::{FnId, intern, name_of};
use crate::interp::{self, Env};
use crate::name::{Name, mangled_boxed_name};
use crate::types::*;

mod ops;

/// What the compiler needs to know about the declarations it compiles and calls.
pub trait JitEnv: Env {
    /// The IR declaration of `f`.
    fn decl(&self, f: &Name) -> Option<Arc<Decl>>;
}

/// Runtime entry points of compiled code that slean-ir implements.
mod rt {
    use super::*;

    /// The interpreter environment of the code compiled by a [`Jit`](super::Jit), and the values
    /// of the constants that code loaded (persistent).
    pub struct Handle {
        pub env: Arc<dyn Env>,
        pub consts: std::sync::RwLock<crate::code::FxMap<u32, u64>>,
    }

    unsafe fn env(h: *const Handle) -> Arc<dyn Env> {
        unsafe { (*h).env.clone() }
    }

    /// Calls `f`, which has no native code, with its arguments as slot values.
    pub unsafe extern "C-unwind" fn call(h: *const Handle, f: u32, args: *const u64) -> u64 {
        unsafe {
            let env = env(h);
            interp::with_interpreter(env, |i| {
                let n = i.arity(f);
                i.call_values(f, std::slice::from_raw_parts(args, n))
            })
        }
    }

    /// The value of the nullary function `f`, which has no native code (borrowed: values are
    /// marked persistent, as compiled code's constants are), also stored into the calling code's
    /// `cell` (`[initialized, value]`).
    pub unsafe extern "C-unwind" fn load(h: *const Handle, f: u32, cell: *mut u64) -> u64 {
        unsafe {
            let cached = (*h).consts.read().unwrap().get(&f).copied();
            let v = match cached {
                Some(v) => v,
                None => {
                    // Marked while the interpreter, whose cache holds the value, is alive: a
                    // fresh interpreter (on a thread without one) releases its cache on return.
                    let v = interp::with_interpreter(env(h), |i| {
                        let v = i.load_const(f);
                        if i.returns_obj(f) && !abi::lean_is_scalar(v as Obj) {
                            abi::lean_mark_persistent(v as Obj);
                        }
                        v
                    });
                    (*h).consts.write().unwrap().insert(f, v);
                    v
                }
            };
            use std::sync::atomic::{AtomicU64, Ordering};
            (*(cell.add(1) as *const AtomicU64)).store(v, Ordering::Release);
            (*(cell as *const AtomicU64)).store(1, Ordering::Release);
            v
        }
    }

    /// A partial application of `f`, which has no native code, to `n` (owned) arguments.
    pub unsafe extern "C-unwind" fn pap(h: *const Handle, f: u32, args: *mut Obj, n: u32) -> Obj {
        unsafe {
            interp::with_interpreter(env(h), |i| {
                i.pap(f, std::slice::from_raw_parts_mut(args, n as usize))
            })
        }
    }

    pub unsafe extern "C-unwind" fn unreachable() -> ! {
        interp::throw("unreachable code")
    }

    pub unsafe extern "C-unwind" fn incomplete_case() -> ! {
        interp::throw("incomplete case")
    }

    pub unsafe extern "C-unwind" fn inc_n(o: Obj, n: u32) {
        unsafe { abi::lean_inc_ref_n(o, n as usize) }
    }

    pub unsafe extern "C-unwind" fn alloc_ctor(tag: u32, objs: u32, scalar_sz: u32) -> Obj {
        unsafe { abi::lean_alloc_ctor(tag, objs, scalar_sz) }
    }

    pub unsafe extern "C-unwind" fn alloc_closure(f: *mut c_void, arity: u32, fixed: u32) -> Obj {
        unsafe { abi::lean_alloc_closure(f, arity, fixed) }
    }

    pub unsafe extern "C-unwind" fn ctor_release(o: Obj, n: u32) {
        unsafe {
            for i in 0..n as usize {
                abi::lean_ctor_release(o, i);
            }
        }
    }

    pub unsafe extern "C-unwind" fn box_uint64(v: u64) -> Obj {
        unsafe { abi::lean_box_uint64(v) }
    }

    pub unsafe extern "C-unwind" fn box_usize(v: u64) -> Obj {
        unsafe { abi::lean_box_usize(v as usize) }
    }

    pub unsafe extern "C-unwind" fn box_float(v: f64) -> Obj {
        unsafe { abi::lean_box_float(v) }
    }

    pub unsafe extern "C-unwind" fn box_float32(v: f32) -> Obj {
        unsafe { abi::lean_box_float32(v) }
    }

    pub unsafe extern "C-unwind" fn apply_n(f: Obj, n: u32, args: *mut Obj) -> Obj {
        unsafe { abi::lean_apply_n(f, n, args) }
    }

    pub unsafe extern "C-unwind" fn free_object(o: Obj) {
        unsafe { abi::lean_del_object(o) }
    }

    pub unsafe extern "C-unwind" fn dec_ref_cold(o: Obj) {
        unsafe { abi::lean_dec_ref_cold(o) }
    }

    /// Symbol names and addresses of the entry points.
    pub fn symbols() -> Vec<(&'static str, *const u8)> {
        vec![
            ("slean_ir_rt_call", call as *const u8),
            ("slean_ir_rt_load", load as *const u8),
            ("slean_ir_rt_pap", pap as *const u8),
            ("slean_ir_rt_unreachable", unreachable as *const u8),
            ("slean_ir_rt_incomplete_case", incomplete_case as *const u8),
            ("slean_ir_rt_inc_n", inc_n as *const u8),
            ("slean_ir_rt_alloc_ctor", alloc_ctor as *const u8),
            ("slean_ir_rt_alloc_closure", alloc_closure as *const u8),
            ("slean_ir_rt_ctor_release", ctor_release as *const u8),
            ("slean_ir_rt_box_uint64", box_uint64 as *const u8),
            ("slean_ir_rt_box_usize", box_usize as *const u8),
            ("slean_ir_rt_box_float", box_float as *const u8),
            ("slean_ir_rt_box_float32", box_float32 as *const u8),
            ("slean_ir_rt_apply_n", apply_n as *const u8),
            ("slean_ir_rt_free_object", free_object as *const u8),
            ("slean_ir_rt_dec_ref_cold", dec_ref_cold as *const u8),
        ]
    }
}

/// The Cranelift type of a value of IR type `t`.
fn cl_ty(t: &IrType) -> ir::Type {
    match t {
        IrType::Float => types::F64,
        IrType::Float32 => types::F32,
        IrType::UInt8 => types::I8,
        IrType::UInt16 => types::I16,
        IrType::UInt32 => types::I32,
        IrType::UInt64 | IrType::USize => types::I64,
        _ => types::I64,
    }
}

/// The ABI parameter or result for a value of IR type `t`. C compilers expect the caller to
/// extend 8- and 16-bit integers to 32 bits (clang relies on it), and Lean's are unsigned.
fn abi_param(t: &IrType) -> AbiParam {
    let ty = cl_ty(t);
    if ty == types::I8 || ty == types::I16 {
        AbiParam::new(ty).uext()
    } else {
        AbiParam::new(ty)
    }
}

/// The entry of an `extern` declaration for the C backend (`getExternEntryFor _ `c`: the first
/// entry for `c` or for all backends).
fn c_extern_entry(ext: &[ExternEntry]) -> Option<&ExternEntry> {
    ext.iter().find(|e| match e {
        ExternEntry::Adhoc(b) | ExternEntry::Inline(b, _) | ExternEntry::Standard(b, _) => {
            let s = b.to_string();
            s == "c" || s == "all"
        }
        ExternEntry::Opaque => false,
    })
}

fn is_boxed_name(n: &Name) -> bool {
    n.last_str() == Some("_boxed")
}

/// The C parameters of a function: its parameters without `void` ones (and, for `extern`
/// functions, without erased ones).
fn c_params(ps: &[Param], extern_c: bool) -> Vec<&Param> {
    ps.iter()
        .filter(|p| !matches!(p.ty, IrType::Void))
        .filter(|p| !(extern_c && matches!(p.ty, IrType::Erased)))
        .collect()
}

/// Whether a function of this name and C parameters takes them as one `lean_object**` array.
fn takes_array(name: &Name, n: usize) -> bool {
    n > abi::LEAN_CLOSURE_MAX_ARGS && is_boxed_name(name)
}

/// How generated code calls a function.
#[derive(Clone)]
enum Callee {
    /// A function of this module or a native one, by symbol, with its declaration.
    Direct {
        func: FuncId,
        decl: Arc<Decl>,
        extern_c: bool,
    },
    /// A native function reached through its boxed wrapper (`f._boxed`, every parameter an
    /// owned object), as the interpreter calls native code.
    Boxed { func: FuncId, decl: Arc<Decl> },
    /// An `extern` whose C function `lean.h` defines inline, emitted inline ([`ops`]).
    Inline { cname: String, decl: Arc<Decl> },
    /// A function only the interpreter can run.
    Interp(Arc<Decl>),
}

/// A just-in-time compiler for one interpreter environment.
pub struct Jit {
    module: JITModule,
    ctx: Context,
    fctx: FunctionBuilderContext,
    env: Arc<dyn JitEnv>,
    handle: *const rt::Handle,
    /// Functions declared in the module, by symbol.
    funcs: HashMap<String, FuncId>,
    rt: HashMap<&'static str, FuncId>,
    /// Functions defined by this compiler, with their symbols and declarations.
    defined: HashMap<FnId, (FuncId, String)>,
    /// Unwind information of functions not yet registered.
    unwind: Vec<(FuncId, cranelift_codegen::isa::unwind::systemv::UnwindInfo)>,
}

// SAFETY: the compiler is used by one thread at a time; the handle is immutable.
unsafe impl Send for Jit {}

impl Jit {
    pub fn new(env: Arc<dyn JitEnv>, interp_env: Arc<dyn Env>) -> Result<Jit, String> {
        let mut flags = settings::builder();
        let set = |f: &mut settings::Builder, k: &str, v: &str| {
            f.set(k, v).map_err(|e| format!("cranelift flag {k}: {e}"))
        };
        set(&mut flags, "use_colocated_libcalls", "false")?;
        set(&mut flags, "is_pic", "false")?;
        set(&mut flags, "opt_level", "speed")?;
        set(&mut flags, "unwind_info", "true")?;
        set(&mut flags, "preserve_frame_pointers", "true")?;
        let isa = cranelift_native::builder()
            .map_err(|e| format!("host not supported by cranelift: {e}"))?
            .finish(settings::Flags::new(flags))
            .map_err(|e| e.to_string())?;
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        for (name, p) in rt::symbols() {
            builder.symbol(name, p);
        }
        builder.symbol_lookup_fn(Box::new(|name| {
            let p = abi::lookup_symbol(name);
            (!p.is_null()).then_some(p as *const u8)
        }));
        let module = JITModule::new(builder);
        let handle = Box::into_raw(Box::new(rt::Handle {
            env: interp_env,
            consts: Default::default(),
        }));
        let mut jit = Jit {
            ctx: module.make_context(),
            module,
            fctx: FunctionBuilderContext::new(),
            env,
            handle,
            funcs: HashMap::new(),
            rt: HashMap::new(),
            defined: HashMap::new(),
            unwind: Vec::new(),
        };
        jit.declare_runtime()?;
        Ok(jit)
    }

    fn declare_runtime(&mut self) -> Result<(), String> {
        use types::{F32, F64, I8, I32, I64};
        let sigs: &[(&'static str, &[ir::Type], &[ir::Type])] = &[
            ("slean_ir_rt_call", &[I64, I32, I64], &[I64]),
            ("slean_ir_rt_load", &[I64, I32, I64], &[I64]),
            ("slean_ir_rt_pap", &[I64, I32, I64, I32], &[I64]),
            ("slean_ir_rt_unreachable", &[], &[]),
            ("slean_ir_rt_incomplete_case", &[], &[]),
            ("slean_ir_rt_inc_n", &[I64, I32], &[]),
            ("slean_ir_rt_alloc_ctor", &[I32, I32, I32], &[I64]),
            ("slean_ir_rt_alloc_closure", &[I64, I32, I32], &[I64]),
            ("slean_ir_rt_ctor_release", &[I64, I32], &[]),
            ("slean_ir_rt_box_uint64", &[I64], &[I64]),
            ("slean_ir_rt_box_usize", &[I64], &[I64]),
            ("slean_ir_rt_box_float", &[F64], &[I64]),
            ("slean_ir_rt_box_float32", &[F32], &[I64]),
            ("slean_ir_rt_apply_n", &[I64, I32, I64], &[I64]),
            ("slean_ir_rt_free_object", &[I64], &[]),
            ("slean_ir_rt_dec_ref_cold", &[I64], &[]),
            ("lean_alloc_small_object_core", &[I32], &[I64]),
        ];
        let _ = I8;
        for (name, ps, rs) in sigs {
            let mut s = self.module.make_signature();
            s.params.extend(ps.iter().map(|t| AbiParam::new(*t)));
            s.returns.extend(rs.iter().map(|t| AbiParam::new(*t)));
            let id = self
                .module
                .declare_function(name, Linkage::Import, &s)
                .map_err(|e| e.to_string())?;
            self.rt.insert(name, id);
        }
        Ok(())
    }

    fn signature(&self, d: &Decl, extern_c: bool) -> ir::Signature {
        let mut s = self.module.make_signature();
        let ps = c_params(d.params(), extern_c);
        if takes_array(d.name(), ps.len()) {
            s.params.push(AbiParam::new(types::I64));
        } else {
            s.params.extend(ps.iter().map(|p| abi_param(&p.ty)));
        }
        s.returns.push(abi_param(d.result_type()));
        s
    }

    /// The C symbol of a function: its `@[export]` name, else its symbol stem (the name the
    /// interpreter's native lookup uses; Lean's C backend also names `main` `_lean_main`).
    fn c_name(&self, d: &Decl) -> String {
        let n = d.name();
        if let Some(e) = self.env.export_name(n) {
            return e;
        }
        self.env.symbol_stem(n)
    }

    /// How to call `f`, declaring it in the module if needed.
    fn callee(&mut self, f: &Name) -> Result<Callee, String> {
        let decl = self
            .env
            .decl(f)
            .ok_or_else(|| format!("(interpreter) unknown declaration '{f}'"))?;
        if let Some((func, _)) = self.defined.get(&intern(f)) {
            return Ok(Callee::Direct {
                func: *func,
                decl,
                extern_c: false,
            });
        }
        if let Decl::Extern { ext, .. } = &*decl {
            // An `extern` with a C function: inline when `lean.h` defines it inline and we have
            // its lowering, else call it directly if this process has it as a symbol
            // (static-inline functions of `lean.h` are not symbols), else through the boxed
            // wrapper Lean compiled for it.
            if let Some(ExternEntry::Standard(_, sym)) = c_extern_entry(ext) {
                if ops::has_inline(sym) {
                    return Ok(Callee::Inline {
                        cname: sym.clone(),
                        decl,
                    });
                }
                if !abi::lookup_symbol(sym).is_null() {
                    let sig = self.signature(&decl, true);
                    let func = self.declare_import(sym, &sig)?;
                    return Ok(Callee::Direct {
                        func,
                        decl,
                        extern_c: true,
                    });
                }
            }
            let bsym = mangled_boxed_name(&self.env.symbol_stem(f));
            if !abi::lookup_symbol(&bsym).is_null() {
                let n = decl.params().len();
                let mut sig = self.module.make_signature();
                if n > abi::LEAN_CLOSURE_MAX_ARGS {
                    sig.params.push(AbiParam::new(types::I64));
                } else {
                    sig.params.extend((0..n).map(|_| AbiParam::new(types::I64)));
                }
                sig.returns.push(AbiParam::new(types::I64));
                let func = self.declare_import(&bsym, &sig)?;
                return Ok(Callee::Boxed { func, decl });
            }
            return Ok(Callee::Interp(decl));
        }
        let sym = self.c_name(&decl);
        if !abi::lookup_symbol(&sym).is_null() {
            let sig = self.signature(&decl, false);
            let func = self.declare_import(&sym, &sig)?;
            return Ok(Callee::Direct {
                func,
                decl,
                extern_c: false,
            });
        }
        Ok(Callee::Interp(decl))
    }

    fn declare_import(&mut self, sym: &str, sig: &ir::Signature) -> Result<FuncId, String> {
        if let Some(&id) = self.funcs.get(sym) {
            return Ok(id);
        }
        let id = self
            .module
            .declare_function(sym, Linkage::Import, sig)
            .map_err(|e| format!("{sym}: {e}"))?;
        self.funcs.insert(sym.to_string(), id);
        Ok(id)
    }

    /// Compiles the declarations `names` (function declarations; externs and constants are
    /// skipped) and registers their symbols for the interpreter. Declarations they call that have
    /// no native code run in the interpreter. Returns the names of the compiled functions.
    pub fn compile(&mut self, names: &[Name]) -> Result<Vec<Name>, String> {
        let mut todo = Vec::new();
        for n in names {
            let Some(d) = self.env.decl(n) else {
                return Err(format!("(interpreter) unknown declaration '{n}'"));
            };
            if !matches!(&*d, Decl::Fdecl { .. }) || d.params().is_empty() {
                continue;
            }
            // The boxed wrapper of an `extern` only calls the extern: its native code is the C
            // wrapper compiled with the extern's implementation, if any. Compiling it here would
            // make it the extern's implementation (and call itself).
            if n.last_str() == Some("_boxed")
                && matches!(
                    self.env.decl(&n.prefix()).as_deref(),
                    Some(Decl::Extern { .. })
                )
            {
                continue;
            }
            let sym = self.c_name(&d);
            let sig = self.signature(&d, false);
            let id = self
                .module
                .declare_function(&sym, Linkage::Export, &sig)
                .map_err(|e| format!("{sym}: {e}"))?;
            self.funcs.insert(sym.clone(), id);
            self.defined.insert(intern(n), (id, sym));
            todo.push(d);
        }
        for d in &todo {
            self.define(d)?;
        }
        self.module
            .finalize_definitions()
            .map_err(|e| e.to_string())?;
        for d in &todo {
            let (id, sym) = &self.defined[&intern(d.name())];
            let p = self.module.get_finalized_function(*id);
            abi::register_symbol(sym, p as usize);
        }
        self.register_unwind_info()?;
        Ok(todo.iter().map(|d| d.name().clone()).collect())
    }

    fn define(&mut self, d: &Decl) -> Result<(), String> {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            ..
        } = d
        else {
            unreachable!()
        };
        let (func, sym) = self.defined[&intern(name)].clone();
        let target = self.module.target_config();
        let mut fctx = std::mem::take(&mut self.fctx);
        let mut ctx = std::mem::replace(&mut self.ctx, self.module.make_context());
        ctx.func.signature = self.signature(d, false);
        ctx.func.name = UserFuncName::user(0, func.as_u32());
        {
            let b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let mut t = Translator {
                jit: self,
                b,
                vars: HashMap::new(),
                self_id: intern(name),
                params: params.clone(),
                header: None,
                callees: HashMap::new(),
            };
            let _ = ty;
            let r = t.function(body);
            let Translator { mut b, .. } = t;
            r?;
            b.seal_all_blocks();
            b.finalize(target);
        }
        self.module
            .define_function(func, &mut ctx)
            .map_err(|e| format!("{sym}: {e:?}"))?;
        // Unwind information, registered once the code has its address, so that interpreter
        // errors (Rust panics) unwind through compiled frames.
        let unwind = ctx
            .compiled_code()
            .map(|c| c.create_unwind_info(self.module.isa()))
            .transpose()
            .map_err(|e| format!("{sym}: {e:?}"))?
            .flatten();
        if let Some(cranelift_codegen::isa::unwind::UnwindInfo::SystemV(info)) = unwind {
            self.unwind.push((func, info));
        }
        self.module.clear_context(&mut ctx);
        self.ctx = ctx;
        self.fctx = fctx;
        Ok(())
    }

    /// Registers the unwind information of the functions finalized since the last call with the
    /// system unwinder (`__register_frame`, libgcc's: one call per `.eh_frame` section).
    fn register_unwind_info(&mut self) -> Result<(), String> {
        use cranelift_codegen::gimli::write::{Address, EhFrame, EndianVec, FrameTable};
        if self.unwind.is_empty() {
            return Ok(());
        }
        let cie = self
            .module
            .isa()
            .create_systemv_cie()
            .ok_or("no System V unwind information for this target")?;
        let mut table = FrameTable::default();
        let cie_id = table.add_cie(cie);
        for (func, info) in self.unwind.drain(..) {
            let addr = self.module.get_finalized_function(func) as u64;
            table.add_fde(cie_id, info.to_fde(Address::Constant(addr)));
        }
        let mut eh = EhFrame(EndianVec::new(
            cranelift_codegen::gimli::RunTimeEndian::Little,
        ));
        table.write_eh_frame(&mut eh).map_err(|e| e.to_string())?;
        let mut bytes = eh.0.into_vec();
        // The section ends with a zero-length entry.
        bytes.extend_from_slice(&[0; 4]);
        let bytes: &'static [u8] = Box::leak(bytes.into_boxed_slice());
        unsafe extern "C" {
            fn __register_frame(begin: *const u8);
        }
        // SAFETY: a well-formed `.eh_frame` section that lives as long as the process.
        unsafe { __register_frame(bytes.as_ptr()) };
        Ok(())
    }
}

struct Translator<'a, 'b> {
    jit: &'b mut Jit,
    b: FunctionBuilder<'a>,
    vars: HashMap<VarId, (Variable, ir::Type)>,
    self_id: FnId,
    params: Vec<Param>,
    /// The block a self tail call jumps to.
    header: Option<ir::Block>,
    callees: HashMap<Name, Callee>,
}

/// Join points in scope: their block and parameters.
type JpScope = HashMap<JoinPointId, (ir::Block, Vec<VarId>)>;

pub(crate) const NOTRAP: MemFlagsData = MemFlagsData::trusted();

impl Translator<'_, '_> {
    fn declare_vars(&mut self, b: &FnBody) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, t, _) => {
                    self.var(*x, t);
                }
                Instr::Jdecl(_, xs, v) => {
                    for p in xs {
                        self.var(p.x, &p.ty);
                    }
                    self.declare_vars(v);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                self.declare_vars(a.body());
            }
        }
    }

    fn var(&mut self, x: VarId, t: &IrType) -> Variable {
        let ty = cl_ty(t);
        if let Some((v, _)) = self.vars.get(&x) {
            return *v;
        }
        let v = self.b.declare_var(ty);
        self.vars.insert(x, (v, ty));
        v
    }

    fn get(&mut self, x: VarId) -> ir::Value {
        let (v, _) = self.vars[&x];
        self.b.use_var(v)
    }

    fn set(&mut self, x: VarId, val: ir::Value) {
        let (v, _) = self.vars[&x];
        self.b.def_var(v, val);
    }

    fn arg(&mut self, a: &Arg) -> ir::Value {
        match a {
            Arg::Var(x) => self.get(*x),
            Arg::Erased => self.b.ins().iconst(types::I64, 1),
        }
    }

    fn rt(&mut self, name: &str) -> ir::FuncRef {
        let id = self.jit.rt[name];
        self.jit.module.declare_func_in_func(id, self.b.func)
    }

    /// A C function of the running process (resolved by symbol), with parameters `params` and
    /// result `ret` (`types::INVALID` for none).
    fn c_func(&mut self, name: &str, params: &[ir::Type], ret: ir::Type) -> ir::FuncRef {
        let id = match self.jit.funcs.get(name) {
            Some(&id) => id,
            None => {
                let ext = |t: ir::Type| {
                    if t == types::I8 || t == types::I16 {
                        AbiParam::new(t).uext()
                    } else {
                        AbiParam::new(t)
                    }
                };
                let mut sig = self.jit.module.make_signature();
                sig.params.extend(params.iter().map(|t| ext(*t)));
                if ret != types::INVALID {
                    sig.returns.push(ext(ret));
                }
                let id = self
                    .jit
                    .module
                    .declare_function(name, Linkage::Import, &sig)
                    .unwrap_or_else(|e| interp::throw(format!("{name}: {e}")));
                self.jit.funcs.insert(name.to_string(), id);
                id
            }
        };
        self.jit.module.declare_func_in_func(id, self.b.func)
    }

    fn call_rt(&mut self, name: &str, args: &[ir::Value]) -> Option<ir::Value> {
        let f = self.rt(name);
        let c = self.b.ins().call(f, args);
        self.b.inst_results(c).first().copied()
    }

    fn function(&mut self, body: &FnBody) -> Result<(), String> {
        let entry = self.b.create_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        let params = self.params.clone();
        for p in &params {
            self.var(p.x, &p.ty);
        }
        self.declare_vars(body);
        let name = name_of(self.self_id);
        let cps: Vec<VarId> = c_params(&params, false).iter().map(|p| p.x).collect();
        let block_params = self.b.block_params(entry).to_vec();
        if takes_array(&name, cps.len()) {
            let arr = block_params[0];
            for (i, x) in cps.iter().enumerate() {
                let v = self.b.ins().load(types::I64, NOTRAP, arr, (8 * i) as i32);
                self.set(*x, v);
            }
        } else {
            for (x, v) in cps.iter().zip(block_params) {
                self.set(*x, v);
            }
        }
        for p in &params {
            if matches!(p.ty, IrType::Void) {
                let v = self.b.ins().iconst(types::I64, 1);
                self.set(p.x, v);
            }
        }
        let header = self.b.create_block();
        self.b.ins().jump(header, &[]);
        self.b.switch_to_block(header);
        self.header = Some(header);
        let mut work: Vec<(ir::Block, &FnBody, JpScope)> = Vec::new();
        self.body(body, JpScope::new(), &mut work)?;
        while let Some((blk, b, scope)) = work.pop() {
            self.b.switch_to_block(blk);
            self.body(b, scope, &mut work)?;
        }
        Ok(())
    }

    /// Emits `b` into the current block; nested bodies (join points, alternatives) are queued.
    fn body<'f>(
        &mut self,
        b: &'f FnBody,
        mut scope: JpScope,
        work: &mut Vec<(ir::Block, &'f FnBody, JpScope)>,
    ) -> Result<(), String> {
        for (k, instr) in b.instrs.iter().enumerate() {
            match instr {
                Instr::Vdecl(x, t, e) => {
                    if let Expr::Fap(c, ys) = e
                        && k + 1 == b.instrs.len()
                        && matches!(b.term, Terminal::Ret(Arg::Var(r)) if r == *x)
                        && !ys.is_empty()
                        && intern(c) == self.self_id
                    {
                        // Self tail call: evaluate the arguments, then rebind the parameters.
                        let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                        let params = self.params.clone();
                        for (p, v) in params.iter().zip(vals) {
                            self.set(p.x, v);
                        }
                        let h = self.header.unwrap();
                        self.b.ins().jump(h, &[]);
                        return Ok(());
                    }
                    let v = self.expr(e, t)?;
                    self.set(*x, v);
                }
                Instr::Jdecl(j, xs, v) => {
                    let blk = self.b.create_block();
                    work.push((blk, v, scope.clone()));
                    scope.insert(*j, (blk, xs.iter().map(|p| p.x).collect()));
                }
                Instr::Set(x, i, y) => {
                    let o = self.get(*x);
                    let v = self.arg(y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i) as i32);
                }
                Instr::SetTag(x, c) => {
                    let o = self.get(*x);
                    let v = self.b.ins().iconst(types::I8, *c as i64);
                    self.b.ins().store(NOTRAP, v, o, 7);
                }
                Instr::USet(x, i, y) => {
                    let o = self.get(*x);
                    let v = self.get(*y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i) as i32);
                }
                Instr::SSet(x, i, off, y, _) => {
                    let o = self.get(*x);
                    let v = self.get(*y);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * i + off) as i32);
                }
                Instr::Inc { x, n, check, .. } => {
                    let o = self.get(*x);
                    self.inc(o, *n, *check);
                }
                Instr::Dec { x, n, check, .. } => {
                    for _ in 0..*n {
                        let o = self.get(*x);
                        self.dec(o, *check);
                    }
                }
                Instr::Del(x) => {
                    let o = self.get(*x);
                    self.call_rt("slean_ir_rt_free_object", &[o]);
                }
            }
        }
        match &b.term {
            Terminal::Ret(a) => {
                let v = self.arg(a);
                self.b.ins().return_(&[v]);
            }
            Terminal::Jmp(j, ys) => {
                let (blk, ps) = scope
                    .get(j)
                    .cloned()
                    .ok_or_else(|| format!("jump to unknown join point block_{j}"))?;
                let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                for (p, v) in ps.iter().zip(vals) {
                    self.set(*p, v);
                }
                self.b.ins().jump(blk, &[]);
            }
            Terminal::Case { x, x_ty, alts, .. } => {
                let v = self.get(*x);
                let tag = if cl_ty(x_ty) == types::I64 && !x_ty.is_scalar() {
                    self.obj_tag(v)
                } else if cl_ty(x_ty) == types::I64 {
                    v
                } else {
                    self.b.ins().uextend(types::I64, v)
                };
                let mut sw = Switch::new();
                let mut default = None;
                for a in alts {
                    let blk = self.b.create_block();
                    match a {
                        Alt::Ctor(i, _) => {
                            if !sw.entries().contains_key(&(i.cidx as u128)) {
                                sw.set_entry(i.cidx as u128, blk);
                            }
                        }
                        Alt::Default(_) => {
                            if default.is_none() {
                                default = Some(blk);
                            }
                        }
                    }
                    work.push((blk, a.body(), scope.clone()));
                }
                let (otherwise, incomplete) = match default {
                    Some(d) => (d, false),
                    None => {
                        let blk = self.b.create_block();
                        self.b.set_cold_block(blk);
                        (blk, true)
                    }
                };
                sw.emit(&mut self.b, tag, otherwise);
                if incomplete {
                    self.b.switch_to_block(otherwise);
                    self.call_rt("slean_ir_rt_incomplete_case", &[]);
                    self.b.ins().trap(ir::TrapCode::unwrap_user(1));
                }
            }
            Terminal::Unreachable => {
                self.call_rt("slean_ir_rt_unreachable", &[]);
                self.b.ins().trap(ir::TrapCode::unwrap_user(1));
            }
        }
        Ok(())
    }

    /// `lean_obj_tag`.
    fn obj_tag(&mut self, o: ir::Value) -> ir::Value {
        let scalar = self.b.ins().band_imm_u(o, 1);
        let unboxed = self.b.ins().ushr_imm_u(o, 1);
        let ptr_blk = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b
            .ins()
            .brif(scalar, join, &[unboxed.into()], ptr_blk, &[]);
        self.b.switch_to_block(ptr_blk);
        let t = self.b.ins().uload8(types::I64, NOTRAP, o, 7);
        self.b.ins().jump(join, &[t.into()]);
        self.b.switch_to_block(join);
        r
    }

    /// `lean_inc_n` (`check`: `o` may be a tagged scalar).
    fn inc(&mut self, o: ir::Value, n: u32, check: bool) {
        let done = self.b.create_block();
        if check {
            let obj_blk = self.b.create_block();
            let scalar = self.b.ins().band_imm_u(o, 1);
            self.b.ins().brif(scalar, done, &[], obj_blk, &[]);
            self.b.switch_to_block(obj_blk);
        }
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        let st = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, rc, 0);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        self.b.set_cold_block(slow);
        self.b.ins().brif(st, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let rc2 = self.b.ins().iadd_imm_s(rc, n as i64);
        self.b.ins().store(NOTRAP, rc2, o, 0);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(slow);
        let nv = self.b.ins().iconst(types::I32, n as i64);
        self.call_rt("slean_ir_rt_inc_n", &[o, nv]);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
    }

    /// `lean_dec` (`check`: `o` may be a tagged scalar).
    fn dec(&mut self, o: ir::Value, check: bool) {
        let done = self.b.create_block();
        if check {
            let obj_blk = self.b.create_block();
            let scalar = self.b.ins().band_imm_u(o, 1);
            self.b.ins().brif(scalar, done, &[], obj_blk, &[]);
            self.b.switch_to_block(obj_blk);
        }
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        let shared = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, rc, 1);
        let fast = self.b.create_block();
        let other = self.b.create_block();
        let cold = self.b.create_block();
        self.b.set_cold_block(cold);
        self.b.ins().brif(shared, fast, &[], other, &[]);
        self.b.switch_to_block(fast);
        let rc2 = self.b.ins().iadd_imm_s(rc, -1);
        self.b.ins().store(NOTRAP, rc2, o, 0);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(other);
        let persistent = self.b.ins().icmp_imm_s(IntCC::Equal, rc, 0);
        self.b.ins().brif(persistent, done, &[], cold, &[]);
        self.b.switch_to_block(cold);
        self.call_rt("slean_ir_rt_dec_ref_cold", &[o]);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
    }

    /// `lean_alloc_ctor` (mimalloc configuration of `lean.h`).
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalar_sz: u32) -> ir::Value {
        let sz = 8 + 8 * objs as usize + scalar_sz as usize;
        let sz1 = sz.div_ceil(8) * 8;
        if sz1 > 128 * 8 {
            let t = self.b.ins().iconst(types::I32, tag as i64);
            let n = self.b.ins().iconst(types::I32, objs as i64);
            let s = self.b.ins().iconst(types::I32, scalar_sz as i64);
            return self.call_rt("slean_ir_rt_alloc_ctor", &[t, n, s]).unwrap();
        }
        let szv = self.b.ins().iconst(types::I32, sz1 as i64);
        let o = self
            .call_rt("lean_alloc_small_object_core", &[szv])
            .unwrap();
        if sz1 > sz {
            let zero = self.b.ins().iconst(types::I64, 0);
            self.b.ins().store(NOTRAP, zero, o, (sz1 - 8) as i32);
        }
        let one = self.b.ins().iconst(types::I32, 1);
        self.b.ins().store(NOTRAP, one, o, 0);
        let other = self.b.ins().iconst(types::I8, objs as i64);
        self.b.ins().store(NOTRAP, other, o, 6);
        let t = self.b.ins().iconst(types::I8, tag as i64);
        self.b.ins().store(NOTRAP, t, o, 7);
        o
    }

    fn ctor(&mut self, i: &CtorInfo, ys: &[Arg]) -> ir::Value {
        if !i.is_ref() {
            return self.b.ins().iconst(types::I64, ((i.cidx as i64) << 1) | 1);
        }
        let o = self.alloc_ctor(i.cidx, i.size, i.usize * 8 + i.ssize);
        for (k, a) in ys.iter().enumerate() {
            let v = self.arg(a);
            self.b.ins().store(NOTRAP, v, o, (8 + 8 * k) as i32);
        }
        o
    }

    fn is_exclusive(&mut self, o: ir::Value) -> ir::Value {
        let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
        self.b.ins().icmp_imm_s(IntCC::Equal, rc, 1)
    }

    fn callee(&mut self, f: &Name) -> Result<Callee, String> {
        if let Some(c) = self.callees.get(f) {
            return Ok(c.clone());
        }
        let c = self.jit.callee(f)?;
        self.callees.insert(f.clone(), c.clone());
        Ok(c)
    }

    /// Converts a value of Cranelift type `ty` to slot bits (`u64`).
    fn slot_bits(&mut self, v: ir::Value, ty: ir::Type) -> ir::Value {
        match ty {
            types::I64 => v,
            types::I8 | types::I16 | types::I32 => self.b.ins().uextend(types::I64, v),
            types::F64 => self.b.ins().bitcast(types::I64, MemFlagsData::new(), v),
            types::F32 => {
                let i = self.b.ins().bitcast(types::I32, MemFlagsData::new(), v);
                self.b.ins().uextend(types::I64, i)
            }
            _ => unreachable!("type {ty}"),
        }
    }

    fn of_slot_bits(&mut self, v: ir::Value, ty: ir::Type) -> ir::Value {
        match ty {
            types::I64 => v,
            types::I8 | types::I16 | types::I32 => self.b.ins().ireduce(ty, v),
            types::F64 => self.b.ins().bitcast(types::F64, MemFlagsData::new(), v),
            types::F32 => {
                let i = self.b.ins().ireduce(types::I32, v);
                self.b.ins().bitcast(types::F32, MemFlagsData::new(), i)
            }
            _ => unreachable!("type {ty}"),
        }
    }

    fn handle(&mut self) -> ir::Value {
        self.b.ins().iconst(types::I64, self.jit.handle as i64)
    }

    fn full_app(&mut self, f: &Name, ys: &[Arg], t: &IrType) -> Result<ir::Value, String> {
        match self.callee(f)? {
            Callee::Direct {
                func,
                decl,
                extern_c,
            } => {
                let fr = self.jit.module.declare_func_in_func(func, self.b.func);
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void) || (extern_c && matches!(p.ty, IrType::Erased))
                    {
                        continue;
                    }
                    args.push(self.arg(a));
                }
                let args = if takes_array(decl.name(), args.len()) {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                let c = self.b.ins().call(fr, &args);
                Ok(self.b.inst_results(c)[0])
            }
            Callee::Inline { cname, decl } => {
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    if matches!(p.ty, IrType::Void | IrType::Erased) {
                        continue;
                    }
                    args.push(self.arg(a));
                }
                self.inline_extern(&cname, &args)
                    .ok_or_else(|| format!("no inline code for `{cname}`"))
            }
            Callee::Boxed { func, decl } => {
                let fr = self.jit.module.declare_func_in_func(func, self.b.func);
                let mut args = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    let v = self.arg(a);
                    let o = if p.ty.is_scalar() {
                        self.box_value(v, &p.ty)
                    } else {
                        if p.borrow {
                            // The wrapper owns its parameters and decrements originally borrowed
                            // ones after the call.
                            self.inc(v, 1, true);
                        }
                        v
                    };
                    args.push(o);
                }
                let args = if args.len() > abi::LEAN_CLOSURE_MAX_ARGS {
                    vec![self.spill(&args)]
                } else {
                    args
                };
                let c = self.b.ins().call(fr, &args);
                let r = self.b.inst_results(c)[0];
                let ret = decl.result_type().clone();
                if ret.is_scalar() {
                    // This unboxing is not in the IR: consume the box.
                    let u = self.unbox_value(r, &ret);
                    self.dec(r, true);
                    Ok(u)
                } else {
                    Ok(r)
                }
            }
            Callee::Interp(decl) => {
                let mut slots = Vec::new();
                for (p, a) in decl.params().iter().zip(ys) {
                    let v = self.arg(a);
                    slots.push(self.slot_bits(v, cl_ty(&p.ty)));
                }
                let arr = self.spill(&slots);
                let h = self.handle();
                let fid = self.b.ins().iconst(types::I32, intern(f) as i64);
                let r = self.call_rt("slean_ir_rt_call", &[h, fid, arr]).unwrap();
                Ok(self.of_slot_bits(r, cl_ty(t)))
            }
        }
    }

    /// Stores 64-bit values into a stack array and returns its address.
    fn spill(&mut self, vals: &[ir::Value]) -> ir::Value {
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (8 * vals.len().max(1)) as u32,
            3,
        ));
        for (i, v) in vals.iter().enumerate() {
            self.b
                .ins()
                .stack_store(types::I64, *v, slot, (8 * i) as i32);
        }
        self.b.ins().stack_addr(types::I64, slot, 0)
    }

    fn constant(&mut self, f: &Name, t: &IrType) -> Result<ir::Value, String> {
        let ty = cl_ty(t);
        let decl = self
            .jit
            .env
            .decl(f)
            .ok_or_else(|| format!("(interpreter) unknown declaration '{f}'"))?;
        let sym = self.jit.c_name(&decl);
        let p = abi::lookup_symbol(&sym);
        if !p.is_null() && !self.jit.defined.contains_key(&intern(f)) {
            // A native constant: its global variable, initialized by its module.
            let addr = self.b.ins().iconst(types::I64, p as i64);
            return Ok(self.b.ins().load(ty, NOTRAP, addr, 0));
        }
        // Otherwise its value is computed once, by the interpreter, into a cell of this code:
        // `[initialized, value]`.
        let cell = Box::into_raw(Box::new([0u64; 2])) as i64;
        let addr = self.b.ins().iconst(types::I64, cell);
        let flag = self.b.ins().load(types::I64, NOTRAP, addr, 0);
        let fast = self.b.create_block();
        let slow = self.b.create_block();
        let join = self.b.create_block();
        let r = self.b.append_block_param(join, types::I64);
        self.b.set_cold_block(slow);
        self.b.ins().brif(flag, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let v = self.b.ins().load(types::I64, NOTRAP, addr, 8);
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(slow);
        let h = self.handle();
        let fid = self.b.ins().iconst(types::I32, intern(f) as i64);
        let v = self.call_rt("slean_ir_rt_load", &[h, fid, addr]).unwrap();
        self.b.ins().jump(join, &[v.into()]);
        self.b.switch_to_block(join);
        Ok(self.of_slot_bits(r, ty))
    }

    fn lit(&mut self, v: &LitVal, t: &IrType) -> Result<ir::Value, String> {
        // The interpreter's literal values: scalars as slot bits, objects persistent.
        let bits = crate::code::literal_bits(v, crate::code::ty(t)?)?;
        let ty = cl_ty(t);
        Ok(match ty {
            types::F64 => self.b.ins().f64const(f64::from_bits(bits)),
            types::F32 => self.b.ins().f32const(f32::from_bits(bits as u32)),
            _ => self.b.ins().iconst(ty, bits as i64),
        })
    }

    fn expr(&mut self, e: &Expr, t: &IrType) -> Result<ir::Value, String> {
        Ok(match e {
            Expr::Ctor(i, ys) => self.ctor(i, ys),
            Expr::Reset(n, x) => {
                let o = self.get(*x);
                let excl = self.is_exclusive(o);
                let yes = self.b.create_block();
                let no = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, types::I64);
                self.b.ins().brif(excl, yes, &[], no, &[]);
                self.b.switch_to_block(yes);
                let nv = self.b.ins().iconst(types::I32, *n as i64);
                self.call_rt("slean_ir_rt_ctor_release", &[o, nv]);
                self.b.ins().jump(join, &[o.into()]);
                self.b.switch_to_block(no);
                self.dec(o, false);
                let boxed0 = self.b.ins().iconst(types::I64, 1);
                self.b.ins().jump(join, &[boxed0.into()]);
                self.b.switch_to_block(join);
                r
            }
            Expr::Reuse(x, i, upd, ys) => {
                let o = self.get(*x);
                let scalar = self.b.ins().band_imm_u(o, 1);
                let fresh = self.b.create_block();
                let reuse = self.b.create_block();
                let join = self.b.create_block();
                let r = self.b.append_block_param(join, types::I64);
                self.b.ins().brif(scalar, fresh, &[], reuse, &[]);
                self.b.switch_to_block(fresh);
                let n = self.ctor(i, ys);
                self.b.ins().jump(join, &[n.into()]);
                self.b.switch_to_block(reuse);
                if *upd {
                    let tv = self.b.ins().iconst(types::I8, i.cidx as i64);
                    self.b.ins().store(NOTRAP, tv, o, 7);
                }
                for (k, a) in ys.iter().enumerate() {
                    let v = self.arg(a);
                    self.b.ins().store(NOTRAP, v, o, (8 + 8 * k) as i32);
                }
                self.b.ins().jump(join, &[o.into()]);
                self.b.switch_to_block(join);
                r
            }
            Expr::Proj(i, x) | Expr::UProj(i, x) => {
                let o = self.get(*x);
                self.b.ins().load(types::I64, NOTRAP, o, (8 + 8 * i) as i32)
            }
            Expr::SProj(n, off, x) => {
                let o = self.get(*x);
                self.b
                    .ins()
                    .load(cl_ty(t), NOTRAP, o, (8 + 8 * n + off) as i32)
            }
            Expr::Fap(c, ys) => {
                if ys.is_empty() {
                    self.constant(c, t)?
                } else {
                    self.full_app(c, ys, t)?
                }
            }
            Expr::Pap(c, ys) => {
                let callee = self.callee(c)?;
                let (fptr, arity) = match &callee {
                    Callee::Direct { func, decl, .. } | Callee::Boxed { func, decl } => {
                        let fr = self.jit.module.declare_func_in_func(*func, self.b.func);
                        (self.b.ins().func_addr(types::I64, fr), decl.params().len())
                    }
                    Callee::Interp(_) | Callee::Inline { .. } => {
                        // A closure over an interpreter stub.
                        let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                        let arr = self.spill(&vals);
                        let h = self.handle();
                        let fid = self.b.ins().iconst(types::I32, intern(c) as i64);
                        let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                        return Ok(self.call_rt("slean_ir_rt_pap", &[h, fid, arr, n]).unwrap());
                    }
                };
                let a = self.b.ins().iconst(types::I32, arity as i64);
                let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                let cls = self
                    .call_rt("slean_ir_rt_alloc_closure", &[fptr, a, n])
                    .unwrap();
                for (k, y) in ys.iter().enumerate() {
                    let v = self.arg(y);
                    self.b.ins().store(NOTRAP, v, cls, (24 + 8 * k) as i32);
                }
                cls
            }
            Expr::Ap(x, ys) => {
                let f = self.get(*x);
                let vals: Vec<ir::Value> = ys.iter().map(|a| self.arg(a)).collect();
                let arr = self.spill(&vals);
                let n = self.b.ins().iconst(types::I32, ys.len() as i64);
                self.call_rt("slean_ir_rt_apply_n", &[f, n, arr]).unwrap()
            }
            Expr::Box(bt, x) => {
                let v = self.get(*x);
                self.box_value(v, bt)
            }
            Expr::Unbox(x) => {
                let o = self.get(*x);
                self.unbox_value(o, t)
            }
            Expr::Lit(v, _) => self.lit(v, t)?,
            Expr::IsShared(x) => {
                let o = self.get(*x);
                let rc = self.b.ins().load(types::I32, NOTRAP, o, 0);
                self.b.ins().icmp_imm_s(IntCC::NotEqual, rc, 1)
            }
        })
    }

    /// `lean_box`, `lean_box_uint64`, ... of a value of type `t` (owned result).
    fn box_value(&mut self, v: ir::Value, t: &IrType) -> ir::Value {
        match t {
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                let w = self.b.ins().uextend(types::I64, v);
                let s = self.b.ins().ishl_imm_u(w, 1);
                self.b.ins().bor_imm_u(s, 1)
            }
            IrType::UInt64 => self.call_rt("slean_ir_rt_box_uint64", &[v]).unwrap(),
            IrType::USize => self.call_rt("slean_ir_rt_box_usize", &[v]).unwrap(),
            IrType::Float => self.call_rt("slean_ir_rt_box_float", &[v]).unwrap(),
            IrType::Float32 => self.call_rt("slean_ir_rt_box_float32", &[v]).unwrap(),
            _ => v,
        }
    }

    /// `lean_unbox`, `lean_unbox_uint64`, ... to a value of type `t` (borrows `o`).
    fn unbox_value(&mut self, o: ir::Value, t: &IrType) -> ir::Value {
        match t {
            IrType::UInt8 | IrType::UInt16 | IrType::UInt32 => {
                let s = self.b.ins().ushr_imm_u(o, 1);
                self.b.ins().ireduce(cl_ty(t), s)
            }
            IrType::UInt64 | IrType::USize => self.b.ins().load(types::I64, NOTRAP, o, 8),
            IrType::Float => self.b.ins().load(types::F64, NOTRAP, o, 8),
            IrType::Float32 => self.b.ins().load(types::F32, NOTRAP, o, 8),
            _ => o,
        }
    }
}

/// The boxed symbol of `stem` (`mkMangledBoxedName`), re-exported for callers of [`Jit`].
pub fn boxed_symbol(stem: &str) -> String {
    mangled_boxed_name(stem)
}
