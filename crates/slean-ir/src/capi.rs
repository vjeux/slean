//! The C entry points of Lean's interpreter (`src/library/ir_interpreter.cpp`, Lean v4.36.0), so
//! that a binary linking Lean's compiled frontend can use slean-ir instead of the C++
//! interpreter: `lean_eval_const`, `lean_eval_main`, `lean_run_init` and `lean_run_mod_init_core`.
//!
//! [`LeanEnv`] answers the interpreter's questions about a Lean `Environment` object by calling
//! the same `@[export]`ed Lean functions as the C++ interpreter, through lean-calls, with objects
//! as lean-obj handles. Code compiled from persistent (imported) IR declarations is shared by all
//! environments; code of the current module's declarations lives as long as its `LeanEnv`. The
//! raw boundary with the interpreter core (the entry points' arguments and results, closure
//! contexts and stub declarations) is the few audited blocks left.
use std::sync::{Arc, OnceLock, RwLock};

use lean_calls::init::prelude as lprelude;
use lean_obj::ffi::{as_raw, into_raw};
use lean_obj::{LString, Nat, Obj as LObj, Value};
use lean_types::init::prelude::Name as LName;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, FxMap, intern, name_of};
use crate::decode::{Decoder, LiveObj};
use crate::interp::{self, Env, Interp, catch, run_boxed, type_returns_uint32, with_interpreter};
use crate::name::{Comp, Name};
use lean_types::prelude::*;

/// A lean-obj object pointer as the interpreter's (`abi::Obj`, the same layout).
fn raw<T: Value>(v: &T) -> Obj {
    as_raw(v) as Obj
}

/// lean-obj's object pointer type.
type RawLean = *mut lean_obj::ffi::lean_object;

/// A Lean object held by a process-wide cache or by code compiled from it, and only read or
/// reference-counted, which Lean does from any thread.
struct Held<T>(T);
// SAFETY: as above.
unsafe impl<T> Send for Held<T> {}
// SAFETY: as above.
unsafe impl<T> Sync for Held<T> {}

/// Whether `o` is persistent (imported, or marked so): never freed, reference-count free.
fn is_persistent(o: &LObj) -> bool {
    // SAFETY: reading the header of a live object.
    !o.is_scalar() && unsafe { abi::lean_is_persistent(raw(o)) }
}

/// The bytes of the string object `s` (borrowed for as long as `s`).
fn str_bytes(s: &LObj) -> &[u8] {
    // SAFETY: a live string object (a name component), read while `s` is borrowed.
    unsafe { abi::lean_string_bytes(raw(s)) }
}

/// Persistent Lean `Name` objects of function ids.
fn name_obj(f: FnId) -> LName {
    static C: OnceLock<RwLock<FxMap<FnId, Held<LName>>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    if let Some(n) = c.read().unwrap().get(&f) {
        return n.0.clone();
    }
    let n = lean_name(&name_of(f));
    c.write().unwrap().insert(f, Held(n.clone()));
    n
}

/// A new persistent Lean `Name`. Lean's C++ interpreter passes the IR's own name objects to the
/// environment queries, so building these is not counted in heartbeats.
fn lean_name(n: &Name) -> LName {
    abi::without_heartbeats(|| {
        let mut o: LName = Value::from_obj(LObj::boxed(0));
        // Lean's constructors compute the cached hash.
        for c in n.comps() {
            o = match c {
                Comp::Str(s) => lprelude::mk_str(o, LString::new(s)),
                Comp::Num(i) => lprelude::mk_num(o, Nat::small(*i as usize)),
            };
        }
        if !o.as_obj().is_scalar() {
            // SAFETY: an object this function owns, made immortal.
            unsafe { abi::lean_mark_persistent(raw(&o)) };
        }
        o
    })
}

/// The name of the (borrowed) Lean `Name` object `n`.
fn decode_name(n: &LObj) -> Name {
    Decoder::new()
        .name(LiveObj(raw(n)))
        .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")))
}

/// Code compiled from `Decl` objects, by object address. Persistent (imported) declarations stay
/// for the process; the current module's declarations are kept alive by a reference while cached,
/// so that their address cannot be reused, and the cache of those is emptied when it grows past
/// [`LOCAL_CODES_MAX`].
struct DeclCodes {
    persistent: FxMap<usize, Arc<Code>>,
    local: FxMap<usize, (Arc<Code>, Held<LObj>)>,
}

const LOCAL_CODES_MAX: usize = 10_000;

fn decl_codes() -> &'static RwLock<DeclCodes> {
    static C: OnceLock<RwLock<DeclCodes>> = OnceLock::new();
    C.get_or_init(|| {
        RwLock::new(DeclCodes {
            persistent: FxMap::default(),
            local: FxMap::default(),
        })
    })
}

/// Interned function ids by the hash Lean caches in `Name` objects (its `hash` computed field).
fn ids_by_lean_hash() -> &'static RwLock<FxMap<u64, Vec<FnId>>> {
    static C: OnceLock<RwLock<FxMap<u64, Vec<FnId>>>> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// The hash Lean caches in the name object `o` (`Name.hash`: the scalar field after the two object
/// fields of `str` and `num`, at offset 0 of the scalar area; 1723 for `anonymous`).
fn lean_name_hash(o: &LObj) -> u64 {
    o.ctor().map_or(1723, |c| c.u64(0))
}

/// Whether the name object `o` has the components `comps`, compared without allocating: `str`
/// (tag 1) and `num` (tag 2) have the prefix in field 0 and the component in field 1.
fn name_obj_eq(o: &LObj, comps: &[Comp]) -> bool {
    let mut o = o;
    for c in comps.iter().rev() {
        let Some(ctor) = o.ctor() else {
            return false;
        };
        let v = ctor.field(1);
        let same = match (ctor.tag(), c) {
            (1, Comp::Str(s)) => str_bytes(v) == s.as_bytes(),
            (2, Comp::Num(n)) => v.unbox().is_some_and(|x| x as u64 == *n),
            _ => false,
        };
        if !same {
            return false;
        }
        o = ctor.field(0);
    }
    o.is_scalar()
}

/// The function id of the (borrowed) Lean `Name` object `o`. Persistent names (those of
/// imported declarations) are cached by address; others are found by Lean's cached hash and
/// compared, and decoded only the first time their name is seen.
fn name_id(o: &LObj) -> FnId {
    static C: OnceLock<RwLock<FxMap<usize, FnId>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    let persistent = is_persistent(o);
    if persistent && let Some(&f) = c.read().unwrap().get(&o.addr()) {
        return f;
    }
    let h = lean_name_hash(o);
    let found = ids_by_lean_hash().read().unwrap().get(&h).and_then(|ids| {
        ids.iter()
            .copied()
            .find(|&f| name_obj_eq(o, name_of(f).comps()))
    });
    let f = match found {
        Some(f) => f,
        None => {
            let f = intern(&decode_name(o));
            ids_by_lean_hash()
                .write()
                .unwrap()
                .entry(h)
                .or_default()
                .push(f);
            f
        }
    };
    if persistent {
        c.write().unwrap().insert(o.addr(), f);
    }
    f
}

/// The name object of the `Decl` object `d` (its field 0).
fn decl_name_obj(d: &LObj) -> &LObj {
    match d.ctor() {
        Some(c) => c.field(0),
        None => interp::throw("an IR declaration that is not a constructor"),
    }
}

/// The code of the (borrowed) `Decl` object `d`: its signature now, its body when first run.
fn lazy_code(d: &LObj) -> Result<Code, String> {
    let name = name_of(name_id(decl_name_obj(d)));
    let sig = Decoder::new()
        .decl_signature(LiveObj(raw(d)), Some(name))
        .map_err(|e| e.to_string())?;
    let r = Held(d.clone());
    let source: crate::code::BodySource = Box::new(move || {
        // The whole `Held` (`Send`), not its field.
        let r = &r;
        let decl = Decoder::new()
            .decl(LiveObj(raw(&r.0)))
            .map_err(|e| e.to_string())?;
        crate::code::compile_body(&decl)
    });
    Code::lazy(
        sig.name,
        &sig.params,
        &sig.ty,
        sig.sorry_dep,
        sig.is_extern,
        sig.body_is_unreachable,
        d.addr(),
        source,
    )
}

/// The code of the (borrowed) `Decl` object `d`, compiling it on first use.
fn decl_code(d: &LObj) -> Arc<Code> {
    let persistent = is_persistent(d);
    let addr = d.addr();
    {
        let c = decl_codes().read().unwrap();
        let found = if persistent {
            c.persistent.get(&addr)
        } else {
            c.local.get(&addr).map(|(code, _)| code)
        };
        if let Some(code) = found {
            return code.clone();
        }
    }
    let code = Arc::new(lazy_code(d).unwrap_or_else(|e| {
        interp::throw(format!(
            "decoding the IR of {}: {e}",
            name_of(name_id(decl_name_obj(d)))
        ))
    }));
    let mut c = decl_codes().write().unwrap();
    if persistent {
        c.persistent.insert(addr, code.clone());
    } else {
        if c.local.len() >= LOCAL_CODES_MAX {
            c.local.clear();
        }
        c.local
            .entry(addr)
            .or_insert_with(|| (code.clone(), Held(d.clone())));
    }
    code
}

/// An interpreter environment over a Lean `Environment` and `Options`. Its queries call Lean
/// exactly where `ir_interpreter.cpp` does (once per interpreter and function, ...), since what
/// they allocate counts in heartbeats; only slean-ir's own work (decoding and compiling IR) is
/// cached across interpreters.
pub struct LeanEnv {
    env: RawLean,
    opts: RawLean,
    /// References to both, for an environment that outlives its creating call
    /// ([`LeanEnv::new_owned`]).
    _held: Option<(LeanEnvironment, Options)>,
}

// SAFETY: the objects are only read and reference-counted, which Lean does from any thread.
unsafe impl Send for LeanEnv {}
// SAFETY: as above.
unsafe impl Sync for LeanEnv {}

/// An imported module: its index among the imports and its name.
struct ImportedModule {
    idx: lean_obj::Nat,
    name: lean_types::init::prelude::Name,
}

impl LeanEnv {
    /// The imported module that declares `f`, if any: a key (its name's object, which the imports
    /// keep alive) and the module.
    fn imported_module(&self, f: &Name) -> Option<(usize, ImportedModule)> {
        let env = self.env();
        let opt_idx = slean_env::environment::get_module_idx_for_q(env, &name_obj(intern(f)));
        let idx = opt_idx.get()?;
        let names = slean_env::environment::all_imported_module_names(env);
        let name = idx.to_u64().and_then(|i| names.get(i as usize))?.clone();
        Some((
            as_raw(&name) as usize,
            ImportedModule {
                idx: idx.clone(),
                name,
            },
        ))
    }

    /// An imported module's name and its initializer's symbol.
    fn module_init_symbol(&self, m: &ImportedModule) -> (Name, String) {
        let pkg = slean_compiler_ir::compiler::mod_pkg_ext::environment_get_module_package_by_idx_q(
            self.env(),
            &m.idx,
        );
        let module_name = name_of(name_id(m.name.as_obj()));
        let init = crate::name::module_init_fn_name(
            &module_name,
            pkg.get().map(|p| p.as_str()),
            crate::name::IrPhases::All,
        );
        (module_name, init)
    }
    /// Borrows `env` and `opts` for the call that creates this environment (an entry point or a
    /// stub closure's invocation), as the C++ interpreter refers to its caller's objects: holding
    /// references longer would make them shared, and Lean's in-place updates of the environment
    /// copy shared objects (allocations that count in heartbeats).
    ///
    /// # Safety
    /// `env` and `opts` are a valid Lean `Environment` and `Options` that outlive this value.
    pub unsafe fn new(env: Obj, opts: Obj) -> LeanEnv {
        LeanEnv {
            env: env as RawLean,
            opts: opts as RawLean,
            _held: None,
        }
    }

    /// Like [`LeanEnv::new`], holding references: for code compiled just in time, which outlives
    /// the call that compiled it (its calls into the interpreter run in this environment when
    /// no interpreter of the thread can take them).
    ///
    /// # Safety
    /// `env` and `opts` are a valid Lean `Environment` and `Options`.
    pub unsafe fn new_owned(env: Obj, opts: Obj) -> LeanEnv {
        // SAFETY: valid objects, per the contract.
        let e = unsafe { LeanEnv::new(env, opts) };
        e.owned_copy()
    }

    /// This environment holding its own references.
    fn owned_copy(&self) -> LeanEnv {
        LeanEnv {
            env: self.env,
            opts: self.opts,
            _held: Some((self.env().clone(), self.opts().clone())),
        }
    }

    /// [`LeanEnv::owned_copy`] with the objects marked multi-threaded (atomic counts), as a value
    /// given to a task is: for code that any thread may run (spec 015 FR10).
    fn shared_copy(&self) -> LeanEnv {
        let env = lean_obj::Shared::new(self.env().clone()).into_inner();
        let opts = lean_obj::Shared::new(self.opts().clone()).into_inner();
        LeanEnv {
            env: self.env,
            opts: self.opts,
            _held: Some((env, opts)),
        }
    }

    fn env(&self) -> &LeanEnvironment {
        // SAFETY: a valid `Environment` for this value's life (`new`'s contract, or `held`).
        unsafe { lean_obj::ffi::borrow(&self.env) }
    }

    fn opts(&self) -> &Options {
        // SAFETY: valid `Options` for this value's life (`new`'s contract, or `held`).
        unsafe { lean_obj::ffi::borrow(&self.opts) }
    }

    /// `find_ir_decl` / `find_ir_decl_boxed`: the `Option Decl` of `f`.
    fn find_decl(&self, f: FnId, boxed: bool) -> lean_types::Option<IrDecl> {
        let find = if boxed {
            slean_compiler_ir::compiler::ir::compiler_m::find_interp_decl_boxed
        } else {
            slean_compiler_ir::compiler::ir::compiler_m::find_interp_decl
        };
        find(self.env().clone(), name_obj(f))
    }

    fn find(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        let opt = self.find_decl(f, boxed);
        opt.get().map(|d| decl_code(d.as_obj()))
    }

    /// An `Option Name` query of `f`, decoded.
    fn name_query(
        &self,
        q: fn(LeanEnvironment, LName) -> lean_types::Option<LName>,
        f: &Name,
    ) -> Option<Name> {
        q(self.env().clone(), name_obj(intern(f)))
            .get()
            .map(|n| decode_name(n.as_obj()))
    }
}

type IrDecl = lean_types::lean::compiler::ir::basic::Decl;

impl Env for LeanEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, false)
    }

    fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, true)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        slean_compiler_ir::compiler::mod_pkg_ext::get_symbol_stem(
            self.env().clone(),
            name_obj(intern(f)),
        )
        .as_str()
        .to_string()
    }

    fn native_names(&self, f: &Name) -> (String, String) {
        let s = slean_compiler_ir::compiler::mod_pkg_ext::get_symbol_stem(
            self.env().clone(),
            name_obj(intern(f)),
        );
        // `mk_mangled_boxed_name(mangled)` takes a new reference to the stem, which C++ keeps:
        // the stem is shared, so the append copies it, as in C++.
        let b = slean_compiler_ir::compiler::name_mangling::mk_mangled_boxed_name(s.clone());
        (s.as_str().to_string(), b.as_str().to_string())
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        // `name::get_string`: the last string component.
        self.name_query(
            slean_compiler_ir::compiler::export_attr::get_export_name_for_q,
            f,
        )
        .map(|n| n.last_str().unwrap_or_default().to_string())
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        self.name_query(
            slean_compiler_ir::compiler::init_attr::get_init_fn_name_for_q,
            f,
        )
        .is_some()
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        let Some((key, module)) = self.imported_module(f) else {
            // The module being elaborated, or no module at all.
            return true;
        };
        static CACHE: OnceLock<RwLock<FxMap<usize, bool>>> = OnceLock::new();
        let cache = CACHE.get_or_init(Default::default);
        if let Some(&b) = cache.read().unwrap().get(&key) {
            return b;
        }
        let b = !abi::lookup_symbol(&self.module_init_symbol(&module).1).is_null();
        cache.write().unwrap().insert(key, b);
        b
    }

    fn native_module(&self, f: &Name) -> Option<crate::probe::NativeModule> {
        let (_, module) = self.imported_module(f)?;
        let (module, init_symbol) = self.module_init_symbol(&module);
        Some(crate::probe::NativeModule {
            has_native: !abi::lookup_symbol(&init_symbol).is_null(),
            module,
            init_symbol,
        })
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_compiler_ir::compiler::init_attr::get_regular_init_fn_name_for_q,
            f,
        )
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.name_query(
            slean_compiler_ir::compiler::ir::compiler_m::get_sorry_dep,
            f,
        )
    }

    fn time_interpretation(&self, decl: Option<FnId>, f: &mut dyn FnMut()) {
        // `time_task t("interpretation", opts, fn)` in `with_interpreter`: nothing to time with the
        // profiler off.
        if !slean_data::util::profile::get_profiler(self.opts().clone()) {
            return f();
        }
        /// The `Unit → α` closure `profileit` applies once: its fixed argument boxes the address
        /// of `f` below.
        unsafe extern "C-unwind" fn run(slot: Obj, _unit: Obj) -> Obj {
            // SAFETY: `slot` boxes the address of the `&mut dyn FnMut()` below, alive while
            // `lean_profileit` runs, which applies this closure once before it returns; both
            // arguments are scalars (nothing to release).
            let f = unsafe { &mut *(abi::lean_unbox(slot) as *mut &mut dyn FnMut()) };
            f();
            abi::lean_box(0)
        }
        let mut f: &mut dyn FnMut() = f;
        // SAFETY: a closure of arity 2 with one fixed scalar argument (the address of `f`, which
        // outlives the call: user-space addresses fit a box); `lean_profileit` borrows the fresh
        // category and this environment's options and takes the closure and `decl` owned; its
        // result is the closure's, a scalar.
        unsafe {
            let clo = abi::lean_alloc_closure(run as *const () as *mut std::ffi::c_void, 2, 1);
            abi::lean_closure_set(
                clo,
                0,
                abi::lean_box(&mut f as *mut &mut dyn FnMut() as usize),
            );
            let category = abi::mk_string("interpretation");
            let decl = match decl {
                Some(d) => into_raw(name_obj(d)) as Obj,
                None => abi::lean_box(0),
            };
            let r = abi::lean_profileit(category, self.opts as Obj, clo, decl);
            abi::lean_dec(r);
            abi::lean_dec(category);
        }
    }

    fn start_interpreter(&self) -> bool {
        // The interpreter's constructor: `opts.get_bool(interpreter.prefer_native, true)`.
        static PREFER: OnceLock<FnId> = OnceLock::new();
        let prefer = name_obj(
            *PREFER.get_or_init(|| intern(&Name::from_dotted("interpreter.prefer_native"))),
        );
        slean_data::data::options::option_get_bool(self.opts().clone(), prefer, true)
    }

    fn closure_decl(&self, code: &Code) -> Obj {
        // SAFETY: the code keeps its `Decl` object alive; the closure takes a new reference.
        unsafe { abi::lean_inc(code.origin as Obj) };
        code.origin as Obj
    }

    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        let p = o as RawLean;
        // SAFETY: a `Decl` object stored by `closure_decl`, alive while the closure is.
        decl_code(unsafe { lean_obj::ffi::borrow::<LObj>(&p) })
    }

    fn main_returns_uint32(&self) -> bool {
        // Reading the `ConstantInfo` of `main` in the kernel environment.
        let kenv = slean_env::environment::to_kernel_env(self.env().clone());
        let o = slean_env::environment::kernel_find_q(
            kenv,
            name_obj(intern(&Name::from_dotted("main"))),
        );
        o.get()
            .is_some_and(|ci| type_returns_uint32(LiveObj(raw(ci))).unwrap_or(false))
    }

    fn identity(&self) -> (usize, usize) {
        (self.env as usize, self.opts as usize)
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        // New references for the closure.
        (
            into_raw(self.env().clone()) as Obj,
            into_raw(self.opts().clone()) as Obj,
        )
    }

    fn jit_compile(&self, code: &Code, known: &crate::interp::KnownCodes) {
        // The environment of the interpreter running `code`, which the compiled code's handle
        // keeps for every thread that runs the code: its counts must be atomic, or two threads
        // updating them at once lose updates and free it early.
        crate::jit::compile_hot(Arc::new(self.shared_copy()), code, known);
    }

    fn owned(&self) -> Option<Arc<dyn Env>> {
        Some(Arc::new(self.owned_copy()))
    }
}

impl crate::jit::JitEnv for LeanEnv {
    fn decl(&self, f: &Name) -> Option<Arc<crate::types::Decl>> {
        // spec 015 FR10: the declarations of the module being elaborated are read from its
        // kernel-checked environment, which the running code may itself be producing (a
        // tactic's code, say): the compiler waits for none of them, leaving such a function to
        // the interpreter until that environment is ready.
        let n = name_obj(intern(f));
        if slean_env::environment::get_module_idx_for_q(self.env(), &n)
            .get()
            .is_none()
            && lean_calls::init::system::io::get_task_state(&self.env().checked()) != 2
        {
            return None;
        }
        let opt = self.find_decl(intern(f), false);
        opt.get().and_then(|d| decoded_decl(d.as_obj()))
    }
}

/// The IR declaration of a `Decl` object, decoded (cached for persistent, imported objects).
fn decoded_decl(d: &LObj) -> Option<Arc<crate::types::Decl>> {
    static CACHE: OnceLock<RwLock<FxMap<usize, Arc<crate::types::Decl>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    let persistent = is_persistent(d);
    if persistent && let Some(x) = cache.read().unwrap().get(&d.addr()) {
        return Some(x.clone());
    }
    let decl = Arc::new(Decoder::new().decl(LiveObj(raw(d))).ok()?);
    if persistent {
        cache.write().unwrap().insert(d.addr(), decl.clone());
    }
    Some(decl)
}

fn make_lean_env(env: Obj, opts: Obj) -> Arc<dyn Env> {
    // SAFETY: objects of a stub closure's invocation or of a C entry point's arguments, which
    // outlive the interpreter using this environment.
    Arc::new(unsafe { LeanEnv::new(env, opts) })
}

pub(crate) fn init() {
    static INIT: OnceLock<()> = OnceLock::new();
    INIT.get_or_init(|| {
        abi::load_process().expect("the Lean runtime symbols of this process");
        interp::set_lean_env_factory(make_lean_env);
    });
}

/// spec 011 FR19: binds the interpreter to this process's runtime and to Lean's environment objects
/// (idempotent): what the C entry points do first, for an import image's hit, which skips the
/// initializers that would (slean-compiler-ir's `init_attr::ensure_interpreter_ready`).
#[unsafe(no_mangle)]
pub extern "C" fn slean_ir_ensure_ready() -> u8 {
    init();
    1
}

/// `with_interpreter` on a Lean environment: reuse this thread's interpreter if it runs on the
/// same environment and options.
fn with_lean_env<R>(env: Obj, opts: Obj, decl: FnId, f: impl FnOnce(&Interp) -> R) -> R {
    init();
    with_interpreter(make_lean_env(env, opts), Some(decl), f)
}

/// `Name.str .anonymous s` built as C++'s `name(char const *)` does: `ir_interpreter.cpp` builds
/// such names (for `main`), and what they allocate counts in heartbeats.
fn cpp_name(s: &str) -> LName {
    lprelude::mk_str(Value::from_obj(LObj::boxed(0)), LString::new(s))
}

/// `evalConstCore (Î±) (env : @& Environment) (opts : @& Options) (constName : @& Name) :
/// Except String Î±`.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_const(env: Obj, opts: Obj, c: Obj) -> Obj {
    // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature); the result is an
    // owned `Except String Î±` holding the value `run_boxed` returned.
    unsafe {
        let cp = c as RawLean;
        let c = lean_obj::ffi::borrow::<LObj>(&cp);
        let r = catch(|| Ok(name_id(c)))
            .and_then(|f| with_lean_env(env, opts, f, |i| i.catch(|| run_boxed(i, f, &mut []))));
        match r {
            Ok(v) => {
                let o = abi::lean_alloc_ctor(1, 1, 0);
                abi::lean_ctor_set(o, 0, v);
                o
            }
            Err(msg) => {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::mk_string(&msg));
                o
            }
        }
    }
}

/// `interpreter::run_main`, with `main`'s arguments as Lean's `List String` (borrowed).
///
/// # Safety
/// `args` is a valid `List String`.
unsafe fn run_main(i: &Interp, args: Obj) -> interp::IResult<u32> {
    let f = intern(&Name::from_dotted("main"));
    // `get_decl("main")`
    let n = cpp_name("main");
    let code = i.env().code(f);
    drop(n);
    let Some(code) = code else {
        return Err(interp::fail("(interpreter) unknown declaration 'main'"));
    };
    // SAFETY: Lean objects as `run_main` builds and passes them; `w` is the owned IO result.
    unsafe {
        let mut call_args = Vec::new();
        if code.params.len() == 2 {
            // `List String â IO _`
            abi::lean_inc(args);
            call_args.push(args);
        }
        call_args.push(abi::lean_io_mk_world());
        // `call_boxed("main", ...)`
        let n = cpp_name("main");
        let w = i.call_boxed(f, &mut call_args)?;
        drop(n);
        Ok(if abi::lean_io_result_is_ok(w) {
            // `m_env.get("main").get_type()`
            let n = cpp_name("main");
            let ret = if i.env().main_returns_uint32() {
                abi::lean_unbox_uint32(abi::lean_io_result_get_value(w))
            } else {
                0
            };
            drop(n);
            abi::lean_dec_ref(w);
            ret
        } else {
            abi::lean_io_result_show_error(w);
            abi::lean_dec_ref(w);
            1
        })
    }
}

/// `runMain (env : @& Environment) (opts : @& Options) (args : @& List String) : BaseIO UInt32`.
///
/// An error escapes Lean's `runMain` in C++ and ends the process after printing it; here it is
/// printed the same way and `runMain` returns 1.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_main(env: Obj, opts: Obj, args: Obj) -> u32 {
    // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature).
    unsafe {
        init();
        // `run_main(env, opts, args)` passes `name("main")` to `with_interpreter`.
        let n = cpp_name("main");
        let main = intern(&Name::from_dotted("main"));
        let r = with_lean_env(env, opts, main, |i| i.catch(|| run_main(i, args)));
        drop(n);
        match r {
            Ok(code) => code,
            Err(msg) => {
                abi::print_error(&msg);
                1
            }
        }
    }
}

/// `runInit (env : @& Environment) (opts : @& Options) (decl initDecl : @& Name) : IO Unit`, whose C
/// entry point took a trailing unused world argument until v4.37 (spec 036 FR3): the function is
/// written once, with or without it.
macro_rules! lean_run_init {
    ($($world:ident: $world_ty:ty)?) => {
        /// `runInit (env : @& Environment) (opts : @& Options) (decl initDecl : @& Name) : IO Unit`.
        ///
        /// # Safety
        /// Called by Lean's compiled code with valid borrowed objects.
        #[unsafe(no_mangle)]
        pub unsafe extern "C-unwind" fn lean_run_init(
            env: Obj,
            opts: Obj,
            decl: Obj,
            init_decl: Obj,
            $($world: $world_ty,)?
        ) -> Obj {
            // SAFETY: valid borrowed arguments (Lean's C++ entry point's signature); the result is
            // an owned IO result.
            unsafe {
                let (dp, ip) = (decl as RawLean, init_decl as RawLean);
                let (d, i) = (
                    lean_obj::ffi::borrow::<LObj>(&dp),
                    lean_obj::ffi::borrow::<LObj>(&ip),
                );
                match catch(|| Ok((name_id(d), name_id(i)))) {
                    Ok((decl, init_decl)) => {
                        with_lean_env(env, opts, decl, |i| interp::run_init(i, decl, init_decl))
                    }
                    Err(msg) => abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(
                        abi::mk_string(&msg),
                    )),
                }
            }
        }
    };
}

slean_version::if_else_ge_4_37! {{
    lean_run_init!();
} else {
    lean_run_init!(_world: Obj);
}}

slean_version::if_ge_4_37! {
    /// `markNonNativeModule (mod : @& Name) : BaseIO Unit` (v4.37, spec 036 FR3): `runInitAttrs`
    /// records that an imported module has no native code, so that C++'s interpreter skips native
    /// symbol lookups for its declarations until the next library is loaded. A hint only, which
    /// slean-ir does without: its native lookups cache their misses.
    #[unsafe(no_mangle)]
    pub extern "C-unwind" fn lean_mark_non_native_module(_module: Obj) -> Obj {
        abi::lean_box(0)
    }
}

/// `runModInitCore (sym : @& String) : IO Bool`: runs the native initializer `sym` if this
/// process has it.
///
/// # Safety
/// Called by Lean's compiled code with a valid borrowed string.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_run_mod_init_core(sym: Obj) -> Obj {
    // Imports are read: load the ahead-of-time libraries of the imported modules, if current.
    crate::jit::aot::ensure_loaded();
    // SAFETY: a valid borrowed string (Lean's C++ entry point's signature); the symbol is a
    // module initializer `lean_object *(uint8_t)` returning an owned IO result.
    unsafe {
        init();
        let sp = sym as RawLean;
        let name = lean_obj::ffi::borrow::<LString>(&sp).as_str().to_string();
        let p = abi::lookup_symbol(&name);
        if p.is_null() {
            return abi::lean_io_result_mk_ok(abi::lean_box(0));
        }
        let f =
            std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C-unwind" fn(u8) -> Obj>(p);
        let r = f(0);
        if abi::lean_io_result_is_ok(r) {
            abi::lean_dec(r);
            abi::lean_io_result_mk_ok(abi::lean_box(1))
        } else {
            r
        }
    }
}

/// The addresses of the C entry points, for binaries that link Lean's C code statically: a
/// reference from code the binary uses makes the linker keep them (they replace the C++
/// definitions, which the link renames out of the way).
pub fn entry_points() -> [*const (); 6] {
    [
        lean_eval_const as *const (),
        lean_eval_main as *const (),
        lean_run_init as *const (),
        lean_run_mod_init_core as *const (),
        // Called by object code (`--aot` libraries) only.
        crate::interp::slean_ir_throw as *const (),
        crate::jit::aot::slean_aot_resolve as *const (),
    ]
}

#[cfg(test)]
mod version_abi_tests {
    use super::*;

    /// spec 036 FR3: `lean_run_init` takes a trailing world argument before v4.37 only, as the
    /// target Lean's C++ entry point does, and v4.37's `lean_mark_non_native_module` (called by
    /// `runInitAttrs`) is exported and returns `()`.
    #[test]
    fn run_init_entry_points_match_the_target_lean() {
        slean_version::if_else_ge_4_37! {{
            let _: unsafe extern "C-unwind" fn(Obj, Obj, Obj, Obj) -> Obj = lean_run_init;
            assert_eq!(lean_mark_non_native_module(abi::lean_box(7)), abi::lean_box(0));
        } else {
            let _: unsafe extern "C-unwind" fn(Obj, Obj, Obj, Obj, Obj) -> Obj = lean_run_init;
        }}
    }
}

/// spec 002 FR30: called by a function of the IR archive compiled for `xtask slean
/// --cold-tail-trace` at its first run: appends `symbol<TAB>CLOCK_REALTIME nanoseconds<TAB>pid<TAB>module`
/// (the innermost archive initializer running, else `-`) to the file
/// `SLEAN_LOG=cold-tail-trace=<file>` names (one write per line, so processes can share it; a
/// process's first hit first writes `#<pid><TAB><argv joined by spaces>`), for
/// the set of Init/Std functions a run executes.
///
/// # Safety
/// `symbol` is a NUL-terminated string (the object code's own constant).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_cold_tail_hit(symbol: *const std::ffi::c_char) {
    static LOG: std::sync::OnceLock<Option<slean_config::env::LogTarget>> =
        std::sync::OnceLock::new();
    let Some(log) = LOG.get_or_init(|| {
        let log = slean_config::env::log("cold-tail-trace");
        // The process's header: its pid and command line (which module a `lean` elaborates).
        if let Some(l) = &log {
            let argv: Vec<String> = std::env::args().collect();
            l.write(&format!("#{}\t{}\n", std::process::id(), argv.join(" ")));
        }
        log
    }) else {
        return;
    };
    let init = INITIALIZING.with(|s| s.borrow().last().copied());
    // SAFETY: the object code passes its own NUL-terminated constants (the symbol, and the module
    // name `slean_cold_tail_init_enter` received).
    let (s, init) = unsafe {
        (
            std::ffi::CStr::from_ptr(symbol),
            init.map(|m| std::ffi::CStr::from_ptr(m as *const std::ffi::c_char)),
        )
    };
    let init = init.map_or("-".into(), |m| m.to_string_lossy());
    let ns = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    log.write(&format!(
        "{}\t{ns}\t{}\t{init}\n",
        s.to_string_lossy(),
        std::process::id()
    ));
}

/// spec 015 FR25 under `SLEAN_DEBUG=stack-sentinel`: object code calls it where a constructor the
/// escape analysis would keep on the stack dies while something else still holds it, which would
/// be a use after free with the stack allocation: a bug of spec 015 FR24's analysis.
#[unsafe(no_mangle)]
pub extern "C" fn slean_ir_rt_stack_escape() {
    eprintln!(
        "slean: a constructor spec 015 FR25 would keep on the stack is still referenced where it dies (the escape analysis is wrong)"
    );
    std::process::abort();
}

std::thread_local! {
    /// The archive module initializers running on this thread, innermost last (their names'
    /// addresses: the object code's constants), for `slean_cold_tail_hit`'s fourth field.
    static INITIALIZING: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// spec 002 FR30: a traced archive's module initializer starts (`module`: its NUL-terminated name,
/// a constant of the object code).
#[unsafe(no_mangle)]
pub extern "C" fn slean_cold_tail_init_enter(module: *const std::ffi::c_char) {
    INITIALIZING.with(|s| s.borrow_mut().push(module as usize));
}

/// spec 002 FR30: the innermost running archive module initializer returns.
#[unsafe(no_mangle)]
pub extern "C" fn slean_cold_tail_init_exit() {
    INITIALIZING.with(|s| {
        s.borrow_mut().pop();
    });
}

/// spec 002 FR30: what a link-time stub of an unported Init/Std function calls once, with the
/// function's C symbol (NUL-terminated, the stub object's own constant), in a slean built with no
/// Init/Std C and no cold tail (`xtask link-check --init-std --b0`): the address of the function
/// compiled just in time ([`crate::jit::shim::resolve_symbol`]). A symbol that cannot be compiled
/// aborts the process with its reason: there is no caller to report to.
///
/// # Safety
/// `symbol` is a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_resolve_stub(symbol: *const std::ffi::c_char) -> usize {
    // SAFETY: the stub passes its own NUL-terminated constant.
    let s = unsafe { std::ffi::CStr::from_ptr(symbol) }.to_string_lossy();
    match crate::interp::catch(|| Ok(crate::jit::shim::resolve_symbol(&s))).and_then(|r| r) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("slean: {s} (an Init/Std function no port defines) cannot be compiled: {e}");
            std::process::abort();
        }
    }
}

/// spec 002 FR30: slean-leanobj's resolver of a compiled original B0 lacks (`port::b0_resolve`,
/// which finds this symbol: no binary has to register it). In B0 only (the stub object's mark), the
/// original of `symbol` from the IR: with `mode` 0 or 2 the function's address (2: a failure not
/// reported, another mode follows), with 1 the constant's value; 0 when it cannot (the reason
/// printed) or the binary is not B0.
///
/// # Safety
/// `symbol` is a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_b0_resolve(symbol: *const std::ffi::c_char, mode: u8) -> usize {
    if !crate::jit::resolve::is_b0() {
        return 0;
    }
    // SAFETY: the caller passes a NUL-terminated name.
    let s = unsafe { std::ffi::CStr::from_ptr(symbol) }.to_string_lossy();
    let r = crate::interp::catch(|| Ok(crate::jit::resolve::resolve_for_original(&s, mode == 1)))
        .and_then(|r| r);
    match r {
        Ok(a) => a,
        Err(e) => {
            if mode != 2 {
                eprintln!("slean: the original of {s} is not linked, and from its IR: {e}");
            }
            0
        }
    }
}

/// spec 002 FR30: lean-obj's filler of a Lean global read while still null (`ffi::Global::get`,
/// which finds this symbol): in B0, one of the stub object's data words gets its constant from
/// the IR ([`crate::jit::resolve::b0_fill_global`]); elsewhere nothing.
#[unsafe(no_mangle)]
pub extern "C" fn slean_b0_fill_global(slot: usize) {
    crate::jit::resolve::b0_fill_global(slot);
}
