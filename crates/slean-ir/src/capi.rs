//! The C entry points of Lean's interpreter (`src/library/ir_interpreter.cpp`, Lean v4.36.0), so
//! that a binary linking Lean's compiled frontend can use slean-ir instead of the C++
//! interpreter: `lean_eval_const`, `lean_eval_main`, `lean_run_init` and `lean_run_mod_init_core`.
//!
//! [`LeanEnv`] answers the interpreter's questions about a Lean `Environment` object by calling
//! the same `@[export]`ed Lean functions as the C++ interpreter. Code compiled from persistent
//! (imported) IR declarations is shared by all environments; code of the current module's
//! declarations lives as long as its `LeanEnv`.

use std::sync::{Arc, OnceLock, RwLock};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, FxMap, intern, name_of};
use crate::decode::{Decoder, LiveObj};
use crate::interp::{self, Env, Interp, catch, run_boxed, type_returns_uint32, with_interpreter};
use crate::name::{Comp, Name};

macro_rules! lean_fns {
    ($($name:ident ( $($a:ident : $t:ty),* ) -> $r:ty ;)*) => {
        #[allow(non_snake_case)]
        struct LeanFns {
            $($name: unsafe extern "C-unwind" fn($($t),*) -> $r,)*
        }

        fn lean_fns() -> &'static LeanFns {
            static F: OnceLock<LeanFns> = OnceLock::new();
            F.get_or_init(|| LeanFns {
                $($name: {
                    let p = abi::lookup_symbol(stringify!($name));
                    assert!(!p.is_null(), "Lean function `{}` not found", stringify!($name));
                    // SAFETY: the `@[export]` has this signature (all parameters owned).
                    unsafe {
                        std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C-unwind" fn($($t),*) -> $r>(p)
                    }
                },)*
            })
        }
    };
}

lean_fns! {
    lean_ir_find_env_decl(env: Obj, n: Obj) -> Obj;
    lean_ir_find_env_decl_boxed(env: Obj, n: Obj) -> Obj;
    lean_get_symbol_stem(env: Obj, n: Obj) -> Obj;
    lean_get_export_name_for(env: Obj, n: Obj) -> Obj;
    lean_get_init_fn_name_for(env: Obj, n: Obj) -> Obj;
    lean_get_regular_init_fn_name_for(env: Obj, n: Obj) -> Obj;
    lean_decl_get_sorry_dep(env: Obj, n: Obj) -> Obj;
    lean_options_get_bool(opts: Obj, n: Obj, default: u8) -> u8;
    lean_elab_environment_to_kernel_env(env: Obj) -> Obj;
    lean_environment_find(kenv: Obj, n: Obj) -> Obj;
    lean_name_mk_string(p: Obj, s: Obj) -> Obj;
    lean_name_mk_numeral(p: Obj, n: Obj) -> Obj;
    lean_mk_mangled_boxed_name(s: Obj) -> Obj;
    lean_get_profiler(opts: Obj) -> u8;
    lean_get_profiler_threshold(opts: Obj) -> f64;
}

/// Persistent Lean `Name` objects of function ids.
fn name_obj(f: FnId) -> Obj {
    static C: OnceLock<RwLock<FxMap<FnId, usize>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    if let Some(&o) = c.read().unwrap().get(&f) {
        return o as Obj;
    }
    let o = lean_name(&name_of(f));
    c.write().unwrap().insert(f, o as usize);
    o
}

/// A new persistent Lean `Name`. Lean's C++ interpreter passes the IR's own name objects to the
/// environment queries, so building these is not counted in heartbeats.
fn lean_name(n: &Name) -> Obj {
    abi::without_heartbeats(|| lean_name_core(n))
}

fn lean_name_core(n: &Name) -> Obj {
    let fns = lean_fns();
    // SAFETY: building a name with Lean's constructors (which compute the cached hash).
    unsafe {
        let mut o = abi::lean_box(0);
        for c in n.comps() {
            o = match c {
                Comp::Str(s) => (fns.lean_name_mk_string)(o, abi::mk_string(s)),
                Comp::Num(i) => (fns.lean_name_mk_numeral)(o, abi::lean_uint64_to_nat(*i)),
            };
        }
        if !abi::lean_is_scalar(o) {
            abi::lean_mark_persistent(o);
        }
        o
    }
}

/// Decodes an owned `Option Name`, consuming it.
unsafe fn take_option_name(o: Obj) -> Option<Name> {
    unsafe {
        let r = if abi::lean_is_scalar(o) {
            None
        } else {
            Some(
                Decoder::new()
                    .name(LiveObj(abi::lean_ctor_get(o, 0)))
                    .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}"))),
            )
        };
        abi::lean_dec(o);
        r
    }
}

/// Code compiled from `Decl` objects, by object address. Persistent (imported) declarations stay
/// for the process; the current module's declarations are kept alive by a reference while cached,
/// so that their address cannot be reused, and the cache of those is emptied when it grows past
/// [`LOCAL_CODES_MAX`].
struct DeclCodes {
    persistent: FxMap<usize, Arc<Code>>,
    local: FxMap<usize, Arc<Code>>,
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

/// A reference to a `Decl` object, held by the code compiled from it.
struct DeclRef(Obj);

// SAFETY: the object is only read and reference-counted, which Lean does from any thread.
unsafe impl Send for DeclRef {}
unsafe impl Sync for DeclRef {}

impl DeclRef {
    fn get(&self) -> Obj {
        self.0
    }
}

impl Drop for DeclRef {
    fn drop(&mut self) {
        // SAFETY: the reference taken in `lazy_code`.
        unsafe { abi::lean_dec(self.0) }
    }
}

/// Interned function ids by the hash Lean caches in `Name` objects (its `hash` computed field).
fn ids_by_lean_hash() -> &'static RwLock<FxMap<u64, Vec<FnId>>> {
    static C: OnceLock<RwLock<FxMap<u64, Vec<FnId>>>> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// The hash Lean caches in the name object `o` (`Name.hash`: a scalar field after the two object
/// fields of `str` and `num`; 1723 for `anonymous`).
unsafe fn lean_name_hash(o: Obj) -> u64 {
    // SAFETY: a valid name object.
    unsafe {
        if abi::lean_is_scalar(o) {
            1723
        } else {
            abi::lean_ctor_get_uint64(o, 16)
        }
    }
}

/// Whether the name object `o` has the components `comps`, compared without allocating.
unsafe fn name_obj_eq(o: Obj, comps: &[Comp]) -> bool {
    // SAFETY: a valid name object: `str` (tag 1) and `num` (tag 2) have the prefix in field 0 and
    // the component in field 1.
    unsafe {
        let mut o = o;
        for c in comps.iter().rev() {
            if abi::lean_is_scalar(o) {
                return false;
            }
            let v = abi::lean_ctor_get(o, 1);
            let same = match (abi::lean_ptr_tag(o), c) {
                (1, Comp::Str(s)) => abi::lean_string_bytes(v) == s.as_bytes(),
                (2, Comp::Num(n)) => abi::lean_is_scalar(v) && abi::lean_unbox(v) as u64 == *n,
                _ => false,
            };
            if !same {
                return false;
            }
            o = abi::lean_ctor_get(o, 0);
        }
        abi::lean_is_scalar(o)
    }
}

/// The function id of the (borrowed) Lean `Name` object `o`. Persistent names (those of
/// imported declarations) are cached by address; others are found by Lean's cached hash and
/// compared, and decoded only the first time their name is seen.
unsafe fn name_id(o: Obj) -> FnId {
    static C: OnceLock<RwLock<FxMap<usize, FnId>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    // SAFETY: a valid name object.
    let persistent = unsafe { !abi::lean_is_scalar(o) && abi::lean_is_persistent(o) };
    if persistent && let Some(&f) = c.read().unwrap().get(&(o as usize)) {
        return f;
    }
    // SAFETY: as above.
    let h = unsafe { lean_name_hash(o) };
    let found = ids_by_lean_hash().read().unwrap().get(&h).and_then(|ids| {
        ids.iter()
            .copied()
            .find(|&f| unsafe { name_obj_eq(o, name_of(f).comps()) })
    });
    let f = match found {
        Some(f) => f,
        None => {
            let name = Decoder::new()
                .name(LiveObj(o))
                .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")));
            let f = intern(&name);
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
        c.write().unwrap().insert(o as usize, f);
    }
    f
}

/// The code of the (borrowed) `Decl` object `d`: its signature now, its body when first run.
unsafe fn lazy_code(d: Obj) -> Result<Code, String> {
    unsafe {
        let name = name_of(name_id(abi::lean_ctor_get(d, 0)));
        let sig = Decoder::new()
            .decl_signature(LiveObj(d), Some(name))
            .map_err(|e| e.to_string())?;
        abi::lean_inc(d);
        let r = DeclRef(d);
        let source: crate::code::BodySource = Box::new(move || {
            let decl = Decoder::new()
                .decl(LiveObj(r.get()))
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
            d as usize,
            source,
        )
    }
}

/// The code of the (borrowed) `Decl` object `d`, compiling it on first use.
unsafe fn decl_code(d: Obj) -> Arc<Code> {
    unsafe {
        let persistent = abi::lean_is_persistent(d);
        {
            let c = decl_codes().read().unwrap();
            let m = if persistent { &c.persistent } else { &c.local };
            if let Some(code) = m.get(&(d as usize)) {
                return code.clone();
            }
        }
        let code = Arc::new(lazy_code(d).unwrap_or_else(|e| {
            interp::throw(format!(
                "decoding the IR of {}: {e}",
                name_of(name_id(abi::lean_ctor_get(d, 0)))
            ))
        }));
        let mut c = decl_codes().write().unwrap();
        if persistent {
            c.persistent.insert(d as usize, code.clone());
        } else {
            if c.local.len() >= LOCAL_CODES_MAX {
                for &addr in c.local.keys() {
                    abi::lean_dec(addr as Obj);
                }
                c.local.clear();
            }
            if c.local.insert(d as usize, code.clone()).is_none() {
                abi::lean_inc(d);
            }
        }
        code
    }
}

/// An interpreter environment over a Lean `Environment` and `Options`. Its queries call Lean
/// exactly where `ir_interpreter.cpp` does (once per interpreter and function, ...), since what
/// they allocate counts in heartbeats; only slean-ir's own work (decoding and compiling IR) is
/// cached across interpreters.
pub struct LeanEnv {
    env: Obj,
    opts: Obj,
    /// Holding a reference to each ([`LeanEnv::new_owned`]).
    owned: bool,
}

impl Drop for LeanEnv {
    fn drop(&mut self) {
        if self.owned {
            // SAFETY: the references `new_owned` took.
            unsafe {
                abi::lean_dec(self.env);
                abi::lean_dec(self.opts);
            }
        }
    }
}

// SAFETY: the objects are only read and reference-counted, which Lean does from any thread.
unsafe impl Send for LeanEnv {}
unsafe impl Sync for LeanEnv {}

impl LeanEnv {
    /// Borrows `env` and `opts` for the call that creates this environment (an entry point or a
    /// stub closure's invocation), as the C++ interpreter refers to its caller's objects: holding
    /// references longer would make them shared, and Lean's in-place updates of the environment
    /// copy shared objects (allocations that count in heartbeats).
    ///
    /// # Safety
    /// `env` and `opts` are a valid Lean `Environment` and `Options` that outlive this value.
    pub unsafe fn new(env: Obj, opts: Obj) -> LeanEnv {
        LeanEnv {
            env,
            opts,
            owned: false,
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
        unsafe {
            abi::lean_inc(env);
            abi::lean_inc(opts);
        }
        LeanEnv {
            env,
            opts,
            owned: true,
        }
    }

    /// The `Decl` object of `f` (borrowed from the environment) and what `find_ir_decl`
    /// returned (owned, to release after use).
    fn decl_obj(&self, f: FnId) -> Option<(Obj, Obj)> {
        let opt = self.call_env(lean_fns().lean_ir_find_env_decl, f);
        // SAFETY: an owned `Option Decl`.
        unsafe {
            if abi::lean_is_scalar(opt) {
                None
            } else {
                Some((abi::lean_ctor_get(opt, 0), opt))
            }
        }
    }

    fn call_env(&self, f: unsafe extern "C-unwind" fn(Obj, Obj) -> Obj, n: FnId) -> Obj {
        // SAFETY: owned arguments as the exports take them.
        unsafe {
            abi::lean_inc(self.env);
            f(self.env, name_obj(n))
        }
    }

    /// `find_ir_decl` / `find_ir_decl_boxed`.
    fn find(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        let fns = lean_fns();
        let finder = if boxed {
            fns.lean_ir_find_env_decl_boxed
        } else {
            fns.lean_ir_find_env_decl
        };
        let opt = self.call_env(finder, f);
        // SAFETY: an owned `Option Decl`.
        unsafe {
            if abi::lean_is_scalar(opt) {
                None
            } else {
                let d = abi::lean_ctor_get(opt, 0);
                let code = decl_code(d);
                abi::lean_dec(opt);
                Some(code)
            }
        }
    }
}

impl Env for LeanEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, false)
    }

    fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
        self.find(f, true)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        let s = self.call_env(lean_fns().lean_get_symbol_stem, intern(f));
        // SAFETY: an owned string.
        unsafe {
            let r = String::from_utf8_lossy(abi::lean_string_bytes(s)).into_owned();
            abi::lean_dec(s);
            r
        }
    }

    fn native_names(&self, f: &Name) -> (String, String) {
        let s = self.call_env(lean_fns().lean_get_symbol_stem, intern(f));
        // SAFETY: owned strings. `mk_mangled_boxed_name(mangled)` takes a new reference to the
        // stem, which C++ keeps: the stem is shared, so the append copies it, as in C++.
        unsafe {
            abi::lean_inc(s);
            let b = (lean_fns().lean_mk_mangled_boxed_name)(s);
            let stem = String::from_utf8_lossy(abi::lean_string_bytes(s)).into_owned();
            let boxed = String::from_utf8_lossy(abi::lean_string_bytes(b)).into_owned();
            abi::lean_dec(b);
            abi::lean_dec(s);
            (stem, boxed)
        }
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        let o = self.call_env(lean_fns().lean_get_export_name_for, intern(f));
        // SAFETY: an owned `Option Name`; `name::get_string` is the last string component.
        unsafe { take_option_name(o) }.map(|n| n.last_str().unwrap_or_default().to_string())
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        let o = self.call_env(lean_fns().lean_get_init_fn_name_for, intern(f));
        // SAFETY: an owned `Option Name`.
        unsafe { take_option_name(o) }.is_some()
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        let o = self.call_env(lean_fns().lean_get_regular_init_fn_name_for, intern(f));
        // SAFETY: an owned `Option Name`.
        unsafe { take_option_name(o) }
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        let o = self.call_env(lean_fns().lean_decl_get_sorry_dep, intern(f));
        // SAFETY: an owned `Option Name`.
        unsafe { take_option_name(o) }
    }

    fn start_interpreter(&self) -> bool {
        let fns = lean_fns();
        // SAFETY: owned arguments as the exports take them; the option name is persistent.
        unsafe {
            // `time_task t("interpretation", opts, fn)` in `with_interpreter`.
            abi::lean_inc(self.opts);
            if (fns.lean_get_profiler)(self.opts) != 0 {
                abi::lean_inc(self.opts);
                (fns.lean_get_profiler_threshold)(self.opts);
            }
            // The interpreter's constructor: `opts.get_bool(interpreter.prefer_native, true)`.
            abi::lean_inc(self.opts);
            static PREFER: OnceLock<FnId> = OnceLock::new();
            let prefer = name_obj(
                *PREFER.get_or_init(|| intern(&Name::from_dotted("interpreter.prefer_native"))),
            );
            (fns.lean_options_get_bool)(self.opts, prefer, 1) != 0
        }
    }

    fn closure_decl(&self, code: &Code) -> Obj {
        // SAFETY: the code keeps its `Decl` object alive; the closure takes a new reference.
        unsafe { abi::lean_inc(code.origin as Obj) };
        code.origin as Obj
    }

    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        // SAFETY: a `Decl` object stored by `closure_decl`; its name is field 0.
        unsafe { decl_code(o) }
    }

    fn main_returns_uint32(&self) -> bool {
        let fns = lean_fns();
        // SAFETY: owned arguments; reading the `ConstantInfo` of `main` in the kernel environment.
        unsafe {
            abi::lean_inc(self.env);
            let kenv = (fns.lean_elab_environment_to_kernel_env)(self.env);
            let o = (fns.lean_environment_find)(kenv, name_obj(intern(&Name::from_dotted("main"))));
            if abi::lean_is_scalar(o) {
                return false;
            }
            let r = type_returns_uint32(LiveObj(abi::lean_ctor_get(o, 0))).unwrap_or(false);
            abi::lean_dec(o);
            r
        }
    }

    fn identity(&self) -> (usize, usize) {
        (self.env as usize, self.opts as usize)
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        // SAFETY: new references for the closure.
        unsafe {
            abi::lean_inc(self.env);
            abi::lean_inc(self.opts);
        }
        (self.env, self.opts)
    }

    fn jit_compile(&self, code: &Code) {
        // SAFETY: the environment of the interpreter running `code`; the compiled code holds
        // references to it.
        let env = Arc::new(unsafe { LeanEnv::new_owned(self.env, self.opts) });
        crate::jit::compile_hot(env, code);
    }
}

impl crate::jit::JitEnv for LeanEnv {
    fn decl(&self, f: &Name) -> Option<Arc<crate::types::Decl>> {
        let (d, opt) = self.decl_obj(intern(f))?;
        // SAFETY: a `Decl` object of the environment; `opt` holds it during decoding.
        unsafe {
            let r = decoded_decl(d);
            abi::lean_dec(opt);
            r
        }
    }
}

/// The IR declaration of a `Decl` object, decoded (cached for persistent, imported objects).
unsafe fn decoded_decl(d: Obj) -> Option<Arc<crate::types::Decl>> {
    static CACHE: OnceLock<RwLock<FxMap<usize, Arc<crate::types::Decl>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    // SAFETY: a live `Decl` object.
    let persistent = unsafe { abi::lean_is_persistent(d) };
    if persistent && let Some(x) = cache.read().unwrap().get(&(d as usize)) {
        return Some(x.clone());
    }
    let decl = Arc::new(Decoder::new().decl(LiveObj(d)).ok()?);
    if persistent {
        cache.write().unwrap().insert(d as usize, decl.clone());
    }
    Some(decl)
}

fn make_lean_env(env: Obj, opts: Obj) -> Arc<dyn Env> {
    // SAFETY: objects of a stub closure's invocation or of a C entry point's arguments, which
    // outlive the interpreter using this environment.
    Arc::new(unsafe { LeanEnv::new(env, opts) })
}

fn init() {
    static INIT: OnceLock<()> = OnceLock::new();
    INIT.get_or_init(|| {
        abi::load_process().expect("the Lean runtime symbols of this process");
        interp::set_lean_env_factory(make_lean_env);
    });
}

/// `with_interpreter` on a Lean environment: reuse this thread's interpreter if it runs on the
/// same environment and options.
fn with_lean_env<R>(env: Obj, opts: Obj, f: impl FnOnce(&Interp) -> R) -> R {
    init();
    with_interpreter(make_lean_env(env, opts), f)
}

/// `SLEAN_IR_CPP=1`: the entry points forward to Lean's C++ interpreter (`ir_interpreter.cpp`),
/// which binaries that link it keep as `slean_cpp_<symbol>`, for comparing the two interpreters
/// in one binary (heartbeats, speed).
fn use_cpp() -> bool {
    static C: OnceLock<bool> = OnceLock::new();
    *C.get_or_init(|| std::env::var_os("SLEAN_IR_CPP").is_some_and(|v| v != "0"))
}

/// The C++ original of entry point `symbol` (`slean_cpp_<symbol>`); exits when the binary lacks
/// it, as the switch must not fall back silently.
fn cpp_original(symbol: &str) -> *mut std::ffi::c_void {
    let p = abi::lookup_symbol(&format!("slean_cpp_{symbol}"));
    if p.is_null() {
        abi::print_error(&format!(
            "slean: SLEAN_IR_CPP: this binary has no C++ original of {symbol}"
        ));
        std::process::exit(1);
    }
    p
}

/// `evalConstCore (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) :
/// Except String α`.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_const(env: Obj, opts: Obj, c: Obj) -> Obj {
    if use_cpp() {
        type F = unsafe extern "C-unwind" fn(Obj, Obj, Obj) -> Obj;
        // SAFETY: the C++ function of the same signature.
        return unsafe {
            std::mem::transmute::<*mut std::ffi::c_void, F>(cpp_original("lean_eval_const"))(
                env, opts, c,
            )
        };
    }
    let r = catch(|| unsafe { name_id(c) })
        .and_then(|f| with_lean_env(env, opts, |i| i.catch(|| run_boxed(i, f, &mut []))));
    // SAFETY: building `Except String α`.
    unsafe {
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

/// `Name.str .anonymous s` built as C++'s `name(char const *)` does: `ir_interpreter.cpp` builds
/// such names (for `main`), and what they allocate counts in heartbeats.
unsafe fn cpp_name(s: &str) -> Obj {
    // SAFETY: Lean's name constructor with an owned string.
    unsafe { (lean_fns().lean_name_mk_string)(abi::lean_box(0), abi::mk_string(s)) }
}

/// `interpreter::run_main`, with `main`'s arguments as Lean's `List String` (borrowed).
unsafe fn run_main(i: &Interp, args: Obj) -> u32 {
    let f = intern(&Name::from_dotted("main"));
    // SAFETY: Lean objects as `run_main` builds and passes them.
    unsafe {
        // `get_decl("main")`
        let n = cpp_name("main");
        let code = i.env().code(f);
        abi::lean_dec(n);
        let Some(code) = code else {
            interp::throw("(interpreter) unknown declaration 'main'");
        };
        let mut call_args = Vec::new();
        if code.params.len() == 2 {
            // `List String → IO _`
            abi::lean_inc(args);
            call_args.push(args);
        }
        call_args.push(abi::lean_io_mk_world());
        // `call_boxed("main", ...)`
        let n = cpp_name("main");
        let w = i.call_boxed(f, &mut call_args);
        abi::lean_dec(n);
        if abi::lean_io_result_is_ok(w) {
            // `m_env.get("main").get_type()`
            let n = cpp_name("main");
            let ret = if i.env().main_returns_uint32() {
                abi::lean_unbox_uint32(abi::lean_io_result_get_value(w))
            } else {
                0
            };
            abi::lean_dec(n);
            abi::lean_dec_ref(w);
            ret
        } else {
            abi::lean_io_result_show_error(w);
            abi::lean_dec_ref(w);
            1
        }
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
    if use_cpp() {
        type F = unsafe extern "C-unwind" fn(Obj, Obj, Obj) -> u32;
        // SAFETY: the C++ function of the same signature.
        return unsafe {
            std::mem::transmute::<*mut std::ffi::c_void, F>(cpp_original("lean_eval_main"))(
                env, opts, args,
            )
        };
    }
    init();
    // `run_main(env, opts, args)` passes `name("main")` to `with_interpreter`.
    // SAFETY: a name built and released as C++ does.
    let n = unsafe { cpp_name("main") };
    let r = with_lean_env(env, opts, |i| i.catch(|| unsafe { run_main(i, args) }));
    // SAFETY: as above.
    unsafe { abi::lean_dec(n) };
    match r {
        Ok(code) => code,
        Err(msg) => {
            abi::print_error(&msg);
            1
        }
    }
}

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
    _world: Obj,
) -> Obj {
    if use_cpp() {
        type F = unsafe extern "C-unwind" fn(Obj, Obj, Obj, Obj, Obj) -> Obj;
        // SAFETY: the C++ function of the same signature.
        return unsafe {
            std::mem::transmute::<*mut std::ffi::c_void, F>(cpp_original("lean_run_init"))(
                env, opts, decl, init_decl, _world,
            )
        };
    }
    let names = catch(|| unsafe { (name_id(decl), name_id(init_decl)) });
    match names {
        Ok((decl, init_decl)) => with_lean_env(env, opts, |i| interp::run_init(i, decl, init_decl)),
        // SAFETY: building an IO error.
        Err(msg) => unsafe {
            abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(abi::mk_string(&msg)))
        },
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
    if use_cpp() {
        type F = unsafe extern "C-unwind" fn(Obj) -> Obj;
        // SAFETY: the C++ function of the same signature.
        return unsafe {
            std::mem::transmute::<*mut std::ffi::c_void, F>(cpp_original("lean_run_mod_init_core"))(
                sym,
            )
        };
    }
    init();
    // SAFETY: a borrowed string; the symbol is a module initializer `lean_object *(uint8_t)`.
    unsafe {
        let name = String::from_utf8_lossy(abi::lean_string_bytes(sym)).into_owned();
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
pub fn entry_points() -> [*const (); 5] {
    [
        lean_eval_const as *const (),
        lean_eval_main as *const (),
        lean_run_init as *const (),
        lean_run_mod_init_core as *const (),
        // Called by object code (`--aot` libraries) only.
        crate::interp::slean_ir_throw as *const (),
    ]
}
