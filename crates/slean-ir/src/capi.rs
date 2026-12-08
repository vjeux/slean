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

/// A new persistent Lean `Name`.
fn lean_name(n: &Name) -> Obj {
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

const LOCAL_CODES_MAX: usize = 100_000;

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

/// The function id of the (borrowed) Lean `Name` object `o`. Persistent names (those of
/// imported declarations) are cached by address.
unsafe fn name_id(o: Obj) -> FnId {
    static C: OnceLock<RwLock<FxMap<usize, FnId>>> = OnceLock::new();
    let c = C.get_or_init(Default::default);
    // SAFETY: a valid name object.
    let persistent = unsafe { !abi::lean_is_scalar(o) && abi::lean_is_persistent(o) };
    if persistent && let Some(&f) = c.read().unwrap().get(&(o as usize)) {
        return f;
    }
    let name = Decoder::new()
        .name(LiveObj(o))
        .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")));
    let f = intern(&name);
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
            source,
        )
    }
}

/// The code of the (borrowed) `Decl` object `d` of function `f`, compiling it on first use.
unsafe fn decl_code(d: Obj, f: FnId) -> Arc<Code> {
    unsafe {
        let persistent = abi::lean_is_persistent(d);
        {
            let c = decl_codes().read().unwrap();
            let m = if persistent { &c.persistent } else { &c.local };
            if let Some(code) = m.get(&(d as usize)) {
                return code.clone();
            }
        }
        let code =
            Arc::new(lazy_code(d).unwrap_or_else(|e| {
                interp::throw(format!("decoding the IR of {}: {e}", name_of(f)))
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

/// The code found for a function (or `_boxed` version), or its absence.
type CodeEntry = Option<Arc<Code>>;

/// An interpreter environment over a Lean `Environment` and `Options`.
pub struct LeanEnv {
    env: Obj,
    opts: Obj,
    prefer_native: bool,
    codes: RwLock<FxMap<(FnId, bool), CodeEntry>>,
}

// SAFETY: the objects are only read and reference-counted, which Lean does from any thread.
unsafe impl Send for LeanEnv {}
unsafe impl Sync for LeanEnv {}

impl LeanEnv {
    /// Borrows `env` and `opts` (takes new references).
    ///
    /// # Safety
    /// `env` and `opts` are a valid Lean `Environment` and `Options`.
    pub unsafe fn new(env: Obj, opts: Obj) -> LeanEnv {
        // SAFETY: valid Lean objects.
        unsafe {
            abi::lean_inc(env);
            abi::lean_inc(opts);
            let prefer = name_obj(intern(&Name::from_dotted("interpreter.prefer_native")));
            abi::lean_inc(opts);
            let prefer_native = (lean_fns().lean_options_get_bool)(opts, prefer, 1) != 0;
            LeanEnv {
                env,
                opts,
                prefer_native,
                codes: RwLock::new(FxMap::default()),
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

    fn find(&self, f: FnId, boxed: bool) -> Option<Arc<Code>> {
        if let Some(c) = self.codes.read().unwrap().get(&(f, boxed)) {
            return c.clone();
        }
        let fns = lean_fns();
        let finder = if boxed {
            fns.lean_ir_find_env_decl_boxed
        } else {
            fns.lean_ir_find_env_decl
        };
        let opt = self.call_env(finder, f);
        // SAFETY: an owned `Option Decl`.
        let code = unsafe {
            if abi::lean_is_scalar(opt) {
                None
            } else {
                let d = abi::lean_ctor_get(opt, 0);
                let code = decl_code(d, f);
                abi::lean_dec(opt);
                Some(code)
            }
        };
        self.codes.write().unwrap().insert((f, boxed), code.clone());
        code
    }
}

impl Drop for LeanEnv {
    fn drop(&mut self) {
        // SAFETY: the references taken in `new`.
        unsafe {
            abi::lean_dec(self.env);
            abi::lean_dec(self.opts);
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

    fn prefer_native(&self) -> bool {
        self.prefer_native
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
}

/// Recently used environments, most recent first: entering the interpreter again on the same
/// environment and options (e.g. a callback from native code) reuses their caches.
const RECENT_ENVS: usize = 16;

fn make_lean_env(env: Obj, opts: Obj) -> Arc<dyn Env> {
    static RECENT: OnceLock<std::sync::Mutex<Vec<Arc<LeanEnv>>>> = OnceLock::new();
    let recent = RECENT.get_or_init(Default::default);
    let id = (env as usize, opts as usize);
    let mut r = recent.lock().unwrap();
    if let Some(i) = r.iter().position(|e| e.identity() == id) {
        let e = r.remove(i);
        r.insert(0, e.clone());
        return e;
    }
    // SAFETY: objects of a stub closure or of a C entry point's arguments.
    let e = Arc::new(unsafe { LeanEnv::new(env, opts) });
    r.insert(0, e.clone());
    r.truncate(RECENT_ENVS);
    e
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

/// `evalConstCore (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) :
/// Except String α`.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_const(env: Obj, opts: Obj, c: Obj) -> Obj {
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

/// `runMain (env : @& Environment) (opts : @& Options) (args : @& List String) : BaseIO UInt32`.
///
/// An error escapes Lean's `runMain` in C++ and ends the process after printing it; here it is
/// printed the same way and `runMain` returns 1.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_main(env: Obj, opts: Obj, args: Obj) -> u32 {
    // SAFETY: a borrowed `List String`.
    let mut list = Vec::new();
    unsafe {
        let mut l = args;
        while !abi::lean_is_scalar(l) {
            let s = abi::lean_ctor_get(l, 0);
            list.push(String::from_utf8_lossy(abi::lean_string_bytes(s)).into_owned());
            l = abi::lean_ctor_get(l, 1);
        }
    }
    let r = with_lean_env(env, opts, |i| i.catch(|| i.run_main(&list)));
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
pub fn entry_points() -> [*const (); 4] {
    [
        lean_eval_const as *const (),
        lean_eval_main as *const (),
        lean_run_init as *const (),
        lean_run_mod_init_core as *const (),
    ]
}
