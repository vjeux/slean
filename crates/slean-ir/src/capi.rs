//! The C entry points of Lean's interpreter (`src/library/ir_interpreter.cpp`, Lean v4.36.0), so
//! that a binary linking Lean's compiled frontend can use slean-ir instead of the C++
//! interpreter: `lean_eval_const`, `lean_eval_main`, `lean_run_init` and `lean_run_mod_init_core`.
//!
//! [`LeanEnv`] answers the interpreter's questions about a Lean `Environment` object by calling
//! the same `@[export]`ed Lean functions as the C++ interpreter. Code compiled from persistent
//! (imported) IR declarations is shared by all environments; code of the current module's
//! declarations lives as long as its `LeanEnv`.

use std::collections::HashMap;
use std::sync::{Arc, OnceLock, RwLock};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, compile, intern, name_of};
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
    static C: OnceLock<RwLock<HashMap<FnId, usize>>> = OnceLock::new();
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

/// Code compiled from persistent `Decl` objects, by object address.
fn shared_codes() -> &'static RwLock<HashMap<usize, Arc<Code>>> {
    static C: OnceLock<RwLock<HashMap<usize, Arc<Code>>>> = OnceLock::new();
    C.get_or_init(Default::default)
}

/// The code found for a function (or `_boxed` version), or its absence.
type CodeEntry = Option<Arc<Code>>;

/// An interpreter environment over a Lean `Environment` and `Options`.
pub struct LeanEnv {
    env: Obj,
    opts: Obj,
    prefer_native: bool,
    codes: RwLock<HashMap<(FnId, bool), CodeEntry>>,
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
                codes: RwLock::new(HashMap::new()),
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
                let persistent = !abi::lean_is_scalar(d) && abi::lean_is_persistent(d);
                let cached = if persistent {
                    shared_codes().read().unwrap().get(&(d as usize)).cloned()
                } else {
                    None
                };
                let code = cached.unwrap_or_else(|| {
                    let decl = Decoder::new().decl(LiveObj(d)).unwrap_or_else(|e| {
                        interp::throw(format!("decoding the IR of {}: {e}", name_of(f)))
                    });
                    let c = Arc::new(compile(&decl).unwrap_or_else(|e| interp::throw(e)));
                    if persistent {
                        shared_codes()
                            .write()
                            .unwrap()
                            .insert(d as usize, c.clone());
                    }
                    c
                });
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

fn make_lean_env(env: Obj, opts: Obj) -> Arc<dyn Env> {
    // SAFETY: objects of a stub closure or of a C entry point's arguments.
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

/// `evalConstCore (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) :
/// Except String α`.
///
/// # Safety
/// Called by Lean's compiled code with valid borrowed objects.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_eval_const(env: Obj, opts: Obj, c: Obj) -> Obj {
    let r = catch(|| {
        Decoder::new()
            .name(LiveObj(c))
            .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")))
    })
    .and_then(|name| {
        let f = intern(&name);
        with_lean_env(env, opts, |i| i.catch(|| run_boxed(i, f, &mut [])))
    });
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
            eprintln!("{msg}");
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
    let names = catch(|| {
        let mut d = Decoder::new();
        let mut f = |o| {
            d.name(LiveObj(o))
                .unwrap_or_else(|e| interp::throw(format!("decoding a name: {e}")))
        };
        (intern(&f(decl)), intern(&f(init_decl)))
    });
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
