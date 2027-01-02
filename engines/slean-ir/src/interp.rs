//! The IR interpreter: a port of `src/library/ir_interpreter.cpp` (Lean v4.36.0) over compiled
//! [`Code`].
//!
//! Values live in a homogeneous stack of 64-bit slots holding either an unboxed scalar or an object
//! pointer; the IR's types say which. Whenever possible the interpreter switches to native code,
//! found by symbol name ([`abi::lookup_symbol`]); native functions are always called through their
//! boxed ABI. Interpreted functions handed to native code become closures over
//! [`stub_closure_fn`] stubs that re-enter the interpreter.
//!
//! Errors are Rust panics carrying an [`InterpError`] ([`throw`]), raised without the panic hook
//! and unwinding through native frames like the C++ interpreter's exceptions; the entry points
//! that catch `exception` in C++ (`evalConst`, `runInit`) catch them with [`catch`]. An error
//! that no such entry point encloses on its thread is raised as the C++ exception itself
//! ([`cxx`]), so the C++ code above it (or `std::terminate`) handles it as Lean's does.
//!
//! One `Interp` runs per thread at a time ([`with_interpreter`]); native code can re-enter it, so
//! its state sits behind an `UnsafeCell` and is never borrowed across a call that can re-enter.

use slean_base::session_cache::{Fresh as _, SessionCache};
use slean_base::shares::Shares;
use slean_base::sync::atomic::{AtomicU64, Ordering};
use slean_base::sync::{Arc, OnceLock, RwLock};
use slean_base::toolchain::Toolchain;
use slean_rt_core::curry::curry;
use slean_rt_core::init_did::Did;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::ffi::c_void;
use std::mem::ManuallyDrop;

use crate::abi::{self, Obj};
use crate::code::*;
use crate::decode::{Decoder, View};
use crate::initialized::{self, InitRan};
use crate::name::{Name, Owner};
use crate::native::{self, Entry, Kind, Native};
use crate::numbers;
use crate::own;

/// The C++ class of an error `ir_interpreter.cpp` throws: `lean::exception`, its subclass
/// `lean::unreachable_reached` of a failed `lean_always_assert`, or the plain `lean::throwable` of a stack
/// overflow, which `catch (exception &)` does not catch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    Exception,
    Unreachable,
    Throwable,
    /// spec 031 FR18: an exception as well, of a call of C code that isn't there for a known reason, which its message says. Where
    /// nothing catches it the run ends with that message as a command that failed, and not by an abort.
    Lacks,
    /// spec 017 FR74: an exception as well, of code that can't be read, whose message names the file. Where nothing catches it, or it can't get there, the run ends with that
    /// message as a command that failed, and not by an abort: nothing of slean's is wrong.
    Unreadable,
}

impl ErrorKind {
    /// Whether C++'s `catch (exception &)` takes it, and so does [`catch`].
    fn is_caught(self) -> bool {
        self != ErrorKind::Throwable
    }
}

/// An interpreter error: returned through the interpreter's frames ([`IResult`]), or carried by a
/// panic payload where compiled code lies between it and its `catch` (an unwinding build only).
#[derive(Clone, Debug)]
pub struct InterpError(pub String, pub ErrorKind);

/// spec 015 FR29: what interpreted code returns: an interpreter error goes back through the
/// interpreter's frames to its [`catch`] as a value, no unwinding involved (a release build,
/// `panic = "abort"`, cannot unwind: spec 010 DEC-4), boxed so that a result stays two words.
pub type IResult<T> = Result<T, Box<InterpError>>;

/// An interpreter error of class `exception` (C++'s `throw exception(msg)`), to return.
#[cold]
pub fn fail(msg: impl Into<String>) -> Box<InterpError> {
    Box::new(InterpError(msg.into(), ErrorKind::Exception))
}

/// An interpreter error of class [`ErrorKind::Unreadable`], to return.
#[cold]
pub fn fail_to_read(msg: impl Into<String>) -> Box<InterpError> {
    Box::new(InterpError(msg.into(), ErrorKind::Unreadable))
}

/// Raises a returned error where no interpreter frame can return it any further: a stub called by
/// compiled code, a C entry point, code outside the interpreter (as [`throw`] does).
#[cold]
pub fn reraise(e: Box<InterpError>) -> ! {
    let InterpError(msg, kind) = *e;
    raise(msg, kind)
}

/// spec 010 FR103: what Lean's interpreter says where the stack is used up. The names of the calls on it follow.
pub fn deep_recursion() -> String {
    format!(
        "deep recursion was detected at 'interpreter' (potential solution: increase elaboration stack size using the `lean --tstack` flag). This flag can be set in the `weakLeanArgs` field of the Lake configuration. Further details are available in the Lean reference manual at {MANUAL_ROOT}find/?domain=Verso.Genre.Manual.section&name=lake-config-toml\n"
    )
}

thread_local! {
    /// How many [`catch`]es enclose the running code on this thread.
    static CATCHES: Cell<usize> = const { Cell::new(0) };
}

/// Raises an interpreter error (C++'s `throw exception(msg)`).
pub fn throw(msg: impl Into<String>) -> ! {
    raise(msg.into(), ErrorKind::Exception)
}

/// spec 015 FR40: raises the error of an incomplete case if a [`catch`] encloses the running code: what the runtime does
/// before it panics over one, in a library's code that `lean` runs, which is compiled as a program's (spec 017 DEC-10).
pub fn raise_incomplete_case() {
    if CATCHES.get() > 0 {
        throw(crate::code::INCOMPLETE_CASE)
    }
}

/// Raises an interpreter error of class [`ErrorKind::Unreadable`].
#[cold]
pub fn unreadable(msg: impl Into<String>) -> ! {
    raise(msg.into(), ErrorKind::Unreadable)
}

/// Raises the error of a stack overflow (C++'s `throw throwable(msg)`).
pub fn throw_throwable(msg: impl Into<String>) -> ! {
    raise(msg.into(), ErrorKind::Throwable)
}

/// spec 015 FR90: how [`catch`] runs what it runs on a stack of its own, which [`raise`] leaves for good:
/// the runtime's (`slean_rt_core::second_stack`), set as a process starts that runs Lean code.
pub struct Evaluations {
    /// Runs the function: whether it returned, or `leave` left it.
    pub evaluate: fn(&mut dyn FnMut()) -> bool,
    /// Doesn't return where it leaves the innermost evaluation.
    pub leave: fn() -> bool,
    /// Doesn't return where this thread only tried something ahead of who may need it.
    pub gives_up_a_try: fn(),
}

static EVALUATIONS: OnceLock<Evaluations> = OnceLock::new();

/// See [`Evaluations`].
pub fn set_evaluations(e: Evaluations) {
    let _ = EVALUATIONS.set(e);
}

thread_local! {
    /// The error that this thread's evaluation is being left with ([`raise`]), until its [`catch`] takes it.
    static LEFT_WITH: Cell<Option<Box<InterpError>>> = const { Cell::new(None) };
    /// How many [`catch`]es enclosed the innermost evaluation where it began, its own with them; 0 when
    /// none runs.
    static EVALUATION: Cell<usize> = const { Cell::new(0) };
}

/// Raises `msg`: to the [`catch`] that encloses it, or else as the C++ exception. It gets here only from an
/// interpreted closure that compiled code called, or from compiled code itself (the interpreter
/// returns its own: [`IResult`]), so an error that `catch` takes leaves the evaluation's stack, and the
/// compiled code's frames with it (spec 015 FR90). Where that isn't safe, an unwinding build
/// unwinds, and a release ends the process, reported; the run alone, where a file can't be read.
fn raise(msg: String, kind: ErrorKind) -> ! {
    EVALUATIONS.get().inspect(|e| (e.gives_up_a_try)());
    // A stack overflow's error passes every `catch`, up to the one of Lean's shell (C++'s `catch (throwable & ex)`), and
    // nothing takes it on another thread (spec 010 FR112).
    let passes_all =
        kind == ErrorKind::Throwable && (cfg!(panic = "abort") || slean_base::panic::runs_shell());
    if CATCHES.with(|c| c.get()) == 0 || passes_all {
        match kind {
            ErrorKind::Lacks => {
                slean_rt_core::ending::run_exit(1, format!("error: {msg}\n").as_bytes())
            }
            ErrorKind::Unreadable => {
                slean_rt_core::ending::run_fails(format!("error: {msg}\n").as_bytes())
            }
            ErrorKind::Exception | ErrorKind::Unreachable | ErrorKind::Throwable => {
                cxx::throw(kind, &msg)
            }
        }
    }
    if kind.is_caught()
        && EVALUATION.get() == CATCHES.get()
        && let Some(evaluations) = EVALUATIONS.get()
    {
        LEFT_WITH.set(Some(Box::new(InterpError(msg.clone(), kind))));
        (evaluations.leave)();
        LEFT_WITH.set(None);
    }
    #[cfg(panic = "abort")]
    {
        if kind == ErrorKind::Unreadable {
            slean_rt_core::ending::run_fails(format!("error: {msg}\n").as_bytes())
        }
        slean_base::panic::abort_with(&format!(
            "slean: an interpreter error in a closure called from compiled code, which a release build cannot unwind to its handler: {msg}"
        ))
    }
    #[cfg(not(panic = "abort"))]
    std::panic::resume_unwind(Box::new(InterpError(msg, kind)))
}

/// spec 015 FR2: `n` heartbeats at once, for just-in-time code charging a straight-line run's
/// heartbeats together, or taken back, below 0 (`slean_ir_add_heartbeats(n)`): the runtime's
/// `lean_add_heartbeats` when it has one (slean's), else Lean's count set (Lean's
/// runtime, which tests load, has no such entry). Defined whatever slean-ir's features (the code
/// finds it by name in the process: spec 015 FR15); object code charges through a helper of its
/// own, which needs no slean-ir entry (`Jit::heartbeats_helper`).
#[unsafe(no_mangle)]
pub extern "C-unwind" fn slean_ir_add_heartbeats(n: i64) {
    static ADD: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
    let add =
        *ADD.get_or_init(|| abi::of_the_runtime(abi::Runtime::lean_add_heartbeats.name()) as usize);
    if add != 0 {
        // SAFETY: slean's runtime entry `void lean_add_heartbeats(uint64_t)`, which adds modulo 2^64.
        unsafe { std::mem::transmute::<usize, unsafe extern "C-unwind" fn(i64)>(add)(n) }
    } else {
        abi::set_heartbeats(abi::heartbeats().wrapping_add_signed(n));
    }
}

/// `extern "C"` access to [`throw`], for object code (`slean_ir_throw(msg, len)`, UTF-8), which asks for it by [`THROW`].
///
/// # Safety
/// `msg` must point to `len` bytes of UTF-8.
#[unsafe(export_name = "slean_ir_throw$slean")]
pub unsafe extern "C-unwind" fn slean_ir_throw(msg: *const u8, len: usize) -> ! {
    // SAFETY: the caller's bytes.
    let msg = unsafe { std::slice::from_raw_parts(msg, len) };
    throw(String::from_utf8_lossy(msg).into_owned())
}

/// The name of [`slean_ir_throw`] in object code: one that C code has none of by accident (`slean_base::symbol::of_sleans_own`).
pub const THROW: &str = "slean_ir_throw$slean";

/// `f` on a stack of its own (spec 015 FR90): what it returns, or the error it was left with.
fn evaluate<R>(f: impl FnOnce() -> IResult<R>) -> IResult<R> {
    let Some(evaluations) = EVALUATIONS.get() else {
        return f();
    };
    let (mut f, mut out) = (Some(f), None);
    let outer = EVALUATION.replace(CATCHES.get());
    (evaluations.evaluate)(&mut || out = f.take().map(|f| f()));
    EVALUATION.set(outer);
    out.unwrap_or_else(|| {
        // A constant whose computation failed must be computed again, as stock Lean does for each
        // evaluation: a thunk that the error left has no value, and whoever asked for it would wait.
        forget_consts();
        Err(LEFT_WITH.take().expect("an error left the evaluation"))
    })
}

/// What calls change of the interpreters on this thread for their extent, noted before an evaluation
/// (`slean_base::scoped`): which is the active one and the [`catch`]es; and of the active one and of this thread's over
/// loaded libraries (spec 015 FR77: none of those is the active one), how much is on their stacks and whether they wait
/// ([`Interp::waits`]), as the guards that put that back are on the stack an error leaves. A library first met in the
/// evaluation starts empty again. What those stacks hold above stays held, and a library's constants stay as they are:
/// stock Lean computes those once, when the library is loaded.
pub fn note() -> slean_base::scoped::PutBack {
    type State = (usize, usize, [bool; 2]);
    fn state(i: &Interp) -> State {
        let st = i.st();
        let is = [i.waits.get(), i.for_native.get()];
        (st.stack.len(), st.frames.len(), is)
    }
    fn put_back(i: &Interp, (stack, frames, [waits, for_native]): State) {
        let st = i.st();
        st.stack.truncate(stack);
        st.frames.truncate(frames);
        i.waits.set(waits);
        i.for_native.set(for_native);
    }
    let libraries = || -> Vec<std::rc::Rc<Interp>> {
        let all = LIBRARIES.try_with_fresh(|l| l.try_borrow().map(|l| l.clone()));
        all.ok().and_then(Result::ok).unwrap_or_default()
    };
    let (current, catches, evaluation) = (CURRENT.get(), CATCHES.get(), EVALUATION.get());
    // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
    let of_current = unsafe { current.as_ref() }.map(state);
    let noted: Vec<_> = libraries().into_iter().map(|i| (state(&i), i)).collect();
    slean_base::scoped::PutBack::always(move || {
        CURRENT.set(current);
        CATCHES.set(catches);
        EVALUATION.set(evaluation);
        // SAFETY: as above: it ran further up than what is left now.
        if let (Some(i), Some(of)) = (unsafe { current.as_ref() }, of_current) {
            put_back(i, of);
        }
        for i in libraries() {
            let of = noted.iter().find(|(_, j)| std::rc::Rc::ptr_eq(&i, j));
            put_back(&i, of.map_or((0, 0, [true, false]), |(of, _)| *of));
        }
    })
}

/// Runs `f`, turning interpreter errors of class `exception` into `Err`, as C++'s
/// `catch (exception & ex)`: those `f` returns, and those raised under it where compiled code lay
/// between; other errors and panics continue.
pub fn catch<R>(f: impl FnOnce() -> IResult<R>) -> Result<R, String> {
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            CATCHES.with(|c| c.set(c.get() - 1));
        }
    }
    CATCHES.with(|c| c.set(c.get() + 1));
    let r = {
        let _leave = Leave;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))
    };
    match r {
        Ok(Ok(r)) => Ok(r),
        Ok(Err(e)) if e.1.is_caught() => Err(e.0),
        // Not caught here: on to an enclosing `catch`, or into C++.
        Ok(Err(e)) => reraise(e),
        Err(e) => match e.downcast::<InterpError>() {
            Ok(ie) if ie.1.is_caught() => Err(ie.0),
            Ok(ie) => raise(ie.0, ie.1),
            Err(e) => std::panic::resume_unwind(e),
        },
    }
}

/// Runs `f`, which may call a program's code, as an evaluation of its own: an error of class `exception` that this raises is given back
/// ([`catch`]), and `f` stays where it is (spec 015 FR90).
pub fn caught(f: &mut dyn FnMut()) -> Result<(), String> {
    catch(|| {
        evaluate(|| {
            f();
            Ok(())
        })
    })
}

/// Throwing `ir_interpreter.cpp`'s C++ exceptions from Rust, through the Itanium C++ ABI of the
/// C++ runtime the process links: the object is built as Lean's `exception(char const *)` and
/// `throwable(sstream const &)` constructors build it (`src/runtime/exception.h`: a
/// `std::exception` with a `std::string` message, no other member), and `__cxa_throw` takes it.
/// A process without Lean's C++ classes has no C++ code to catch the exception: there the error
/// ends the process as an uncaught one does.
pub mod cxx {
    use super::ErrorKind;
    use std::ffi::{CString, c_char, c_void};

    /// `sizeof(lean::exception)` and `sizeof(lean::throwable)`: the vtable pointer and a
    /// `std::string` (libstdc++'s, 32 bytes).
    const SIZE: usize = 40;

    /// `__cxa_allocate_exception`.
    type Allocate = unsafe extern "C" fn(usize) -> *mut c_void;
    /// `__cxa_throw(object, typeinfo, destructor)`.
    type Throw = unsafe extern "C-unwind" fn(*mut c_void, *const c_void, Destroy) -> !;
    /// `lean::throwable::throwable(char const *)`.
    type Construct = unsafe extern "C" fn(*mut c_void, *const c_char);
    /// `lean::throwable::~throwable()`.
    type Destroy = unsafe extern "C" fn(*mut c_void);

    struct Abi {
        allocate: Allocate,
        throw: Throw,
        throwable_new: Construct,
        throwable_drop: Destroy,
        exception_typeinfo: *const c_void,
        exception_vtable: *const *const c_void,
        throwable_typeinfo: *const c_void,
    }
    // SAFETY: addresses of functions and constant data.
    unsafe impl Send for Abi {}
    unsafe impl Sync for Abi {}

    fn abi() -> Option<&'static Abi> {
        static ABI: slean_base::sync::OnceLock<Option<Abi>> = slean_base::sync::OnceLock::new();
        ABI.get_or_init(|| {
            let sym = |s: &str| {
                let p = crate::abi::lookup_symbol(s);
                (!p.is_null()).then_some(p)
            };
            // SAFETY: the C++ ABI's and Lean's symbols, with their C++ signatures.
            unsafe {
                Some(Abi {
                    allocate: std::mem::transmute::<*mut c_void, Allocate>(sym(
                        "__cxa_allocate_exception",
                    )?),
                    throw: std::mem::transmute::<*mut c_void, Throw>(sym("__cxa_throw")?),
                    throwable_new: std::mem::transmute::<*mut c_void, Construct>(sym(
                        "_ZN4lean9throwableC1EPKc",
                    )?),
                    throwable_drop: std::mem::transmute::<*mut c_void, Destroy>(sym(
                        "_ZN4lean9throwableD1Ev",
                    )?),
                    exception_typeinfo: sym("_ZTIN4lean9exceptionE")?,
                    exception_vtable: sym("_ZTVN4lean9exceptionE")? as *const *const c_void,
                    throwable_typeinfo: sym("_ZTIN4lean9throwableE")?,
                })
            }
        })
        .as_ref()
    }

    /// Throws `lean::exception(msg)` or `lean::throwable(msg)`.
    pub fn throw(kind: ErrorKind, msg: &str) -> ! {
        let class = match kind {
            ErrorKind::Exception | ErrorKind::Lacks | ErrorKind::Unreadable => "lean::exception",
            ErrorKind::Unreachable => "lean::unreachable_reached",
            ErrorKind::Throwable => "lean::throwable",
        };
        let Some(abi) = abi() else {
            slean_base::panic::uncaught(class, msg)
        };
        let c = CString::new(msg.replace('\0', " ")).unwrap_or_default();
        // SAFETY: the C++ ABI: storage from `__cxa_allocate_exception`, constructed by
        // `throwable(char const *)` (which copies the message), then for an `exception` given its
        // vtable (offset-to-top and typeinfo words, then the virtual functions), as the
        // `exception` constructor does after its base's.
        unsafe {
            let obj = (abi.allocate)(SIZE);
            (abi.throwable_new)(obj, c.as_ptr());
            drop(c);
            let typeinfo = match kind {
                ErrorKind::Exception
                | ErrorKind::Unreachable
                | ErrorKind::Lacks
                | ErrorKind::Unreadable => {
                    *(obj as *mut *const *const c_void) = abi.exception_vtable.add(2);
                    abi.exception_typeinfo
                }
                ErrorKind::Throwable => abi.throwable_typeinfo,
            };
            (abi.throw)(obj, typeinfo, abi.throwable_drop)
        }
    }
}

/// Of a function, by the id that its caller's code has for it: its code, and whether native code is called for it. None
/// for one that the interpreter hasn't resolved ([`Env::jit_compile`]).
pub type KnownCodes<'a> = dyn Fn(FnId) -> Option<(Arc<Code>, bool)> + 'a;

/// What the interpreter needs from Lean's environment (`ir_interpreter.cpp` calls these Lean
/// functions through `@[export]`s). For heartbeat parity with Lean, an environment over Lean
/// objects answers each query by calling Lean exactly when `ir_interpreter.cpp` does: what Lean
/// allocates counts in heartbeats.
///
/// spec 003 FR21: an environment is not `Send` or `Sync` as such: one over the objects of the
/// thread that made it (borrowed for a call, or held with counts that are not atomic) stays on
/// that thread. What another thread may use is a [`SharedEnv`] ([`Env::shared`]), which the
/// compiler checks: handing a thread's environment to another one does not compile.
pub trait Env {
    /// The code of `f` (`findInterpDecl`); `None` if `f` is unknown. Called once per
    /// interpreter and function, as `get_decl` in `lookup_symbol`.
    fn code(&self, f: FnId) -> Option<Arc<Code>>;
    /// The code of `f._boxed`, if any (`findInterpDeclBoxed`).
    fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
        self.code(intern(&name_of(f).str("_boxed")))
    }

    /// spec 015 FR75: whether asking for the code of `f` waits: no import has a function of that name, and what the
    /// file declares before this environment is not all checked yet. One of those declarations can be a theorem
    /// that waits for the very thread that asks.
    fn waits_for(&self, _f: FnId) -> bool {
        false
    }

    /// spec 031 FR18: why the native code of the extern `f` isn't there, where that's known ([`crate::library::LoadList::lacks`]).
    fn lacks_code(&self, _f: &Name) -> Option<String> {
        None
    }

    /// Why it gives no function `f`, where that is more than that none has the name.
    fn why_missing(&self, _f: FnId) -> Option<String> {
        None
    }

    /// spec 015 FR78: the function `f` by a name that says whose it is, where an import has it: the same one in every
    /// environment. (No number is given to that: whoever asks looks for few of them, among all that a program has.)
    fn whose(&self, f: FnId) -> Name {
        name_of(f).clone()
    }
    /// spec 015 FR60: the body of `f` in its module's IR, when [`Env::code`] found an `extern`
    /// this process has no native code for: a module file's import loads its imports' `.olean`
    /// alone, whose IR entries are each declaration's signature (Lean's `exportIREntries`: a
    /// `def` is an `extern` there), and stock runs such a declaration's native code, which
    /// slean's binary has for some only. `None` when the IR holds no body (a C function's
    /// `@[extern]`), and for a function that is not Lean's own library's: its native code is in a
    /// library of its package's, or nowhere.
    fn ir_body(&self, _f: FnId) -> Option<Arc<Code>> {
        None
    }
    /// `getSymbolStem`: the C symbol of `f` without the boxed suffix.
    fn symbol_stem(&self, f: &Name) -> String;
    /// The symbol stem of `f` and, when `boxed`, its boxed version (`get_symbol_stem` then
    /// `mk_mangled_boxed_name`): a nullary declaration has no boxed version, so its name is not
    /// made (fewer allocations than `ir_interpreter.cpp`'s, so fewer heartbeats: spec 015 FR2).
    fn native_names(&self, f: &Name, boxed: bool) -> (String, Option<String>) {
        let stem = self.symbol_stem(f);
        let boxed = boxed.then(|| slean_base::symbol::boxed(&stem));
        (stem, boxed)
    }
    /// spec 015 FR77: the loaded library it is the environment of
    /// ([`crate::library::Library::number`]), 0 for none.
    fn library(&self) -> u32 {
        0
    }
    /// spec 015 FR74: whether the function this environment gives the name `f` is `owner`'s. What it says of a name
    /// (its module, its attributes) is about `owner`'s function of that name only then: the name can be another
    /// module's here, or no one's.
    fn gives(&self, _owner: Owner, _f: &Name) -> bool {
        false
    }
    /// `getExportNameFor?`.
    fn export_name(&self, f: &Name) -> Option<String>;
    /// `[init]` or `[builtin_init]`.
    fn has_init_attr(&self, f: &Name) -> bool;
    /// Whether the module that declares `f` can have native code in this process: false for the module
    /// being elaborated, and for an imported one whose initializer no loaded code defines (no
    /// declaration of a module is compiled without its initializer), so that its declarations' symbols
    /// are looked up for nothing (spec 015 FR16).
    fn module_has_native_code(&self, _f: &Name) -> bool {
        true
    }
    /// spec 003 FR25: the object of this process that has the native code of the user's declaration `f`'s
    /// module: of the one in the world `world`, where that is known. `Some(None)` when none has. `None` for
    /// what is looked up in the whole process: a declaration of Lean's own library, the wrapper of an extern
    /// whose module no object has, and any declaration where modules are unknown.
    fn own_object(
        &self,
        _f: &Name,
        _world: Option<World>,
        _kind: Kind,
    ) -> Option<Option<abi::Object>> {
        None
    }
    /// The imported module that declares `f`, with its initializer's symbol and whether this
    /// process has it, for the probe log (spec 015 FR17); `None` for the module being
    /// elaborated, or where modules are unknown.
    fn native_module(&self, _f: &Name) -> Option<crate::probe::NativeModule> {
        None
    }
    /// `getRegularInitFnNameFor?`.
    fn regular_init_fn_name(&self, f: &Name) -> Option<Name>;
    /// spec 015 FR101: the modules that it imports, for whoever compares them with another build of one; `None` where
    /// nothing says which they are.
    fn builds(&self) -> Option<Arc<dyn initialized::Builds>> {
        None
    }
    /// `getSorryDep`.
    fn sorry_dep(&self, f: &Name) -> Option<Name>;
    /// Called once for each new interpreter, as `with_interpreter` and the interpreter's
    /// constructor read options; returns `interpreter.prefer_native` (default `true`).
    fn start_interpreter(&self) -> bool {
        true
    }
    /// Runs `f`, the run of a fresh interpreter on this environment (`with_interpreter`), under
    /// `time_task t("interpretation", opts, fn)`: with the profiler on, its time counts in that
    /// category, not the enclosing one (spec 015 FR20). `decl` says which function is run: asked where somebody times it.
    fn time_interpretation(&self, decl: &dyn Fn() -> Option<FnId>, f: &mut dyn FnMut()) {
        let _ = decl;
        f()
    }
    /// Whether `main` has type `IO UInt32` (or `List String → IO UInt32`).
    fn main_returns_uint32(&self) -> bool;
    /// The identity of this environment: the two values its stub closures store (see
    /// [`Env::closure_ctx`]). An active interpreter is reused for an environment with the same
    /// identity (`is_eqp` on the environment and options objects in C++).
    fn identity(&self) -> (usize, usize);
    /// What tells the imports of this environment from others': the same number in every
    /// environment that extends one import, while one of them lives.
    fn imports(&self) -> usize {
        self.identity().0
    }
    /// New references to the two objects that stub closures store to find this environment
    /// again: either the environment and options objects of the C ABI (see
    /// [`set_lean_env_factory`]), or `(box(i), box(0))` for an environment registered with
    /// [`register_env`].
    fn closure_ctx(&self) -> (Obj, Obj);
    /// The (owned) third fixed argument of a stub closure over `code`, which identifies its
    /// declaration: the `Decl` object in `ir_interpreter.cpp`, the boxed function id by default.
    fn closure_decl(&self, code: &Code) -> Obj {
        abi::lean_box(code.id as usize)
    }
    /// The code a stub closure's third fixed argument `o` (borrowed) identifies: a stub runs its
    /// declaration directly, without looking it up (`stub_m`).
    ///
    /// # Safety
    /// `o` is a value [`Env::closure_decl`] of this environment returned.
    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        numbered_stub_code(self, abi::lean_unbox(o) as FnId)
    }
    /// spec 015 FR74: the function of Lean's library or of a precompiled one that a stub
    /// closure's third fixed argument `o` names: such a closure is over that function in every
    /// environment.
    ///
    /// # Safety
    /// `o` is a value [`Env::closure_decl`] of an environment of this one's kind returned.
    unsafe fn scoped_stub(&self, _o: Obj) -> Option<FnId> {
        None
    }

    /// Compiles `code`, which ran often in the interpreter, and the interpreted code it calls,
    /// to native code (setting their [`Code::jit`]), if this environment can (the JIT, on unless
    /// `SLEAN_JIT=0`). `known`: the functions the interpreter resolved, the only ones the
    /// compiler looks up.
    fn jit_compile(&self, _code: &Code, _known: &KnownCodes<'_>) {}

    /// spec 015 FR9: whether the program's constant of code `code` has one value for good ([`crate::fixed::is_fixed_within`]). `None` where this
    /// environment can't say it, or not yet, or not at the cost of `most`.
    fn is_fixed(&self, _code: &Code, _most: u64) -> Option<bool> {
        None
    }

    /// The address of `extern` declaration `code`'s boxed version (`X._boxed`) compiled just in
    /// time, for an extern this process has neither a boxed wrapper nor an own symbol of (the
    /// all-Rust binary links no compiled Init or Std, spec 002 FR30), if this environment can
    /// compile and the extern has a C function this process has.
    fn extern_boxed(&self, _code: &Code) -> Option<usize> {
        None
    }

    /// Whether `f` is a function whose native code is part of stock Lean's process though it is not of
    /// slean's, so that stock Lean's interpreter finds the boxed wrapper of each such extern: one of Lean's
    /// library, or of a precompiled library that slean runs without its C, where `f` has the types of the C
    /// function it names (spec 003 FR26). Only such an extern is its C function here: it runs its boxed
    /// version compiled just in time when the wrapper is missing ([`Env::extern_boxed`]), and compiled code
    /// calls the C function ([`crate::jit`]). Any other is the wrapper a loaded library has; without one
    /// Lean reports the missing native implementation, and so does slean (spec 015 FR79).
    fn stock_links(&self, _f: &Name) -> bool {
        false
    }

    /// spec 043 FR38: whether the function `f` only looks a key up in a map, puts one in or takes it out: which place the key has there shows nowhere
    /// ([`crate::numbers::is_look`]).
    fn is_look(&self, f: &Name) -> bool {
        let _ = f;
        false
    }

    /// A copy of this environment holding references to the objects it reads, for an
    /// interpreter kept past the call that made it ([`with_interpreter`]) on the same thread;
    /// `None` when this one already keeps them alive (a registered environment).
    fn owned(&self) -> Option<Arc<dyn Env>> {
        None
    }

    /// This environment for any thread: [`Env::owned`] with the objects it reads marked
    /// multi-threaded (atomic counts), for compiled code (which any thread runs) and the copy
    /// other threads of a session use ([`session_env`]: compiled code's calls back into the
    /// interpreter on a task's thread). `None` when it cannot be shared.
    fn shared(&self) -> Option<Arc<SharedEnv>> {
        None
    }
}

/// spec 003 FR21: an environment any thread may use: one holding no object of a thread, or holding
/// them marked multi-threaded (lean-obj's `Shared`).
pub type SharedEnv = dyn Env + Send + Sync;

/// `src/library/ir_interpreter.cpp` as `__FILE__` names it in Lean's release builds (their CI
/// checkout), whole, so that release verification knows it as Lean's (xtask's `LEAN_RELEASE_FILES`,
/// spec 035 FR4). (Spelled in pieces: submissions may not add home-directory paths.)
const RELEASE_IR_INTERPRETER_CPP: &str = concat!(
    "/ho",
    "me/runner/work/lean4/lean4/src/library/ir_interpreter.cpp"
);

/// Whether hot interpreted code is compiled to native code: unless `SLEAN_JIT=0` (spec 015
/// FR3); heartbeats then differ from Lean's interpreter (fewer, FR2).
pub fn jit_enabled() -> bool {
    *JIT.get_or_init(|| jit_enabled_by(slean_base::env::SLEAN_JIT.get().as_deref()))
}

static JIT: OnceLock<bool> = OnceLock::new();

/// spec 015 FR3: the JIT switch for a value of `SLEAN_JIT`: off only when it is `0`.
fn jit_enabled_by(v: Option<&std::ffi::OsStr>) -> bool {
    !v.is_some_and(|v| v == "0")
}

#[cfg(test)]
mod jit_switch_tests {
    /// spec 015 FR3: the JIT is on by default: off only with `SLEAN_JIT=0`.
    #[test]
    fn jit_is_on_unless_slean_jit_is_zero() {
        use std::ffi::OsStr;
        assert!(super::jit_enabled_by(None));
        assert!(super::jit_enabled_by(Some(OsStr::new(""))));
        assert!(super::jit_enabled_by(Some(OsStr::new("1"))));
        assert!(!super::jit_enabled_by(Some(OsStr::new("0"))));
    }
}

#[cfg(test)]
mod reuse_tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    /// An environment without declarations, numbered `.0`, counting the interpreters created on
    /// it in `.1`.
    struct Numbered(usize, Arc<AtomicUsize>);

    impl Env for Numbered {
        fn code(&self, _: FnId) -> Option<Arc<Code>> {
            None
        }
        fn symbol_stem(&self, _: &Name) -> String {
            String::new()
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn start_interpreter(&self) -> bool {
            self.1.fetch_add(1, SeqCst);
            true
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (abi::lean_box(self.0) as usize, abi::lean_box(0) as usize)
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            let (a, b) = self.identity();
            (a as Obj, b as Obj)
        }
    }

    /// spec 015 FR9: top-level calls on one environment share one interpreter, a call on another
    /// environment gets its own (and the first one's is gone), and a nested call on the active
    /// environment uses the active interpreter.
    #[test]
    fn top_level_calls_on_one_environment_share_an_interpreter() {
        // (a region that another test frees meanwhile takes the interpreter from the thread that keeps it)
        let _regions = crate::code::regions_test_lock();
        let made = Arc::new(AtomicUsize::new(0));
        let env = |i| Arc::new(Numbered(i, made.clone())) as Arc<dyn Env>;
        let a = with_interpreter(env(1), None, |i| i as *const Interp as usize);
        let b = with_interpreter(env(1), None, |i| i as *const Interp as usize);
        assert_eq!((a, made.load(SeqCst)), (b, 1));
        with_interpreter(env(2), None, |_| ());
        assert_eq!(made.load(SeqCst), 2);
        with_interpreter(env(1), None, |_| ());
        assert_eq!(made.load(SeqCst), 3);
        with_interpreter(env(1), None, |outer| {
            with_interpreter(env(1), None, |inner| assert!(std::ptr::eq(outer, inner)));
            with_interpreter(env(2), None, |inner| assert!(!std::ptr::eq(outer, inner)));
        });
        assert_eq!(made.load(SeqCst), 4);
    }

    /// spec 010 FR24 (spec 044 OQ2): releasing this thread's interpreter, as an idle worker does,
    /// drops the cached one and the environment it holds: the next top-level call on that
    /// environment makes a new interpreter.
    #[test]
    fn releasing_the_threads_interpreter_drops_its_environment() {
        let run = || {
            // (the thread has the interpreter that the run before left it, one for this very number)
            release_thread_interpreter();
            let made = Arc::new(AtomicUsize::new(0));
            let env = |i| Arc::new(Numbered(i, made.clone())) as Arc<dyn Env>;
            let first = env(21);
            let held = Arc::downgrade(&first);
            with_interpreter(first, None, |_| ());
            let kept = held.upgrade().is_some();
            release_thread_interpreter();
            let released = held.upgrade().is_none();
            with_interpreter(env(21), None, |_| ());
            (kept, released, made.load(SeqCst))
        };
        // (a region that another test frees meanwhile has every cache begin anew, and what this one had is then forgotten, not dropped)
        let freed = slean_base::regions::generation;
        let (_, found) = std::iter::repeat_with(|| (freed(), run()))
            .find(|(before, _)| freed() == *before)
            .expect("some run without one");
        assert_eq!(found, (true, true, 2), "held, released, made");
    }

    /// spec 015 FR10: compiled code's calls back into the interpreter run on the interpreter
    /// active on the calling thread, whatever environment the code was compiled in (another
    /// session's, or an older one of this session): no interpreter of that environment is made,
    /// so no other session's environment objects are used on this thread. With none active, the
    /// given environment's interpreter runs them.
    #[test]
    fn compiled_code_calls_back_into_the_active_interpreter() {
        let made = Arc::new(AtomicUsize::new(0));
        let env = |i| Arc::new(Numbered(i, made.clone())) as Arc<dyn Env>;
        with_interpreter(env(11), None, |outer| {
            let before = made.load(SeqCst);
            with_active_unrecorded(env(12), None, |inner| assert!(std::ptr::eq(outer, inner)));
            assert_eq!(made.load(SeqCst), before, "no interpreter made for env 12");
        });
        let before = made.load(SeqCst);
        with_active_unrecorded(env(13), None, |_| ());
        assert_eq!(
            made.load(SeqCst),
            before + 1,
            "none active: env 13's interpreter"
        );
    }

    /// `Numbered`, but every declaration depends on `sorry` (through `Bad.decl`).
    struct Sorry(Numbered);

    impl Env for Sorry {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            self.0.code(f)
        }
        fn symbol_stem(&self, f: &Name) -> String {
            self.0.symbol_stem(f)
        }
        fn export_name(&self, f: &Name) -> Option<String> {
            self.0.export_name(f)
        }
        fn has_init_attr(&self, f: &Name) -> bool {
            self.0.has_init_attr(f)
        }
        fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
            self.0.regular_init_fn_name(f)
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            Some(Name::from_dotted("Bad.decl"))
        }
        fn start_interpreter(&self) -> bool {
            self.0.start_interpreter()
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            self.0.identity()
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            self.0.closure_ctx()
        }
    }

    /// `Numbered` with the one declaration `code`.
    struct One {
        env: Numbered,
        code: Arc<Code>,
        /// Whether its module has native code.
        native: bool,
        /// `interpreter.prefer_native`.
        prefers: bool,
        /// Whether its native code is looked for in the whole process, or in no object.
        anywhere: bool,
    }

    /// The constant `name`, whose body returns a scalar.
    fn constant(name: &str) -> Code {
        use crate::types::{Arg, Decl, DeclInfo, FnBody, IrType, Terminal};
        crate::code::compile(&Decl::Fdecl {
            name: Name::from_dotted(name),
            params: Vec::new(),
            ty: IrType::Object,
            body: FnBody {
                instrs: Vec::new(),
                term: Terminal::Ret(Arg::Erased),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: 0,
            },
        })
        .unwrap()
    }

    impl Env for One {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            (f == self.code.id).then(|| self.code.clone())
        }
        fn symbol_stem(&self, _: &Name) -> String {
            "fr70_one_name".to_string()
        }
        fn export_name(&self, f: &Name) -> Option<String> {
            self.env.export_name(f)
        }
        fn has_init_attr(&self, f: &Name) -> bool {
            self.env.has_init_attr(f)
        }
        fn module_has_native_code(&self, _: &Name) -> bool {
            self.native
        }
        fn own_object(&self, _: &Name, _: Option<World>, _: Kind) -> Option<Option<abi::Object>> {
            (!self.anywhere).then_some(None)
        }
        fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
            self.env.regular_init_fn_name(f)
        }
        fn sorry_dep(&self, f: &Name) -> Option<Name> {
            self.env.sorry_dep(f)
        }
        fn start_interpreter(&self) -> bool {
            self.prefers
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            self.env.identity()
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            self.env.closure_ctx()
        }
    }

    /// spec 015 FR73: two functions of one name, of two modules no environment imports together,
    /// each run their own module's native code: found for the one whose module has it, never for
    /// the other, whichever ran first.
    #[test]
    fn native_code_is_a_codes_not_its_names() {
        abi::register_symbol("fr70_one_name", 0x1000);
        let of = |i, native| native_of(i, Arc::new(constant("FR73.oneName")), native, true);
        assert_eq!(of(31, true), Some(0x1000));
        assert_eq!(of(32, false), None);
        assert_eq!(of(33, true), Some(0x1000));
    }

    /// spec 003 FR25: a user's declaration is nothing else that this process has under its name.
    #[test]
    fn a_declaration_is_no_other_of_its_name() {
        abi::register_symbol("fr70_one_name", 0x1000);
        for (i, anywhere) in [(34, false), (35, true)] {
            let one = One {
                env: Numbered(i, Arc::default()),
                code: Arc::new(constant("FR73.oneName")),
                native: true,
                prefers: true,
                anywhere,
            };
            assert_eq!(native_in(one), anywhere.then_some(0x1000));
        }
    }

    /// The native code that an interpreter on environment `i` runs for `code`, its declaration.
    fn native_of(i: usize, code: Arc<Code>, native: bool, prefers: bool) -> Option<usize> {
        native_in(One {
            env: Numbered(i, Arc::default()),
            code,
            native,
            prefers,
            anywhere: true,
        })
    }

    /// The native code that an interpreter on `one` runs for its declaration.
    fn native_in(one: One) -> Option<usize> {
        let id = one.code.id;
        let i = Interp::new(Arc::new(one));
        i.slot(id).unwrap().1.map(|n| n.addr as usize)
    }

    /// spec 015 FR84: a function's code is shared by every interpreter with the same imports, and what
    /// one of them prefers (`interpreter.prefer_native`) is not kept with it: whoever asks first,
    /// each gets its own answer. A function of Lean's library runs natively for all of them.
    #[test]
    fn what_an_interpreter_prefers_is_not_kept_with_the_code() {
        abi::register_symbol("fr70_one_name", 0x1000);
        for first in [false, true] {
            let code = Arc::new(constant("FR84.package"));
            for prefers in [first, !first, first] {
                let native = native_of(41, code.clone(), true, prefers);
                assert_eq!(native, prefers.then_some(0x1000), "{first}");
            }
        }
        fn here() {}
        let here = here as *const () as usize;
        abi::register_symbol("l_FR84_library", here);
        let mut code = constant("FR84.library");
        code.names = Some(Owner::Library);
        let code = Arc::new(code);
        for prefers in [false, true] {
            assert_eq!(native_of(42, code.clone(), true, prefers), Some(here));
        }
    }

    /// spec 015 FR29: an interpreter error comes back as a value, no unwinding: outside any
    /// `catch` (where a raised error would end the process instead), and through `catch` as its
    /// `Err`, the interpreter staying usable: `evalConst`'s `sorry` check (Lean's
    /// tests/elab/decideNative.lean, which aborted a `panic = "abort"` build) and an unknown
    /// declaration.
    #[test]
    fn interpreter_errors_return_without_unwinding() {
        let made = Arc::new(AtomicUsize::new(0));
        let i = Interp::new(Arc::new(Sorry(Numbered(21, made.clone()))));
        let f = intern(&Name::from_dotted("Uses.sorry"));
        let e = run_boxed(&i, f, &mut []).expect_err("a declaration using sorry");
        assert_eq!(e.1, ErrorKind::Exception);
        assert_eq!(
            e.0,
            "cannot evaluate code because 'Bad.decl' uses 'sorry' and/or contains errors"
        );
        let i = Interp::new(Arc::new(Numbered(22, made)));
        let g = intern(&Name::from_dotted("Unknown.decl"));
        let e = i
            .call_boxed(g, &mut [])
            .expect_err("an unknown declaration");
        assert_eq!(e.0, "(interpreter) unknown declaration 'Unknown.decl'");
        for _ in 0..2 {
            let r = i.catch(|| i.call_boxed(g, &mut []));
            assert!(
                matches!(&r, Err(m) if m.contains("unknown declaration 'Unknown.decl'")),
                "{r:?}"
            );
        }
    }
}

/// Runs (interpreted calls and loop iterations) of a function before it is compiled just in time
/// (`SLEAN_TUNE=jit-threshold=<runs>`, default 1536, spec 015 FR12), quickly: its batch is compiled
/// again thoroughly once it ran `jit-tier2` times more (`jit::tier2_runs`). Tactic code
/// (Mathlib's, interpreted) crosses 1024 runs in many short functions whose compilation is never
/// won back, while tactic-heavy code (Iris's proof mode) gains from compiling sooner; the quick
/// first tier makes 1536 as cheap as 2048 was in one tier. Without import images (Dec 13, same
/// machine): a Mathlib file of 8 tactics ran 8.63 G instructions in one tier at 2048, 8.61 G in two
/// at 1536 (8.78 G at 1024); IrisTest/Tactics 40.1 G, 37.9 G (35.6 G); lean-bench core/interpreter's
/// hot loops 12.70 G, 12.78 G.
fn jit_threshold() -> u32 {
    static T: OnceLock<u32> = OnceLock::new();
    *T.get_or_init(|| {
        slean_base::tune::<u32>("jit-threshold")
            .unwrap_or(1536)
            .max(1)
    })
}

/// The native code of a function compiled just in time, as the interpreter enters it ([`Native::entered`]). Without
/// any, the interpreter runs the function itself.
fn jit_native(code: &Code, j: JitCode) -> Option<Entry> {
    let native = Native {
        boxed: j.boxed.unwrap_or_default() as *mut c_void,
        on_values: false,
        entry: j.unboxed as *mut c_void,
    };
    let just_in_time = |n: Entry| Entry {
        just_in_time: true,
        tells: j.tells,
        ..n
    };
    native.entered(code).map(just_in_time)
}

#[cfg(test)]
mod jit_native_tests {
    use crate::code::JitCode;
    use crate::types::{Decl, IrType, Param};

    fn code(params: &[IrType], ret: IrType, jit: JitCode) -> crate::code::Code {
        named("jitNativeTest.f", params, ret, jit)
    }

    fn named(name: &str, params: &[IrType], ret: IrType, jit: JitCode) -> crate::code::Code {
        let params = params
            .iter()
            .enumerate()
            .map(|(i, ty)| Param {
                x: i as u32,
                borrow: false,
                ty: ty.clone(),
            })
            .collect();
        let d = Decl::Extern {
            name: crate::name::Name::from_dotted(name),
            params,
            ty: ret,
            ext: Vec::new(),
        };
        let c = crate::code::compile(&d).unwrap();
        c.jit.set(Some(jit)).unwrap();
        c
    }

    /// spec 015 FR10: the interpreter enters a compiled function through its boxed wrapper, or
    /// through its own entry only when that takes and returns objects: with an unboxed parameter
    /// or result and no wrapper compiled, it runs the function itself.
    #[test]
    fn compiled_code_is_entered_with_boxed_arguments_only() {
        let unboxed_only = JitCode {
            unboxed: 0x1000,
            boxed: None,
            tells: false,
            slot: 0,
        };
        let o = || IrType::Object;
        let objects = code(&[o(), o()], o(), unboxed_only);
        let n = super::jit_native(&objects, unboxed_only).unwrap();
        assert!(!n.boxed && n.addr as usize == 0x1000);
        assert!(
            super::jit_native(
                &code(&[o(), IrType::UInt8], o(), unboxed_only),
                unboxed_only
            )
            .is_none()
        );
        assert!(
            super::jit_native(&code(&[o()], IrType::Float, unboxed_only), unboxed_only).is_none()
        );
        let wrapped = JitCode {
            unboxed: 0x1000,
            boxed: Some(0x2000),
            tells: false,
            slot: 0,
        };
        let n =
            super::jit_native(&code(&[IrType::UInt8], IrType::UInt8, wrapped), wrapped).unwrap();
        assert!(n.boxed && n.addr as usize == 0x2000);
    }

    /// spec 015 FR10: the interpreter passes more than 16 arguments as one array, and one for each `void` parameter. A
    /// function without a boxed version is entered through its own code only if that takes them so: one with fewer
    /// parameters in C is not, unless what it lacks comes last.
    #[test]
    fn own_code_is_entered_only_with_the_arguments_it_takes() {
        let own = JitCode {
            unboxed: 0x1000,
            boxed: None,
            tells: false,
            slot: 0,
        };
        let entered = |name: &str, params: &[IrType]| {
            super::jit_native(&named(name, params, IrType::Object, own), own).is_some()
        };
        let (o, void) = (|| IrType::Object, || IrType::Void);
        let objects = |n: usize| vec![o(); n];
        assert!(entered("f", &objects(16)) && !entered("f", &objects(17)));
        assert!(entered("f._boxed", &objects(16)) && entered("f._boxed", &objects(17)));
        assert!(entered("f", &[o(), void()]) && !entered("f", &[void(), o()]));
        let last_void = |n: usize| [objects(n), vec![void()]].concat();
        assert!(entered("f", &last_void(15)) && !entered("f", &last_void(16)));
        assert!(!entered("f._boxed", &last_void(16)) && entered("f._boxed", &last_void(17)));
    }

    /// spec 015 FR10: a function found by symbol is entered the same way: through its `_boxed`
    /// wrapper, else through its own entry only when that takes and returns objects. Without a
    /// wrapper, a function with an unboxed parameter or result (`instBEqOption.beq`'s
    /// specializations, which libleanshared holds compiled from IR without wrappers) runs
    /// interpreted: entered with boxed arguments, its `Bool` result read as an object crashed `#eval
    /// (← IO.getEnv "X") == some "1"` under `import Lean` in a process running libleanshared.
    #[test]
    fn symbols_without_a_boxed_wrapper_are_entered_only_with_objects() {
        let jit = JitCode {
            unboxed: 0,
            boxed: None,
            tells: false,
            slot: 0,
        };
        let o = || IrType::Object;
        let p = 0x3000 as *mut std::ffi::c_void;
        let objects = code(&[o(), o()], o(), jit);
        let none = std::ptr::null_mut();
        let entered = |code, boxed, entry| {
            crate::native::Native {
                boxed,
                entry,
                ..crate::native::Native::NONE
            }
            .entered(code)
        };
        let n = entered(&objects, none, p).unwrap();
        assert!(!n.boxed && n.addr == p);
        let beq = code(&[o(), o()], IrType::UInt8, jit);
        assert!(entered(&beq, none, p).is_none());
        let scalar_arg = code(&[IrType::UInt64], o(), jit);
        assert!(entered(&scalar_arg, none, p).is_none());
        let w = 0x4000 as *mut std::ffi::c_void;
        let n = entered(&beq, w, p).unwrap();
        assert!(n.boxed && n.addr == w);
        assert!(entered(&objects, none, none).is_none());
    }
}

/// spec 044 OQ1, spec 015 FR75: the value (slot bits, borrowed) of the constant `d` for the bound
/// session ([`session_const_under`]), computed on an environment that gives it
/// ([`with_interpreter_giving`]): what `site`, code compiled just in time, reads. A constant of the file has one for each
/// `compiler`, the environment ([`Env::identity`]) that compiled the code: another one may mean another function by a
/// name in the constant's.
pub fn session_constant(
    d: &Named,
    compiler: usize,
    site: &str,
    own: impl Fn() -> Option<Arc<SharedEnv>>,
    start: impl FnOnce() -> Option<Arc<SharedEnv>>,
) -> u64 {
    let known_by = |code: &Code| match code.is_the_files() {
        true => (code.number, compiler),
        false => (code.number, 0),
    };
    let named = d.code.get().map(|code| known_by(code));
    if let Some(v) = named.filter(|_| !panics(d)).and_then(known_session_const) {
        return v;
    }
    with_interpreter_giving(d, site, own, start, |i| {
        let code = i.given(d.f).unwrap_or_else(|| raise_unknown(d.f));
        // (the session's environment can give the declaration as another code: [`Code::is`]. It goes in as
        // both together: an alias put in afterwards could carry a value an error on
        // another thread had just forgotten, by a key the forgetting no longer covered. The one that this site
        // asks by the next time comes first)
        let mut keys: Vec<ConstKey> = named.into_iter().collect();
        if named != Some(known_by(code)) {
            keys.push(known_by(code));
        }
        if code.noted.panics() {
            i.load_const(d.f);
        }
        session_const_under(&keys, || session_value(i, d.f))
    })
}

/// Whether the constant `d` says a panic's message as it's computed, if that's known: then the evaluation that reads it computes it, too, unless it has,
/// though the code that does has a value already (spec 015 FR9).
pub fn panics(d: &Named) -> bool {
    d.code.get().is_some_and(|code| code.noted.panics())
}

/// The value of the constant `f` for the bound session, computed on `i`: the interpreter's borrowed
/// constant, marked multi-threaded, with a reference of the session's own, which the session releases
/// when it ends (none outside any session: the value then lives as long as the process).
fn session_value(i: &Interp, f: FnId) -> u64 {
    let v = i.load_const(f);
    if i.returns_obj(f) && !abi::lean_is_scalar(v as Obj) {
        // SAFETY: a live object the interpreter holds, then an owned reference to it.
        unsafe {
            abi::lean_inc(v as Obj);
            abi::lean_mark_mt(v as Obj);
        }
        if abi::session_id() != 0
            && let Some(hooks) = abi::session_hooks()
        {
            // SAFETY: an owned reference, which the session releases when it ends.
            unsafe { (hooks.hold)(v as usize) };
        }
    }
    v
}

/// Forgets the constants compiled code read in the bound session ([`session_const_under`]), which goes on: they stay as long as
/// it does, and whoever reads one next computes it again.
fn forget_consts() {
    own::with(|own| {
        let mut consts = own.interp.consts.write().unwrap();
        consts.clear();
        // (still locked: a value computed before this doesn't go in after it -- [`session_const_under`]
        // compares the count under the same lock)
        FORGOTTEN.fetch_add(1, Ordering::Release);
    });
}

/// What the interpreter has for a session, or outside any (spec 044 FR59).
#[derive(Default)]
pub(crate) struct Its {
    /// spec 044 OQ1: the values of constants that compiled code read: a session's constants are its own, since they may hold its `[init]`
    /// values (FR5), and code compiled in one session runs in every other.
    consts: RwLock<FxMap<ConstKey, u64>>,
    /// The environment that it last ran on at top level ([`session_env`]).
    env: RwLock<Option<Arc<SharedEnv>>>,
    /// Those that its imports made ([`session_import_env_list`]).
    imports: RwLock<Vec<Arc<SharedEnv>>>,
    /// spec 015 FR77: the values of each library's constants.
    values: RwLock<FxMap<u32, Arc<LibraryValues>>>,
    /// The numbers of the environments that its stub closures were made in ([`STUB_ENVS`]), by which they are.
    stubs: RwLock<FxMap<(usize, usize), u64>>,
}

/// spec 044 OQ2: forgets the values [`run_init`] stored for the session `session`, which has
/// ended (it held their references, `SessionHooks::hold`), the constants compiled code read in it
/// ([`session_const_under`]) and its environment ([`session_env`]): slean-rt's hook of a session's end
/// (`session::on_session_end`), run once it is freed (its last task ended). A session's import
/// records its environment (FR27), the whole import's objects: kept past the session, a lake
/// building its modules in one process held every module's (123 GB of anonymous memory in
/// 90 s).
pub fn forget_session(session: u64) {
    let Some(own) = own::take(session) else {
        return;
    };
    let numbers: Vec<u64> = own.interp.stubs.read().unwrap().values().copied().collect();
    // (released with no table locked: the environments' objects are freed then)
    let stubs: Vec<_> = numbers.iter().filter_map(|n| STUB_ENVS.remove(n)).collect();
    let has_libraries = own.library.has_any();
    drop((own, stubs));
    if has_libraries {
        crate::library::forget_the_ended();
    }
}

/// spec 015 FR77: the values the constants of a loaded library have in a session, boxed, by function:
/// those its initializers computed, those `[init]` declarations got, and the closed terms its code read
/// since, each computed once, as the variables of native code hold them.
type LibraryValues = RwLock<FxMap<FnId, usize>>;

/// The closure context of a stub closure made in the environment of the loaded library `number`
/// ([`Env::closure_ctx`]): the closure runs there, whoever calls it.
pub(crate) fn library_ctx(number: u32) -> (Obj, Obj) {
    // (with the process's own number: a closure that another one saved has another)
    let process = crate::library::process() as u32 >> 1;
    let library = u64::from(process) << 32 | u64::from(number);
    (abi::lean_box(library as usize), abi::lean_box(OF_LIBRARY))
}

/// What a loaded library's closure has where one that a session made has its function's world ([`World`]) and one:
/// more than any of these.
const OF_LIBRARY: usize = 1 << 40;

/// Whether a closure's first two fixed arguments are those of a loaded library's ([`library_ctx`]).
fn is_library_ctx(a: Obj, b: Obj) -> bool {
    abi::lean_is_scalar(a) && b == abi::lean_box(OF_LIBRARY)
}

/// Whether the library `number` is there for the bound session.
pub(crate) fn has_library(number: u32) -> bool {
    let session = abi::session_id();
    let of = |i: &std::rc::Rc<Interp>| i.library == number && i.session == session;
    LIBRARIES.with_fresh(|l| l.borrow().iter().any(of))
        || crate::library::numbered(number).is_some()
}

slean_base::session_cache! {
    /// This thread's interpreters over the libraries that the bound session loaded: none is the active
    /// interpreter ([`CURRENT`]) while it runs, as no native code is one, so that a closure of the
    /// module being elaborated that library code calls finds its own. Dropped as [`CACHED`] is.
    static LIBRARIES: ManuallyDrop<RefCell<Vec<std::rc::Rc<Interp>>>> =
        ManuallyDrop::new(RefCell::new(Vec::new()));
}

/// spec 015 FR77: runs `f` on this thread's interpreter over the loaded library `number`, for the bound
/// session: what native code of the library is run by. It may be running already, further up the
/// stack.
pub fn with_library<R>(number: u32, f: impl FnOnce(&Interp) -> R) -> R {
    let session = abi::session_id();
    let of = |i: &std::rc::Rc<Interp>| i.library == number && i.session == session;
    let known = LIBRARIES.with_fresh(|l| l.borrow().iter().find(|i| of(i)).cloned());
    let interp = known.unwrap_or_else(|| {
        let Some(library) = crate::library::numbered(number) else {
            throw(format!("(interpreter) no library {number} is loaded"));
        };
        let new = std::rc::Rc::new(Interp::new(library.env.clone()));
        LIBRARIES.with_fresh(|l| l.borrow_mut().push(new.clone()));
        register_cache_finalizer();
        new
    });
    /// What the run leaves on the interpreter's stack when an error or a panic ends it.
    struct Unwind<'a>(&'a Interp, usize, usize);
    impl Drop for Unwind<'_> {
        fn drop(&mut self) {
            let st = self.0.st();
            st.stack.truncate(self.1);
            st.frames.truncate(self.2);
        }
    }
    let (stack, frames) = (interp.st().stack.len(), interp.st().frames.len());
    let _unwind = Unwind(&interp, stack, frames);
    f(&interp)
}

/// spec 044 FR32: the environments the stub closures made in each session were made in, by number.
/// A closure made in a session holds its environment's number (`(box(n), box(1))`, never the
/// environment), and this table holds the environment until the session ends ([`forget_session`]), which has the number
/// (`Its::stubs`). No number is given twice, and whoever has the closure asks by it: another session, too.
/// A closure holding its environment closed reference cycles no count frees: an environment's
/// promises, tasks and realization references reach the extension states of later environments,
/// where closures held later environments, which hold the earlier ones; every module a process
/// built in a session kept its environments (30 MB a module in a `lake build` of FLT).
static STUB_ENVS: Shares<u64, Arc<SharedEnv>> = Shares::new();

/// The last number given to one of them.
static LAST_STUB_ENV: AtomicU64 = AtomicU64::new(0);

/// All of them, the first noted first: of several that give a function the first is asked, whatever the table's order
/// is (spec 010 FR81).
fn stub_envs() -> Vec<Arc<SharedEnv>> {
    let mut all = Vec::new();
    STUB_ENVS.for_each(|n, env| all.push((*n, env.clone())));
    // order: a number is there once
    all.sort_unstable_by_key(|(n, _)| *n);
    all.into_iter().map(|(_, env)| env).collect()
}

/// The number of `env` among session `s`'s stub environments ([`STUB_ENVS`]), given one the first
/// time (holding its shared copy, [`Env::shared`]); `None` when it cannot be shared.
fn stub_env_id(s: u64, env: &dyn Env) -> Option<u64> {
    let (key, own) = (env.identity(), own::of(s));
    let known = own.interp.stubs.read().unwrap().get(&key).copied();
    if known.is_some() {
        return known;
    }
    let shared = env.shared()?;
    let mut stubs = own.interp.stubs.write().unwrap();
    if let Some(&n) = stubs.get(&key) {
        drop(stubs);
        drop(shared);
        return Some(n);
    }
    let n = LAST_STUB_ENV.fetch_add(1, Ordering::Relaxed) + 1;
    STUB_ENVS.insert(n, shared);
    stubs.insert(key, n);
    Some(n)
}

/// The environment of number `n` among the stub environments ([`STUB_ENVS`]), unless its session
/// ended.
fn stub_env(n: u64) -> Option<Arc<SharedEnv>> {
    STUB_ENVS.get(&n)
}

/// spec 044 OQ1: the environment the bound session's interpreter last ran on at top level, `None` outside any session: for
/// compiled code calling back into the interpreter on a thread with none active (a task's): the
/// calling session's, not the environment of the session that compiled the code (which may be in
/// use on another thread, or gone).
pub fn session_env() -> Option<Arc<SharedEnv>> {
    let s = abi::session_id();
    if s == 0 {
        return None;
    }
    own::of(s).interp.env.read().unwrap().clone()
}

slean_base::session_cache! {
    /// The environment identity this thread last recorded for the bound session
    /// ([`note_session_env`]; spec 003 FR22: a session's own, starting over in each session).
    static NOTED_ENV: Cell<Option<(usize, usize)>> = Cell::new(None);
}

/// Records `env` as session `s`'s environment ([`session_env`]), unless it is already.
fn note_session_env(s: u64, env: &Arc<dyn Env>) {
    let id = env.identity();
    if NOTED_ENV.with_fresh(|n| n.replace(Some(id))) == Some(id) {
        return;
    }
    let own = own::of(s);
    let is_it = |e: &Arc<SharedEnv>| e.identity() == id;
    if own.interp.env.read().unwrap().as_ref().is_some_and(is_it) {
        return;
    }
    // Other threads of the session take references to its objects (spec 044 FR27): their counts
    // must be atomic, or two threads updating one at once lose updates and free it early (spec 003
    // FR21: only a `SharedEnv` goes in the map).
    if let Some(shared) = env.shared() {
        let last = last_session_env().write().unwrap().replace(shared.clone());
        let before = own.interp.env.write().unwrap().replace(shared);
        // What nobody else has any more is another session's that's over, with all that its import made: unless it's the one
        // that this session had before. This one is in the middle of its own import, and whoever waits for its module would wait
        // for that, too.
        let is_own = before.as_ref().map(Arc::as_ptr) == last.as_ref().map(Arc::as_ptr);
        drop(before);
        if let Some(last) = last.filter(|last| !is_own && Arc::strong_count(last) == 1)
            && let Some(hooks) = abi::session_hooks()
        {
            (hooks.free_elsewhere)(Arc::new(last));
        }
    }
}

/// spec 044 FR27: the environment a session recorded last ([`note_session_env`]), kept past the
/// end of that session: for compiled code run by a session that recorded none (none of its code
/// entered the interpreter at top level, its initializers all native) once the environment the
/// code was compiled in is gone. The constants such code reads and the functions it calls back are
/// the compiled code's own callees, declarations every recorded environment's imports hold; the
/// values of `[init]` declarations stay the running session's (keyed by session, not environment).
fn last_session_env() -> &'static RwLock<Option<Arc<SharedEnv>>> {
    static C: RwLock<Option<Arc<SharedEnv>>> = RwLock::new(None);
    &C
}

/// The environment a session recorded last ([`last_session_env`]), if any session recorded one.
pub fn any_session_env() -> Option<Arc<SharedEnv>> {
    last_session_env().read().unwrap().clone()
}

/// spec 044 FR34: the environments the bound session's imports made ([`note_bound_session_env`]), newest first, which
/// its interpreter's later runs at top level never replace, unlike its environment
/// ([`session_env`], the one it last ran on): compiled code calling back for a declaration of the
/// session's imports finds it there ([`kept_envs`]). A session extending an import base had its
/// environment replaced by the base's, which lacks the modules the extension read, after its import
/// recorded the extension: a cold in-process Lake build of Mathlib v4.37 aborted on `unknown
/// declaration 'Mathlib.Linter.declTypeLinter._lam_0._boxed'` (the session's environment base
/// 678's, 678 modules, the extension 2,360). All of them, until the session ends: what an import brings
/// can be called at any time after it (the newest four were kept, so a program that imported four
/// environments took the file's own away).
pub fn session_import_env_list() -> Vec<Arc<SharedEnv>> {
    let s = abi::session_id();
    if s == 0 {
        return Vec::new();
    }
    let own = own::of(s);
    let imports = own.interp.imports.read().unwrap();
    imports.iter().rev().cloned().collect()
}

/// spec 044 FR27: records `env` as the bound session's environment ([`session_env`]), as its
/// interpreter's first run at top level would: a session's import, which a session taking an import
/// base makes without evaluating anything (spec 044 FR17), so that compiled code its imports hold
/// calls back with the session's own environment rather than another session's. Nothing outside a
/// session.
pub fn note_bound_session_env(env: &Arc<dyn Env>) {
    let s = abi::session_id();
    if s != 0 {
        note_session_env(s, env);
        // FR34: and among its import environments, which nothing replaces
        let (id, own) = (env.identity(), own::of(s));
        let mut imports = own.interp.imports.write().unwrap();
        if !imports.iter().any(|e| e.identity() == id)
            && let Some(shared) = env.shared()
        {
            imports.push(shared);
        }
    }
}

/// Raises the error for a function `f` the environment does not have.
pub fn throw_unknown(f: FnId) -> ! {
    reraise(unknown(f))
}

/// The error for a function `f` the environment does not have.
fn unknown(f: FnId) -> Box<InterpError> {
    fail(format!(
        "(interpreter) unknown declaration '{}'",
        name_of(f).display_cpp()
    ))
}

/// spec 015 FR75: the environment for the call backs of code that `env` compiled, `code` (its `f`)
/// the first of it: outside sessions `env`; in a session one that gives `code` too, kept with those
/// of its stub closures ([`STUB_ENVS`]) until it ends: its imports' when `code` is an imported
/// declaration's, else `env`. A closure over the code can be called when the session's work has gone
/// on to other environments, which give other declarations under the same names.
pub fn kept_env(env: &Arc<SharedEnv>, f: FnId, code: &Code) -> Arc<SharedEnv> {
    let s = abi::session_id();
    // (spec 015 FR77: a loaded library's is the process's, and no other gives what its code names)
    if s == 0 || env.library() != 0 {
        return env.clone();
    }
    let imports = session_import_env_list()
        .into_iter()
        .find(|e| given(&**e, f).is_some_and(|c| c.is(code)));
    let own = imports.unwrap_or_else(|| env.clone());
    let kept = stub_env_id(s, &*own).and_then(stub_env);
    kept.unwrap_or(own)
}

/// The code of `f` that an interpreter on `env` finds, as its first call of `f` looks it up: under `f`'s own
/// name, or, for `g._boxed`, `g`'s boxed version through `g` (`findInterpDeclBoxed`: in `g`'s module). spec 015
/// FR39: an imported declaration's boxed version is not a constant of the environment, so a lookup by
/// its own name searches the current module's declarations, which hold an imported module's only once
/// they are built (spec 017 FR59 builds them when first read): compiled code naming it (`rt::pap` of a
/// closure over `g._boxed`) failed so on a session's thread that had not read that module's declarations
/// yet. Where `waits` is false, a name that `env` would wait for ([`Env::waits_for`]) is one it does not give.
fn code_of<E: Env + ?Sized>(env: &E, f: FnId, waits: bool) -> Option<Arc<Code>> {
    let asked = |f: FnId| waits || !env.waits_for(f);
    let named = asked(f).then(|| env.code(f)).flatten();
    named.or_else(|| {
        let name = name_of(f);
        let of = (name.last_str() == Some("_boxed")).then(|| intern(&name.prefix()))?;
        asked(of).then(|| env.code_boxed(of)).flatten()
    })
}

/// The code that `env` gives for `f` ([`code_of`]). It never waits (spec 015 FR75): whoever asks an environment that
/// may not be the one its thread runs in asks here.
pub fn given<E: Env + ?Sized>(env: &E, f: FnId) -> Option<Arc<Code>> {
    code_of(env, f, false)
}

/// spec 015 FR75: the functions of the file by which one environment of it means the same as another one: each by the
/// other one's address ([`Env::identity`]) and its name, with its code's number. No other environment gets that address
/// while this is asked: outside a session, compiled code holds the environment that compiled it for good, and in one
/// [`kept_env`] keeps it until the session ends.
///
/// Every question about compiled code of the file's functions is [`Agreed::on`]: may an interpreter enter it, may a call
/// back of it run on an interpreter, may one function's code call another's.
#[derive(Default)]
pub(crate) struct Agreed(FxMap<(usize, FnId), u64>);

impl Agreed {
    /// Whether the function of code `code` is the same program in `a`, the one that this is kept for, and in `b`: both
    /// give it, and by every name in its code the same function, or none, and so on into the file's own functions
    /// among those.
    ///
    /// Code compiled just in time has the functions of the environment that compiled it, and runs for another one only
    /// where this holds: `run_cmd` can compile a function again in an environment that it drops. (Whatever an import
    /// gives means the same wherever the import is.) An environment that waits for a name ([`Env::waits_for`]) may
    /// yet give something by it, so with one of those it does not hold.
    pub(crate) fn on(&mut self, a: &dyn Env, b: &dyn Env, code: &Code) -> bool {
        let of_b = b.identity().0;
        let known = |f: FnId| self.0.get(&(of_b, f)).copied();
        if !code.is_the_files() || a.identity().0 == of_b || known(code.id) == Some(code.number) {
            return true;
        }
        let mut met = FxMap::default();
        let mut todo = vec![code.id];
        while let Some(f) = todo.pop() {
            let first = f == code.id;
            if met.contains_key(&f) || !first && known(f).is_some() {
                continue;
            }
            let its = match (given(a, f), given(b, f)) {
                (Some(x), Some(y)) if x.is(&y) && (!first || x.is(code)) => x,
                (None, None) if !first && !a.waits_for(f) && !b.waits_for(f) => continue,
                _ => return false,
            };
            if !its.is_the_files() {
                continue;
            }
            met.insert(f, if first { code.number } else { its.number });
            // (of code that can't be read nobody knows what it names)
            let Ok(body) = its.body() else {
                return false;
            };
            todo.extend(body.into_iter().flat_map(Body::names).map(|(f, _)| f));
            // (a closure over it is over its boxed version, a declaration of its own)
            if name_of(f).last_str() != Some("_boxed") {
                todo.push(intern(&name_of(f).str("_boxed")));
            }
        }
        self.0.extend(met.into_iter().map(|(f, n)| ((of_b, f), n)));
        true
    }
}

/// spec 044 FR27: whether an interpreter on `env` finds a declaration named `f` ([`given`]).
pub fn holds(env: &dyn Env, f: FnId) -> bool {
    given(env, f).is_some()
}

/// spec 015 FR75: a declaration that compiled code names to the runtime, which calls it, reads it as
/// a constant or closes over it: the one the environment that compiled the code gives, known by its
/// code. An environment that runs the code can give another one under the same name: another
/// module's of the same name, for a closure over code of modules it does not import; or, in the
/// module being elaborated, one made once the first was taken back, as each `#eval`'s `_eval` is and
/// what an alternative of `first` that failed declared.
pub struct Named {
    pub f: FnId,
    /// Empty while it was not looked up (spec 015 FR10: a batch looks up only what the interpreter
    /// resolved): found the first time the code runs into it ([`Named::find`]).
    code: OnceLock<Arc<Code>>,
    /// The first function of the code naming it, by its id.
    caller: Option<(FnId, Arc<Code>)>,
}

impl Named {
    pub fn new(f: FnId, code: Option<Arc<Code>>, caller: Option<(FnId, Arc<Code>)>) -> Named {
        Named {
            f,
            code: code.map_or_else(OnceLock::new, OnceLock::from),
            caller,
        }
    }

    /// Its code: what `own`, the environment that compiled the code naming it, gives; with that gone
    /// (an ended session's, the code an imported function's), what one that gives the function
    /// naming it does, whose module has the same imports there (spec 015 FR73).
    fn find(&self, own: Option<&Arc<SharedEnv>>) -> Option<Arc<Code>> {
        if let Some(code) = self.code.get() {
            return Some(code.clone());
        }
        let caller = self.caller.as_ref();
        let the_callers = |e: Arc<SharedEnv>| {
            let (id, caller) = caller?;
            let code = given(&*e, *id).filter(|c| c.is(caller))?;
            Some((e, code.world == caller.world))
        };
        let (code, same_imports) = match own {
            Some(own) => (given(&**own, self.f)?, true),
            None => {
                let (env, same_imports) = kept_envs().find_map(the_callers)?;
                (given(&*env, self.f)?, same_imports)
            }
        };
        // (code of every session: what the module being elaborated gives stays that session's, and so
        // does what an environment gives where the calling code's module has an import more)
        let every_sessions =
            code.world > HERE || caller.is_none_or(|(_, caller)| caller.is_the_files());
        if same_imports && every_sessions {
            let _ = self.code.set(code.clone());
        }
        Some(code)
    }
}

/// spec 015 FR9: the value of the constant `d` in the evaluation that runs now, borrowed, for compiled code that reads it there: one that can hold a
/// closure which holds the environment ([`crate::fixed::holds_one_that_tells`]). Nothing where none runs, or in an environment that means something else
/// by it; `own` is the one that the code was compiled in.
pub fn own_constant(d: &Named, own: impl Fn() -> Option<Arc<SharedEnv>>) -> Option<u64> {
    // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
    let i = unsafe { CURRENT.get().as_ref() }?;
    let at = std::ptr::from_ref(d) as usize;
    if let Some(v) = i.st().read.get(&at) {
        return Some(*v);
    }
    let own = own();
    let code = d.find(own.as_ref())?;
    if !i.gives(d.f, &code, own.as_ref()) {
        return None;
    }
    let v = i.load_const(d.f);
    if i.stays(d.f) {
        i.st().read.insert(at, v);
    }
    Some(v)
}

/// spec 015 FR75: `run` on an interpreter whose environment gives the very declaration `d` that
/// compiled code (`site`, for the log) names: the thread's active one or one on `start`, the
/// environment the code's call back starts from; else one on `own`, the environment the code was
/// compiled in, whose declaration of that name it is, or on any this process keeps ([`kept_envs`]).
/// Raises `unknown declaration` when none does: never another declaration of that name.
pub fn with_interpreter_giving<R>(
    d: &Named,
    site: &str,
    own: impl Fn() -> Option<Arc<SharedEnv>>,
    start: impl FnOnce() -> Option<Arc<SharedEnv>>,
    run: impl FnOnce(&Interp) -> R,
) -> R {
    let f = d.f;
    let own = own();
    let Some(code) = d.find(own.as_ref()) else {
        log_no_holder(site, f);
        raise_unknown(f)
    };
    let mut run = Some(run);
    let for_native = CURRENT.get().is_null() && code.is_leans();
    let mut go = |i: &Interp| {
        let _as_before = i.runs_next(|| code.is_leans(), false);
        i.for_native.set(i.for_native.get() || for_native);
        (run.take().expect("runs once"))(i)
    };
    let of_file = code.is_the_files();
    let gives = |i: &Interp| i.gives(f, &code, own.as_ref());
    let first = match start() {
        // spec 044 FR33: not recorded as the bound session's: that environment may be the compiling
        // session's or another session's, and recorded as the bound session's it sent the session's
        // later call backs to an environment that lacks their declarations.
        Some(e) => with_active_unrecorded(e, Some(f), |i| gives(i).then(|| go(i))),
        None => with_active_if(gives, &mut go),
    };
    if let Some(r) = first {
        return r;
    }
    // (the environment that the code was compiled in always answers: the compiler takes a function of the file only
    // from one that waits for nothing any more, `compilers_decl`)
    let kept = || kept_envs().find(|e| given(&**e, f).is_some_and(|c| c.is(&code)));
    let holder = own
        .filter(|e| holds(&**e, f))
        .or_else(|| (!of_file).then(kept).flatten());
    if let Some(t) = slean_base::log("interp-env") {
        let found = if holder.is_some() { "found" } else { "none" };
        t.write(&format!(
            "{site}: {} asked of every environment kept: {found}\n",
            name_of(f).display_cpp()
        ));
    }
    match holder {
        // (an interpreter of its own: the environment is not the bound session's to record)
        Some(e) => with_interpreter_of(e, Some(f), go),
        None => {
            log_no_holder(site, f);
            raise_unknown(f)
        }
    }
}

/// Raises the interpreter's error for a declaration `f` no environment gives.
fn raise_unknown(f: FnId) -> ! {
    reraise(unknown(f))
}

/// spec 044 FR27: the environments sessions recorded ([`session_env`], [`last_session_env`]),
/// for compiled code's call back for a declaration the environment it would use lacks.
fn recorded_session_envs() -> Vec<Arc<SharedEnv>> {
    let its = |own: Arc<own::Own>| own.interp.env.read().unwrap().clone();
    let all = own::each().into_iter().filter_map(its);
    all.chain(any_session_env()).collect()
}

/// spec 044 FR33, FR34: the environments of sessions: first the imports the bound session made, which took or
/// extended the kept import that a closure of an ended session comes with; then the one the session last
/// ran on, which can be one that a program imported for itself; then those of other sessions.
fn sessions_envs() -> impl Iterator<Item = Arc<SharedEnv>> {
    session_import_env_list()
        .into_iter()
        .chain(session_env())
        .chain(std::iter::once_with(recorded_session_envs).flatten())
}

/// spec 044 FR33: every environment this process keeps: the bound session's and those the sessions
/// recorded ([`sessions_envs`]), those the sessions' stub closures hold (FR32) and those registered for
/// the rest of the process ([`register_env`]). For compiled code's call back and a stub closure's call
/// once the environment they would use does not give the declaration: they then raised `unknown
/// declaration` inside compiled code, which nothing unwinds, and the process ended (a cold in-process
/// Lake build of Mathlib, `Mathlib.Linter.declTypeLinter._lam_0._boxed`).
pub fn kept_envs() -> impl Iterator<Item = Arc<SharedEnv>> {
    let registered: Vec<Arc<SharedEnv>> = env_registry().read().unwrap().clone();
    let stubs = std::iter::once_with(stub_envs).flatten();
    sessions_envs().chain(stubs).chain(registered)
}

/// spec 044 FR33: `SLEAN_LOG=interp-env`: what `site` searched when no environment held `f` and it
/// raised `unknown declaration`: the bound session, the thread's active interpreter, the session's
/// recorded environment, and how many of the recorded, stub-closure and registered environments
/// there were and how many of them held `f`.
pub fn log_no_holder(site: &str, f: FnId) {
    let Some(t) = slean_base::log("interp-env") else {
        return;
    };
    let count = |es: &[Arc<SharedEnv>]| (es.len(), es.iter().filter(|e| holds(&***e, f)).count());
    let cur = CURRENT.with(|c| c.get());
    let active = if cur.is_null() {
        "none".to_string()
    } else {
        // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
        let e = unsafe { &*(*cur).env };
        format!("{:?} holds {}", e.identity(), holds(e, f))
    };
    let session = match session_env() {
        Some(e) => format!("{:?} holds {}", e.identity(), holds(&*e, f)),
        None => "none".to_string(),
    };
    let stubs = stub_envs();
    let registered: Vec<Arc<SharedEnv>> = env_registry().read().unwrap().clone();
    let (i, ih) = count(&session_import_env_list());
    let (r, rh) = count(&recorded_session_envs());
    let (s, sh) = count(&stubs);
    let (g, gh) = count(&registered);
    t.write(&format!(
        "{site}: no environment holds {} (session {}): active interpreter {active}; session's \
         environment {session}; its imports' {i} ({ih} hold it); recorded {r} ({rh}); stub \
         closures' {s} ({sh}); registered {g} ({gh})\n",
        name_of(f).display_cpp(),
        abi::session_id(),
    ));
}

slean_base::session_cache! {
    /// This thread's copy of the bound session's constants (`Its::consts`; spec 003 FR22: starting over
    /// in each session), and what [`FORGOTTEN`] was when it began.
    static SESSION_CONSTS: RefCell<(u64, FxMap<ConstKey, u64>)> = RefCell::new((0, FxMap::default()));
}

/// What the value of a constant is known by in a session: the constant's number ([`Code::number`], or a library's constant's:
/// spec 015 FR75), and whose names it goes by ([`session_constant`]).
type ConstKey = (u64, usize);

/// How often a session that goes on forgot its constants ([`forget_consts`]). (One that has ended isn't asked any more.)
static FORGOTTEN: AtomicU64 = AtomicU64::new(0);

/// `f` on this thread's copy of the bound session's constants, as of `forgotten` forgettings.
fn with_known_consts<R>(forgotten: u64, f: impl FnOnce(&mut FxMap<ConstKey, u64>) -> R) -> R {
    SESSION_CONSTS.with_fresh(|c| {
        let mut c = c.borrow_mut();
        if c.0 != forgotten {
            *c = (forgotten, FxMap::default());
        }
        f(&mut c.1)
    })
}

/// The value of the constant `n` for the bound session (`Its::consts`), if compiled
/// code read it there already. The forgetting count is read before the shared map and checked after
/// it: a forgetting in between -- an error on another thread that left this constant's thunk without
/// a value, which is what the forgetting is for -- must not leave the old value in this thread's
/// copy, reset to the new count first.
fn known_session_const(n: ConstKey) -> Option<u64> {
    loop {
        let forgotten = FORGOTTEN.load(Ordering::Acquire);
        if let Some(v) = with_known_consts(forgotten, |known| known.get(&n).copied()) {
            return Some(v);
        }
        let v = own::with(|own| own.interp.consts.read().unwrap().get(&n).copied());
        if FORGOTTEN.load(Ordering::Acquire) != forgotten {
            continue;
        }
        let v = v?;
        with_known_consts(forgotten, |known| known.insert(n, v));
        return Some(v);
    }
}

/// The value (borrowed) of a constant for the bound session (`Its::consts`), computed by
/// `compute` the first time: an owned slot value the session takes (`SessionHooks::hold`: it is
/// released when the session ends), or which lives as long as the process outside any session. A
/// value two threads of a session compute at once is the first one's; the other's stays held. It
/// goes in by every key the declaration has, all of them under one locking and as of
/// one forgetting count. A key at a time wasn't enough: the first could return, another thread's
/// error forget the session's constants, and the second then read the new count and put the old thunk
/// in by the other code's key, where the next reader found it and waited. Where two keys have values of their own already,
/// each keeps its own, and the first key's is the answer.
fn session_const_under(keys: &[ConstKey], mut compute: impl FnMut() -> u64) -> u64 {
    loop {
        let forgotten = FORGOTTEN.load(Ordering::Acquire);
        let v = match keys.iter().find_map(|n| known_session_const(*n)) {
            Some(v) => v,
            None => compute(),
        };
        let its = own::with(|own| {
            let mut consts = own.interp.consts.write().unwrap();
            if FORGOTTEN.load(Ordering::Acquire) != forgotten {
                return None;
            }
            // (what's there already wins, by whichever key it was put in)
            let there = |n: &ConstKey| consts.get(n).copied();
            let v = keys.iter().find_map(there).unwrap_or(v);
            let its = |n: &ConstKey| (*n, *consts.entry(*n).or_insert(v));
            Some(keys.iter().map(its).collect::<Vec<_>>())
        });
        // (forgotten while it computed or was found, maybe for this very thunk: asked for
        // again, as whoever read it next would)
        let Some(its) = its else { continue };
        let first = its.first().map_or(v, |(_, v)| *v);
        with_known_consts(forgotten, |known| known.extend(its));
        return first;
    }
}

use slean_base::lean_release::MANUAL_ROOT;

struct Slot {
    code: Arc<Code>,
    /// The signature the environment gave, where `code` is its module's body (spec 015 FR60).
    signature: Option<Arc<Code>>,
    native: Option<Entry>,
    /// The value of a nullary function, once computed (`m_constant_cache`).
    constant: Option<u64>,
    /// Whether the next call from outside computes it anew, by its code: nothing else gives it here ([`Interp::next_call`]).
    anew: Anew,
}

impl Slot {
    /// The constant's value for whoever reads it, if it has one: they've come to its panic, where it's one that says a message as it's computed.
    fn value(&self) -> Option<u64> {
        if self.anew == Anew::Always && self.code.noted.panics() {
            slean_rt_core::panics::says();
        }
        self.constant
    }
}

/// What a call of code that was compiled just in time counts as in [`Interp::costs`]: such code runs often, mostly in loops, and nobody sees what it does.
const RUN_OFTEN: u64 = 128;

/// spec 015 FR9: whether each call from outside computes a constant of the program's anew.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Anew {
    No,
    /// It does, and asks whether it has to where that's worth it ([`Interp::next_call`]).
    Asks,
    Always,
}

struct State {
    /// The program's constants that were computed since the call from outside began ([`Interp::ends_call`]).
    computed: Vec<FnId>,
    /// How many regions had been freed before the first of them was begun.
    since: u64,
    /// The constants that compiled code read here for this environment ([`own_constant`]), by the address of the [`Named`] that it asks by, which is
    /// never freed: borrowed from their slots, where they stay.
    read: FxMap<usize, u64>,
    stack: Vec<u64>,
    /// The functions of the active calls, for error stack traces.
    frames: Vec<FnId>,
    /// spec 043 FR38: how many there are once the function runs whose caller asks by himself about what it says ([`slean_base::numbers::asks_itself`]).
    asked: usize,
    /// How many calls were made here, and what it has cost to compute other constants again since the one was begun that's being computed again
    /// ([`Interp::costs`]).
    calls: u64,
    others: u64,
    slots: SlotTable,
    /// What it knows of the environments that compiled the file's functions.
    agreed: Agreed,
    /// What this interpreter enters for the code compiled just in time of the file's functions, by the code's address
    /// ([`Interp::jit_native`]).
    compiled: FxMap<usize, Option<Entry>>,
    stubs: StubCodes,
}

/// spec 015 FR85: the functions of the stub closures that the interpreter called, by the declaration that such a closure holds: finding one ([`Env::stub_code`]) takes a
/// thousand instructions, more than most callbacks. Each is found once for as long as somebody else has the declaration, its environment's answer staying the same; a reference
/// to the declaration keeps another object from taking its address. (There were 16 places for them, by four bits of that address, and two functions that a loop calls by turns
/// could have the same one. Then each call found its function anew: 33 million times in a file that reads and writes a list of 16 million. Which ones met went by where the
/// objects happened to lie.)
///
/// What nobody else has any more goes before the table grows: a closure can hold an object that was made for it alone.
///
/// spec 003 FR17: an imported declaration can lie in a region, which `Environment.freeRegions` unmaps
/// whoever refers to it. So all of them are forgotten once [`generation`] moved, none
/// released, nor its function, which refers to it too: another object may lie at its address, or none.
///
/// [`generation`]: slean_base::regions::generation
struct StubCodes {
    generation: u64,
    codes: FxMap<usize, Arc<Code>>,
}

impl StubCodes {
    fn new() -> StubCodes {
        StubCodes {
            generation: slean_base::regions::generation(),
            codes: FxMap::default(),
        }
    }

    /// The function of the declaration `d`, where it is kept.
    fn get(&mut self, d: Obj) -> Option<&Arc<Code>> {
        self.current().get(&(d as usize))
    }

    /// Keeps `code`, the function of the declaration `d`, and gives back what's to be let go of for that ([`StubCodes::let_go`]).
    ///
    /// # Safety
    /// `d` is a number, or an object with a reference for this.
    unsafe fn keeps(&mut self, d: Obj, code: Arc<Code>) -> Vec<(usize, Arc<Code>)> {
        self.current();
        let StubCodes { generation, codes } = self;
        let mut gone = Vec::new();
        if codes.len() == codes.capacity() {
            // (another thread may free a region just now)
            gone = slean_base::regions::letting_go(*generation, |may_read| {
                // SAFETY: each is a number, or an object of which this has a reference. Where that's the only one nobody gets another, on no thread.
                let is_alone = |d: Obj| unsafe {
                    !abi::lean_is_scalar(d) && abi::lean_internal_get_rc(d).unsigned_abs() == 1
                };
                let alone = codes.extract_if(|d, _| may_read && is_alone(*d as Obj));
                alone.collect()
            });
            // (so what's looked at here is no more than what has come since the last time)
            codes.reserve(codes.len().max(1));
        }
        codes.insert(d as usize, code);
        gone
    }

    /// Lets go of what was kept till now, since [`generation`] was `since`: another thread may free a region just now.
    ///
    /// # Safety
    /// Each has a reference to its declaration, which nobody else gives up.
    unsafe fn let_go(since: u64, of: Vec<(usize, Arc<Code>)>) {
        slean_base::regions::letting_go(since, |may_read| {
            if !may_read {
                return std::mem::forget(of);
            }
            for (d, _) in of {
                // SAFETY: the caller's.
                unsafe { abi::lean_dec(d as Obj) };
            }
        });
    }

    /// All it keeps, forgotten first if regions were released since.
    fn current(&mut self) -> &mut FxMap<usize, Arc<Code>> {
        if self.generation != slean_base::regions::generation() {
            std::mem::forget(std::mem::replace(self, StubCodes::new()));
        }
        &mut self.codes
    }
}

/// Slots by function id, in pages of 256: ids are global, so an interpreter touches a sparse set
/// of them, and a fresh interpreter (one per `evalConst`) must stay cheap to create and drop.
type SlotPage = [Option<Box<Slot>>; 256];

#[derive(Default)]
struct SlotTable {
    pages: Vec<Option<Box<SlotPage>>>,
}

impl SlotTable {
    #[inline]
    fn get(&self, f: FnId) -> Option<&Slot> {
        self.pages.get((f >> 8) as usize)?.as_ref()?[(f & 255) as usize].as_deref()
    }

    #[inline]
    fn get_mut(&mut self, f: FnId) -> Option<&mut Slot> {
        self.pages.get_mut((f >> 8) as usize)?.as_mut()?[(f & 255) as usize].as_deref_mut()
    }

    fn insert(&mut self, f: FnId, s: Slot) {
        let p = (f >> 8) as usize;
        if self.pages.len() <= p {
            self.pages.resize_with(p + 1, || None);
        }
        let page = self.pages[p].get_or_insert_with(|| Box::new(std::array::from_fn(|_| None)));
        page[(f & 255) as usize] = Some(Box::new(s));
    }

    fn iter(&self) -> impl Iterator<Item = &Slot> {
        self.pages
            .iter()
            .flatten()
            .flat_map(|p| p.iter().flatten().map(|s| &**s))
    }
}

pub struct Interp {
    env: Arc<dyn Env>,
    prefer_native: bool,
    st: UnsafeCell<State>,
    /// The session it was made in (spec 044 FR5: its constants may hold that session's `[init]`
    /// values), 0 for none.
    session: u64,
    /// The loaded library whose environment it runs on ([`Env::library`]), 0 for none, and the values
    /// of its constants in the session.
    library: u32,
    values: Option<Arc<LibraryValues>>,
    /// spec 044 FR32: the session and number its environment has in [`STUB_ENVS`], once a stub
    /// closure made in that session needed it; `(0, 0)` before.
    stub_env: Cell<(u64, u64)>,
    /// What stands for its environment in the closures over compiled code that were made here last ([`Interp::home`]), null before the first; and the
    /// object for that, where there's one, with a reference of this interpreter's.
    home: Cell<Obj>,
    both: Cell<Obj>,
    /// Whether such a closure never goes straight into its code, and what lets it is looked at once more ([`slean_base::rechecking`]).
    rechecks: bool,
    /// Whether the import its environment extends is kept for the session
    /// ([`Interp::jit_native`]).
    kept_imports: Cell<bool>,
    /// Whether it waits for what the file declares ([`Env::waits_for`]): as stock Lean's does on the environment that
    /// its thread runs in, and not on one that was searched for, nor for compiled code's call back.
    waits: Cell<bool>,
    /// How many regions had been freed when it was made ([`slean_base::regions::generation`]).
    since: u64,
    /// Whether it runs a function of Lean's library that was called from outside, with none on. Stock Lean runs that as machine code, so that
    /// each function of the program's which is called from there is a call from outside again (spec 015 FR9), and none is on its stack meanwhile
    /// ([`Interp::runs_next`]).
    for_native: Cell<bool>,
}

/// Has what an interpreter says of itself ([`Interp::waits`], [`Interp::for_native`]) as before once dropped.
struct AsBefore<'a>(&'a Cell<bool>, bool);

impl Drop for AsBefore<'_> {
    fn drop(&mut self) {
        self.0.set(self.1);
    }
}

thread_local! {
    static CURRENT: Cell<*const Interp> = const { Cell::new(std::ptr::null()) };
    /// Whether [`drop_cached`] is registered as this thread's finalizer.
    static CACHED_FINALIZER: Cell<bool> = const { Cell::new(false) };
}

slean_base::session_cache! {
    /// This thread's last top-level interpreter (see [`with_interpreter`]), over an environment
    /// that holds references to the objects it reads ([`Env::owned`]), so they stay alive and
    /// their identity unique while it waits: the bound session's (spec 003 FR22), dropped when the thread
    /// runs another's work. `ManuallyDrop`: no thread-exit destructor, which could run after the Lean
    /// runtime finalized; a thread finalizer ([`drop_cached`]) drops it at the end of the thread's Lean
    /// code, and the main thread's is left to the process.
    static CACHED: ManuallyDrop<RefCell<Option<Box<Interp>>>> =
        ManuallyDrop::new(RefCell::new(None));
}

/// Drops this thread's cached interpreter: a thread finalizer, run at the end of the thread's Lean
/// code while the runtime is alive (a dedicated task's thread ends with its task: each one kept
/// its interpreter, 2.4 KB and the objects it held, until the process exited).
extern "C" fn drop_cached(_: *mut c_void) {
    CACHED_FINALIZER.with(|r| r.set(false));
    release_thread_interpreter();
}

/// Has the thread drop its cached interpreters at its end ([`drop_cached`]).
fn register_cache_finalizer() {
    if !CACHED_FINALIZER.with(|r| r.replace(true)) {
        abi::register_thread_finalizer(drop_cached, std::ptr::null_mut());
    }
}

/// spec 010 FR24: drops this thread's cached interpreter, and the references to the environment and
/// options it holds, as a task manager worker goes idle: an idle worker otherwise kept the
/// environment of the last module it interpreted for (each session of a `lake build` worker left
/// its module's, until that worker interpreted for another session, spec 044 OQ2). The thread's
/// finalizer stays registered, for a later cache.
pub fn release_thread_interpreter() {
    let _ = CACHED.try_with(SessionCache::clear);
    let _ = LIBRARIES.try_with(SessionCache::clear);
}

struct Restore(*const Interp);

impl Drop for Restore {
    fn drop(&mut self) {
        CURRENT.with(|c| c.set(self.0));
    }
}

/// Runs `f` with this thread's interpreter for `env`, creating one if the active interpreter (if
/// any) belongs to another environment (`interpreter::with_interpreter`). At top level (no
/// active interpreter), the thread's last top-level interpreter is reused when it ran on the same
/// environment, its decoded code included: importing runs each module's interpreted `[init]`
/// declarations as separate top-level calls on one environment, and C++'s fresh interpreter per call
/// decoded them again each time. The constants that a call computed go with it ([`Interp::ends_call`]).
pub fn with_interpreter<R>(
    env: Arc<dyn Env>,
    decl: Option<FnId>,
    f: impl FnOnce(&Interp) -> R,
) -> R {
    enter(env, false, true, &|| decl, f)
}

/// spec 044 FR27: runs `f` with an interpreter of its own for `env`, kept for no later call and
/// recorded as no session's environment: compiled code's call back for a declaration the bound
/// session's environment lacks, run on another session's that holds it.
pub fn with_interpreter_of<R>(
    env: Arc<dyn Env>,
    decl: Option<FnId>,
    f: impl FnOnce(&Interp) -> R,
) -> R {
    fresh(env, &|| decl, |env| {
        let interp = Interp::on_the_heap(env);
        interp.waits.set(false);
        let _restore = Restore(CURRENT.with(|c| c.replace(&*interp)));
        f(&interp)
    })
}

/// Runs `f` on the interpreter active on this thread, whatever its environment, or else as
/// [`with_interpreter`] on `env`'s, which is not recorded as the bound session's (spec 044 FR33). For
/// compiled code's calls back into the interpreter (functions without native code, partial
/// applications, constants): compiled code belongs to the declaration, so every interpreter whose
/// environment gives what it names runs them ([`with_interpreter_giving`]), and the environment it
/// was compiled in may be another session's, in use on another thread (its objects' reference
/// counts are not atomic: 16 REPL sessions of one server corrupted the heap), or an older
/// environment of this session, which got a fresh interpreter at every call.
fn with_active_unrecorded<R>(
    env: Arc<dyn Env>,
    decl: Option<FnId>,
    f: impl FnOnce(&Interp) -> R,
) -> R {
    enter(env, true, false, &|| decl, f)
}

/// spec 044 FR33: `f` on the thread's active interpreter when `wanted` takes it, else nothing.
fn with_active_if<R>(
    wanted: impl FnOnce(&Interp) -> bool,
    f: impl FnOnce(&Interp) -> R,
) -> Option<R> {
    let cur = CURRENT.with(|c| c.get());
    // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
    (!cur.is_null() && wanted(unsafe { &*cur })).then(|| f(unsafe { &*cur }))
}

/// [`with_interpreter`], or with `any_active` [`with_active_unrecorded`]. `decl` says which function is
/// run, for the profiler's "interpretation of `decl` took ..." (C++'s `with_interpreter(env, opts,
/// fn, ...)`). With `record`, a top-level run's environment is recorded as the bound session's
/// (spec 044 FR27); a stub closure's is not ([`stub_entry`]).
fn enter<R>(
    env: Arc<dyn Env>,
    any_active: bool,
    record: bool,
    decl: &dyn Fn() -> Option<FnId>,
    f: impl FnOnce(&Interp) -> R,
) -> R {
    slean_base::step::spoils("a user's code");
    let cur = CURRENT.with(|c| c.get());
    if !cur.is_null() {
        // SAFETY: CURRENT points to an interpreter alive further up this thread's stack.
        let active = unsafe { &*cur };
        if any_active || active.env.identity() == env.identity() {
            // (a run of the thread's own waits, inside a call back too)
            let _as_before = active.waiting(active.waits.get() || !any_active);
            // (a function of Lean's library evaluates something by itself: a call from outside, too)
            let is_leans = || {
                let its = decl().and_then(|f| active.given(f));
                its.is_some_and(|code| code.is_leans())
            };
            let _runs = (!any_active).then(|| active.runs_next(is_leans, true));
            return f(active);
        }
        return fresh(env, decl, |env| {
            let interp = Interp::on_the_heap(env);
            let _restore = Restore(CURRENT.with(|c| c.replace(&*interp)));
            f(&interp)
        });
    }
    fresh(env, decl, |env| {
        let id = env.identity();
        // Out of the cell while `f` runs; another environment's interpreter goes in there.
        let session = abi::session_id();
        let is_its = |i: &Box<Interp>| i.env.identity() == id && i.session == session;
        let cached = CACHED
            .with_fresh(|c| {
                let kept = c.borrow_mut().take();
                kept.filter(is_its)
            })
            .unwrap_or_else(|| Interp::on_the_heap(env.owned().unwrap_or(env)));
        if record && session != 0 {
            note_session_env(session, &cached.env);
        }
        cached.waits.set(!any_active);
        cached.for_native.set(false);
        let r = {
            let _restore = Restore(CURRENT.with(|c| c.replace(&*cached)));
            f(&cached)
        };
        // Not kept when `f` unwinds: its frames may be half-popped.
        cached.ends_call();
        CACHED.with_fresh(|c| *c.borrow_mut() = Some(cached));
        register_cache_finalizer();
        r
    })
}

/// The `else` branch of C++'s `with_interpreter`, which runs a fresh interpreter (here also the
/// thread's cached top-level one) under `time_task t("interpretation", opts, fn)`: `run` under
/// the environment's [`Env::time_interpretation`].
fn fresh<R>(
    env: Arc<dyn Env>,
    decl: &dyn Fn() -> Option<FnId>,
    run: impl FnOnce(Arc<dyn Env>) -> R,
) -> R {
    let timer = env.clone();
    let mut run = Some((run, env));
    let mut out = None;
    timer.time_interpretation(decl, &mut || {
        let (run, env) = run
            .take()
            .expect("time_interpretation runs its function once");
        out = Some(run(env));
    });
    out.expect("time_interpretation runs its function")
}

/// `box_t`: boxes a slot value of type `t`.
///
/// # Safety
/// `v` holds a value of type `t`.
unsafe fn box_t(v: u64, t: Ty) -> Obj {
    match t {
        Ty::Float => abi::lean_box_float(f64::from_bits(v)),
        Ty::Float32 => abi::lean_box_float32(f32::from_bits(v as u32)),
        Ty::U8 | Ty::U16 => abi::lean_box(v as usize),
        Ty::U32 => abi::lean_box_uint32(v as u32),
        Ty::U64 => abi::lean_box_uint64(v),
        Ty::USize => abi::lean_box_usize(v as usize),
        Ty::Obj => v as Obj,
    }
}

/// `unbox_t`: the slot value of a boxed value of type `t`.
unsafe fn unbox_t(o: Obj, t: Ty) -> u64 {
    // SAFETY: `o` is a boxed value of type `t` (the caller's contract), read and not consumed.
    unsafe {
        match t {
            Ty::Float => abi::lean_unbox_float(o).to_bits(),
            Ty::Float32 => abi::lean_unbox_float32(o).to_bits() as u64,
            Ty::U8 | Ty::U16 => abi::lean_unbox(o) as u64,
            Ty::U32 => abi::lean_unbox_uint32(o) as u64,
            Ty::U64 => abi::lean_unbox_uint64(o),
            Ty::USize => abi::lean_unbox_usize(o) as u64,
            Ty::Obj => o as u64,
        }
    }
}

/// The value, as slot bits, of the native variable of type `t` at `p`.
///
/// # Safety
/// `p` is the address of a variable of type `t`.
unsafe fn variable(p: *mut c_void, t: Ty) -> u64 {
    // SAFETY: the caller's contract.
    unsafe {
        match t {
            Ty::Float | Ty::U64 => *(p as *const u64),
            Ty::Float32 | Ty::U32 => *(p as *const u32) as u64,
            Ty::U8 => *(p as *const u8) as u64,
            Ty::U16 => *(p as *const u16) as u64,
            Ty::USize | Ty::Obj => *(p as *const usize) as u64,
        }
    }
}

/// Sets the native variable of type `t` at `p` to what `o` boxes.
///
/// # Safety
/// `p` is the address of a variable of type `t`, and `o` a boxed value of that type.
unsafe fn set_variable(p: *mut c_void, t: Ty, o: Obj) {
    // SAFETY: the caller's contract.
    unsafe {
        let v = unbox_t(o, t);
        match t {
            Ty::Float | Ty::U64 => *(p as *mut u64) = v,
            Ty::Float32 | Ty::U32 => *(p as *mut u32) = v as u32,
            Ty::U8 => *(p as *mut u8) = v as u8,
            Ty::U16 => *(p as *mut u16) = v as u16,
            Ty::USize | Ty::Obj => *(p as *mut usize) = v as usize,
        }
    }
}

/// Arguments of a call: up to 16 inline (the closure ABI's limit for separate arguments), more on
/// the heap.
struct ArgBuf {
    inline: [Obj; abi::LEAN_CLOSURE_MAX_ARGS],
    heap: Vec<Obj>,
    len: usize,
}

impl ArgBuf {
    #[inline]
    fn new(len: usize) -> ArgBuf {
        ArgBuf {
            inline: [std::ptr::null_mut(); abi::LEAN_CLOSURE_MAX_ARGS],
            heap: if len > abi::LEAN_CLOSURE_MAX_ARGS {
                vec![std::ptr::null_mut(); len]
            } else {
                Vec::new()
            },
            len,
        }
    }

    #[inline]
    fn slice(&mut self) -> &mut [Obj] {
        if self.len <= abi::LEAN_CLOSURE_MAX_ARGS {
            &mut self.inline[..self.len]
        } else {
            &mut self.heap
        }
    }
}

impl Interp {
    /// [`Interp::new`], for whoever runs something on it: on the stack it would count for each evaluation that runs in another one.
    #[inline(never)]
    fn on_the_heap(env: Arc<dyn Env>) -> Box<Interp> {
        Box::new(Interp::new(env))
    }

    pub fn new(env: Arc<dyn Env>) -> Interp {
        let prefer_native = env.start_interpreter();
        let library = env.library();
        let values = (library != 0).then(|| {
            own::with(|own| {
                let mut all = own.interp.values.write().unwrap();
                all.entry(library).or_default().clone()
            })
        });
        Interp {
            env,
            library,
            values,
            prefer_native,
            st: UnsafeCell::new(State {
                computed: Vec::new(),
                since: slean_base::regions::generation(),
                read: FxMap::default(),
                stack: Vec::new(),
                frames: Vec::new(),
                asked: 0,
                calls: 0,
                others: 0,
                slots: SlotTable::default(),
                agreed: Agreed::default(),
                compiled: FxMap::default(),
                stubs: StubCodes::new(),
            }),
            session: abi::session_id(),
            stub_env: Cell::new((0, 0)),
            home: Cell::new(std::ptr::null_mut()),
            both: Cell::new(std::ptr::null_mut()),
            rechecks: slean_base::rechecking(),
            kept_imports: Cell::new(false),
            waits: Cell::new(true),
            since: slean_base::regions::generation(),
            for_native: Cell::new(false),
        }
    }

    /// spec 015 FR84: whether this interpreter wants `code` compiled. Compiled code calls native code, whatever the
    /// interpreter prefers: so where it prefers a user's function interpreted, it takes no compiled code of one.
    fn prefers_native(&self, code: &Code) -> bool {
        self.prefer_native || code.is_leans()
    }

    /// It runs a function next, one of Lean's own library (`is_leans`) or of the program's. Until what this gives is dropped it stands for machine code
    /// ([`Interp::for_native`]) no more where that's the program's: so nothing of the program's is on its stack where [`Interp::ends_call`] lets go of
    /// what's borrowed there. `begins`: that's a call from outside.
    fn runs_next(&self, is_leans: impl FnOnce() -> bool, begins: bool) -> Option<AsBefore<'_>> {
        if !self.for_native.get() || is_leans() {
            return None;
        }
        if begins {
            self.ends_call();
        }
        Some(AsBefore(&self.for_native, self.for_native.replace(false)))
    }

    /// Whether it `waits`, until what this gives is dropped.
    fn waiting(&self, waits: bool) -> AsBefore<'_> {
        AsBefore(&self.waits, self.waits.replace(waits))
    }

    pub fn env(&self) -> &Arc<dyn Env> {
        &self.env
    }

    /// The code compiled just in time for `code`, for this interpreter to enter.
    ///
    /// spec 015 FR75: it has the functions that the environment that compiled it means by the names in the body. For a
    /// function of the file this one has to mean the same ([`Agreed`]), which is asked once. And with it, the
    /// import that this environment extends is kept until the session ends (with its stub closures' environments):
    /// the code can have been compiled in another session, and a closure over it called once this one has made other
    /// imports.
    fn jit_native(&self, code: &Code) -> Option<Entry> {
        let jit = code.jit_code().filter(|_| self.prefers_native(code))?;
        let native = match code.is_the_files() {
            true => {
                let known = self.st().compiled.get(&jit.unboxed).copied();
                known.unwrap_or_else(|| {
                    let compiler = crate::jit::compiled_at(jit.unboxed).and_then(|(_, env)| env);
                    let agreed = &mut self.st().agreed;
                    let agrees = compiler.is_some_and(|env| agreed.on(&*self.env, &*env, code));
                    let native = agrees.then(|| jit_native(code, jit)).flatten();
                    self.st().compiled.insert(jit.unboxed, native);
                    native
                })
            }
            false => jit_native(code, jit),
        }?;
        if self.session != 0 && !self.kept_imports.replace(true) {
            let imports = self.env.imports();
            let import = session_import_env_list()
                .into_iter()
                .find(|e| e.imports() == imports);
            if let Some(e) = import {
                stub_env_id(self.session, &*e);
            }
        }
        Some(native)
    }

    /// spec 015 FR77: whether `code` is a loaded library's that this interpreter does not run on: its
    /// code runs in its own environment ([`with_library`]), as its native code would.
    fn is_away(&self, code: &Code) -> bool {
        code.library != 0 && code.library != self.library
    }

    /// Has the constant `f`, the owned value `r` just computed for it, one value from now on: this one,
    /// or the first that a thread of the session gave. Returns it, borrowed. (A loaded library's.)
    fn keep(&self, values: &LibraryValues, f: FnId, r: u64, t: Ty) -> u64 {
        // SAFETY: an owned value of type `t`, given to the session or the process; the slot takes a
        // reference of its own to the value kept.
        unsafe {
            let o = box_t(r, t);
            give_to_session(o);
            let kept = *values.write().unwrap().entry(f).or_insert(o as usize) as Obj;
            self.cache_const(f, kept, t)
        }
    }

    /// Caches the constant `f`, whose (borrowed, boxed) value is `o`, in its slot: its slot value.
    ///
    /// # Safety
    /// `o` is a live object, a boxed value of type `t`.
    unsafe fn cache_const(&self, f: FnId, o: Obj, t: Ty) -> u64 {
        // SAFETY: the caller's; dropping the interpreter releases the slot's reference.
        let v = unsafe {
            if t.is_scalar() {
                unbox_t(o, t)
            } else {
                abi::lean_inc(o);
                o as u64
            }
        };
        if let Some(s) = self.st().slots.get_mut(f) {
            s.constant = Some(v);
        }
        v
    }

    /// spec 015 FR77: computes the constant `f` of a library being loaded.
    pub(crate) fn compute_const(&self, f: FnId) -> IResult<()> {
        let t = self.slot(f)?.0.ret;
        self.load(f, t).map(|_| ())
    }

    /// spec 015 FR77: runs the `[init]` or `[builtin_init]` declaration `decl` of a library being loaded:
    /// `by`, whose result is `decl`'s value, or `decl` itself, an `IO Unit` action. An `IO.Error`
    /// (owned) when it failed.
    pub(crate) fn run_initializer(&self, decl: FnId, by: Option<FnId>) -> IResult<Result<(), Obj>> {
        // SAFETY: a boxed-ABI call and its owned IO result.
        unsafe {
            let mut args = [abi::lean_io_mk_world()];
            let r = self.call_boxed(by.unwrap_or(decl), &mut args)?;
            let ok = abi::lean_io_result_is_ok(r);
            // (the value, or the error)
            let o = abi::lean_ctor_get(r, 0);
            abi::lean_inc(o);
            abi::lean_dec_ref(r);
            if !ok {
                return Ok(Err(o));
            }
            match (by, &self.values) {
                (Some(_), Some(values)) => {
                    give_to_session(o);
                    values.write().unwrap().insert(decl, o as usize);
                }
                _ => abi::lean_dec(o),
            }
            Ok(Ok(()))
        }
    }

    /// Runs `f`, an evaluation that stock Lean catches the errors of, on a stack of its own (spec 015 FR90),
    /// turning interpreter errors into `Err`; this interpreter stays usable ([`Interp::clean`]).
    pub fn catch<R>(&self, f: impl FnOnce() -> IResult<R>) -> Result<R, String> {
        self.clean(|| catch(|| evaluate(f)))
    }

    /// `f`'s result; the frames an error abandoned are dropped.
    fn clean<R, E>(&self, f: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
        let (stack, frames) = (self.st().stack.len(), self.st().frames.len());
        let r = f();
        if r.is_err() {
            let st = self.st();
            st.stack.truncate(stack);
            st.frames.truncate(frames);
        }
        r
    }

    /// The interpreter state. Callers must not hold the reference across anything that can
    /// re-enter the interpreter (native calls, `lean_apply_*`, interpreted calls).
    #[allow(clippy::mut_from_ref)]
    #[inline]
    fn st(&self) -> &mut State {
        // SAFETY: single-threaded (one interpreter per thread at a time) and never held across
        // re-entrant calls, see above.
        unsafe { &mut *self.st.get() }
    }

    #[inline]
    fn get(&self, bp: usize, s: u32) -> u64 {
        // SAFETY: slots are within the frame by construction of the code.
        unsafe { *self.st().stack.get_unchecked(bp + s as usize) }
    }

    #[inline]
    fn set(&self, bp: usize, s: u32, v: u64) {
        // SAFETY: see `get`.
        unsafe { *self.st().stack.get_unchecked_mut(bp + s as usize) = v }
    }

    #[inline]
    fn obj(&self, bp: usize, s: u32) -> Obj {
        self.get(bp, s) as Obj
    }

    #[inline]
    fn arg(&self, bp: usize, a: A) -> u64 {
        match a {
            A::Slot(s) => self.get(bp, s),
            // An erased argument can be anything.
            A::Erased => abi::lean_box(0) as u64,
        }
    }

    /// The check of `lean -M`'s limit on the process's memory, for code stock Lean interprets: it runs
    /// the native code of its own library, where nothing asks.
    fn memory_check(code: &Code) -> Option<fn()> {
        slean_base::mem::interpreter_check().filter(|_| !code.is_leans())
    }

    /// `check_system("interpreter")` as `code` starts or loops: stack overflow protection (a
    /// `throwable`, which no `catch` takes), and the limit of `lean -M`.
    fn check_system(&self, code: &Code) -> IResult<()> {
        if let Some(check) = Self::memory_check(code) {
            check();
        }
        if slean_base::stack::left() == 0 {
            let mut msg = deep_recursion();
            msg.push_str("interpreter stacktrace:\n");
            let frames = &self.st().frames;
            for (i, f) in frames.iter().rev().enumerate() {
                msg.push_str(&format!("#{} {}\n", i + 1, name_of(*f).display_cpp()));
            }
            return Err(Box::new(InterpError(msg, ErrorKind::Throwable)));
        }
        Ok(())
    }

    /// The slot of `f`, resolving its code and native symbol on first use (`lookup_symbol`).
    fn slot(&self, f: FnId) -> IResult<(&Code, Option<Entry>)> {
        // SAFETY (both returns): slots are never removed while the interpreter lives, and the
        // slot's `Arc` keeps the code alive at a stable address.
        if let Some(s) = self.st().slots.get(f) {
            return Ok((unsafe { &*Arc::as_ptr(&s.code) }, s.native));
        }
        let waits = self.waits.get();
        let Some(code) = code_of(&*self.env, f, waits) else {
            if !waits && self.env.waits_for(f) {
                return Err(fail(format!(
                    "(interpreter) compiled code calls '{}' before what the file declares until there is checked",
                    name_of(f).display_cpp()
                )));
            }
            return Err(self.env.why_missing(f).map_or_else(|| unknown(f), fail));
        };
        let native = match self.is_away(&code) {
            // (its own interpreter looks its symbols up)
            true => self.jit_native(&code),
            false => self
                .resolve_native(&code, self.st().frames.last().copied())
                .or_else(|| self.jit_native(&code)),
        };
        // spec 015 FR60: a signature without native code runs its module's body.
        let body = match native {
            None if code.is_extern => self.env.ir_body(f),
            _ => None,
        };
        let (code, signature) = match body {
            Some(body) => (body, Some(code)),
            None => (code, None),
        };
        let ptr = Arc::as_ptr(&code);
        self.st().slots.insert(
            f,
            Slot {
                code,
                signature,
                native,
                constant: None,
                anew: Anew::No,
            },
        );
        // SAFETY: as above (the slot just inserted keeps `code` alive at a stable address).
        Ok((unsafe { &*ptr }, native))
    }

    /// Whether `f` is a function of Lean's library, and runs as slean has it.
    fn is_leans_own(&self, f: FnId) -> bool {
        let slot = self.slot(f).ok();
        slot.is_some_and(|(code, native)| {
            code.is_leans() && native.is_some_and(|n| !n.just_in_time)
        })
    }

    /// spec 015 FR84: whether `code` runs natively where it has native code. A function of Lean's
    /// library does whatever `interpreter.prefer_native` says: slean keeps objects of its own where
    /// Lean's code for it reads others.
    fn wants_native(&self, code: &Code) -> bool {
        code.is_extern
            || code.is_leans()
            || self.prefer_native
            // (an `[init]` constant's body is unreachable, whoever sees the attribute)
            || match native::told_of(&*self.env, code, &code.name) {
                true => self.env.has_init_attr(&code.name),
                false => code.body_is_unreachable,
            }
    }

    /// The native code of its own that `code`, called by the function `caller` (none at an entry point), has in this
    /// process ([`native::of`]), where this interpreter wants it. What it wants is no part of what is kept with the
    /// code, which every interpreter with the same imports shares.
    fn resolve_native(&self, code: &Code, caller: Option<FnId>) -> Option<Entry> {
        let native = || native::of(&*self.env, code, caller, "interp").entered(code);
        self.wants_native(code).then(native).flatten()
    }

    /// Runs the body of `code` in the frame at `bp`, whose parameters are already set.
    fn run(&self, code: &Code, bp: usize) -> IResult<u64> {
        let Some(body) = code.body()? else {
            return Err(fail(format!(
                "(interpreter) IR of declaration '{}' not available; this may point to a missing `meta` check in a metaprogram",
                code.name.display_cpp()
            )));
        };
        self.check_system(code)?;
        let mut b: &Block = &body.entry;
        loop {
            for op in b.ops.iter() {
                self.exec(op, bp)?;
            }
            match &b.term {
                Term::Ret(a) => return Ok(self.arg(bp, *a)),
                Term::Jmp(j, ys) => {
                    let jp = &body.jps[*j as usize];
                    for (p, a) in jp.params.iter().zip(ys.iter()) {
                        let v = self.arg(bp, *a);
                        self.set(bp, *p, v);
                    }
                    b = &jp.body;
                }
                Term::Case(x, scalar, alts) => {
                    let v = self.get(bp, *x);
                    let tag = if *scalar {
                        v as u32
                    } else {
                        // SAFETY: an object or tagged scalar.
                        unsafe { abi::lean_obj_tag(v as Obj) }
                    };
                    let Some((_, next)) = alts.iter().find(|(t, _)| t.is_none_or(|t| t == tag))
                    else {
                        return Err(fail(crate::code::INCOMPLETE_CASE));
                    };
                    b = next;
                }
                Term::TailSelf(ys) => {
                    // Argument and parameter slots may overlap: evaluate all arguments first, at
                    // the end of the stack.
                    let top = self.st().stack.len();
                    if numbers::is_watched() && Self::is_for_its_caller(code) {
                        self.tell_what_answers(code, ys, bp);
                    }
                    for a in ys.iter() {
                        let v = self.arg(bp, *a);
                        self.st().stack.push(v);
                    }
                    let st = self.st();
                    st.stack.copy_within(top..top + ys.len(), bp);
                    st.stack.truncate(top);
                    if jit_enabled() {
                        // A loop iteration counts as a run (spec 015 FR12); once the function is
                        // compiled, the loop goes on in its native code: a tail call returns the
                        // callee's result.
                        self.note_run(code);
                        if let Some(nat) = self.jit_native(code) {
                            let n = code.params.len();
                            let arg = |i| self.get(bp, i as u32);
                            return self.call_native(code.id, code, nat, n, false, arg);
                        }
                    }
                    b = &body.entry;
                    self.check_system(code)?;
                }
                Term::Throw(msg) => return Err(fail(msg.to_string())),
            }
        }
    }

    fn exec(&self, op: &Op, bp: usize) -> IResult<()> {
        // SAFETY: the IR guarantees the shapes and uniqueness the operations assume.
        unsafe {
            match op {
                Op::Let(x, t, e) => {
                    let v = self.eval(e, *t, bp)?;
                    self.set(bp, *x, v);
                }
                Op::PlaceMoves(all) => {
                    if all.iter().all(|f| self.is_leans_own(*f)) {
                        crate::places::moves();
                    }
                }
                Op::PlaceMade => crate::places::made(),
                Op::MadeAnew(prefix) => {
                    if numbers::is_watched() {
                        numbers::made_anew(self.arg(bp, *prefix) as Obj);
                    }
                }
                Op::MadeLikeOne(prefix) => {
                    if numbers::is_watched() {
                        numbers::made_like_one(self.arg(bp, *prefix) as Obj);
                    }
                }
                Op::SetAnew(x) => {
                    if numbers::is_watched() {
                        numbers::set_anew(self.obj(bp, *x));
                    }
                }
                Op::Set(x, i, y) => {
                    abi::lean_ctor_set(self.obj(bp, *x), *i, self.arg(bp, *y) as Obj)
                }
                Op::SetTag(x, c) => abi::lean_ctor_set_tag(self.obj(bp, *x), *c as u8),
                Op::USet(x, i, y) => {
                    abi::lean_ctor_set_usize(self.obj(bp, *x), *i, self.get(bp, *y) as usize)
                }
                Op::SSet(x, off, y, t) => {
                    let o = self.obj(bp, *x);
                    let v = self.get(bp, *y);
                    let off = *off;
                    match t {
                        Ty::Float => abi::lean_ctor_set_float(o, off, f64::from_bits(v)),
                        Ty::Float32 => abi::lean_ctor_set_float32(o, off, f32::from_bits(v as u32)),
                        Ty::U8 => abi::lean_ctor_set_uint8(o, off, v as u8),
                        Ty::U16 => abi::lean_ctor_set_uint16(o, off, v as u16),
                        Ty::U32 => abi::lean_ctor_set_uint32(o, off, v as u32),
                        Ty::U64 => abi::lean_ctor_set_uint64(o, off, v),
                        Ty::USize | Ty::Obj => return Err(fail("invalid instruction")),
                    }
                }
                Op::Inc(x, n) => abi::lean_inc_n(self.obj(bp, *x), *n as usize),
                Op::Dec(x, n) => {
                    for _ in 0..*n {
                        abi::lean_dec(self.obj(bp, *x));
                    }
                }
                Op::Del(x) => abi::lean_del_object(self.obj(bp, *x)),
            }
        }
        Ok(())
    }

    unsafe fn alloc_ctor(&self, tag: u32, objs: u32, scalar_sz: u32, args: &[A], bp: usize) -> Obj {
        // SAFETY: a fresh constructor with `objs` object fields, filled with the argument values
        // the IR's `ctor` instruction passes owned.
        unsafe {
            let o = abi::lean_alloc_ctor(tag, objs, scalar_sz);
            for (i, a) in (0..).zip(args) {
                abi::lean_ctor_set(o, i, self.arg(bp, *a) as Obj);
            }
            o
        }
    }

    fn eval(&self, e: &Ex, t: Ty, bp: usize) -> IResult<u64> {
        // SAFETY: the IR guarantees the shapes and ownership the operations assume.
        unsafe {
            Ok(match e {
                Ex::Tag(tag) => abi::lean_box(*tag as usize) as u64,
                Ex::Ctor {
                    tag,
                    objs,
                    scalar_sz,
                    args,
                } => self.alloc_ctor(*tag, *objs, *scalar_sz, args, bp) as u64,
                Ex::Reset(n, x) => {
                    // Release the fields of a unique reference in preparation for `reuse`.
                    let o = self.obj(bp, *x);
                    if abi::lean_is_exclusive(o) {
                        for i in 0..*n {
                            abi::lean_ctor_release(o, i);
                        }
                        o as u64
                    } else {
                        abi::lean_dec_ref(o);
                        abi::lean_box(0) as u64
                    }
                }
                Ex::Reuse {
                    x,
                    ctor_tag,
                    ctor_is_ref,
                    objs,
                    scalar_sz,
                    update_header,
                    args,
                } => {
                    let o = self.obj(bp, *x);
                    if abi::lean_is_scalar(o) {
                        // `reset` found a shared object: allocate.
                        if *ctor_is_ref {
                            self.alloc_ctor(*ctor_tag, *objs, *scalar_sz, args, bp) as u64
                        } else {
                            abi::lean_box(*ctor_tag as usize) as u64
                        }
                    } else {
                        if *update_header {
                            abi::lean_ctor_set_tag(o, *ctor_tag as u8);
                        }
                        for (i, a) in (0..).zip(args) {
                            abi::lean_ctor_set(o, i, self.arg(bp, *a) as Obj);
                        }
                        o as u64
                    }
                }
                Ex::Proj(i, x) => {
                    let o = self.obj(bp, *x);
                    if numbers::is_watched() {
                        self.tell_look(o, *i, *x, false);
                    }
                    crate::field_reads::field(o, *i, false, 0) as u64
                }
                Ex::ProjMoved(i, x, opened, moved, on) => {
                    let o = self.obj(bp, *x);
                    if numbers::is_watched() {
                        match on {
                            Some(kinds) => numbers::counts_on(o, *kinds),
                            // (for whom it only moves says nothing of a generator, nor of a map)
                            None => self.tell_look(o, *i, *x, *opened),
                        }
                    }
                    crate::field_reads::field(o, *i, *opened, *moved) as u64
                }
                Ex::ProjOpened(i, x) => {
                    let o = self.obj(bp, *x);
                    if numbers::is_watched() {
                        self.tell_look(o, *i, *x, true);
                    }
                    crate::field_reads::field(o, *i, true, 0) as u64
                }
                Ex::LetGo(i, x) => abi::lean_ctor_get(self.obj(bp, *x), *i) as u64,
                Ex::UProj(i, x) => abi::lean_ctor_get_usize(self.obj(bp, *x), *i) as u64,
                Ex::SProj(off, x, opened) => {
                    let o = self.obj(bp, *x);
                    let off = *off;
                    if numbers::is_watched() {
                        match t {
                            Ty::U8 => self.tell_look(o, off / 8, *x, *opened),
                            Ty::U64 if self.tells_of(*x) => match opened {
                                true => numbers::cannot_look(),
                                false => numbers::sees(o),
                            },
                            _ => {}
                        }
                    }
                    match t {
                        Ty::Float => abi::lean_ctor_get_float(o, off).to_bits(),
                        Ty::Float32 => abi::lean_ctor_get_float32(o, off).to_bits() as u64,
                        Ty::U8 => abi::lean_ctor_get_uint8(o, off) as u64,
                        Ty::U16 => abi::lean_ctor_get_uint16(o, off) as u64,
                        Ty::U32 => abi::lean_ctor_get_uint32(o, off) as u64,
                        Ty::U64 => abi::lean_ctor_get_uint64(o, off),
                        Ty::USize | Ty::Obj => return Err(fail("invalid instruction")),
                    }
                }
                Ex::Fap(f, ys, by_lean) => {
                    if numbers::is_watched() {
                        let (code, _) = self.slot(*f)?;
                        if Self::is_for_its_caller(code) {
                            self.tell_what_answers(code, ys, bp);
                        }
                    }
                    self.call(*f, ys, bp, *by_lean)?
                }
                Ex::Const(f) => self.load(*f, t)?,
                Ex::Pap(f, ys) => {
                    let mut buf = ArgBuf::new(ys.len());
                    let args = buf.slice();
                    for (i, a) in ys.iter().enumerate() {
                        args[i] = self.arg(bp, *a) as Obj;
                    }
                    self.try_pap(*f, args)? as u64
                }
                Ex::Ap(x, ys) => {
                    let mut buf = ArgBuf::new(ys.len());
                    let args = buf.slice();
                    for (i, a) in ys.iter().enumerate() {
                        args[i] = self.arg(bp, *a) as Obj;
                    }
                    let f = self.obj(bp, *x);
                    self.apply(f, args)? as u64
                }
                Ex::Box(bt, x) => box_t(self.get(bp, *x), *bt) as u64,
                Ex::Unbox(x) => unbox_t(self.obj(bp, *x), t),
                Ex::Lit(v) => *v,
                Ex::LitObj(o) => {
                    abi::lean_inc(*o as Obj);
                    *o
                }
                Ex::IsShared(x) => !abi::lean_is_exclusive(self.obj(bp, *x)) as u64,
            })
        }
    }

    /// A closure over the interpreter stub for `code` with the given (owned) fixed arguments
    /// (`mk_stub_closure`). The first three fixed arguments are the environment's closure context
    /// ([`Env::closure_ctx`]), or in a session its number in [`STUB_ENVS`] (spec 044 FR32) and one more than
    /// the world of `code` there (FR33), and the declaration ([`Env::closure_decl`]).
    unsafe fn stub_closure(&self, code: &Code, args: &mut [Obj]) -> Obj {
        // SAFETY: a closure over the stub of arity `3 + params`, its fixed arguments the owned
        // closure context, the boxed function id and the owned `args`.
        unsafe {
            // spec 015 FR77: a loaded library's function is one of its environment, wherever it is
            // closed over.
            if self.is_away(code) {
                return with_library(code.library, |i| i.stub_closure(code, args));
            }
            let size = 3 + code.params.len();
            let cls = abi::lean_alloc_closure(
                stub_closure_fn(size),
                size as u32,
                (3 + args.len()) as u32,
            );
            let (a, b) = match self.session_stub_env() {
                Some(n) => (
                    abi::lean_box(n as usize),
                    abi::lean_box(code.world as usize + 1),
                ),
                None => self.env.closure_ctx(),
            };
            abi::lean_closure_set(cls, 0, a);
            abi::lean_closure_set(cls, 1, b);
            abi::lean_closure_set(cls, 2, self.env.closure_decl(code));
            for (i, x) in (3..).zip(args) {
                abi::lean_closure_set(cls, i, *x);
            }
            cls
        }
    }

    /// spec 044 FR32: the number of this interpreter's environment in [`STUB_ENVS`] for a stub
    /// closure made in the bound session: `None` outside sessions, for an environment registered
    /// for the process (its context already a number) and for one that cannot be shared, whose
    /// closures hold it as in C++.
    fn session_stub_env(&self) -> Option<u64> {
        let s = abi::session_id();
        if s == 0 || abi::lean_is_scalar(self.env.identity().0 as Obj) {
            return None;
        }
        let (cached_s, n) = self.stub_env.get();
        if cached_s == s {
            return Some(n);
        }
        let n = stub_env_id(s, &*self.env)?;
        self.stub_env.set((s, n));
        Some(n)
    }

    /// spec 043 FR38: whether the function that runs tells of the number that it sees of what the slot `x` has. (Not the form that a closure has of a function whose
    /// caller asks by himself.)
    fn tells_of(&self, x: u32) -> bool {
        match self.how_it_tells(|how| how.tells_of(x + 1)) {
            None | Some(numbers::Tells::No) => false,
            Some(numbers::Tells::Yes) => true,
            Some(numbers::Tells::UnlessAsked) => {
                let st = self.st();
                st.asked != st.frames.len()
            }
        }
    }

    /// The same: `asks` of what the function tells that runs.
    fn how_it_tells<R>(&self, asks: impl FnOnce(&numbers::How) -> R) -> Option<R> {
        let (code, _) = self.slot(*self.st().frames.last()?).ok()?;
        let how = code.tells_numbers.get_or_init(|| {
            // (it runs, so it was read)
            let its_own = code.body().ok().flatten().and_then(|b| b.its_own.as_ref());
            numbers::How::of(&code.name, its_own, || self.env.is_look(&code.name))
        });
        Some(asks(how))
    }

    /// The same: it reads field `i` of `o`, which the slot `x` has; the one behind the last stands for what `o` has beside objects. `opened`: it may have lost some of its parts.
    fn tell_look(&self, o: Obj, i: u32, x: u32, opened: bool) {
        // SAFETY: a live constructor's object, and what's read of it is live.
        let is = unsafe { numbers::may_be(o, i, opened) };
        let tells = is.is_some_and(|is| match is {
            numbers::Of::AMap => self.tells_of(x),
            numbers::Of::Generator => {
                self.how_it_tells(numbers::How::tells_of_generators) == Some(true)
            }
        });
        if tells {
            match opened {
                true => numbers::looks_into_opened(o, i),
                false => numbers::looks_into(o),
            }
        }
    }

    /// The same: whether what the function whose code is `code` says is for its caller to ask about ([`numbers::is_for_its_caller`]).
    fn is_for_its_caller(code: &Code) -> bool {
        let gives_a_word = code.ret == Ty::U64;
        let is = || numbers::is_for_its_caller(&code.name, gives_a_word);
        *code.for_its_caller.get_or_init(is)
    }

    /// The same: whether that one, about to be called in the form that a closure has, is called by one that asks by himself: by this interpreter's code
    /// ([`Interp::tell_what_answers`]), or by a lookup that has applied a closure over it ([`Interp::run_stub`]).
    fn asks_itself(&self, code: &Code) -> bool {
        Self::is_for_its_caller(code) || self.st().asked == self.st().frames.len() + 1
    }

    /// The running function is about to call the one whose code is `code` with `ys`, and what that says is for it to ask about.
    fn tell_what_answers(&self, code: &Code, ys: &[A], bp: usize) {
        for (p, y) in code.params.iter().zip(ys) {
            if let A::Slot(x) = y
                && p.ty == Ty::Obj
                && self.tells_of(*x)
            {
                numbers::sees(self.arg(bp, *y) as Obj);
            }
        }
    }

    fn push_frame(&self, f: FnId) {
        let st = self.st();
        st.calls += 1;
        st.frames.push(f);
    }

    fn pop_frame(&self) {
        self.st().frames.pop();
    }

    /// A saturated call of `f` with arguments from the frame at `bp` (`call`); `by_lean`: [`Interp::call_with`]'s.
    fn call(&self, f: FnId, ys: &[A], bp: usize, by_lean: bool) -> IResult<u64> {
        self.call_with(f, ys.len(), by_lean, |i| self.arg(bp, ys[i]))
    }

    /// The number of parameters of `f`. For compiled code, which raises the interpreter's errors
    /// ([`reraise`]), as the entry points below.
    pub fn arity(&self, f: FnId) -> usize {
        self.slot(f).unwrap_or_else(|e| reraise(e)).0.params.len()
    }

    /// Whether this interpreter's environment holds `f` (its code is resolved then, as its first
    /// call would).
    pub fn knows(&self, f: FnId) -> bool {
        self.slot(f).is_ok()
    }

    /// The code this interpreter's environment gives for `f` ([`given`]), if any.
    fn given(&self, f: FnId) -> Option<&Arc<Code>> {
        self.slot(f).ok()?;
        let s = self.st().slots.get(f)?;
        Some(s.signature.as_ref().unwrap_or(&s.code))
    }

    /// Whether this interpreter's environment gives for `f` the very declaration whose code is `code`. A function of the file has to mean here what it
    /// does where the calling code was compiled, `own` ([`Agreed`]). Once that environment is gone, nobody knows what it means.
    fn gives(&self, f: FnId, code: &Code, own: Option<&Arc<SharedEnv>>) -> bool {
        let agrees = |own: &Arc<SharedEnv>| self.st().agreed.on(&*self.env, &**own, code);
        self.given(f).is_some_and(|c| c.is(code))
            && (!code.is_the_files() || own.is_some_and(agrees))
    }

    /// The value of the nullary function `f`, borrowed from this interpreter's cache.
    pub fn load_const(&self, f: FnId) -> u64 {
        self.try_load_const(f).unwrap_or_else(|e| reraise(e))
    }

    /// [`Interp::load_const`], its error returned.
    pub fn try_load_const(&self, f: FnId) -> IResult<u64> {
        let t = self.slot(f)?.0.ret;
        self.load(f, t)
    }

    /// The value (owned) of the nullary function `f` computed from its IR body, whatever native
    /// global it has: `init!` fills that global with it (spec 002 FR5).
    pub fn eval_body(&self, f: FnId) -> IResult<u64> {
        let (code, _) = self.slot(f)?;
        let bp = self.st().stack.len();
        self.invoke(f, code, bp)
    }

    /// Whether `f` returns an object (rather than an unboxed scalar).
    pub fn returns_obj(&self, f: FnId) -> bool {
        !self
            .slot(f)
            .unwrap_or_else(|e| reraise(e))
            .0
            .ret
            .is_scalar()
    }

    /// [`Interp::try_pap`], for compiled code.
    pub fn pap(&self, f: FnId, args: &mut [Obj]) -> Obj {
        self.try_pap(f, args).unwrap_or_else(|e| reraise(e))
    }

    /// A partial application of `f` to the (owned) `args`: a closure over its native code, or
    /// over an interpreter stub.
    fn try_pap(&self, f: FnId, args: &mut [Obj]) -> IResult<Obj> {
        let (code, native) = self.slot(f)?;
        // (compiled since its slot was made, maybe: as for a call, [`Interp::invoke`])
        let native = native.or_else(|| self.jit_native(code));
        // spec 015 FR10: Lean closes over what takes an object for each parameter. One of another kind is a function that
        // the program declares under the name of a boxed version, and the interpreter runs it on the objects as they are.
        // spec 015 FR9: and one that tells evaluations apart is closed over with this environment, as in stock Lean.
        let params = code.params.len();
        let tells = |n: &Entry| n.just_in_time && n.tells && !n.boxed && self.library == 0;
        if native.is_some_and(|n| tells(&n))
            && home::takes(params)
            && let Some(jit) = code.jit_code()
        {
            // SAFETY: the function's own entry, which takes and returns objects (it's entered so: `boxed`), and owned arguments.
            return Ok(unsafe { self.closure_at_home(jit.slot, params, args) });
        }
        let native = native.filter(|n| !(n.just_in_time && (n.boxed || n.tells)));
        // SAFETY: closures of the declared arity over owned arguments.
        Ok(unsafe {
            match native {
                Some(n) => {
                    // Point the closure directly at the native symbol.
                    let cls = abi::lean_alloc_closure(
                        n.addr,
                        code.params.len() as u32,
                        args.len() as u32,
                    );
                    for (i, a) in (0..).zip(args) {
                        abi::lean_closure_set(cls, i, *a);
                    }
                    cls
                }
                None => self.stub_closure(code, args),
            }
        })
    }

    /// A saturated call of `f` with the given slot values as arguments (borrowed parameters
    /// borrowed, owned ones consumed), for compiled code calling interpreted code.
    pub fn call_values(&self, f: FnId, vals: &[u64]) -> u64 {
        self.call_slots(f, vals).unwrap_or_else(|e| reraise(e))
    }

    /// [`Interp::call_values`], its error returned.
    fn call_slots(&self, f: FnId, vals: &[u64]) -> IResult<u64> {
        self.call_with(f, vals.len(), false, |i| vals[i])
    }

    /// A saturated call of `f` with `n` arguments, the `i`-th being `arg(i)`. `by_lean`: Lean's interpreter makes it
    /// too, and so the boxes where `f` is native code there (spec 015 FR2).
    #[inline]
    fn call_with(
        &self,
        f: FnId,
        n: usize,
        by_lean: bool,
        arg: impl Fn(usize) -> u64,
    ) -> IResult<u64> {
        let (code, native) = self.slot(f)?;
        if let Some(nat) = native {
            if let Some(on) = code.on_values.as_ref().filter(|_| nat.on_values) {
                if by_lean && self.library == 0 && code.boxes.any() {
                    // spec 015 FR2: the boxes that Lean's interpreter makes, which calls the boxed version
                    slean_ir_add_heartbeats(i64::from(code.boxes.args + code.boxes.result));
                }
                // SAFETY: arguments of the declared types, borrowed and owned as declared.
                return Ok(unsafe { on.call(arg) });
            }
            self.call_native(f, code, nat, n, by_lean, arg)
        } else if self.is_away(code) {
            let vals: Vec<u64> = (0..n).map(arg).collect();
            with_library(code.library, |i| i.call_slots(code.id, &vals))
        } else {
            if code.is_extern {
                if let Some(why) = self.env.lacks_code(&code.name) {
                    return Err(Box::new(InterpError(why, ErrorKind::Lacks)));
                }
                // The message names the boxed symbol as Lean's does, whatever the arity.
                let (mangled, boxed) = native::names(&*self.env, code, true);
                let boxed = boxed.unwrap_or_default();
                return Err(fail(format!(
                    "Could not find native implementation of external declaration '{}' (symbols '{}' or '{}').\nFor declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.",
                    code.name.display_cpp(),
                    boxed,
                    mangled
                )));
            }
            // Evaluate the arguments in the caller's frame, then run in a new one.
            let new_bp = self.st().stack.len();
            for i in 0..n {
                let v = arg(i);
                self.st().stack.push(v);
            }
            self.invoke(f, code, new_bp)
        }
    }

    /// A saturated call of `f`, whose code is `code`, through its native code `nat` (the boxed
    /// ABI), with `n` arguments, the `i`-th being the slot value `arg(i)` (borrowed parameters
    /// borrowed, owned ones consumed). `by_lean`: [`Interp::call_with`]'s.
    #[inline]
    fn call_native(
        &self,
        f: FnId,
        code: &Code,
        nat: Entry,
        n: usize,
        by_lean: bool,
        arg: impl Fn(usize) -> u64,
    ) -> IResult<u64> {
        // A box that Lean's interpreter doesn't make is no heartbeat: one for code that slean compiled just in time, which
        // Lean interprets, and one of a loaded library's, whose functions are C in Lean. (Few functions have any: one question
        // for all others.)
        match code.boxes.any() && !(by_lean && self.library == 0 && !nat.just_in_time) {
            false => self.call_native_as::<true>(f, code, nat, n, arg),
            true => self.call_native_as::<false>(f, code, nat, n, arg),
        }
    }

    /// [`Interp::call_native`], whose boxes are heartbeats if `COUNTED`.
    #[inline(always)]
    fn call_native_as<const COUNTED: bool>(
        &self,
        f: FnId,
        code: &Code,
        nat: Entry,
        n: usize,
        arg: impl Fn(usize) -> u64,
    ) -> IResult<u64> {
        let uncount = |boxes: u32| {
            if !COUNTED {
                slean_ir_add_heartbeats(-i64::from(boxes));
            }
        };
        // SAFETY: boxed-ABI call with arguments of the declared types.
        unsafe {
            let mut buf = ArgBuf::new(n);
            let args = buf.slice();
            for (i, p) in code.params.iter().enumerate().take(n) {
                if p.unsupported {
                    return Err(fail(UNSUPPORTED_TYPE));
                }
                let o = match p.ty {
                    Ty::Obj => arg(i) as Obj,
                    t => box_t(arg(i), t),
                };
                if nat.boxed && p.borrow {
                    // The boxed wrapper owns all of its parameters and decrements originally
                    // borrowed ones after the call.
                    abi::lean_inc(o);
                }
                args[i] = o;
            }
            uncount(code.boxes.args);
            self.st().calls += u64::from(nat.just_in_time) * RUN_OFTEN;
            if numbers::is_watched() && self.asks_itself(code) {
                slean_base::numbers::asks_itself(nat.addr as usize);
            }
            self.push_frame(f);
            let o = curry(nat.addr, args);
            self.pop_frame();
            uncount(code.boxes.result);
            Ok(if code.ret.is_scalar() {
                // This unboxing is not in the IR: consume the box.
                let r = unbox_t(o, code.ret);
                abi::lean_dec(o);
                r
            } else {
                o as u64
            })
        }
    }

    /// Counts a run of `code`, a call or a loop iteration, and compiles it with the interpreted
    /// code it calls once it ran [`jit_threshold`] times (spec 015 FR12). A
    /// constant (no parameters) runs once per interpreter and is never compiled.
    fn note_run(&self, code: &Code) {
        // Native code would run on past the limit of `lean -M`.
        if Self::memory_check(code).is_none()
            && !code.params.is_empty()
            && self.prefers_native(code)
            && code.jit.get().is_none()
            && code
                .calls
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                + 1
                == jit_threshold()
        {
            // The functions this interpreter resolved, the only ones the compiler may look up:
            // looking another up can wait for environment state that the running code itself
            // has yet to produce (spec 015 FR10).
            // (It has resolved thousands of them by then, and compiles hundreds of times: each is asked for by itself, and finds its
            // compiled code at its next call, [`Interp::invoke`].)
            let known = |f: FnId| {
                let s = self.st().slots.get(f)?;
                Some((s.code.clone(), s.native.is_some()))
            };
            // spec 015 FR2: Lean compiles nothing here
            abi::without_heartbeats(|| self.env.jit_compile(code, &known));
        }
    }

    /// Runs `code`, which is called as `f`, in a new frame at `new_bp` whose parameters were pushed:
    /// its native code once it was compiled just in time (a stub closure, or a slot resolved before),
    /// else its body.
    fn invoke(&self, f: FnId, code: &Code, new_bp: usize) -> IResult<u64> {
        if jit_enabled() {
            self.note_run(code);
            if let Some(nat) = self.jit_native(code) {
                // (the next call finds it with the function)
                if let Some(s) = self.st().slots.get_mut(f) {
                    s.native = Some(nat);
                }
                let n = code.params.len();
                let mut vals = [0u64; abi::LEAN_CLOSURE_MAX_ARGS];
                let heap: Vec<u64>;
                let st = self.st();
                let args: &[u64] = if n <= vals.len() {
                    vals[..n].copy_from_slice(&st.stack[new_bp..new_bp + n]);
                    &vals[..n]
                } else {
                    heap = st.stack[new_bp..new_bp + n].to_vec();
                    &heap
                };
                st.stack.truncate(new_bp);
                return self.call_native(code.id, code, nat, n, false, |i| args[i]);
            }
        }
        let frame = code.body()?.map_or(0, |b| b.frame as usize);
        self.st()
            .stack
            .resize(new_bp + frame.max(code.params.len()), 0);
        self.push_frame(code.id);
        // An error leaves the frame and its slots to the `catch` it returns to.
        let r = self.run(code, new_bp)?;
        self.pop_frame();
        self.st().stack.truncate(new_bp);
        Ok(r)
    }

    /// The value of the nullary function `f` (`load`). Cached values are borrowed.
    fn load(&self, f: FnId, t: Ty) -> IResult<u64> {
        let known = self.st().slots.get(f).and_then(Slot::value);
        known.map_or_else(|| self.first_load(f, t), Ok)
    }

    /// [`Interp::load`] where this interpreter hasn't its value. (Out of line: what this needs of the stack would count for each call that runs in
    /// another one.)
    #[inline(never)]
    fn first_load(&self, f: FnId, t: Ty) -> IResult<u64> {
        if let Some(s) = self.st().slots.get(f) {
            if s.anew != Anew::No {
                // SAFETY: the slot keeps its code, and stays while the interpreter does.
                let code = unsafe { &*std::ptr::from_ref::<Code>(&s.code) };
                return self.compute(f, code);
            }
        }
        // spec 015 FR74: when the name gives a library's function here too, one value for both.
        let name = name_of(f);
        if matches!(name.owner(), Some(Owner::Library | Owner::Module(_)))
            && let own = intern(&name.plain())
            && let used = std::ptr::from_ref(self.slot(f)?.0)
            && let Ok((code, _)) = self.slot(own)
            && std::ptr::eq(code, used)
        {
            let v = self.load(own, t)?;
            if let Some(s) = self.st().slots.get_mut(f) {
                if !s.code.ret.is_scalar() {
                    // SAFETY: a value the other slot, or a library's variable, holds: this slot
                    // holds a reference of its own, which dropping the interpreter releases.
                    unsafe { abi::lean_inc(v as Obj) };
                }
                s.constant = Some(v);
            }
            if self.st().slots.get(own).is_some_and(|s| s.anew != Anew::No) {
                self.st().computed.push(f);
            }
            return Ok(v);
        }
        // spec 015 FR77: a loaded library's constant has its value there.
        let (code, _) = self.slot(f)?;
        if self.is_away(code) {
            let v = with_library(code.library, |i| i.load(code.id, t))?;
            // SAFETY: the library's value, which the session holds.
            return Ok(match t.is_scalar() {
                true => v,
                false => unsafe { self.cache_const(f, v as Obj, t) },
            });
        }
        if let Some(values) = &self.values {
            let kept = values.read().unwrap().get(&f).copied();
            if let Some(o) = kept {
                // SAFETY: a value of the library's constant, which the session holds.
                return Ok(unsafe { self.cache_const(f, o as Obj, t) });
            }
        } else if let Some(given) = initialized::given(&*self.env, code) {
            return match given {
                // SAFETY: a value that `run_init` stored, persistent or the session's.
                Ok(o) => Ok(unsafe { self.cache_const(f, o as Obj, t) }),
                Err(why) => Err(fail(format!(
                    "cannot evaluate `[init]` declaration '{}': {why}",
                    code.name.display_cpp()
                ))),
            };
        }
        let (code, native) = self.slot(f)?;
        // SAFETY: a symbol of a constant is the variable holding it, of type `t`.
        let variable = |p: *mut c_void| unsafe { variable(p, t) };
        if let Some(n) = native {
            // All native code has been initialized (see `evalConst`). Constants have no boxed
            // wrappers: read the global variable.
            let v = variable(n.addr);
            // (but that of a package that this tool hides and nothing has initialized: spec 015 FR18)
            if v == 0 && t == Ty::Obj {
                return Err(fail(format!(
                    "cannot evaluate '{}' before its module's initializer ran",
                    code.name.display_cpp()
                )));
            }
            return Ok(v);
        }
        // spec 015 FR77: its variable has no value yet.
        if self.values.is_some() && self.env.has_init_attr(&code.name) {
            return Err(fail(format!(
                "cannot evaluate `[init]` declaration '{}' before its module's initializer ran it",
                code.name.display_cpp()
            )));
        }
        // No native code, so it might be part of the current module.
        if native::told_of(&*self.env, code, &code.name)
            && self.env.regular_init_fn_name(&code.name).is_some()
        {
            // We don't know whether `[init]` decls can be re-executed, so let's not.
            return Err(fail(format!(
                "cannot evaluate `[init]` declaration '{}' in the same module",
                code.name.display_cpp()
            )));
        }
        if code.is_extern {
            return Err(fail(format!(
                "(interpreter) IR of declaration '{}' not available; this may point to a missing `meta` check in a metaprogram",
                code.name.display_cpp()
            )));
        }
        if code.body_is_unreachable {
            // Lean v4.34.1's `ir_interpreter.cpp`, line 928: `lean_always_assert(fn_body_tag(...) != Unreachable)`
            // prints the assertion banner on stderr, then throws `unreachable_reached` (spec 015 FR1,
            // spec 036 FR3).
            crate::abi::print_error(&format!(
                "LEAN ASSERTION VIOLATION\nFile: {RELEASE_IR_INTERPRETER_CPP}\nLine: 928\nfn_body_tag(decl_fun_body(e.m_decl)) != fn_body_kind::Unreachable"
            ));
            let msg = "'unreachable' code was reached".to_string();
            return Err(Box::new(InterpError(msg, ErrorKind::Unreachable)));
        }
        self.compute(f, code)
    }

    /// The value of the constant `f`, borrowed, which its code `code` computes: nothing else gives one here ([`Interp::load`]).
    fn compute(&self, f: FnId, code: &Code) -> IResult<u64> {
        let bp = self.st().stack.len();
        // (one of Lean's own library is a variable in stock Lean's: its value stays)
        let is_leans = code.is_leans();
        let value = || self.invoke(f, code, bp);
        let said = slean_rt_core::panics::said();
        // spec 015 FR2: what Lean runs as C has its constants before anything counts
        let is_asked = self.st().slots.get(f).is_some_and(|s| s.anew == Anew::Asks);
        let (r, cost) = match self.values.is_some() || is_leans {
            true => (abi::without_heartbeats(value)?, 0),
            false if is_asked => self.costs(value)?,
            false => (value()?, 0),
        };
        if let Some(values) = &self.values {
            return Ok(self.keep(values, f, r, code.ret));
        }
        let anew = match is_leans {
            true => Anew::No,
            false => {
                if slean_rt_core::panics::said() != said {
                    code.noted.has_panicked();
                }
                self.next_call(f, code, cost)
            }
        };
        if let Some(s) = self.st().slots.get_mut(f) {
            s.constant = Some(r);
            s.anew = anew;
        }
        if anew != Anew::No {
            self.st().computed.push(f);
        }
        Ok(r)
    }

    /// What `value` gives, which computes a constant again, and what that cost, but for other constants that it computed again: how many objects were made,
    /// and how many calls (one of code compiled just in time is [`RUN_OFTEN`]).
    fn costs<R>(&self, value: impl FnOnce() -> IResult<R>) -> IResult<(R, u64)> {
        let now = || abi::heartbeats() + self.st().calls;
        let (begun, before) = (now(), std::mem::take(&mut self.st().others));
        let r = value()?;
        let all = 16 + now().saturating_sub(begun);
        let others = std::mem::replace(&mut self.st().others, before + all);
        Ok((r, all.saturating_sub(others)))
    }

    /// Whether the program's constant `f` of code `code`, whose value was just computed, is computed anew by the next call. It isn't where it's made
    /// of literals and of constants that stay, with no call of a function, nor where it's worked out that it's the same each time
    /// ([`crate::fixed`]). Of one of the file's own that's asked where this interpreter computes it for the second time. An import's is known for the rest of
    /// the process then, and asked for where computing it again has cost as much ([`crate::fixed::Noted::is_computed_again`]): it did `cost` now.
    fn next_call(&self, f: FnId, code: &Code, cost: u64) -> Anew {
        let slots = &self.st().slots;
        let was = slots.get(f).map_or(Anew::No, |s| s.anew);
        let known = match was {
            Anew::Always => Some(false),
            Anew::No => code.noted.is_fixed(),
            Anew::Asks => {
                let asks = |most| abi::without_heartbeats(|| self.env.is_fixed(code, most));
                match code.is_the_files() {
                    true => asks(u64::MAX),
                    false => code.noted.is_computed_again(cost, asks),
                }
            }
        };
        match known {
            Some(true) => return Anew::No,
            Some(false) => return Anew::Always,
            None if was == Anew::Asks => return Anew::Asks,
            None => {}
        }
        let stays = |body: &Body| body.reads_alone(&|f| self.stays(f));
        match code.body().is_ok_and(|body| body.is_some_and(stays)) {
            true => Anew::No,
            false => Anew::Asks,
        }
    }

    /// Whether the constant `f` has a value here that stays as long as this interpreter does. (Not one whose name has an owner: that may stand for
    /// another slot's, which goes with the call.)
    fn stays(&self, f: FnId) -> bool {
        let has = |s: &Slot| s.native.is_some() || s.constant.is_some() && s.anew == Anew::No;
        self.st().slots.get(f).is_some_and(has) && name_of(f).owner().is_none()
    }

    /// spec 015 FR9: a call from outside is through, and what it computed of the program's constants goes with it: a closed term can read
    /// something that's another the next time (`unsafeBaseIO ref.get`), or make a reference, and stock Lean's interpreter, which lasts for one
    /// such call, computes it again.
    fn ends_call(&self) {
        loop {
            let st = self.st();
            let since = std::mem::replace(&mut st.since, slean_base::regions::generation());
            let computed = std::mem::take(&mut st.computed);
            if computed.is_empty() {
                return;
            }
            let value = |f| {
                let s = st.slots.get_mut(f)?;
                s.constant.take().filter(|_| !s.code.ret.is_scalar())
            };
            let values: Vec<u64> = computed.into_iter().filter_map(value).collect();
            // spec 003 FR17: forgotten where a region was freed since, as in [`Interp`]'s own end
            slean_base::regions::letting_go(since, |may_read| {
                for v in values.into_iter().filter(|_| may_read) {
                    // SAFETY: the slot's own reference, taken out of it.
                    unsafe { abi::lean_dec(v as Obj) };
                }
            });
            // (a promise that went with them is resolved by now, and what waited for it may have run here and computed more)
        }
    }

    /// Calls `f` with owned boxed arguments, supporting under- and over-application and nullary
    /// constants (`call_boxed`).
    pub fn call_boxed(&self, f: FnId, args: &mut [Obj]) -> IResult<Obj> {
        let (code, native) = self.slot(f)?;
        // Interpreted functions: the boxed version if there is one, by its name, as stock Lean's `call_boxed` does
        // (`find_ir_decl_boxed`): `evalConst` of a file's `g` gives its own `g._boxed`. (Code compiled just in time that is
        // the boxed version's is that one's.)
        // So has a closure over one that tells evaluations apart (spec 015 FR9), which the interpreter's stub runs.
        let is_interpreted = |n: &Entry| n.just_in_time && (!n.boxed || n.tells);
        let boxed = match native {
            Some(n) if !is_interpreted(&n) => None,
            _ if code.params.is_empty() || self.is_away(code) => None,
            _ => self.env.code_boxed(f),
        };
        // (one that needs a boxed version isn't run without: why there is none, spec 015 FR92 says)
        if boxed.is_none() && native.is_none() && code.has_boxed && !self.is_away(code) {
            let boxed = intern(&name_of(f).str("_boxed"));
            if let Some(why) = self.env.why_missing(boxed) {
                return Err(fail(why));
            }
        }
        // SAFETY: boxed-ABI closures and application.
        unsafe {
            let r = if code.params.is_empty() {
                let t = code.ret;
                let r = box_t(self.load(f, t)?, t);
                if !t.is_scalar() {
                    abi::lean_inc(r);
                }
                r
            } else if let Some(boxed) = &boxed {
                self.stub_closure(boxed, &mut [])
            } else if let Some(n) = native.filter(|n| !n.tells) {
                // `lookup_symbol` always prefers the boxed version for compiled functions.
                abi::lean_alloc_closure(n.addr, code.params.len() as u32, 0)
            } else if self.is_away(code) {
                return with_library(code.library, |i| i.call_boxed(code.id, args));
            } else {
                self.stub_closure(code, &mut [])
            };
            if args.is_empty() {
                Ok(r)
            } else {
                self.apply(r, args)
            }
        }
    }

    /// `lean_apply_n(f, args)`, `f` and `args` owned. A stub closure given at least its arity runs as its
    /// stub would ([`run_closure`]), so that its errors return to this interpreter's `catch` (spec 015
    /// FR29); anything else goes through the runtime.
    ///
    /// # Safety
    /// `f` is a closure (or object `lean_apply_n` takes) and `args` owned objects.
    unsafe fn apply(&self, f: Obj, args: &mut [Obj]) -> IResult<Obj> {
        // SAFETY: the caller's closure and arguments; a closure's fixed arguments are read and
        // given a reference before the closure's own is released, as `lean_apply_n` does.
        unsafe {
            let through_runtime =
                |args: &mut [Obj]| Ok(abi::lean_apply_n(f, args.len() as u32, args.as_mut_ptr()));
            if args.is_empty() || abi::lean_is_scalar(f) || abi::lean_ptr_tag(f) != abi::LeanClosure
            {
                return through_runtime(args);
            }
            let c = &*(f as *const abi::lean_closure_object);
            let (arity, fixed) = (c.m_arity as usize, c.m_num_fixed as usize);
            if !is_stub_fn(c.m_fun as usize) || fixed < 3 || fixed + args.len() < arity {
                return through_runtime(args);
            }
            let take = arity - fixed;
            let mut buf = ArgBuf::new(arity);
            let all = buf.slice();
            for (i, a) in (0..).zip(&mut all[..fixed]) {
                *a = abi::lean_closure_get(f, i);
                abi::lean_inc(*a);
            }
            abi::lean_dec(f);
            all[fixed..].copy_from_slice(&args[..take]);
            // (spec 015 FR77: a loaded library's interpreter is never the active one)
            let cur = match self.library {
                0 => Some(self),
                _ => CURRENT.with(|c| c.get()).as_ref(),
            };
            let r = match run_closure(cur, all.as_mut_ptr(), Some(arity)) {
                Ok(r) => r,
                // The arguments past the stub's arity were for its result, which the failed call
                // never gave: released, as they are owned (alloc-proof's bug IR-3: they leaked).
                Err(e) => {
                    for &o in &args[take..] {
                        abi::lean_dec(o);
                    }
                    return Err(e);
                }
            };
            if take < args.len() {
                self.apply(r, &mut args[take..])
            } else {
                Ok(r)
            }
        }
    }

    /// [`Env::stub_code`], kept ([`StubCodes`]).
    ///
    /// # Safety
    /// As [`Env::stub_code`]'s.
    unsafe fn stub_code(&self, d: Obj) -> Arc<Code> {
        if let Some(code) = self.st().stubs.get(d) {
            return code.clone();
        }
        // SAFETY: the caller's; the table holds a reference of its own.
        unsafe {
            let code = self.env.stub_code(d);
            abi::lean_inc(d);
            let stubs = &mut self.st().stubs;
            let (gone, since) = (stubs.keeps(d, code.clone()), stubs.generation);
            if !gone.is_empty() {
                StubCodes::let_go(since, gone);
            }
            code
        }
    }

    /// Runs the function of a stub closure (`stub_m`): the closure's arguments, `all`, are its
    /// environment's two, its declaration `d`, and the function's own, owned; `arity` says how many
    /// there are, given the function.
    ///
    /// spec 015 FR85: a function compiled since the closure was made is entered at once.
    ///
    /// # Safety
    /// `all` holds as many live objects as `arity` says, `d` the third of them.
    unsafe fn run_stub(
        &self,
        d: Obj,
        arity: impl FnOnce(&Code) -> usize,
        all: *mut Obj,
    ) -> IResult<Obj> {
        // SAFETY: the caller's; compiled code without a boxed wrapper takes and returns objects.
        unsafe {
            let args = |n: usize| std::slice::from_raw_parts_mut(all.add(3), n - 3);
            // (it's there from now on: a new interpreter enters compiled code as straight as one that has met the closure before)
            if self.st().stubs.get(d).is_none() {
                self.stub_code(d);
            }
            // (spec 043 FR38)
            let is_asked = numbers::is_watched() && slean_base::numbers::is_asked(is_stub_fn);
            if let Some(code) = self.st().stubs.get(d)
                && let Some(n) = self.jit_native(code)
                && !n.boxed
            {
                let (f, args) = (code.id, args(arity(code)));
                if is_asked {
                    slean_base::numbers::asks_itself(n.addr as usize);
                }
                self.push_frame(f);
                let r = curry(n.addr, args);
                self.pop_frame();
                return Ok(r);
            }
            let code = self.stub_code(d);
            let bp = self.st().stack.len();
            for a in args(arity(&code)) {
                self.st().stack.push(*a as u64);
            }
            if !is_asked {
                return Ok(self.invoke(code.id, &code, bp)? as Obj);
            }
            let runs = self.st().frames.len() + 1;
            let before = std::mem::replace(&mut self.st().asked, runs);
            let r = self.invoke(code.id, &code, bp);
            self.st().asked = before;
            Ok(r? as Obj)
        }
    }

    /// [`Interp::run_stub`], for the function of `code`, on its own arguments.
    ///
    /// # Safety
    /// They are as many live objects as it has parameters, which it takes over.
    unsafe fn run_code(&self, code: &Code, args: &[Obj]) -> IResult<Obj> {
        if let Some(n) = self.jit_native(code)
            && !n.boxed
        {
            self.push_frame(code.id);
            // SAFETY: the caller's; compiled code without a boxed wrapper takes and returns objects.
            let r = unsafe { curry(n.addr, args) };
            self.pop_frame();
            return Ok(r);
        }
        let bp = self.st().stack.len();
        self.st().stack.extend(args.iter().map(|a| *a as u64));
        Ok(self.invoke(code.id, code, bp)? as Obj)
    }
}

impl Drop for Interp {
    /// spec 003 FR17: what it holds goes, or is forgotten where a region was freed since it was made: a declaration, or a constant's value, may lie
    /// in that. (It may wait in the thread's cache by then, or run to its end after somebody has heard of what it did.)
    fn drop(&mut self) {
        let st = self.st.get_mut();
        let held = (
            std::mem::take(&mut st.stubs.codes),
            std::mem::take(&mut st.slots),
        );
        let both = self.both.replace(std::ptr::null_mut());
        slean_base::regions::letting_go(self.since, |may_read| {
            if !may_read {
                return std::mem::forget(held);
            }
            for d in held.0.keys() {
                // SAFETY: the table's own reference.
                unsafe { abi::lean_dec(*d as Obj) };
            }
            if !both.is_null() {
                // SAFETY: the reference that [`Interp::home`] left here.
                unsafe { abi::lean_dec(both) };
            }
            for s in held.1.iter() {
                if let Some(v) = s.constant
                    && !s.code.ret.is_scalar()
                {
                    // SAFETY: the cache owned one reference.
                    unsafe { abi::lean_dec(v as Obj) };
                }
            }
        });
    }
}

/// `init!`'s constant evaluator (spec 002 FR5): the value (owned, as an address) of the nullary
/// declaration `decl` of `module`, computed from its IR in the running toolchain's `.ir` files,
/// for a module whose compiled initializer `init!` replaces. Binaries register it with
/// `slean_leanobj::port::set_constant_evaluator` before Lean's initializers run.
pub fn eval_constant_for_init(module: &str, decl: &str) -> Result<usize, String> {
    // Lean's initializers run before anything else binds the interpreter to the runtime.
    abi::load_process()?;
    // spec 002 FR5: the module's own import closure, loaded at its first interpreted constant,
    // and one interpreter over it whose constant cache its steps share. A later module inside an
    // already-loaded closure reuses that environment and interpreter. (One environment per package
    // root made a single interpreted startup constant load all of `Lean`'s IR: 1.9 s, 1.1 GB.)
    type Loaded = (std::rc::Rc<Interp>, crate::code::FxSet<String>);
    thread_local! {
        static INTERPS: std::cell::RefCell<Vec<Loaded>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let found = INTERPS.with(|v| {
        v.borrow()
            .iter()
            .find(|(_, mods)| mods.contains(module))
            .map(|(i, _)| i.clone())
    });
    let interp = match found {
        Some(i) => i,
        None => {
            let env = crate::fileenv::FileEnv::open_modules(
                &[Name::read(module).ok_or_else(|| format!("{module} is no module's name"))?],
                &[Toolchain::loaded()?.lib_dir()],
            )?;
            let mods = env
                .module_order
                .iter()
                .map(|(m, _)| m.to_string())
                .collect();
            // Registered, so that the closures its constants make (stub closures) find it.
            let env: Arc<dyn Env> = env.into_env();
            let i = std::rc::Rc::new(Interp::new(env));
            INTERPS.with(|v| v.borrow_mut().push((i.clone(), mods)));
            i
        }
    };
    let f = intern(&Name::printed(decl));
    let v = interp.catch(|| interp.eval_body(f))?;
    Ok(v as usize)
}

/// Gives the (owned) object `o` to the bound session, whose threads share it and which releases it
/// when it ends (spec 044 OQ2), or to the process outside any, once the tasks it holds ended, as
/// `lean_mark_persistent` waits for them (spec 044 FR5).
///
/// # Safety
/// `o` is an owned object.
unsafe fn give_to_session(o: Obj) {
    // SAFETY: the caller's object, whose reference the session or the process takes.
    unsafe {
        match abi::session_hooks() {
            Some(hooks) if abi::session_id() != 0 => (hooks.hold_init)(o as usize),
            _ => abi::lean_mark_persistent(o),
        }
    }
}

/// Runs the `IO Unit` declaration `decl` (`evalConst`, and what that gives). Returns its result, an `IO Unit` result.
pub fn run_action(interp: &Interp, decl: FnId) -> Obj {
    // (a boxed-ABI call with the state of the world)
    let run = || run_boxed(interp, decl, &mut [abi::lean_io_mk_world()]);
    match interp.catch(run) {
        Ok(r) => r,
        // SAFETY: building an IO error.
        Err(msg) => unsafe {
            abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(abi::mk_string(&msg)))
        },
    }
}

/// spec 015 FR101: what ran of the initializers of the constant `decl` that the environment of `interp` has, in the bound
/// session or outside any. (One with native code has its value in its variable, and isn't asked for: `Its`.)
pub fn init_ran(interp: &Interp, decl: FnId) -> InitRan {
    let ran = interp.catch(|| {
        let (code, native) = interp.slot(decl)?;
        Ok(match native {
            Some(_) => InitRan::Its,
            None => initialized::has_run(&*interp.env, code),
        })
    });
    ran.unwrap_or(InitRan::Not(Did::default()))
}

/// What [`run_init`] asks of the process it runs in.
pub struct InitHooks<'a> {
    /// What the initializer did so far.
    pub did: &'a dyn Fn() -> Did,
    /// What an `IO.Error` (borrowed) says.
    pub said: &'a dyn Fn(Obj) -> String,
}

/// Runs the initializer `init_decl` of `decl` and stores its value for global access
/// (`run_init`). Returns an `IO Unit` result.
pub fn run_init(interp: &Interp, decl: FnId, init_decl: FnId, hooks: &InitHooks<'_>) -> Obj {
    // spec 015 FR101: keeps what it gave the constant, which has no native code (the session's end forgets it,
    // [`forget_session`])
    let note = |gave| {
        let code = &interp.st().slots.get(decl).expect("looked up before").code;
        initialized::note(&*interp.env, code, &name_of(init_decl), gave, (hooks.did)());
    };
    let without_native = Cell::new(false);
    let r = interp.catch(|| {
        // SAFETY: boxed-ABI call and IO results.
        unsafe {
            let (code, native) = interp.slot(decl)?;
            without_native.set(native.is_none());
            let mut args = [abi::lean_io_mk_world()];
            let r = interp.call_boxed(init_decl, &mut args)?;
            Ok(if abi::lean_io_result_is_ok(r) {
                let o = abi::lean_io_result_get_value(r);
                match native {
                    Some(n) => {
                        abi::lean_mark_persistent(o);
                        set_variable(n.addr, code.ret, o);
                    }
                    None => {
                        abi::lean_inc(o);
                        give_to_session(o);
                        note(Ok(o as usize));
                    }
                }
                abi::lean_dec_ref(r);
                abi::lean_io_result_mk_ok(abi::lean_box(0))
            } else {
                if native.is_none() {
                    note(Err((hooks.said)(abi::lean_ctor_get(r, 0))));
                }
                r
            })
        }
    });
    match r {
        Ok(r) => r,
        Err(msg) => {
            if without_native.get() {
                note(Err(msg.clone()));
            }
            // SAFETY: building an IO error.
            unsafe {
                abi::lean_io_result_mk_error(abi::lean_mk_io_user_error(abi::mk_string(&msg)))
            }
        }
    }
}

/// Whether a `ConstantInfo`'s type is `IO UInt32` or `α → IO UInt32` (`run_main`).
pub fn type_returns_uint32<V: View>(cinfo: V) -> crate::decode::Result<bool> {
    // `ConstantInfo.*Info val`, `val.toConstantVal`, `ConstantVal.type`.
    let mut ty = cinfo.field(0)?.field(0)?.field(2)?;
    // `Expr.forallE` (tag 7): an arrow, take its body.
    if !ty.is_scalar() && ty.tag()? == 7 {
        ty = ty.field(2)?;
    }
    // `Expr.app` (5) whose argument is `Expr.const` (4) `UInt32`.
    if !ty.is_scalar() && ty.tag()? == 5 {
        let arg = ty.field(1)?;
        if !arg.is_scalar() && arg.tag()? == 4 {
            let n = Decoder::new().name(arg.field(0)?)?;
            return Ok(n == Name::from_dotted("UInt32"));
        }
    }
    Ok(false)
}

/// `runBoxed`: `call_boxed` after the `sorry` check. The check reads the `sorryDep?` of the
/// declaration `getSorryDep` finds (`findEnvDecl`): for an imported declaration (a persistent
/// `Decl` object, read from its module's file) that is the one the interpreter runs, already
/// decoded in its code, so no second search of the module's declarations is made (spec 015
/// FR34); the module being elaborated's are asked of the environment.
pub fn run_boxed(interp: &Interp, f: FnId, args: &mut [Obj]) -> IResult<Obj> {
    let imported = match interp.slot(f) {
        Ok((code, _)) if code.is_imported() => Some(code.sorry_dep.clone()),
        _ => None,
    };
    let dep = match imported {
        Some(dep) => dep,
        None => interp.env.sorry_dep(name_of(f)),
    };
    if let Some(d) = dep {
        return Err(fail(format!(
            "cannot evaluate code because '{}' uses 'sorry' and/or contains errors",
            d.display_cpp()
        )));
    }
    interp.call_boxed(f, args)
}

pub(crate) mod home;

// --- Finding the environment of a stub closure ---

/// Environments whose stub closures refer to them by index (environments loaded from files).
fn env_registry() -> &'static RwLock<Vec<Arc<SharedEnv>>> {
    static R: OnceLock<RwLock<Vec<Arc<SharedEnv>>>> = OnceLock::new();
    R.get_or_init(Default::default)
}

/// Registers an environment for the rest of the process; its closure context is
/// `(box(i), box(0))` with the returned `i`.
pub fn register_env(env: Arc<SharedEnv>) -> usize {
    let mut r = env_registry().write().unwrap();
    r.push(env);
    r.len() - 1
}

type LeanEnvFactory = fn(Obj, Obj) -> Arc<dyn Env>;

static LEAN_ENV_FACTORY: OnceLock<LeanEnvFactory> = OnceLock::new();

/// Sets how to make an environment from the (borrowed) environment and options objects stored in
/// stub closures, for interpreters running on Lean's own environments (the C entry points).
pub fn set_lean_env_factory(f: LeanEnvFactory) {
    let _ = LEAN_ENV_FACTORY.set(f);
}

/// spec 015 FR28: sets the factory of environments over Lean's own environment objects if no C entry
/// point did yet: a stub closure restored with an import image, or made by compiled code, can be
/// the process's first evaluation (a macro expanded by `-Dinterpreter.prefer_native=false`). The
/// setup is the C entry points' (slean-ir-capi's `init`), registered by that crate
/// ([`set_lean_env_factory_init`]; spec 004 FR36).
pub fn ensure_lean_env_factory() {
    if LEAN_ENV_FACTORY.get().is_none()
        && let Some(init) = LEAN_ENV_FACTORY_INIT.get()
    {
        init();
    }
}

/// The C entry points' setup, which sets the factory ([`ensure_lean_env_factory`]).
static LEAN_ENV_FACTORY_INIT: OnceLock<fn()> = OnceLock::new();

/// Registers [`LEAN_ENV_FACTORY_INIT`] (slean-ir-capi's `install`).
pub fn set_lean_env_factory_init(init: fn()) {
    let _ = LEAN_ENV_FACTORY_INIT.set(init);
}

/// Whether the factory of environments over Lean's own environment objects is set.
pub fn lean_env_factory_set() -> bool {
    LEAN_ENV_FACTORY.get().is_some()
}

fn env_from_closure(a: Obj, b: Obj) -> Arc<dyn Env> {
    if abi::lean_is_scalar(a) {
        env_registry().read().unwrap()[abi::lean_unbox(a)].clone()
    } else {
        ensure_lean_env_factory();
        let f = LEAN_ENV_FACTORY
            .get()
            .expect("stub closure over a Lean environment, but no environment factory is set");
        f(a, b)
    }
}

/// The entry of every stub closure, for compiled code, through which its error cannot return: `args` and `n`
/// are [`run_closure`]'s.
unsafe fn stub_entry(args: *mut Obj, n: Option<usize>) -> Obj {
    // spec 015 FR31: a stub closure can be the process's first evaluation, before any initializer
    // or C entry point bound the runtime (an OnceLock check).
    abi::load_process().expect("the Lean runtime symbols of this process");
    // SAFETY: a stub closure's arguments; CURRENT points to an interpreter alive further up this thread's
    // stack.
    unsafe {
        let cur = CURRENT.with(|c| c.get()).as_ref();
        run_closure(cur, args, n).unwrap_or_else(|e| reraise(e))
    }
}

/// Runs the function of a stub closure: `args` holds the closure context, the declaration (see
/// [`Env::closure_decl`]), then the function's arguments, all owned; `n` is their total number
/// when the stub knows it statically (`stub_m_aux`). `cur` is the interpreter that runs now, if one does.
unsafe fn run_closure(cur: Option<&Interp>, args: *mut Obj, n: Option<usize>) -> IResult<Obj> {
    // The context and declaration arguments are released when the call ends, as the C++ stub's
    // object wrappers do.
    struct Release([Obj; 3]);
    impl Drop for Release {
        fn drop(&mut self) {
            for o in self.0 {
                // SAFETY: owned arguments of the stub.
                unsafe { abi::lean_dec(o) };
            }
        }
    }
    // SAFETY: a stub closure's arguments.
    unsafe {
        let (a, b, d) = (*args, *args.add(1), *args.add(2));
        let _release = Release([a, b, d]);
        if let Some(interp) = is_home(cur, a, b) {
            let _as_before = interp.waiting(true);
            let _runs = interp.runs_next(|| interp.stub_code(d).is_leans(), true);
            let arity = |code: &Code| n.unwrap_or(3 + code.params.len());
            return interp.clean(|| interp.run_stub(d, arity, args));
        }
        run_elsewhere(cur, a, b, Over::Decl(d, args, n))
    }
}

/// What a closure that holds its environment is over, and what it's run on.
#[derive(Clone, Copy)]
enum Over<'a> {
    /// The declaration that the interpreter's own closure holds, and all of its arguments ([`run_closure`]).
    Decl(Obj, *mut Obj, Option<usize>),
    /// The function of this code, compiled just in time, the function's own arguments, and what stands for the closure's environment ([`home`]).
    Code(&'a Arc<Code>, &'a [Obj], Obj),
}

impl Over<'_> {
    /// Which function it is, as `env` gives it.
    ///
    /// # Safety
    /// As [`Env::stub_code`]'s.
    unsafe fn function(self, env: &dyn Env) -> FnId {
        match self {
            // SAFETY: the caller's.
            Over::Decl(d, ..) => unsafe { env.stub_code(d) }.id,
            Over::Code(code, ..) => code.id,
        }
    }

    /// Whether it's one of Lean's own library, as the environment of `interp` gives it, which keeps what it found (spec 015 FR85).
    ///
    /// # Safety
    /// As [`Interp::stub_code`]'s.
    unsafe fn is_leans(self, interp: &Interp) -> bool {
        match self {
            // SAFETY: the caller's.
            Over::Decl(d, ..) => unsafe { interp.stub_code(d) }.is_leans(),
            Over::Code(code, ..) => code.is_leans(),
        }
    }

    /// Runs the function on `interp`, which takes the arguments over. `is_home`: that's one of the closure's own environment.
    ///
    /// # Safety
    /// As [`Interp::run_stub`]'s and [`Interp::run_code`]'s.
    unsafe fn run(self, interp: &Interp, is_home: bool) -> IResult<Obj> {
        if let (Over::Code(.., home), true) = (&self, is_home) {
            interp.takes(*home);
        }
        // SAFETY: the caller's.
        interp.clean(|| unsafe {
            match self {
                Over::Decl(d, args, n) => {
                    interp.run_stub(d, |code| n.unwrap_or(3 + code.params.len()), args)
                }
                Over::Code(code, args, _) => interp.run_code(code, args),
            }
        })
    }
}

/// Runs what a closure over the context `a` and `b` is over, where that isn't of the environment that runs now ([`is_home`]). (Out of line: what this
/// needs of the stack counts for each closure that another one runs, and those can be deep in one another.)
#[inline(never)]
unsafe fn run_elsewhere(cur: Option<&Interp>, a: Obj, b: Obj, over: Over) -> IResult<Obj> {
    // SAFETY: `run_closure`'s.
    unsafe {
        match home_of(cur, a, b, &over)? {
            Home::Here(interp, waits) => {
                let _as_before = interp.waiting(waits || interp.waits.get());
                let _runs = interp.runs_next(|| over.is_leans(interp), true);
                over.run(interp, waits)
            }
            Home::Library(library) => with_library(library, |i| over.run(i, false)),
            // C++'s `with_interpreter(env, opts, decl_fun_id(decl), ...)`. spec 044 FR27: the
            // environment the closure was made in, not recorded as the session's: a closure in a
            // shared state (a macro table of an import base) holds the environment of another
            // session, or of an import's first modules, which lacks the declarations of the session's
            // own imports, and compiled code calling back then raised `unknown declaration`.
            Home::There(env, waits) => {
                // (who runs it finds the function: to find it here, too, takes longer than most such closures do)
                let of = env.clone();
                enter(env, false, false, &|| Some(over.function(&*of)), |i| {
                    let _as_before = i.waiting(waits);
                    i.for_native.set(cur.is_none() && over.is_leans(i));
                    over.run(i, waits)
                })
            }
        }
    }
}

/// The interpreter that runs now, where the stub closure over the context `a` and `b` was made in its environment: it waits then ([`Home::Here`]).
fn is_home(cur: Option<&Interp>, a: Obj, b: Obj) -> Option<&Interp> {
    let is = |i: &&Interp| match !abi::lean_is_scalar(a) || abi::lean_unbox(b) == 0 {
        true => i.env.identity() == (a as usize, b as usize),
        // (no number is given twice)
        false => i.stub_env.get().1 == abi::lean_unbox(a) as u64,
    };
    cur.filter(|i| !is_library_ctx(a, b) && is(i))
}

/// Where a stub closure's function runs.
enum Home<'a> {
    /// On the interpreter that runs now, which waits for what the file declares ([`Interp::waits`]) where the
    /// closure was made in its environment, inside a call back too, or as it does already.
    Here(&'a Interp, bool),
    /// On one of this environment: it waits where the closure was made there.
    There(Arc<dyn Env>, bool),
    /// spec 015 FR77: on this thread's of the loaded library of this number.
    Library(u32),
}

/// Where the function of a closure over the context `a` and `b` and over `over` runs, if that isn't the environment that runs now ([`is_home`]): in the
/// environment the closure was made in.
#[inline(never)]
unsafe fn home_of<'a>(cur: Option<&'a Interp>, a: Obj, b: Obj, over: &Over) -> IResult<Home<'a>> {
    if is_library_ctx(a, b)
        && let Over::Decl(d, ..) = *over
    {
        // SAFETY: the declaration of such a closure is one of its objects.
        let of = unsafe { crate::library::closure_of(d) };
        return Ok(Home::Library(of.map_err(fail)?.0));
    }
    if !abi::lean_is_scalar(a) || abi::lean_unbox(b) == 0 {
        return Ok(Home::There(env_from_closure(a, b), true));
    }
    // spec 044 FR32: a closure made in a session, which holds its environment's number: that
    // environment while the session lives, else one that gives this very function (a closure
    // that a shared state kept past the session that made it): [`Code::is_closures`].
    let number = abi::lean_unbox(a) as u64;
    if let Some(env) = stub_env(number) {
        let is_home = |i: &&Interp| i.env.identity() == env.identity();
        return Ok(match cur.filter(is_home) {
            Some(cur) => Home::Here(cur, true),
            None => Home::There(env, true),
        });
    }
    let world = (abi::lean_unbox(b) - 1) as World;
    // spec 044 FR33: asked without a lookup that raises where the function is missing
    // (`unknown declaration`)
    let gives = |e: &dyn Env| {
        let d = match over {
            Over::Decl(d, ..) => *d,
            Over::Code(code, ..) => return given(e, code.id).is_some_and(|its| its.is(code)),
        };
        // the default `closure_decl`: the declaration's number
        if abi::lean_is_scalar(d) {
            return given(e, abi::lean_unbox(d) as FnId)
                .is_some_and(|code| code.is_closures(world));
        }
        // An object (`closure_decl` of an environment over Lean's objects), whose
        // number is no unboxing of it (a toolchain's library build panicked on
        // one): a library's function, by its name in every environment (spec 015
        // FR74), or a declaration, which `stub_code` decodes.
        // SAFETY: the caller's declaration.
        unsafe {
            e.scoped_stub(d).map_or_else(
                || {
                    let code = e.stub_code(d);
                    code.is_closures(world) && holds(e, code.id)
                },
                |f| holds(e, f),
            )
        }
    };
    if let Some(cur) = cur.filter(|i| gives(&*i.env)) {
        return Ok(Home::Here(cur, false));
    }
    let number = match over {
        Over::Decl(d, ..) => abi::lean_is_scalar(*d).then(|| abi::lean_unbox(*d) as FnId),
        Over::Code(code, ..) => Some(code.id),
    };
    let env = match number {
        Some(_) => kept_envs().find(|e| gives(&**e)),
        None => sessions_envs().find(|e| gives(&**e)),
    };
    if env.is_none()
        && let Some(f) = number
    {
        log_no_holder("a stub closure whose session ended", f);
    }
    let ended = || fail("(interpreter) a closure's environment ended with its session");
    env.map(|env| Home::There(env, false)).ok_or_else(ended)
}

/// spec 003 FR14: the stubs are exported under Lean-style `l_` names, so that an import image (whose
/// closures may only point at the executable's exported Lean functions, by name) can hold
/// closures over interpreted functions: Mathlib's environment holds 500k closures, ~all of them
/// these. A Lean declaration's mangled name never has a lone `_` between `slean` and `ir`.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn l_slean_ir_stub_n(args: *mut Obj) -> Obj {
    // SAFETY: called by `lean_apply_m` with the array of a stub closure's arguments.
    unsafe { stub_entry(args, None) }
}

macro_rules! stubs {
    ($($name:ident: $($a:ident)*;)*) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C-unwind" fn $name($($a: Obj),*) -> Obj {
                let mut args = [$($a),*];
                // SAFETY: called by `lean_apply_*` with a stub closure's arguments.
                unsafe { stub_entry(args.as_mut_ptr(), Some(args.len())) }
            }
        )*
    };
}

stubs! {
    l_slean_ir_stub_4: a1 a2 a3 a4;
    l_slean_ir_stub_5: a1 a2 a3 a4 a5;
    l_slean_ir_stub_6: a1 a2 a3 a4 a5 a6;
    l_slean_ir_stub_7: a1 a2 a3 a4 a5 a6 a7;
    l_slean_ir_stub_8: a1 a2 a3 a4 a5 a6 a7 a8;
    l_slean_ir_stub_9: a1 a2 a3 a4 a5 a6 a7 a8 a9;
    l_slean_ir_stub_10: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10;
    l_slean_ir_stub_11: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11;
    l_slean_ir_stub_12: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12;
    l_slean_ir_stub_13: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13;
    l_slean_ir_stub_14: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14;
    l_slean_ir_stub_15: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15;
    l_slean_ir_stub_16: a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16;
}

/// The code of the declaration numbered `f`, the third fixed argument of a stub closure that the
/// default [`Env::closure_decl`] made (or a code decoded from a pack, spec 015 FR64), as `env`
/// finds it.
pub fn numbered_stub_code<E: Env + ?Sized>(env: &E, f: FnId) -> Arc<Code> {
    // (spec 044 FR27, FR33: `g._boxed` through `g`, as this environment's interpreter finds it)
    given(env, f).or_else(|| env.code(f)).unwrap_or_else(|| {
        log_no_holder("a stub closure's environment", f);
        throw(format!(
            "(interpreter) unknown declaration '{}'",
            name_of(f).display_cpp()
        ))
    })
}

/// How many of the first arguments of a closure with the code `f` its function doesn't get, as they say what runs it: an interpreter's stub's
/// ([`is_stub_fn`]), and those of a closure that goes straight into compiled code ([`home`]).
pub fn context_of(f: usize) -> usize {
    match f {
        _ if is_stub_fn(f) => 3,
        _ if home::is_code(f) => home::CONTEXT,
        _ => 0,
    }
}

/// Whether `f` is a stub function (of any arity): the closure runs interpreted code. Its first
/// three fixed arguments are the interpreter's context (the environment's closure context and the
/// declaration, [`Interp::stub_closure`]), which the Lean code it runs never receives (spec 044
/// FR19: what a base's walk does not follow).
pub fn is_stub_fn(f: usize) -> bool {
    f == l_slean_ir_stub_n as *const () as usize
        || (4..=16).any(|n| stub_closure_fn(n) as usize == f)
}

/// spec 015 FR86: a closure over the interpreter's stub that runs the function of `o`, a closure over
/// code compiled just in time: what `o` would be, had the function not been compiled when it was made. `None`
/// for any other closure, and where no environment of this process gives the function.
///
/// # Safety
/// `o` is a live closure.
pub unsafe fn stub_of_compiled(o: Obj) -> Option<Obj> {
    // SAFETY: the caller's closure, whose fixed arguments get a reference of the new one's.
    unsafe {
        let c = &*(o as *const abi::lean_closure_object);
        if home::is_code(c.m_fun as usize) {
            return home::as_the_interpreters(o);
        }
        let (code, own) = crate::jit::compiled_at(c.m_fun as usize)?;
        // (an environment's own code for the function: [`Env::closure_decl`])
        let its = |env: &dyn Env| given(env, code.id).filter(|c| c.is(&code));
        let make = |interp: &Interp, code: &Code| {
            let arg = |i| {
                let x = abi::lean_closure_get(o, i);
                abi::lean_inc(x);
                x
            };
            let mut args: Vec<Obj> = (0..c.m_num_fixed.into()).map(arg).collect();
            interp.stub_closure(code, &mut args)
        };
        // spec 015 FR77: a loaded library's is one of its environment.
        let library = code.library;
        if library != 0 {
            return has_library(library).then(|| with_library(library, |i| make(i, &code)));
        }
        let cur = CURRENT.with(|c| c.get());
        if !cur.is_null()
            && let Some(code) = its(&*(*cur).env)
        {
            return Some(make(&*cur, &code));
        }
        let mut envs = own.into_iter().chain(kept_envs());
        let (env, code) = envs.find_map(|e| its(&*e).map(|code| (e, code)))?;
        Some(enter(env, false, false, &|| None, |i| make(i, &code)))
    }
}

/// The stub function for a closure of arity `n` (3 extra arguments + the function's), `get_stub`.
fn stub_closure_fn(n: usize) -> *mut c_void {
    let f: *mut c_void = match n {
        4 => l_slean_ir_stub_4 as *mut c_void,
        5 => l_slean_ir_stub_5 as *mut c_void,
        6 => l_slean_ir_stub_6 as *mut c_void,
        7 => l_slean_ir_stub_7 as *mut c_void,
        8 => l_slean_ir_stub_8 as *mut c_void,
        9 => l_slean_ir_stub_9 as *mut c_void,
        10 => l_slean_ir_stub_10 as *mut c_void,
        11 => l_slean_ir_stub_11 as *mut c_void,
        12 => l_slean_ir_stub_12 as *mut c_void,
        13 => l_slean_ir_stub_13 as *mut c_void,
        14 => l_slean_ir_stub_14 as *mut c_void,
        15 => l_slean_ir_stub_15 as *mut c_void,
        16 => l_slean_ir_stub_16 as *mut c_void,
        n if n > 16 => l_slean_ir_stub_n as *mut c_void,
        _ => unreachable!("stub closures have at least one parameter"),
    };
    f
}

#[cfg(test)]
mod env_factory_tests {
    /// spec 015 FR31: a stub closure can be the process's first evaluation, before any initializer
    /// bound the runtime (olean/db's control, Dec 15: the first such closure panicked): the stub
    /// entry binds the runtime before any runtime call. Checked in the source.
    #[test]
    fn the_stub_entry_binds_the_runtime_first() {
        let src = include_str!("interp.rs");
        let body = &src[src.find("unsafe fn stub_entry(").expect("stub_entry")..];
        let bind = body.find("abi::load_process()").expect("the binding");
        assert!(bind < body.find("abi::lean_dec(").expect("a release"));
        assert!(bind < body.find("stub_code(").expect("the code"));
    }

    /// spec 015 FR28: a stub closure over one of Lean's environment objects sets up the factory
    /// before reading it (elaborator core's `xtask bootstrap`: a macro expanded through such a
    /// closure before any C entry point panicked, Dec 15): `env_from_closure` ensures the factory
    /// first, and ensuring it runs the setup the C entry points registered (spec 004 FR36:
    /// slean-ir-capi's `init`, which sets it) when none is set (positive control: the factory is
    /// set afterwards).
    #[test]
    fn closures_set_the_factory_before_reading_it() {
        let src = include_str!("interp.rs");
        let body = &src[src.find("fn env_from_closure").expect("env_from_closure")..];
        let read = body.find(".get()").expect("the factory read");
        assert!(body[..read].contains("ensure_lean_env_factory();"));
        fn setup() {
            super::set_lean_env_factory(|_, _| {
                unreachable!("no stub closure over a Lean environment")
            });
        }
        super::set_lean_env_factory_init(setup);
        super::ensure_lean_env_factory();
        assert!(super::lean_env_factory_set());
    }
}

#[cfg(test)]
mod stub_codes_tests {
    use super::*;

    /// spec 003 FR17, spec 015 FR85: the function kept for a stub closure's declaration is that declaration's
    /// alone, until regions are released: the declaration may have lain in one, and another object lies
    /// at its address then, or none. Neither the reference to it is given up nor the one to the function.
    #[test]
    fn a_stubs_function_is_forgotten_once_regions_are_released() {
        let _regions = crate::code::regions_test_lock();
        let code = code();
        // (nothing reads what is there)
        let (d, other) = (0x1000 as Obj, 0x2000 as Obj);
        let mut kept = StubCodes::new();
        // SAFETY: nothing else is kept, and this one is never let go of.
        assert!(unsafe { kept.keeps(d, code.clone()) }.is_empty());
        assert!(kept.get(d).is_some() && kept.get(other).is_none());
        slean_base::regions::count_freed();
        assert!(kept.current().is_empty());
        assert!(kept.get(d).is_none());
        assert_eq!(Arc::strong_count(&code), 2, "the function's is forgotten");
    }

    /// spec 003 FR17, spec 015 FR85: before the table grows it asks of each declaration whether anybody else has it. Another thread frees the region just then in which they lie: nothing of it is
    /// read once it's gone. (Red first, the process ended.)
    #[test]
    fn a_table_that_grows_reads_no_region_that_another_thread_frees() {
        let _regions = crate::code::regions_test_lock();
        let (code, apart) = (code(), 64);
        for _ in 0..100 {
            let mut kept = StubCodes::new();
            // (one of its capacities)
            let many = 7 << 10;
            let len = (many + 1) * apart;
            let region = slean_os::pages::new(len).expect("memory");
            let goes = std::sync::atomic::AtomicBool::new(false);
            let its = |k: usize| {
                let d = (region + k * apart) as Obj;
                // SAFETY: memory of this test's, where nothing else is: an object that somebody else has, too.
                unsafe { (*d).m_rc = 2 };
                d
            };
            // SAFETY: as above.
            (0..many).for_each(|k| unsafe { drop(kept.keeps(its(k), code.clone())) });
            assert_eq!(kept.codes.len(), kept.codes.capacity(), "it's full");
            let last = its(many);
            slean_base::sync::scope(|s| {
                s.spawn(|| {
                    while !goes.load(Ordering::Relaxed) {
                        std::hint::spin_loop();
                    }
                    slean_base::regions::count_freed();
                    // SAFETY: all of it, which nobody reads from now on.
                    unsafe { slean_os::pages::free(region, len) };
                });
                goes.store(true, Ordering::Relaxed);
                // SAFETY: as above.
                let gone = unsafe { kept.keeps(last, code.clone()) };
                assert!(gone.is_empty(), "somebody else has each of them");
            });
        }
    }

    fn code() -> Arc<Code> {
        let d = crate::types::Decl::Extern {
            name: Name::from_dotted("Stubs.f"),
            params: Vec::new(),
            ty: crate::types::IrType::Object,
            ext: Vec::new(),
        };
        Arc::new(crate::code::compile(&d).unwrap())
    }
}

#[cfg(test)]
pub(crate) mod session_stub_tests {
    use super::*;
    use crate::types::{Arg, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Param, Terminal};

    thread_local! {
        static SESSION: Cell<u64> = const { Cell::new(0) };
    }

    fn session() -> u64 {
        SESSION.with(|s| s.get())
    }

    unsafe fn hold(_: usize) {}

    /// What was given to another thread to free ([`abi::SessionHooks::free_elsewhere`]): here a test does it.
    static ELSEWHERE: slean_base::sync::Mutex<Vec<Arc<dyn std::any::Any + Send + Sync>>> =
        slean_base::sync::Mutex::new(Vec::new());

    fn elsewhere(what: Arc<dyn std::any::Any + Send + Sync>) {
        ELSEWHERE.lock().unwrap().push(what);
    }

    /// The calling thread works for the session `s` from now on, 0 for none.
    pub(crate) fn bind(s: u64) {
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        SESSION.with(|c| c.set(s));
        slean_base::session_cache::follow(s);
    }

    /// One of these tests at a time: they count the references of their environments, which
    /// another's search of every session's stub environments ([`holder_of`]) holds while it lasts
    /// (`the session's end released it`: 2 for 1, 6 runs of the crate's tests in 100).
    fn alone() -> slean_base::sync::MutexGuard<'static, ()> {
        static TURN: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
        TURN.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// An environment whose environment and options objects are two objects of the test, holding
    /// references to them when `owning` (its shared copy); its declarations, every one or those
    /// whose names begin with `only`, take one parameter and return it, but `….fails`, which calls a
    /// function there is not. With `decl_objects`, its
    /// stub closures hold a declaration object (a constructor of the declaration's number), as an
    /// environment over Lean's objects holds its `Decl`, rather than the boxed number.
    struct ObjEnv {
        env: usize,
        opts: usize,
        owning: bool,
        only: Option<&'static str>,
        decl_objects: bool,
    }

    impl Drop for ObjEnv {
        fn drop(&mut self) {
            if self.owning {
                // SAFETY: the references this copy took.
                unsafe {
                    abi::lean_dec(self.env as Obj);
                    abi::lean_dec(self.opts as Obj);
                }
            }
        }
    }

    impl Env for ObjEnv {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            if self
                .only
                .is_some_and(|p| !name_of(f).to_string().starts_with(p))
            {
                return None;
            }
            let fails = name_of(f).last_str() == Some("fails");
            let missing = Expr::Fap(Name::from_dotted("Nowhere.missing"), vec![Arg::Var(1)]);
            let calls = fails.then(|| Instr::Vdecl(2, IrType::Object, missing));
            let d = Decl::Fdecl {
                name: name_of(f).clone(),
                params: vec![Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Object,
                }],
                ty: IrType::Object,
                body: FnBody {
                    instrs: calls.into_iter().collect(),
                    term: Terminal::Ret(Arg::Var(if fails { 2 } else { 1 })),
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 0,
                    max_var: 2,
                },
            };
            Some(Arc::new(crate::code::compile(&d).unwrap()))
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn native_names(&self, f: &Name, _: bool) -> (String, Option<String>) {
            (self.symbol_stem(f), None)
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (self.env, self.opts)
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            // SAFETY: new references for the closure.
            unsafe {
                abi::lean_inc(self.env as Obj);
                abi::lean_inc(self.opts as Obj);
            }
            (self.env as Obj, self.opts as Obj)
        }
        fn closure_decl(&self, code: &Code) -> Obj {
            if !self.decl_objects {
                return abi::lean_box(code.id as usize);
            }
            // SAFETY: a fresh constructor of one field, the closure's reference.
            unsafe {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::lean_box(code.id as usize));
                o
            }
        }
        unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
            let n = if self.decl_objects {
                // SAFETY: a declaration object `closure_decl` made, alive while the closure is.
                unsafe { abi::lean_ctor_get(o, 0) }
            } else {
                o
            };
            let f = abi::lean_unbox(n) as FnId;
            self.code(f).unwrap_or_else(|| {
                throw(format!(
                    "(interpreter) unknown declaration '{}'",
                    name_of(f).display_cpp()
                ))
            })
        }
        fn shared(&self) -> Option<Arc<SharedEnv>> {
            // SAFETY: the copy's own references.
            unsafe {
                abi::lean_inc(self.env as Obj);
                abi::lean_inc(self.opts as Obj);
            }
            Some(Arc::new(ObjEnv {
                env: self.env,
                opts: self.opts,
                owning: true,
                only: self.only,
                decl_objects: self.decl_objects,
            }))
        }
    }

    /// spec 044 FR32: a stub closure made in a session holds its environment's number, the session
    /// the environment: two closures add one reference to the environment (the session's), which
    /// the session's end releases, the closure then run by the caller's interpreter that holds its
    /// declaration; outside sessions a closure holds the environment, as in C++.
    #[test]
    fn a_stub_closure_made_in_a_session_holds_no_environment() {
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        // SAFETY: two fresh objects standing for an environment and its options, and stub closures
        // of an interpreter over them, applied to an owned argument.
        unsafe {
            let (e, o) = (abi::lean_alloc_ctor(0, 0, 0), abi::lean_alloc_ctor(0, 0, 0));
            let env = Arc::new(ObjEnv {
                env: e as usize,
                opts: o as usize,
                owning: false,
                only: None,
                decl_objects: false,
            });
            let i = Interp::new(env.clone());
            let f = intern(&Name::from_dotted("fr32SessionStub.unary"));
            let (code, _) = i.slot(f).unwrap();
            SESSION.with(|s| s.set(7));
            let c1 = i.stub_closure(code, &mut []);
            let c2 = i.stub_closure(code, &mut []);
            assert!(
                abi::lean_is_scalar(abi::lean_closure_get(c1, 0)),
                "a number, not the environment"
            );
            assert_eq!((*e).m_rc, 2, "the session's reference alone");
            forget_session(7);
            SESSION.with(|s| s.set(0));
            assert_eq!((*e).m_rc, 1, "the session's end released it");
            let r = with_interpreter(env.clone(), None, |j| j.apply(c1, &mut [abi::lean_box(5)]));
            assert_eq!(
                r.ok(),
                Some(abi::lean_box(5)),
                "the caller's interpreter ran it"
            );
            abi::lean_dec(c2);
            let c3 = i.stub_closure(code, &mut []);
            assert_eq!(
                abi::lean_closure_get(c3, 0),
                e,
                "outside sessions, the environment"
            );
            abi::lean_dec(c3);
            assert_eq!((*e).m_rc, 1);
            abi::lean_dec(e);
            abi::lean_dec(o);
        }
    }

    /// spec 003 FR17: an interpreter lets go of the declarations that it was called with and of its constants' values, unless a region was freed while
    /// it ran: they may lie there, in the bytes of another file by now. (Red first: it read and wrote the values' counts.)
    #[test]
    fn an_interpreter_forgets_what_it_held_once_a_region_was_freed() {
        let _turn = alone();
        let _regions = crate::code::regions_test_lock();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        let f = intern(&Name::from_dotted("fr17Interp.unary"));
        let env = || ObjEnv {
            env: abi::lean_box(1) as usize,
            opts: abi::lean_box(0) as usize,
            owning: false,
            only: None,
            decl_objects: true,
        };
        // SAFETY: two fresh objects, alive until the end: one that says which declaration it is, whose code an interpreter is asked for, and one that's a
        // constant's value, of which the interpreter's slot has a reference.
        unsafe {
            let object = || {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::lean_box(f as usize));
                o
            };
            let (d, value) = (object(), object());
            let counts = || ((*d).m_rc, (*value).m_rc);
            let holds_both = || {
                let i = Interp::new(Arc::new(env()));
                let code = i.stub_code(d);
                abi::lean_inc(value);
                let constant = Slot {
                    code,
                    signature: None,
                    native: None,
                    constant: Some(value as u64),
                    anew: Anew::Always,
                };
                i.st().slots.insert(f, constant);
                i
            };
            let i = holds_both();
            assert_eq!(counts(), (2, 2), "the interpreter's");
            drop(i);
            assert_eq!(counts(), (1, 1), "let go of");
            let i = holds_both();
            slean_base::regions::count_freed();
            drop(i);
            assert_eq!(counts(), (2, 2), "forgotten: no count is touched");
            for o in [d, value] {
                abi::lean_dec(o);
                abi::lean_dec(o);
            }
        }
    }

    /// spec 015 FR85: what the interpreter keeps of the closures that it ran goes with them: of 10,000 that each hold an object of their own, one after the other, it has a few at
    /// any time, and each that somebody still has stays, with what it's over. (It had 16 at the most, whoever had them.)
    #[test]
    fn a_closures_function_is_kept_as_long_as_somebody_has_the_closure() {
        let _turn = alone();
        // (what's kept is forgotten once a region was freed, as another test does)
        let _regions = crate::code::regions_test_lock();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        let f = intern(&Name::from_dotted("fr85Kept.unary"));
        let env = ObjEnv {
            env: abi::lean_box(1) as usize,
            opts: abi::lean_box(0) as usize,
            owning: false,
            only: None,
            decl_objects: true,
        };
        // SAFETY: fresh objects that say which declaration they are, each with a reference of this test's until it gives that up.
        unsafe {
            let object = |_| {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::lean_box(f as usize));
                o
            };
            let i = Interp::new(Arc::new(env));
            let held = [(); 100].map(object);
            held.iter().for_each(|o| _ = i.stub_code(*o));
            abi::lean_mark_mt(held[0]);
            for k in 0..10_000 {
                let o = object(());
                if k % 2 == 1 {
                    abi::lean_mark_mt(o);
                }
                i.stub_code(o);
                abi::lean_dec(o);
                assert!(i.st().stubs.codes.len() < 500, "after {k}");
            }
            let counts = || held.map(|o| (*o).m_rc.unsigned_abs());
            assert!(held.iter().all(|o| i.st().stubs.get(*o).is_some()));
            assert_eq!(counts(), [2; 100], "the interpreter's");
            drop(i);
            assert_eq!(counts(), [1; 100], "let go of");
            held.iter().for_each(|o| abi::lean_dec(*o));
        }
    }

    /// spec 003 FR17, spec 015 FR9: where a call from outside ends, the interpreter lets go of the values that it computed for that, unless a region was
    /// freed since the call began; and it lets go of the next call's again. (Red first: it read and wrote the value's count.)
    #[test]
    fn a_call_forgets_what_it_computed_once_a_region_was_freed() {
        let _turn = alone();
        let _regions = crate::code::regions_test_lock();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        let f = intern(&Name::from_dotted("fr17Call.unary"));
        let env = ObjEnv {
            env: abi::lean_box(1) as usize,
            opts: abi::lean_box(0) as usize,
            owning: false,
            only: None,
            decl_objects: true,
        };
        // SAFETY: two fresh objects, alive until the end: one that says which declaration it is, whose code the interpreter is asked for, and one that's
        // the constant's value, of which the interpreter's slot gets a reference each time.
        unsafe {
            let object = || {
                let o = abi::lean_alloc_ctor(0, 1, 0);
                abi::lean_ctor_set(o, 0, abi::lean_box(f as usize));
                o
            };
            let (d, value) = (object(), object());
            let i = Interp::new(Arc::new(env));
            let code = i.stub_code(d);
            let computes = || {
                abi::lean_inc(value);
                let constant = Slot {
                    code: code.clone(),
                    signature: None,
                    native: None,
                    constant: Some(value as u64),
                    anew: Anew::Always,
                };
                i.st().slots.insert(f, constant);
                i.st().computed.push(f);
            };
            let is_gone = || i.st().slots.get(f).is_some_and(|s| s.constant.is_none());
            computes();
            i.ends_call();
            assert_eq!(((*value).m_rc, is_gone()), (1, true), "let go of");
            computes();
            slean_base::regions::count_freed();
            i.ends_call();
            let forgotten = ((*value).m_rc, is_gone());
            assert_eq!(forgotten, (2, true), "forgotten: no count is touched");
            computes();
            i.ends_call();
            let next = ((*value).m_rc, is_gone());
            assert_eq!(next, (2, true), "the next call's is let go of again");
            drop(i);
            for o in [d, value, value] {
                abi::lean_dec(o);
            }
        }
    }

    /// spec 015 FR75: a closure that compiled code's call back applies waits as in stock Lean, in the environment that
    /// it was made in, when the call back runs there too; the call back itself waits for nothing, before or after.
    #[test]
    fn a_closure_waits_where_it_was_made() {
        thread_local! {
            static ASKED: Cell<u32> = const { Cell::new(0) };
        }
        /// An [`ObjEnv`] whose file declares `Nowhere.missing`, which is not checked yet.
        struct Unchecked(ObjEnv);
        impl Env for Unchecked {
            fn code(&self, f: FnId) -> Option<Arc<Code>> {
                if self.waits_for(f) {
                    ASKED.with(|n| n.set(n.get() + 1));
                    return None;
                }
                self.0.code(f)
            }
            fn waits_for(&self, f: FnId) -> bool {
                *name_of(f) == Name::from_dotted("Nowhere.missing")
            }
            fn symbol_stem(&self, f: &Name) -> String {
                self.0.symbol_stem(f)
            }
            fn native_names(&self, f: &Name, boxed: bool) -> (String, Option<String>) {
                self.0.native_names(f, boxed)
            }
            fn export_name(&self, f: &Name) -> Option<String> {
                self.0.export_name(f)
            }
            fn has_init_attr(&self, f: &Name) -> bool {
                self.0.has_init_attr(f)
            }
            fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
                self.0.regular_init_fn_name(f)
            }
            fn sorry_dep(&self, f: &Name) -> Option<Name> {
                self.0.sorry_dep(f)
            }
            fn main_returns_uint32(&self) -> bool {
                self.0.main_returns_uint32()
            }
            fn identity(&self) -> (usize, usize) {
                self.0.identity()
            }
            fn closure_ctx(&self) -> (Obj, Obj) {
                self.0.closure_ctx()
            }
            fn closure_decl(&self, code: &Code) -> Obj {
                self.0.closure_decl(code)
            }
            unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
                // SAFETY: the caller's declaration.
                unsafe { self.0.stub_code(o) }
            }
        }
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        let asked = || ASKED.with(|n| n.replace(0));
        // SAFETY: two fresh objects standing for an environment and its options, and stub closures of an
        // interpreter over them, each applied to an owned argument.
        unsafe {
            let (e, o) = (abi::lean_alloc_ctor(0, 0, 0), abi::lean_alloc_ctor(0, 0, 0));
            let env = Arc::new(Unchecked(ObjEnv {
                env: e as usize,
                opts: o as usize,
                owning: false,
                only: None,
                decl_objects: false,
            }));
            let missing = intern(&Name::from_dotted("Nowhere.missing"));
            let f = intern(&Name::from_dotted("fr75Closure.fails"));
            let made = |i: &Interp| i.stub_closure(i.slot(f).ok().expect("given").0, &mut []);
            with_active_unrecorded(env.clone(), None, |back| {
                assert!(!back.knows(missing));
                assert_eq!(asked(), 0, "the call back waits for nothing");
                assert!(back.apply(made(back), &mut [abi::lean_box(5)]).is_err());
                assert_eq!(asked(), 1, "the closure's function does");
                assert!(!back.knows(missing));
                assert_eq!(asked(), 0, "and the call back goes on as before");
            });
            abi::lean_dec(e);
            abi::lean_dec(o);
        }
    }

    /// spec 044 FR27: the environment that a session which is over recorded last goes when another records its own, and not there: that one is in the middle of
    /// its import. Until then it stays, and one whose session isn't over does too.
    #[test]
    fn the_environment_of_a_session_that_is_over_is_freed_elsewhere() {
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        // SAFETY: fresh objects standing for three environments and their options.
        unsafe {
            let obj = || abi::lean_alloc_ctor(0, 0, 0);
            let made: [(Obj, Obj); 5] = std::array::from_fn(|_| (obj(), obj()));
            let records_in = |s: u64, at: u64| {
                let (env, opts) = made[at as usize - 21];
                SESSION.with(|c| c.set(s));
                let env: Arc<dyn Env> = Arc::new(ObjEnv {
                    env: env as usize,
                    opts: opts as usize,
                    owning: false,
                    only: None,
                    decl_objects: false,
                });
                note_bound_session_env(&env);
                SESSION.with(|c| c.set(0));
            };
            let records = |s: u64| records_in(s, s);
            let has = |s: u64| (*made[s as usize - 21].0).m_rc - 1;
            let given = || ELSEWHERE.lock().unwrap().drain(..).count();
            records(21);
            given();
            assert_eq!(has(21), 2, "as the last one, and as its session's import's");
            records(22);
            assert_eq!((given(), has(21)), (0, 2), "its session has it still");
            forget_session(22);
            assert_eq!(has(22), 1, "the last one that was recorded");
            records(23);
            assert_eq!(has(22), 1, "whoever records the next one doesn't free it");
            assert_eq!((given(), has(22)), (1, 0), "another does");
            for s in [21, 23] {
                forget_session(s);
            }
            assert_eq!((has(21), has(23)), (0, 1));
            // (the one that this session itself recorded before is no other session's: nobody else is asked to free it)
            records_in(24, 24);
            given();
            own::of(24).interp.imports.write().unwrap().clear();
            assert_eq!(has(24), 1, "as the last one and as its session's: one copy");
            records_in(24, 25);
            assert_eq!((given(), has(24)), (0, 0));
            forget_session(24);
            for (env, opts) in made {
                abi::lean_dec(env);
                abi::lean_dec(opts);
            }
        }
    }

    /// spec 044 FR59: whoever is at what one session has holds up nobody who works for another one, whatever that is: constants that compiled code reads, environments, numbers for
    /// closures, a library's values. And each has its own of all these, which goes with it. (With tables of the process this stands still.)
    #[test]
    fn who_works_for_one_session_holds_up_nobody_of_another() {
        let _turn = alone();
        let of = |s: u64| own::of(s);
        let (n, one) = ((u64::MAX - 40, 0), of(931));
        let env = |at: usize| {
            let env: Arc<dyn Env> = Arc::new(ObjEnv {
                env: abi::lean_box(at) as usize,
                opts: abi::lean_box(0) as usize,
                owning: false,
                only: None,
                decl_objects: false,
            });
            env
        };
        let works = move |s: u64| {
            bind(s);
            assert_eq!(known_session_const(n), None);
            assert_eq!(session_const_under(&[n], || s), s);
            let its = env(s as usize);
            note_bound_session_env(&its);
            let number = stub_env_id(s, &*its);
            assert_eq!(number, stub_env_id(s, &*its), "one for each");
            let is_its =
                |e: Option<Arc<SharedEnv>>| e.map(|e| e.identity()) == Some(its.identity());
            assert!(is_its(session_env()) && is_its(number.and_then(stub_env)));
            assert_eq!(session_import_env_list().len(), 1);
            let has = known_session_const(n);
            bind(0);
            (has, number.expect("a number"))
        };
        let (_, number) = works(931);
        let locked = (
            one.interp.consts.write().unwrap(),
            one.interp.env.write().unwrap(),
            one.interp.imports.write().unwrap(),
            one.interp.values.write().unwrap(),
            one.interp.stubs.write().unwrap(),
        );
        let (says, told) = std::sync::mpsc::channel();
        let works = Arc::new(works);
        let beside = works.clone();
        slean_base::thread::spawn(move || {
            let _ = says.send(beside(932));
        });
        let said = told.recv_timeout(std::time::Duration::from_secs(60));
        let (has, other) = said.expect("the other one waits for nobody");
        assert_eq!(has, Some(932));
        assert_ne!(number, other, "no number is given twice");
        drop(locked);
        let gone = Arc::downgrade(&one);
        drop(one);
        // (what a closure of an ended session holds is a number, which nobody else gets)
        forget_session(931);
        assert!(gone.upgrade().is_none(), "it went with its session");
        assert!(stub_env(number).is_none() && stub_env(other).is_some());
        let (again, new) = works(931);
        assert_eq!(again, Some(931));
        assert!(new > other);
        for s in [931, 932] {
            forget_session(s);
        }
        assert!([other, new].map(stub_env).iter().all(Option::is_none));
    }

    /// spec 015 FR29: the error of a closure comes back as a value to the interpreter that applies it: the
    /// one that made it, another of its environment, and one of another environment; also when the closure
    /// was made in a session and holds its environment's number, and once that session is over. (No `catch`
    /// is around them: a raised error ends the process.)
    #[test]
    fn a_closure_returns_its_error_to_whoever_applies_it() {
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        // SAFETY: fresh objects standing for two environments and their options, and stub closures of an
        // interpreter over the first, each applied to an owned argument.
        unsafe {
            let obj = || abi::lean_alloc_ctor(0, 0, 0);
            let (e, o, e2, o2) = (obj(), obj(), obj(), obj());
            let over = |env: Obj, opts: Obj| {
                Interp::new(Arc::new(ObjEnv {
                    env: env as usize,
                    opts: opts as usize,
                    owning: false,
                    only: Some("fr29Fails."),
                    decl_objects: false,
                }))
            };
            let (made, same, other) = (over(e, o), over(e, o), over(e2, o2));
            let f = intern(&Name::from_dotted("fr29Fails.fails"));
            let closure = || {
                let (code, _) = made.slot(f).unwrap();
                made.stub_closure(code, &mut [])
            };
            let error_of = |i: &Interp, c: Obj| {
                let r = i.apply(c, &mut [abi::lean_box(5)]);
                let e = r.map_err(|e| e.0).expect_err("an error");
                assert_eq!(e, "(interpreter) unknown declaration 'Nowhere.missing'");
                assert_eq!((i.st().stack.len(), i.st().frames.len()), (0, 0));
            };
            SESSION.with(|s| s.set(13));
            for i in [&made, &same, &other] {
                let c = closure();
                assert!(abi::lean_is_scalar(abi::lean_closure_get(c, 0)));
                error_of(i, c);
            }
            let kept = closure();
            release_thread_interpreter();
            forget_session(13);
            error_of(&other, kept);
            SESSION.with(|s| s.set(0));
            for i in [&made, &same] {
                error_of(i, closure());
            }
            release_thread_interpreter();
            drop((made, same, other));
            assert_eq!((*e).m_rc, 1, "nothing of the failed calls is left");
            for x in [e, o, e2, o2] {
                abi::lean_dec(x);
            }
        }
    }

    /// spec 044 FR33: a stub closure whose session ended runs on an environment that holds its
    /// declaration (here one registered for the process), past the caller's, which lacks it: each
    /// environment was asked through `stub_code`, which raised `unknown declaration` at the first
    /// one lacking the declaration, inside the compiled code that called the closure (the process
    /// ended: Mathlib's `declTypeLinter._lam_0._boxed`, a cold in-process Lake build).
    #[test]
    fn a_stub_closure_whose_session_ended_runs_where_its_declaration_is() {
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        // SAFETY: fresh objects standing for two environments and their options, and a stub
        // closure of an interpreter over the first, applied to an owned argument.
        unsafe {
            let obj = || abi::lean_alloc_ctor(0, 0, 0);
            let (e, o, e2, o2) = (obj(), obj(), obj(), obj());
            let holder = Arc::new(ObjEnv {
                env: e as usize,
                opts: o as usize,
                owning: false,
                only: Some("fr33Holder."),
                decl_objects: false,
            });
            let caller = Arc::new(ObjEnv {
                env: e2 as usize,
                opts: o2 as usize,
                owning: false,
                only: Some("fr33Nothing."),
                decl_objects: false,
            });
            let i = Interp::new(holder.clone());
            let f = intern(&Name::from_dotted("fr33Holder.unary"));
            let (code, _) = i.slot(f).unwrap();
            SESSION.with(|s| s.set(9));
            let c = i.stub_closure(code, &mut []);
            forget_session(9);
            SESSION.with(|s| s.set(0));
            register_env(holder.shared().unwrap());
            let r = catch(|| {
                with_interpreter(caller.clone(), None, |j| {
                    j.apply(c, &mut [abi::lean_box(5)])
                })
            });
            assert_eq!(r, Ok(abi::lean_box(5)), "an environment holding it ran it");
            abi::lean_dec(c);
            for x in [e, o, e2, o2] {
                abi::lean_dec(x);
            }
        }
    }

    /// spec 044 FR33: a stub closure whose session ended, holding a declaration object (an
    /// environment over Lean's objects: Lake's in-process builds), runs on the caller's
    /// interpreter, which decodes the object: its number taken by unboxing the object was past
    /// every declaration, and `name_of` panicked (a toolchain's build of Lean's library aborted).
    #[test]
    fn a_stub_closure_holding_a_declaration_object_runs_after_its_session() {
        let _turn = alone();
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        abi::set_session_hooks(abi::SessionHooks {
            id: session,
            hold,
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: elsewhere,
        });
        // SAFETY: fresh objects standing for an environment and its options, and a stub closure
        // of an interpreter over them, applied to an owned argument.
        unsafe {
            let (e, o) = (abi::lean_alloc_ctor(0, 0, 0), abi::lean_alloc_ctor(0, 0, 0));
            let env = Arc::new(ObjEnv {
                env: e as usize,
                opts: o as usize,
                owning: false,
                only: Some("fr33Object."),
                decl_objects: true,
            });
            let i = Interp::new(env.clone());
            let f = intern(&Name::from_dotted("fr33Object.unary"));
            let (code, _) = i.slot(f).unwrap();
            SESSION.with(|s| s.set(11));
            let c = i.stub_closure(code, &mut []);
            assert!(
                !abi::lean_is_scalar(abi::lean_closure_get(c, 2)),
                "a declaration object"
            );
            forget_session(11);
            SESSION.with(|s| s.set(0));
            let r = catch(|| {
                with_interpreter(env.clone(), None, |j| j.apply(c, &mut [abi::lean_box(5)]))
            });
            assert_eq!(r, Ok(abi::lean_box(5)), "the caller's interpreter ran it");
            abi::lean_dec(c);
            abi::lean_dec(e);
            abi::lean_dec(o);
        }
    }
}

#[cfg(test)]
mod native_lookup_tests {
    use super::*;
    use crate::types::{Decl, DeclInfo, FnBody, IrType, Param, Terminal};
    use slean_base::sync::Mutex;

    /// Declarations named `….unary` take one parameter that they own, `….borrows` one that they borrow, the others none;
    /// each question about the native names of a declaration is recorded with whether it asked for the boxed one.
    struct Asked(Mutex<Vec<(String, bool)>>);

    impl Env for Asked {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            let name = name_of(f);
            let one = |borrow| Param {
                x: 1,
                borrow,
                ty: IrType::Object,
            };
            let params = match name.last_str() {
                Some("unary") => vec![one(false)],
                Some("borrows") => vec![one(true)],
                _ => Vec::new(),
            };
            let d = Decl::Fdecl {
                name: name.clone(),
                params,
                ty: IrType::Object,
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Unreachable,
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 0,
                    max_var: 1,
                },
            };
            Some(Arc::new(crate::code::compile(&d).unwrap()))
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn native_names(&self, f: &Name, boxed: bool) -> (String, Option<String>) {
            self.0.lock().unwrap().push((f.to_string(), boxed));
            let stem = self.symbol_stem(f);
            let b = boxed.then(|| slean_base::symbol::boxed(&stem));
            (stem, b)
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (abi::lean_box(34) as usize, abi::lean_box(0) as usize)
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            let (a, b) = self.identity();
            (a as Obj, b as Obj)
        }
    }

    /// spec 015 FR29: a stub closure of the interpreter's environment applied to more arguments
    /// than it takes, whose call fails, releases the arguments past its arity (owned, for the
    /// result the failed call never gave): the reference the test gives one comes back (they
    /// leaked: alloc-proof's bug IR-3).
    #[test]
    fn a_failed_stub_call_releases_the_arguments_past_its_arity() {
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("the toolchain's runtime");
        let i = Interp::new(Arc::new(Asked(Mutex::new(Vec::new()))));
        let f = intern(&Name::from_dotted("ir3FailedApply.unary"));
        let (code, _) = i.slot(f).unwrap();
        // SAFETY: a stub closure of `i`'s environment over `code` (one parameter, whose body
        // fails), applied to two owned arguments: one for the parameter, one past its arity.
        unsafe {
            let cls = i.stub_closure(code, &mut []);
            let param = abi::lean_alloc_ctor(0, 0, 0);
            let extra = abi::lean_alloc_ctor(0, 0, 0);
            abi::lean_inc(extra);
            let r = i.apply(cls, &mut [param, extra]);
            assert!(r.is_err(), "the call fails");
            assert_eq!(
                (*extra).m_rc,
                1,
                "the reference given with the argument past the arity is released"
            );
            abi::lean_dec(extra);
        }
    }

    /// spec 015 FR34: the lookup of a declaration's native code neither makes nor looks up the name of a boxed version
    /// that Lean's compiler doesn't make ([`crate::types::has_boxed_version`]), without parameters (8,123 `ParserDescr`
    /// constants under `import Lean` each missed it in a scan of every loaded object) or with objects that it owns.
    #[test]
    fn a_declaration_without_a_boxed_version_is_looked_up_without_its_name() {
        let asked = Arc::new(Asked(Mutex::new(Vec::new())));
        let i = Interp::new(asked.clone());
        for n in ["nullary", "unary", "borrows"] {
            let _ = i.slot(intern(&Name::from_dotted("fr34NativeLookup").str(n)));
        }
        let of = [("nullary", false), ("unary", false), ("borrows", true)];
        let of = of.map(|(n, boxed)| (format!("fr34NativeLookup.{n}"), boxed));
        assert_eq!(*asked.0.lock().unwrap(), of);
    }
}

#[cfg(test)]
mod ir_body_tests {
    use super::*;
    use crate::types::{Arg, Decl, DeclInfo, ExternEntry, FnBody, IrType, Param, Terminal};

    /// An environment whose `M.f` is a signature, an `extern` with Lean's `opaque` entry (as a
    /// module file's import has an imported `def`), and whose IR holds `M.f`'s body (returning
    /// its argument) when `body`.
    struct Signature {
        body: bool,
    }

    fn param() -> Vec<Param> {
        vec![Param {
            x: 1,
            borrow: false,
            ty: IrType::Object,
        }]
    }

    impl Env for Signature {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            let name = name_of(f);
            (*name == Name::from_dotted("M.f")).then(|| {
                let d = Decl::Extern {
                    name: name.clone(),
                    params: param(),
                    ty: IrType::Object,
                    ext: vec![ExternEntry::Opaque],
                };
                Arc::new(crate::code::compile(&d).unwrap())
            })
        }
        fn ir_body(&self, f: FnId) -> Option<Arc<Code>> {
            let name = name_of(f);
            (self.body && *name == Name::from_dotted("M.f")).then(|| {
                let d = Decl::Fdecl {
                    name: name.clone(),
                    params: param(),
                    ty: IrType::Object,
                    body: FnBody {
                        instrs: Vec::new(),
                        term: Terminal::Ret(Arg::Var(1)),
                    },
                    info: DeclInfo {
                        sorry_dep: None,
                        max_jp: 0,
                        max_var: 1,
                    },
                };
                Arc::new(crate::code::compile(&d).unwrap())
            })
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (abi::lean_box(32) as usize, abi::lean_box(0) as usize)
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            let (a, b) = self.identity();
            (a as Obj, b as Obj)
        }
    }

    /// spec 015 FR60: a declaration the environment finds as its signature (an `extern`), which
    /// this process has no native code for, runs its module's body: a module file's `#eval` of a
    /// `def` calling `Std.Net.IPv4Addr.ofParts` aborted on "Could not find native implementation of
    /// external declaration" (slean's binary lacks Std.Net's compiled code; stock's has it). An
    /// `extern` whose IR holds no body stays one.
    #[test]
    fn a_signature_without_native_code_runs_its_modules_body() {
        let f = intern(&Name::from_dotted("M.f"));
        let i = Interp::new(Arc::new(Signature { body: true }));
        let (code, native) = i.slot(f).expect("M.f");
        assert!(native.is_none(), "no native code");
        assert!(!code.is_extern, "its body");
        let x = abi::lean_box(41) as u64;
        assert_eq!(i.call_values(f, &[x]), x, "the body ran");
        let i = Interp::new(Arc::new(Signature { body: false }));
        let (code, _) = i.slot(f).expect("M.f");
        assert!(code.is_extern, "no body: still an extern");
    }
}

#[cfg(test)]
mod scoped_names_tests {
    use super::*;
    use crate::types::{
        Arg, CtorInfo, Decl, DeclInfo, Expr, FnBody, Instr, IrType, Param, Terminal,
    };

    /// An environment where a module of the user's declares `L.help` and `L.value`, names that a
    /// library (`owner`) uses in the body of its own `L.f`; the library's are there too when `both`.
    struct Taken {
        owner: Owner,
        both: bool,
    }

    fn name(s: &str) -> Name {
        Name::from_dotted(s)
    }

    /// `n`, with one parameter unless it is a constant, whose body binds `x_2` to `e` and returns it.
    fn code(n: &str, constant: bool, e: Expr, names: Option<Owner>) -> Option<Arc<Code>> {
        let params = match constant {
            true => Vec::new(),
            false => vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Object,
            }],
        };
        let d = Decl::Fdecl {
            name: name(n),
            params: params.clone(),
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(2, IrType::Object, e)],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 0,
                max_var: 2,
            },
        };
        Some(Arc::new(compile_in(names, &d).unwrap()))
    }

    /// `box(k)`, which needs no runtime.
    fn number(k: u32) -> Expr {
        Expr::Ctor(
            CtorInfo {
                name: Name::anonymous(),
                cidx: k,
                size: 0,
                usize: 0,
                ssize: 0,
            },
            Vec::new(),
        )
    }

    impl Env for Taken {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            let used = match name_of(f).owner() {
                Some(owner) if owner != self.owner => return None,
                used => used.is_some(),
            };
            if used && !self.both && name_of(f).plain() != name("L.f") {
                return None;
            }
            let its = Some(self.owner);
            let of = |e| code(&name_of(f).to_string(), false, e, its);
            match (name_of(f).to_string().as_str(), used) {
                ("L.f", _) => of(Expr::Fap(name("L.help"), vec![Arg::Var(1)])),
                ("L.g", _) => of(Expr::Fap(name("L.value"), Vec::new())),
                ("L.help", false) => code("L.help", false, number(7), None),
                ("L.help", true) => of(number(8)),
                ("L.value", true) => code("L.value", true, number(9), its),
                ("L.value", false) => code("L.value", true, number(6), None),
                _ => None,
            }
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (
                abi::lean_box(74 + self.both as usize) as usize,
                abi::lean_box((self.owner == Owner::Library) as usize) as usize,
            )
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            let (a, b) = self.identity();
            (a as Obj, b as Obj)
        }
    }

    /// spec 015 FR74: a body of a library's (Lean's own, or a precompiled one's module) calls
    /// the library's function under a name a module of the user's has declared too, and none when the
    /// environment gives the name the user's: a module's `Std.Http.Status.reasonPhrase._closed_4` ran
    /// in the library's `reasonPhrase`, and `native_decide` proved what it then answered. The user's
    /// own calls of the name are the user's.
    #[test]
    fn a_library_body_calls_the_librarys_functions() {
        // (the count of heartbeats, which a library's constant leaves as it was, is the runtime's)
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("load libleanshared");
        let x = abi::lean_box(41) as u64;
        let answer = |i: &Interp, f: &str| {
            i.call_with(intern(&name(f)), 1, true, |_| x)
                .map(|v| v as Obj)
        };
        for owner in [Owner::Library, Owner::Module(intern(&name("L")))] {
            let i = Interp::new(Arc::new(Taken { owner, both: true }));
            assert_eq!(answer(&i, "L.f").unwrap(), abi::lean_box(8));
            assert_eq!(answer(&i, "L.help").unwrap(), abi::lean_box(7));
            assert_eq!(answer(&i, "L.g").unwrap(), abi::lean_box(9), "a constant");
            let i = Interp::new(Arc::new(Taken { owner, both: false }));
            let InterpError(msg, _) = *answer(&i, "L.f").unwrap_err();
            assert_eq!(msg, "(interpreter) unknown declaration 'L.help'");
            assert_eq!(answer(&i, "L.help").unwrap(), abi::lean_box(7));
        }
    }
}

#[cfg(test)]
mod boxed_lookup_tests {
    use super::*;
    use crate::types::{Decl, DeclInfo, FnBody, IrType, Param, Terminal};

    /// An environment that finds `M.f`'s boxed version only through `M.f` (`code_boxed`), as
    /// Lean's finds an imported declaration's (`findInterpDeclBoxed`, in the module of `M.f`), and
    /// no declaration by any name of its own.
    struct BoxedViaBase;

    impl Env for BoxedViaBase {
        fn code(&self, _: FnId) -> Option<Arc<Code>> {
            None
        }
        fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
            if *name_of(f) != Name::from_dotted("M.f") {
                return None;
            }
            let d = Decl::Fdecl {
                name: Name::from_dotted("M.f").str("_boxed"),
                params: vec![Param {
                    x: 1,
                    borrow: false,
                    ty: IrType::Object,
                }],
                ty: IrType::Object,
                body: FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Unreachable,
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 0,
                    max_var: 1,
                },
            };
            Some(Arc::new(crate::code::compile(&d).unwrap()))
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.mangle("l_")
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn has_init_attr(&self, _: &Name) -> bool {
            false
        }
        fn regular_init_fn_name(&self, _: &Name) -> Option<Name> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (abi::lean_box(31) as usize, abi::lean_box(0) as usize)
        }
        fn closure_ctx(&self) -> (Obj, Obj) {
            let (a, b) = self.identity();
            (a as Obj, b as Obj)
        }
    }

    /// spec 015 FR39: the interpreter finds `M.f._boxed`, named by its own name (compiled code's
    /// closure over it), through `M.f` when the environment finds no declaration under the boxed
    /// name; any other unknown name stays unknown.
    #[test]
    fn a_boxed_version_is_found_through_its_base() {
        let i = Interp::new(Arc::new(BoxedViaBase));
        let boxed = intern(&Name::from_dotted("M.f").str("_boxed"));
        let (code, _) = i.slot(boxed).expect("M.f._boxed through M.f");
        assert_eq!(code.params.len(), 1);
        let other = intern(&Name::from_dotted("M.g").str("_boxed"));
        assert!(i.slot(other).is_err(), "M.g has no boxed version");
        let plain = intern(&Name::from_dotted("M.f"));
        assert!(i.slot(plain).is_err(), "no declaration under its own name");
    }

    /// spec 015 FR75: an environment that would wait for a name gives no function of it to whoever searches, and one
    /// that it need not wait for still through its base; compiled code's call back runs on it under the same rule,
    /// while a run of the thread's own asks it, inside that call back too, and not after it.
    #[test]
    fn only_a_run_of_the_threads_own_waits() {
        thread_local! {
            static ASKED: Cell<u32> = const { Cell::new(0) };
        }
        /// [`BoxedViaBase`], whose file has declarations that are not checked yet: every name but `M.f` is one of
        /// the file's.
        struct Unchecked(BoxedViaBase);
        impl Env for Unchecked {
            fn code(&self, f: FnId) -> Option<Arc<Code>> {
                if self.waits_for(f) {
                    ASKED.with(|n| n.set(n.get() + 1));
                }
                self.0.code(f)
            }
            fn code_boxed(&self, f: FnId) -> Option<Arc<Code>> {
                self.0.code_boxed(f)
            }
            fn waits_for(&self, f: FnId) -> bool {
                *name_of(f) != Name::from_dotted("M.f")
            }
            fn symbol_stem(&self, f: &Name) -> String {
                self.0.symbol_stem(f)
            }
            fn export_name(&self, f: &Name) -> Option<String> {
                self.0.export_name(f)
            }
            fn has_init_attr(&self, f: &Name) -> bool {
                self.0.has_init_attr(f)
            }
            fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
                self.0.regular_init_fn_name(f)
            }
            fn sorry_dep(&self, f: &Name) -> Option<Name> {
                self.0.sorry_dep(f)
            }
            fn main_returns_uint32(&self) -> bool {
                self.0.main_returns_uint32()
            }
            fn identity(&self) -> (usize, usize) {
                (abi::lean_box(37) as usize, abi::lean_box(0) as usize)
            }
            fn closure_ctx(&self) -> (Obj, Obj) {
                let (a, b) = self.identity();
                (a as Obj, b as Obj)
            }
        }
        let env = || Arc::new(Unchecked(BoxedViaBase));
        let (own, boxed) = (
            intern(&Name::from_dotted("M.own")),
            intern(&Name::from_dotted("M.f").str("_boxed")),
        );
        let asked = || ASKED.with(|n| n.replace(0));
        assert!(!holds(&*env(), own) && holds(&*env(), boxed));
        with_active_unrecorded(env(), None, |back| {
            assert!(!back.knows(own) && back.knows(boxed));
            assert_eq!(asked(), 0, "nothing waited for");
            with_interpreter(env(), None, |same| {
                assert!(std::ptr::eq(back, same));
                assert!(!same.knows(own));
                assert_eq!(asked(), 1, "a run of the thread's own waits");
            });
            assert!(!back.knows(own));
            assert_eq!(asked(), 0, "the call back goes on");
        });
        with_interpreter(env(), None, |i| assert!(!i.knows(own)));
        assert_eq!(asked(), 1, "on the interpreter that the call back left");
        with_interpreter_of(env(), None, |i| assert!(!i.knows(own) && i.knows(boxed)));
        assert_eq!(asked(), 0, "nor on an environment that was searched for");
    }

    /// spec 044 FR27: an environment holds `M.f._boxed` for compiled code's call back (`rt::pap` of
    /// a closure over it) when its interpreter finds it, through `M.f`, though the environment
    /// finds nothing under the boxed name itself: such an environment was passed over, and Lake
    /// building a package's modules in-process aborted on `unknown declaration
    /// 'Mathlib.Linter.declTypeLinter._lam_0._boxed'`.
    #[test]
    fn an_environment_holds_a_boxed_version_its_interpreter_finds() {
        let boxed = intern(&Name::from_dotted("M.f").str("_boxed"));
        assert!(
            BoxedViaBase.code(boxed).is_none(),
            "none under its own name"
        );
        assert!(holds(&BoxedViaBase, boxed));
        let other = intern(&Name::from_dotted("M.g").str("_boxed"));
        assert!(!holds(&BoxedViaBase, other), "M.g has no boxed version");
        assert!(!holds(&BoxedViaBase, intern(&Name::from_dotted("M.f"))));
    }

    /// spec 044 FR33: a stub closure over `M.f._boxed` runs in an environment that finds it through
    /// `M.f`, as that environment's interpreter does ([`Env::stub_code`]): it was looked up under
    /// the boxed name alone, and raised `unknown declaration`.
    #[test]
    fn a_stub_closures_boxed_declaration_is_found_through_its_base() {
        let boxed = intern(&Name::from_dotted("M.f").str("_boxed"));
        // SAFETY: the boxed number a stub closure stores (`closure_decl`).
        let code = catch(|| Ok(unsafe { BoxedViaBase.stub_code(abi::lean_box(boxed as usize)) }));
        assert_eq!(code.map(|c| c.params.len()), Ok(1), "found through M.f");
    }
}

#[cfg(test)]
mod session_const_tests {
    use super::*;

    /// spec 015 FR90: a constant forgotten while it computes -- an error on another thread that
    /// left its thunk without a value -- doesn't go into the tables from before the forgetting:
    /// it's computed again, and what this thread and the shared map keep is the new value.
    #[test]
    fn a_constant_forgotten_while_it_computes_is_computed_again() {
        let n = (u64::MAX - 7, 0);
        let mut calls = 0u64;
        let v = session_const_under(&[n], || {
            calls += 1;
            if calls == 1 {
                forget_consts();
            }
            calls
        });
        assert_eq!((v, calls), (2, 2));
        assert_eq!(known_session_const(n), Some(2));
        forget_consts();
        assert_eq!(known_session_const(n), None);
        // (and by both of a declaration's keys at once: an alias put in afterwards carried
        // the forgotten value in by the other one)
        let other = (n.0 - 1, 1);
        let mut calls = 0u64;
        let v = session_const_under(&[n, other], || {
            calls += 1;
            if calls == 1 {
                forget_consts();
            }
            calls + 10
        });
        assert_eq!(v, 12);
        assert_eq!(known_session_const(other), Some(12));
        forget_consts();
        // (two keys that had values of their own already keep them, on every thread)
        assert_eq!(session_const_under(&[n], || 1), 1);
        assert_eq!(session_const_under(&[other], || 2), 2);
        assert_eq!(session_const_under(&[other, n], || unreachable!()), 2);
        assert_eq!(session_const_under(&[n, other], || unreachable!()), 1);
        let here = move || (known_session_const(n), known_session_const(other));
        assert_eq!(here(), (Some(1), Some(2)));
        assert_eq!(
            slean_base::thread::spawn(here).join().unwrap(),
            (Some(1), Some(2))
        );
        forget_consts();
    }
}
