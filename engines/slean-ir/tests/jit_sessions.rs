//! spec 044 FR27: code compiled just in time in a process running sessions reads each session's
//! own value of a constant. Compiled code is shared by every session (it belongs to the
//! declaration), and a constant may hold its session's `[init]` values (FR5), so the value it reads
//! is the calling session's, which the interpreter computes the first time that session reads it;
//! the environment a session records for compiled code's calls back into the interpreter on its
//! other threads is the environment's shared copy, and a session that recorded none calls back
//! with the one a session recorded last.

use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Once};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, intern, name_of};
use slean_ir::interp::{Env, SharedEnv};
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Arg, Decl, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, Param, Terminal,
};

thread_local! {
    /// The session the test binds to this thread (0: none).
    static SESSION: Cell<u64> = const { Cell::new(0) };
}

fn bound_session() -> u64 {
    SESSION.with(Cell::get)
}

/// A session's reference: the test's values live as long as the process.
unsafe fn hold(_: usize) {}

/// The boxed version of `Test.tag`, the extern the constant reads, which the interpreter calls
/// (its module's compiled `l_Test_tag___boxed`): ten times the bound session.
extern "C" fn session_tag_boxed(_: Obj) -> Obj {
    abi::lean_box(bound_session() as usize * 10)
}

/// The declarations of the test, each compiled once, so that, as in a process running sessions,
/// every interpreter and every session runs the same code.
struct Decls {
    decls: HashMap<Name, Arc<Decl>>,
    codes: Mutex<HashMap<Name, Arc<Code>>>,
}

impl Env for Decls {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        let n = name_of(f);
        let d = self.decls.get(&n)?;
        let mut codes = self.codes.lock().unwrap();
        Some(
            codes
                .entry(n)
                .or_insert_with(|| Arc::new(slean_ir::code::compile(d).unwrap()))
                .clone(),
        )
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
        (abi::lean_box(0) as usize, abi::lean_box(0) as usize)
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        (abi::lean_box(0), abi::lean_box(0))
    }
    fn shared(&self) -> Option<Arc<SharedEnv>> {
        SHARED_COPIES.fetch_add(1, Ordering::Relaxed);
        Some(Arc::new(Decls {
            decls: self.decls.clone(),
            codes: Mutex::new(HashMap::new()),
        }))
    }
}

/// The shared copies [`Decls`] made ([`Env::shared`]).
static SHARED_COPIES: AtomicUsize = AtomicUsize::new(0);

impl JitEnv for Decls {
    fn decl(&self, f: &Name) -> Option<Arc<Decl>> {
        self.decls.get(f).cloned()
    }
}

fn info(max_var: u32) -> DeclInfo {
    DeclInfo {
        sorry_dep: None,
        max_jp: 0,
        max_var,
    }
}

/// `Test.tag (x_1 : ◾) : obj` (the extern), `Test.c : obj := Test.tag ◾` (the constant) and
/// `Test.f (x_1 : obj) : obj := Test.c` (the function compiled).
fn decls() -> HashMap<Name, Arc<Decl>> {
    let tag = Name::from_dotted("Test.tag");
    let c = Name::from_dotted("Test.c");
    let f = Name::from_dotted("Test.f");
    let mut m = HashMap::new();
    m.insert(
        tag.clone(),
        Arc::new(Decl::Extern {
            name: tag.clone(),
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::Erased,
            }],
            ty: IrType::Object,
            ext: vec![ExternEntry::Standard(
                Name::from_dotted("c"),
                "jit_sessions_test_tag".into(),
            )],
        }),
    );
    m.insert(
        c.clone(),
        Arc::new(Decl::Fdecl {
            name: c.clone(),
            params: vec![],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(
                    1,
                    IrType::Object,
                    Expr::Fap(tag, vec![Arg::Erased]),
                )],
                term: Terminal::Ret(Arg::Var(1)),
            },
            info: info(1),
        }),
    );
    m.insert(
        f.clone(),
        Arc::new(Decl::Fdecl {
            name: f.clone(),
            params: vec![Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(2, IrType::Object, Expr::Fap(c, vec![]))],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: info(2),
        }),
    );
    m
}

/// spec 044 FR27: one compiled function, run by two sessions in turn on one thread and again on
/// another, returns each session's own value of the constant it reads, and the same value to a
/// session reading it twice.
/// The runtime, the extern's boxed version and the session hooks, set once for the process (a
/// process running sessions sets its hooks before any code is compiled).
fn setup() {
    static INIT: Once = Once::new();
    INIT.call_once(|| {
        abi::load_toolchain(&abi::toolchain_dir().expect("Lean v4.36.0 toolchain"))
            .expect("load libleanshared");
        // SAFETY: the runtime is loaded; initialized once.
        unsafe { abi::lean_initialize_runtime_module() };
        abi::register_symbol(
            "l_Test_tag___boxed",
            session_tag_boxed as *const () as usize,
        );
        abi::set_session_hooks(abi::SessionHooks {
            id: bound_session,
            hold,
        });
    });
}

/// Binds session `session` to this thread as slean-rt's binding does: the hook's number, and the
/// interpreter's session caches told (spec 003 FR22).
fn bind(session: u64) {
    SESSION.with(|s| s.set(session));
    slean_base::session_cache::follow(session);
}

#[test]
fn compiled_code_reads_each_sessions_constants() {
    setup();
    let env = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    let f = Name::from_dotted("Test.f");
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), env.clone()).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("Test.f compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .map(|&(_, a)| a)
        .expect("Test.f's address");
    // SAFETY: `Test.f`'s native code takes and returns an object (its parameter borrowed), and
    // `jit` keeps it alive.
    let run = |session: u64| -> usize {
        bind(session);
        let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
        abi::lean_unbox(f(abi::lean_box(0)))
    };
    assert_eq!(run(1), 10, "session 1 reads its own value");
    assert_eq!(run(2), 20, "session 2 reads its own value, not session 1's");
    assert_eq!(run(1), 10, "session 1 reads the value it read before");
    let other = std::thread::spawn(move || {
        bind(2);
        let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
        abi::lean_unbox(f(abi::lean_box(0)))
    })
    .join()
    .unwrap();
    assert_eq!(other, 20, "session 2's value on another thread");
    drop(jit);
}

/// spec 044 FR27: the environment a session records for compiled code's calls back into the
/// interpreter on its other threads (`session_env`) is the environment's shared copy, whose
/// objects' reference counts are atomic (`Env::shared`), not the copy the session's interpreter
/// keeps for its own thread: those threads take and release references to its objects, and two
/// threads updating a count that is not atomic lose updates and free the object early (a lake
/// building Mathlib in one process crashed so within seconds).
#[test]
fn a_sessions_recorded_environment_is_its_shared_copy() {
    setup();
    let env: Arc<dyn Env> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    let made = SHARED_COPIES.load(Ordering::Relaxed);
    bind(7);
    slean_ir::interp::with_interpreter(env.clone(), None, |_| ());
    let recorded = slean_ir::interp::session_env().expect("session 7's environment");
    bind(0);
    assert_ne!(
        Arc::as_ptr(&recorded) as *const (),
        Arc::as_ptr(&env) as *const (),
        "the session's interpreter's own copy was recorded"
    );
    assert!(
        SHARED_COPIES.load(Ordering::Relaxed) > made,
        "the recorded environment is the shared copy"
    );
}

/// spec 044 FR27: compiled code that a session which recorded no environment runs, once the
/// environment the code was compiled in is gone (an ended session's), reads its constants with the
/// environment a session recorded last, instead of failing ("compiled code called the interpreter
/// after its session ended", which aborted an in-process lake build): its value is still the
/// running session's.
#[test]
fn compiled_code_runs_in_a_session_that_recorded_no_environment() {
    setup();
    let env = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    let f = Name::from_dotted("Test.f");
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), compiling).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("Test.f compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .map(|&(_, a)| a)
        .expect("Test.f's address");
    // Another session records an environment, at top level.
    bind(3);
    let other: Arc<dyn Env> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    slean_ir::interp::with_interpreter(other, None, |_| ());
    // A session that recorded none runs the code.
    bind(9);
    // SAFETY: as in `compiled_code_reads_each_sessions_constants`.
    let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
    let v = abi::lean_unbox(f(abi::lean_box(0)));
    bind(0);
    assert_eq!(v, 90, "session 9's own value");
    drop(jit);
}

/// spec 044 FR27: compiled code that a session runs whose recorded environment lacks a
/// declaration the code reads (another module's environment: `Real.termπ._closed_2`, read by a
/// notation's compiled parser) reads it with an environment that holds it, one another session
/// recorded, instead of raising `unknown declaration` (which no release build unwinds through
/// compiled code: a session server aborted with every session it ran); its value is still the
/// running session's.
#[test]
fn compiled_code_reads_a_declaration_its_sessions_environment_lacks() {
    setup();
    let env = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    let f = Name::from_dotted("Test.f");
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), compiling).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("Test.f compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .map(|&(_, a)| a)
        .expect("Test.f's address");
    // A session records an environment that holds the constant.
    bind(25);
    let holder: Arc<dyn Env> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    slean_ir::interp::with_interpreter(holder, None, |_| ());
    // The running session's recorded environment lacks it.
    bind(29);
    let mut without = decls();
    without.remove(&Name::from_dotted("Test.c"));
    let lacking: Arc<dyn Env> = Arc::new(Decls {
        decls: without,
        codes: Mutex::new(HashMap::new()),
    });
    slean_ir::interp::with_interpreter(lacking, None, |_| ());
    // SAFETY: as in `compiled_code_reads_each_sessions_constants`.
    let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
    let v = abi::lean_unbox(f(abi::lean_box(0)));
    bind(0);
    assert_eq!(v, 290, "session 29's own value");
    drop(jit);
}

/// spec 044 FR33: compiled code's call back in a session that recorded no environment runs on the
/// one a session recorded last without recording it as the running session's: recorded so, another
/// session's environment answered the running session's later call backs, and lacked the
/// declarations of its own imports (a cold in-process Lake build of Mathlib aborted on `unknown
/// declaration '…_lam_0._boxed'`).
#[test]
fn compiled_codes_call_back_records_no_environment_as_the_sessions() {
    setup();
    let env = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    let f = Name::from_dotted("Test.f");
    let _ = intern(&f);
    let mut jit = Jit::new(env.clone(), compiling).expect("a JIT");
    let compiled = jit
        .compile_unregistered(std::slice::from_ref(&f))
        .expect("Test.f compiled");
    let addr = compiled
        .iter()
        .find(|(n, _)| *n == f)
        .map(|&(_, a)| a)
        .expect("Test.f's address");
    // Another session records an environment, at top level.
    bind(50);
    let other: Arc<dyn Env> = Arc::new(Decls {
        decls: decls(),
        codes: Mutex::new(HashMap::new()),
    });
    slean_ir::interp::with_interpreter(other, None, |_| ());
    // A session that recorded none runs the code, which calls back for the constant.
    bind(51);
    // SAFETY: as in `compiled_code_reads_each_sessions_constants`.
    let f: extern "C" fn(Obj) -> Obj = unsafe { std::mem::transmute(addr) };
    let v = abi::lean_unbox(f(abi::lean_box(0)));
    let recorded = slean_ir::interp::session_env();
    bind(0);
    assert_eq!(v, 510, "session 51's own value");
    assert!(
        recorded.is_none(),
        "session 51 recorded no environment of its own"
    );
    drop(jit);
}

/// The test's declarations (`decls`, or none) as an environment of identity `(id, 0)`, its shared
/// copies the same: environments whose identities differ, as a session's import and a base's do.
struct IdEnv {
    id: usize,
    decls: Decls,
}

impl IdEnv {
    fn new(id: usize, decls: HashMap<Name, Arc<Decl>>) -> IdEnv {
        IdEnv {
            id,
            decls: Decls {
                decls,
                codes: Mutex::new(HashMap::new()),
            },
        }
    }
}

impl Env for IdEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.decls.code(f)
    }
    fn symbol_stem(&self, f: &Name) -> String {
        self.decls.symbol_stem(f)
    }
    fn export_name(&self, f: &Name) -> Option<String> {
        self.decls.export_name(f)
    }
    fn has_init_attr(&self, f: &Name) -> bool {
        self.decls.has_init_attr(f)
    }
    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.decls.regular_init_fn_name(f)
    }
    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.decls.sorry_dep(f)
    }
    fn main_returns_uint32(&self) -> bool {
        false
    }
    fn identity(&self) -> (usize, usize) {
        (self.id, 0)
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        (abi::lean_box(0), abi::lean_box(0))
    }
    fn shared(&self) -> Option<Arc<SharedEnv>> {
        Some(Arc::new(IdEnv::new(self.id, self.decls.decls.clone())))
    }
}

/// spec 044 FR34: a session's import environment answers compiled code's call back for a
/// declaration of its imports after the session's interpreter ran at top level on an environment
/// lacking it, which became the session's: a session extending an import base had the base's
/// environment become its own after its import recorded the extension, and a cold in-process Lake
/// build of Mathlib v4.37 aborted on `unknown declaration 'Mathlib.Linter.declTypeLinter._lam_0._boxed'`.
#[test]
fn a_sessions_import_environment_answers_its_call_backs() {
    setup();
    let f = intern(&Name::from_dotted("Test.f"));
    bind(52);
    // The session's import, which holds `Test.f`.
    let import: Arc<dyn Env> = Arc::new(IdEnv::new(5201, decls()));
    slean_ir::interp::note_bound_session_env(&import);
    // Its interpreter then runs at top level on an environment without it (a base's).
    let other: Arc<dyn Env> = Arc::new(IdEnv::new(5202, HashMap::new()));
    slean_ir::interp::with_interpreter(other, None, |_| ());
    let session = slean_ir::interp::session_env().map(|e| e.identity());
    let holder = slean_ir::interp::holder_of(f).map(|e| e.identity());
    bind(0);
    assert_eq!(
        session,
        Some((5202, 0)),
        "the session's environment lacks it"
    );
    assert_eq!(holder, Some((5201, 0)), "its import holds it");
}

/// The test's declarations as an environment registered for the process (`register_env`, its
/// number `.0`): a stub closure made on it carries that number, and runs on it.
struct Registered(AtomicUsize, Decls);

impl Registered {
    /// `decls` registered: the environment, its number set.
    fn new(decls: HashMap<Name, Arc<Decl>>) -> Arc<Registered> {
        let env = Arc::new(Registered(
            AtomicUsize::new(0),
            Decls {
                decls,
                codes: Mutex::new(HashMap::new()),
            },
        ));
        let i = slean_ir::interp::register_env(env.clone());
        env.0.store(i, Ordering::Relaxed);
        env
    }
}

impl Env for Registered {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        self.1.code(f)
    }
    fn symbol_stem(&self, f: &Name) -> String {
        self.1.symbol_stem(f)
    }
    fn export_name(&self, n: &Name) -> Option<String> {
        self.1.export_name(n)
    }
    fn has_init_attr(&self, n: &Name) -> bool {
        self.1.has_init_attr(n)
    }
    fn regular_init_fn_name(&self, n: &Name) -> Option<Name> {
        self.1.regular_init_fn_name(n)
    }
    fn sorry_dep(&self, n: &Name) -> Option<Name> {
        self.1.sorry_dep(n)
    }
    fn main_returns_uint32(&self) -> bool {
        false
    }
    fn identity(&self) -> (usize, usize) {
        let i = self.0.load(Ordering::Relaxed);
        (abi::lean_box(i) as usize, abi::lean_box(0) as usize)
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        (
            abi::lean_box(self.0.load(Ordering::Relaxed)),
            abi::lean_box(0),
        )
    }
    fn shared(&self) -> Option<Arc<SharedEnv>> {
        Some(Arc::new(Registered(
            AtomicUsize::new(self.0.load(Ordering::Relaxed)),
            Decls {
                decls: self.1.decls.clone(),
                codes: Mutex::new(HashMap::new()),
            },
        )))
    }
}

/// spec 044 FR27: a stub closure run at top level runs on the environment it was made in, without
/// recording that environment as the bound session's: a closure in a state sessions share (a macro
/// table of an import base) holds another session's environment, or an import's first modules',
/// which lacks the declarations of the session's own imports, and compiled code calling back with
/// it raised `unknown declaration` (Lake building a package's modules in-process aborted).
#[test]
fn a_stub_closure_leaves_the_sessions_recorded_environment() {
    setup();
    // `Test.mk (x_1 : obj) : obj := pap Test.f`: a closure over `Test.f`, which has no native code.
    let mk = Name::from_dotted("Test.mk");
    let mut with_mk = decls();
    with_mk.insert(
        mk.clone(),
        Arc::new(Decl::Fdecl {
            name: mk.clone(),
            params: vec![Param {
                x: 1,
                borrow: true,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Pap(Name::from_dotted("Test.f"), vec![]),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
            info: info(2),
        }),
    );
    let made_in = Registered::new(with_mk);
    // Made with no session bound, so that nothing records `made_in`.
    bind(0);
    let closure = slean_ir::interp::with_interpreter(made_in.clone(), None, |i| {
        i.call_values(intern(&mk), &[abi::lean_box(0) as u64])
    }) as Obj;
    // The session's own environment, recorded by its first run at top level.
    let own = Registered::new(decls());
    bind(41);
    slean_ir::interp::with_interpreter(own.clone(), None, |_| ());
    let mut args = [abi::lean_box(0)];
    // SAFETY: a closure of arity one, given one owned argument (a scalar).
    let v = abi::lean_unbox(unsafe { abi::lean_apply_n(closure, 1, args.as_mut_ptr()) });
    let recorded = slean_ir::interp::session_env().expect("session 41's environment");
    bind(0);
    assert_eq!(
        v, 410,
        "session 41's own value, through the closure's environment"
    );
    assert_eq!(
        recorded.identity(),
        own.identity(),
        "the session's environment, not the closure's"
    );
}
