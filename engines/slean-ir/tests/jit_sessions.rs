//! spec 044 FR27: code compiled just in time in a process running sessions reads each session's
//! own value of a constant. Compiled code is shared by every session (it belongs to the
//! declaration), and a constant may hold its session's `[init]` values (FR5), so the value it reads
//! is the calling session's, which the interpreter computes the first time that session reads it;
//! the environment a session records for compiled code's calls back into the interpreter on its
//! other threads is the environment's shared copy, and a session that recorded none calls back
//! with the one a session recorded last.

use slean_base::toolchain::Toolchain;
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Once};

use slean_ir::abi::{self, Obj};
use slean_ir::code::{Code, FnId, HERE, ReadFrom, SeenModule, World, intern, name_of, worlds};
use slean_ir::interp::{Env, SharedEnv};
use slean_ir::jit::{Jit, JitEnv};
use slean_ir::name::Name;
use slean_ir::types::{
    Arg, CtorInfo, Decl, DeclInfo, Expr, ExternEntry, FnBody, Instr, IrType, LitObj, LitVal, Param,
    Terminal,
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
    codes: Codes,
}

/// The code of each declaration, made once.
type Codes = Arc<Mutex<HashMap<Name, Arc<Code>>>>;

/// The codes of the declarations every environment of these tests imports ([`decls`]): one of each,
/// whichever environment finds it, as an imported declaration has in a process running sessions.
fn imported() -> Codes {
    static CODES: std::sync::OnceLock<Codes> = std::sync::OnceLock::new();
    CODES.get_or_init(Default::default).clone()
}

impl Env for Decls {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        let n = name_of(f);
        let d = self.decls.get(n)?;
        let mut codes = self.codes.lock().unwrap();
        Some(
            codes
                .entry(n.clone())
                .or_insert_with(|| Arc::new(slean_ir::code::compile(d).unwrap()))
                .clone(),
        )
    }
    fn stock_links(&self, _: &Name) -> bool {
        true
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
            codes: self.codes.clone(),
        }))
    }
}

/// The shared copies [`Decls`] made ([`Env::shared`]).
static SHARED_COPIES: AtomicUsize = AtomicUsize::new(0);

impl JitEnv for Decls {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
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
        abi::load_toolchain(&Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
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
            hold_init: hold,
            own_process: |_, _| Ok(()),
            free_elsewhere: drop,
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
        codes: imported(),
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
        codes: imported(),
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
        codes: imported(),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: imported(),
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
        codes: imported(),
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
/// compiled code: the process aborted with every session it ran); its value is still the
/// running session's.
#[test]
fn compiled_code_reads_a_declaration_its_sessions_environment_lacks() {
    setup();
    let env = Arc::new(Decls {
        decls: decls(),
        codes: imported(),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: imported(),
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
        codes: imported(),
    });
    slean_ir::interp::with_interpreter(holder, None, |_| ());
    // The running session's recorded environment lacks it.
    bind(29);
    let mut without = decls();
    without.remove(&Name::from_dotted("Test.c"));
    let lacking: Arc<dyn Env> = Arc::new(Decls {
        decls: without,
        codes: imported(),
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
        codes: imported(),
    });
    // The environment the code calls back with, gone once compiled (the handle only refers to it).
    let compiling: Arc<SharedEnv> = Arc::new(Decls {
        decls: decls(),
        codes: imported(),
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
        codes: imported(),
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
                codes: imported(),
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
        let (decls, codes) = (self.decls.decls.clone(), self.decls.codes.clone());
        Some(Arc::new(IdEnv {
            id: self.id,
            decls: Decls { decls, codes },
        }))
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
    let holder = slean_ir::interp::kept_envs()
        .find(|e| slean_ir::interp::holds(&**e, f))
        .map(|e| e.identity());
    bind(0);
    assert_eq!(
        session,
        Some((5202, 0)),
        "the session's environment lacks it"
    );
    assert_eq!(holder, Some((5201, 0)), "its import holds it");
}

impl JitEnv for IdEnv {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.decls.body(f)
    }
}

/// An environment of the identity `id` whose declarations have the names every one of these
/// environments gives its own, for another value `n`: the constant `Twice.c := n`, `Twice.h x := n`,
/// `Twice.read x := Twice.c` and `Twice.call x := Twice.h x`; those of the module being elaborated.
/// (`Twice` with the first digits of `id`, a test's own: code of one name is compiled by one thread
/// at a time.)
fn twice(id: usize, n: usize) -> Arc<IdEnv> {
    twice_in(id, n, HERE)
}

/// The name of `s` in the environments of the test `id` belongs to ([`twice`]).
fn twice_name(id: usize, s: &str) -> Name {
    Name::from_dotted(&format!("Twice{}.{s}", id / 100))
}

/// The function `s` of these environments, of one parameter, or the constant, whose value is `e`.
fn twice_decl(id: usize, s: &str, params: usize, e: Expr) -> (Name, Arc<Decl>) {
    let x = Param {
        x: 1,
        borrow: true,
        ty: IrType::Object,
    };
    let name = twice_name(id, s);
    let d = Decl::Fdecl {
        name: name.clone(),
        params: vec![x; params],
        ty: IrType::Object,
        body: FnBody {
            instrs: vec![Instr::Vdecl(2, IrType::Object, e)],
            term: Terminal::Ret(Arg::Var(2)),
        },
        info: info(2),
    };
    (name, Arc::new(d))
}

/// [`twice`], its declarations in the world `world`: an imported module's.
fn twice_in(id: usize, n: usize, world: World) -> Arc<IdEnv> {
    let name = |s: &str| twice_name(id, s);
    let lit = Expr::Lit(
        LitVal::Num(slean_ir::types::Nat::Small(n as u64)),
        LitObj::default(),
    );
    let decl = |s: &str, params: usize, e: Expr| twice_decl(id, s, params, e);
    let decls = HashMap::from([
        decl("c", 0, lit.clone()),
        decl("h", 1, lit),
        decl("read", 1, Expr::Fap(name("c"), vec![])),
        decl("call", 1, Expr::Fap(name("h"), vec![Arg::Var(1)])),
    ]);
    let codes = decls.iter().map(|(name, d)| {
        let mut code = slean_ir::code::compile(d).unwrap();
        code.world = world;
        (name.clone(), Arc::new(code))
    });
    let codes = Arc::new(Mutex::new(codes.collect()));
    Arc::new(IdEnv {
        id,
        decls: Decls { decls, codes },
    })
}

/// A module an environment imports, for [`worlds`].
fn module(name: &str, version: usize, imports: &[&str]) -> SeenModule {
    let id = |m: &str| intern(&Name::from_dotted(m));
    SeenModule {
        name: id(name),
        version: Some([version; 2].map(ReadFrom::Object).into()),
        imports: imports.iter().map(|m| id(m).into()).collect(),
        taken: Vec::new(),
        also: Vec::new(),
        library: 0,
        shown: false,
    }
}

/// The world of a module that imports nothing, another for each `n`.
fn world(n: usize) -> World {
    worlds(&[module("Twice.Alone", n, &[])])[0]
}

/// `Twice.<f>` of `env`, compiled as the interpreter compiles it once it ran often.
fn compiled_hot(env: &Arc<IdEnv>, f: &str) -> extern "C" fn(Obj) -> Obj {
    let code = env.code(intern(&twice_name(env.id, f))).expect("its code");
    slean_ir::jit::compile_hot(env.clone(), &code, &|_| None);
    let jit = code.jit_code().expect("compiled");
    // SAFETY: native code of a function taking and returning an object, kept for the process.
    unsafe { std::mem::transmute::<usize, extern "C" fn(Obj) -> Obj>(jit.unboxed) }
}

/// spec 015 FR75: two declarations of one name in one session (what two `#eval`s, or two
/// alternatives of `first`, compile): code compiled from each reads its own constant, whichever ran
/// first, and whichever environment the interpreter that runs it is on.
#[test]
fn compiled_code_reads_the_constant_its_own_environment_gives() {
    setup();
    bind(60);
    let (a, b) = (twice(6001, 1), twice(6002, 2));
    let (of_a, of_b) = (compiled_hot(&a, "read"), compiled_hot(&b, "read"));
    let x = abi::lean_box(0);
    let read = [of_a, of_b, of_a, of_b].map(|f| abi::lean_unbox(f(x)));
    bind(61);
    let on_the_other = slean_ir::interp::with_interpreter(b, None, |_| abi::lean_unbox(of_a(x)));
    bind(0);
    assert_eq!(read, [1, 2, 1, 2]);
    assert_eq!(on_the_other, 1);
}

/// spec 015 FR75: a constant that two environments of the file share, where a function that it calls is another one in
/// each (it was compiled again in one that is dropped): compiled code reads the value that the constant has in its own
/// environment, whichever code of the session read it first.
#[test]
fn a_shared_constant_has_the_value_its_readers_environment_gives_it() {
    setup();
    bind(71);
    let (mut a, mut b) = (twice(7101, 1), twice(7102, 2));
    let calls = Expr::Fap(twice_name(7101, "h"), vec![Arg::Erased]);
    let reads = Expr::Fap(twice_name(7101, "held"), vec![]);
    for (name, d) in [
        twice_decl(7101, "held", 0, calls),
        twice_decl(7101, "one", 1, reads.clone()),
        twice_decl(7101, "two", 1, reads),
    ] {
        let code = Arc::new(slean_ir::code::compile(&d).unwrap());
        for env in [&mut a, &mut b] {
            let its = &mut Arc::get_mut(env).expect("nobody else's").decls;
            its.decls.insert(name.clone(), d.clone());
            let mut codes = its.codes.lock().unwrap();
            codes.insert(name.clone(), code.clone());
        }
    }
    let (of_a, of_b) = (compiled_hot(&a, "one"), compiled_hot(&b, "two"));
    let x = abi::lean_box(0);
    let read = [of_a, of_b, of_a, of_b].map(|f| abi::lean_unbox(f(x)));
    bind(0);
    assert_eq!(read, [1, 2, 1, 2]);
}

/// spec 015 FR75: compiled code calls the function the environment it was compiled in gives, not the
/// one of that name in the environment of the interpreter that runs it; also once the session has
/// gone on from its own environment, which nothing else keeps (a closure over the code of an
/// alternative of `first` that failed).
#[test]
fn compiled_code_calls_the_function_its_own_environment_gives() {
    setup();
    bind(62);
    let (a, b) = (twice(6201, 1), twice(6202, 2));
    let (of_a, of_b) = (compiled_hot(&a, "call"), compiled_hot(&b, "call"));
    drop(a);
    let x = abi::lean_box(0);
    let called = slean_ir::interp::with_interpreter(b, None, |_| {
        [of_a, of_b, of_a].map(|f| abi::lean_unbox(f(x)))
    });
    bind(0);
    assert_eq!(called, [1, 2, 1]);
}

/// spec 015 FR75: a function that was not looked up when the code calling it was compiled is the one
/// the caller's module means also once that environment is gone: what an environment gives that
/// has the caller itself, not what the running session's own has under the name.
#[test]
fn a_function_not_looked_up_yet_is_its_callers_modules() {
    setup();
    bind(63);
    let first = twice_in(6301, 1, world(6301));
    let of_first = compiled_hot(&first, "call");
    drop(first);
    slean_ir::interp::forget_session(63);
    bind(64);
    let import: Arc<dyn Env> = twice_in(6302, 1, world(6301));
    slean_ir::interp::note_bound_session_env(&import);
    let x = abi::lean_box(0);
    let v = slean_ir::interp::with_interpreter(twice_in(6303, 2, world(6303)), None, |_| {
        abi::lean_unbox(of_first(x))
    });
    bind(0);
    assert_eq!(v, 1);
}

/// spec 015 FR73, spec 044 FR21: code compiled in an ended session reads its constants and calls its functions
/// in a session whose import extends that one's, with a module that the code's own imports privately. It
/// raised `unknown declaration`: the code's module has another world there. The session keeps the constant
/// for the code, whatever it imports later.
#[test]
fn code_of_a_kept_import_runs_where_its_module_has_more_of_its_imports() {
    setup();
    let m = || module("Kept.M", 8, &["Kept.P"]);
    let without = worlds(&[m()])[0];
    let with = worlds(&[m(), module("Kept.P", 16, &[])])[0];
    assert_ne!(without, with);
    let import = |env: Arc<IdEnv>| {
        let env: Arc<dyn Env> = env;
        slean_ir::interp::note_bound_session_env(&env);
    };
    bind(67);
    let first = twice_in(6701, 1, without);
    let [reads, calls] = ["read", "call"].map(|f| compiled_hot(&first, f));
    drop(first);
    slean_ir::interp::forget_session(67);
    bind(68);
    import(twice_in(6702, 1, with));
    let x = abi::lean_box(0);
    let ran = [reads, calls].map(|f| abi::lean_unbox(f(x)));
    for k in 3..9 {
        import(twice_in(6700 + k, k, world(6700 + k)));
    }
    let read_again = abi::lean_unbox(reads(x));
    bind(0);
    assert_eq!(ran, [1, 1]);
    assert_eq!(read_again, 1);
}

/// spec 015 FR75: a function that compiled code did not look up is, with the environment that compiled the
/// code gone, what the running session's import gives, for that session alone where the code's module has
/// more of its imports there: the next session's has another version of them.
#[test]
fn what_an_import_with_more_gives_stays_its_sessions() {
    use slean_ir::interp::{Named, session_env, with_interpreter_giving};
    setup();
    let m = || module("Kept.N", 8, &["Kept.Q"]);
    let without = worlds(&[m()])[0];
    let [call, h] = ["call", "h"].map(|f| intern(&twice_name(6900, f)));
    let caller = twice_in(6901, 1, without).code(call).expect("its code");
    let d = Named::new(h, None, Some((call, caller)));
    let ran = [1, 2].map(|version| {
        let with = worlds(&[m(), module("Kept.Q", version, &[])])[0];
        bind(68 + version as u64);
        let import: Arc<dyn Env> = twice_in(6901 + version, version, with);
        slean_ir::interp::note_bound_session_env(&import);
        let run = with_interpreter_giving(
            &d,
            "a test",
            || None,
            session_env,
            |i| i.call_values(h, &[abi::lean_box(0) as u64]),
        );
        bind(0);
        abi::lean_unbox(run as Obj)
    });
    assert_eq!(ran, [1, 2]);
}

/// spec 044 FR33: a closure over an interpreted function whose session ended, which a kept import holds, runs
/// its own module's function, whatever the session imported or ran on since: programs import environments
/// that have another module's function of that name.
#[test]
fn a_closure_of_an_ended_session_runs_its_modules_function() {
    setup();
    let h = intern(&twice_name(7000, "h"));
    let m = || module("Kept.R", 8, &["Kept.S"]);
    let without = worlds(&[m()])[0];
    let with = worlds(&[m(), module("Kept.S", 16, &[])])[0];
    // (even numbers: an odd one is a registered environment's)
    let import = |env: Arc<IdEnv>| {
        let env: Arc<dyn Env> = env;
        slean_ir::interp::note_bound_session_env(&env);
    };
    bind(72);
    let made = twice_in(7002, 1, without);
    let c = slean_ir::interp::with_interpreter(made, None, |i| i.pap(h, &mut []));
    slean_ir::interp::forget_session(72);
    bind(73);
    import(twice_in(7004, 1, with));
    for k in 2..9 {
        import(twice_in(7002 + 2 * k, k, world(7000 + k)));
    }
    slean_ir::interp::with_interpreter(twice_in(7020, 9, world(7009)), None, |_| ());
    let ran = apply(c);
    bind(0);
    assert_eq!(ran, 1);
}

/// spec 015 FR9: a closure that one session made runs others of its in a session after it, on an evaluation that knows their environment by the first one's
/// number alone; and meanwhile the session that made them ends, so that the number is nobody's any more. They go straight into their functions' code, and
/// `SLEAN_DEBUG=recheck` finds that it's the evaluation which they would run on otherwise, too.
#[test]
fn a_closure_of_another_session_goes_straight_in_on_the_right_evaluation() {
    const NAME: &str = "a_closure_of_another_session_goes_straight_in_on_the_right_evaluation";
    if std::env::var("SLEAN_DEBUG").is_err() {
        // (the switch is read once: a process of its own has it)
        let mut own = std::process::Command::new(std::env::current_exe().expect("this program"));
        let own = own.args(["--exact", NAME]).env("SLEAN_DEBUG", "recheck");
        let out = own.output().expect("it runs");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
    setup();
    let name = |f: &str| Name::from_dotted(&format!("Runs.{f}"));
    let object = |x| Param {
        x,
        borrow: false,
        ty: IrType::Object,
    };
    // `both f g x := g (f x)`, `runs f x := f x` and `same x := x`
    let decl = |f: &str, params: u32, does: &[Expr]| {
        let last = params + does.len() as u32;
        let instrs = (params + 1..).zip(does);
        let d = Decl::Fdecl {
            name: name(f),
            params: (1..=params).map(object).collect(),
            ty: IrType::Object,
            body: FnBody {
                instrs: instrs
                    .map(|(x, e)| Instr::Vdecl(x, IrType::Object, e.clone()))
                    .collect(),
                term: Terminal::Ret(Arg::Var(last)),
            },
            info: info(last),
        };
        (name(f), Arc::new(d))
    };
    let ap = |f, x| Expr::Ap(f, vec![Arg::Var(x)]);
    let decls = [
        decl("both", 3, &[ap(1, 3), ap(2, 4)]),
        decl("runs", 2, &[ap(1, 2)]),
        decl("same", 1, &[]),
    ];
    let env = Arc::new(IdEnv::new(7602, HashMap::from(decls)));
    let [both, runs, same] = ["both", "runs", "same"].map(|f| intern(&name(f)));
    for f in [both, runs, same] {
        let code = env.code(f).expect("its code");
        slean_ir::jit::compile_hot(env.clone(), &code, &|_| None);
        assert_eq!(code.jit_code().map(|jit| jit.tells), Some(f != same));
    }
    /// A function of C's, by which the session that made the closures ends.
    extern "C" fn ends(x: Obj) -> Obj {
        slean_ir::interp::forget_session(76);
        x
    }
    bind(76);
    let c = slean_ir::interp::with_interpreter(env, None, |i| {
        let [once, twice] = [(); 2].map(|()| {
            let inner = i.pap(same, &mut []);
            i.pap(runs, &mut [inner])
        });
        // SAFETY: a new closure over a function that takes and gives an object.
        let ends = unsafe { abi::lean_alloc_closure(ends as *mut std::ffi::c_void, 1, 0) };
        let then = i.pap(both, &mut [ends, twice]);
        i.pap(both, &mut [once, then])
    });
    bind(77);
    let ran = apply(c);
    bind(0);
    assert_eq!(ran, 1);
}

/// spec 044 FR33, FR34: a closure over a function of the module that its session elaborated, or of a module
/// whose version nothing tells, knows it by its name: the session's import has it before what the session
/// ran on last.
#[test]
fn a_closure_that_knows_its_function_by_name_asks_the_import_first() {
    setup();
    for (ids, unknown) in [(7100, false), (7200, true)] {
        let h = intern(&twice_name(ids, "h"));
        let mut m = module("Kept.T", 0, &[]);
        m.version = None;
        let its = if unknown { worlds(&[m])[0] } else { HERE };
        bind(74);
        let made = twice_in(ids + 2, 1, its);
        let c = slean_ir::interp::with_interpreter(made, None, |i| i.pap(h, &mut []));
        slean_ir::interp::forget_session(74);
        bind(75);
        let import: Arc<dyn Env> = twice_in(ids + 4, 1, HERE);
        slean_ir::interp::note_bound_session_env(&import);
        slean_ir::interp::with_interpreter(twice(ids + 6, 2), None, |_| ());
        let ran = apply(c);
        slean_ir::interp::forget_session(75);
        bind(0);
        assert_eq!(ran, 1, "{unknown}");
    }
}

/// spec 015 FR75: code whose calls back need the environment of an import runs whatever the session
/// imports later: code compiled in the session, and code compiled in another one that its interpreter
/// entered.
#[test]
fn an_import_whose_compiled_code_ran_is_kept() {
    setup();
    let import = |env: &Arc<IdEnv>| {
        let env: Arc<dyn Env> = env.clone();
        slean_ir::interp::note_bound_session_env(&env);
    };
    let x = abi::lean_box(0);
    bind(65);
    let first = twice_in(6501, 1, world(6501));
    import(&first);
    let of_first = compiled_hot(&first, "call");
    let IdEnv { decls, .. } = &*first;
    let (decls, codes) = (decls.decls.clone(), decls.codes.clone());
    drop(first);
    let more = |ids: usize| {
        for k in 2..9 {
            import(&twice_in(ids + k, k, world(6500 + k)));
        }
    };
    more(6500);
    let compiled_here = abi::lean_unbox(of_first(x));
    slean_ir::interp::forget_session(65);
    bind(66);
    let again = Arc::new(IdEnv {
        id: 6551,
        decls: Decls { decls, codes },
    });
    import(&again);
    let call = intern(&twice_name(6500, "call"));
    let entered = slean_ir::interp::with_interpreter(again.clone(), None, |i| {
        i.call_values(call, &[x as u64])
    });
    drop(again);
    more(6560);
    let compiled_there = abi::lean_unbox(of_first(x));
    bind(0);
    assert_eq!((compiled_here, entered as Obj), (1, abi::lean_box(1)));
    assert_eq!(compiled_there, 1);
}

/// The test's declarations as an environment registered for the process (`register_env`, its
/// number `.0`): a stub closure made on it carries that number, and runs on it. How often it was asked
/// for the function of one is counted in `.2`.
struct Registered(AtomicUsize, Decls, Arc<AtomicUsize>);

impl Registered {
    /// `decls` registered: the environment, its number set.
    fn new(decls: HashMap<Name, Arc<Decl>>) -> Arc<Registered> {
        let env = Arc::new(Registered(
            AtomicUsize::new(0),
            Decls {
                decls,
                codes: imported(),
            },
            Default::default(),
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
                codes: self.1.codes.clone(),
            },
            self.2.clone(),
        )))
    }
    unsafe fn stub_code(&self, o: Obj) -> Arc<Code> {
        self.2.fetch_add(1, Ordering::Relaxed);
        self.code(abi::lean_unbox(o) as FnId).unwrap()
    }
}

impl JitEnv for Registered {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.1.body(f)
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

/// The function a closure runs.
fn function_of(closure: Obj) -> usize {
    // SAFETY: a live closure.
    unsafe { (*(closure as *const abi::lean_closure_object)).m_fun as usize }
}

/// The closure `c` applied to one more argument, the one it lacks.
fn apply(c: Obj) -> usize {
    // SAFETY: a live closure, with a reference for the call.
    unsafe {
        abi::lean_inc(c);
        abi::lean_unbox(abi::lean_apply_n(c, 1, [abi::lean_box(1)].as_mut_ptr()))
    }
}

/// `<name>.f x y := x` and `<name>.mk x := pap <name>.f x`, in an environment of their own.
fn makes_closures(name: &str) -> (Arc<Registered>, [Name; 2]) {
    let names = ["f", "mk"].map(|s| Name::from_dotted(&format!("{name}.{s}")));
    let param = |x| Param {
        x,
        borrow: false,
        ty: IrType::Object,
    };
    let decl = |name: &Name, params, instrs, result| {
        let d = Decl::Fdecl {
            name: name.clone(),
            params,
            ty: IrType::Object,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(result)),
            },
            info: info(2),
        };
        (name.clone(), Arc::new(d))
    };
    let pap = Expr::Pap(names[0].clone(), vec![Arg::Var(1)]);
    let env = Registered::new(HashMap::from([
        decl(&names[0], vec![param(1), param(2)], vec![], 1),
        decl(
            &names[1],
            vec![param(1)],
            vec![Instr::Vdecl(2, IrType::Object, pap)],
            2,
        ),
    ]));
    (env, names)
}

/// The entry of `f`, compiled as the interpreter compiles it once it ran often.
fn entry_of(env: &Arc<Registered>, f: &Name) -> usize {
    let code = env.code(intern(f)).unwrap();
    slean_ir::jit::compile_hot(env.clone(), &code, &|_| None);
    code.jit_code().expect("compiled").unboxed
}

/// spec 015 FR86: saved, a closure over code compiled just in time is the interpreter's own over the same
/// function, with the same arguments, in the environment that compiled it.
#[test]
fn a_closure_over_compiled_code_is_saved_as_the_interpreters() {
    setup();
    bind(0);
    let (env, [f, _]) = makes_closures("Saved");
    let entry = entry_of(&env, &f);
    let made = slean_ir::interp::with_interpreter(env, None, |i| {
        i.pap(intern(&f), &mut [abi::lean_box(7)])
    });
    assert_eq!(function_of(made), entry);
    // SAFETY: live closures.
    let saved = |c| unsafe { slean_ir::interp::stub_of_compiled(c) };
    let stub = saved(made).expect("a closure of the interpreter's");
    assert!(slean_ir::interp::is_stub_fn(function_of(stub)));
    assert_eq!((apply(stub), apply(made)), (7, 7));
    assert!(saved(stub).is_none());
}

/// spec 015 FR85: a closure over a function runs its compiled code, whoever makes the closure and
/// whenever: the interpreter, which found no native code for the function at first; compiled code; and one
/// made before the function was compiled, whose stub looks its function up once.
#[test]
fn a_closure_runs_its_functions_compiled_code_whenever_it_was_made() {
    setup();
    bind(0);
    let (env, [f, mk]) = makes_closures("Late");
    slean_ir::interp::with_interpreter(env.clone(), None, |i| {
        let make = |x: usize| i.call_values(intern(&mk), &[abi::lean_box(x) as u64]) as Obj;
        let early = make(7);
        assert!(slean_ir::interp::is_stub_fn(function_of(early)));
        assert_eq!((apply(early), apply(early)), (7, 7));
        let entry = entry_of(&env, &f);
        let late = [make(8), i.pap(intern(&f), &mut [abi::lean_box(9)])];
        assert_eq!(late.map(function_of), [entry; 2], "the interpreter's");
        assert_eq!((apply(early), late.map(apply)), (7, [8, 9]));
        assert_eq!(env.2.load(Ordering::Relaxed), 1, "looked up once");

        // SAFETY: native code of a function taking and returning an object, kept for the process.
        let native =
            unsafe { std::mem::transmute::<usize, extern "C" fn(Obj) -> Obj>(entry_of(&env, &mk)) };
        let of_native = native(abi::lean_box(10));
        assert_eq!(function_of(of_native), entry, "compiled code's");
        assert_eq!(apply(of_native), 10);
    });
}

/// spec 015 FR85: a closure's function is looked up once where no interpreter is on, too, as with an import's linter: by the one that runs the closure. The thread
/// keeps that one, and what it found.
#[test]
fn a_closures_function_is_looked_up_once_where_no_interpreter_is_on() {
    setup();
    bind(0);
    let (env, [_, mk]) = makes_closures("Alone");
    let made = slean_ir::interp::with_interpreter(env.clone(), None, |i| {
        [7, 8].map(|x| i.call_values(intern(&mk), &[abi::lean_box(x) as u64]) as Obj)
    });
    assert!(
        made.map(function_of)
            .iter()
            .all(|&f| slean_ir::interp::is_stub_fn(f))
    );
    let looked_up = || env.2.load(Ordering::Relaxed);
    assert_eq!(looked_up(), 0);
    assert_eq!((apply(made[0]), looked_up()), (7, 1));
    assert_eq!((made.map(apply), looked_up()), ([7, 8], 1));
}

/// spec 015 FR85: so is the function of each of 40 closures that are called by turns, wherever the objects lie that say which function it is. (There were 16 places for them,
/// and those that had one place sent each other away at every call.)
#[test]
fn closures_that_are_called_by_turns_are_looked_up_once_each() {
    setup();
    bind(0);
    let mut decls = HashMap::new();
    let makers: [Name; 40] = std::array::from_fn(|k| {
        let (its, [_, mk]) = makes_closures(&format!("Turn{k}"));
        decls.extend(its.1.decls.clone());
        mk
    });
    let env = Registered::new(decls);
    slean_ir::interp::with_interpreter(env.clone(), None, |i| {
        let closure = |mk| i.call_values(intern(mk), &[abi::lean_box(7) as u64]) as Obj;
        let all = makers.each_ref().map(closure);
        for _ in 0..3 {
            assert_eq!(all.map(apply), [7; 40]);
        }
    });
    assert_eq!(env.2.load(Ordering::Relaxed), 40);
}

/// How often `At.next` was called, which gives that.
static NEXT: AtomicUsize = AtomicUsize::new(100);

extern "C" fn next_boxed(_: Obj) -> Obj {
    abi::lean_box(NEXT.fetch_add(1, Ordering::Relaxed))
}

/// An environment that is two objects, as one over Lean's is: a closure of the interpreter's that's made there holds those, or in a session its number.
struct OfObjects([usize; 2], Decls);

impl OfObjects {
    /// One of the declarations `decls`, whose codes are `codes`.
    fn new(decls: HashMap<Name, Arc<Decl>>, codes: Codes) -> Arc<OfObjects> {
        // SAFETY: two new objects, which nobody frees.
        let object = || unsafe { abi::lean_alloc_ctor(0, 0, 0) } as usize;
        let env = Arc::new(OfObjects([object(), object()], Decls { decls, codes }));
        all_of_objects().lock().unwrap().push(env.clone());
        env
    }

    fn again(&self) -> OfObjects {
        let Decls { decls, codes } = &self.1;
        let (decls, codes) = (decls.clone(), codes.clone());
        OfObjects(self.0, Decls { decls, codes })
    }
}

fn all_of_objects() -> &'static Mutex<Vec<Arc<OfObjects>>> {
    static ALL: Mutex<Vec<Arc<OfObjects>>> = Mutex::new(Vec::new());
    &ALL
}

impl Env for OfObjects {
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
        self.0.into()
    }
    fn closure_ctx(&self) -> (Obj, Obj) {
        // SAFETY: a reference of the closure's to each, which the test never frees.
        self.0
            .map(|o| unsafe {
                abi::lean_inc(o as Obj);
                o as Obj
            })
            .into()
    }
    fn shared(&self) -> Option<Arc<SharedEnv>> {
        Some(Arc::new(self.again()))
    }
}

impl JitEnv for OfObjects {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        self.1.body(f)
    }
}

/// What the test's closures are of: `At.next ◾`, an extern that gives another number each time; the constant `At.tick := At.next ◾`; `At.look x := At.tick`;
/// `At.twice f x := (f x, f x)`; and `At.mk f := pap At.twice f`.
fn ticks() -> HashMap<Name, Arc<Decl>> {
    let name = |f: &str| Name::from_dotted(&format!("At.{f}"));
    let param = |x, ty| Param {
        x,
        borrow: false,
        ty,
    };
    let object = |x| param(x, IrType::Object);
    // (`first` is what it does before)
    let decl = |f: &str, params: Vec<Param>, first: Option<Instr>, does: Vec<Expr>| {
        let from = params.len() as u32 + 1;
        let last = from + does.len() as u32 - 1;
        let bind = |(x, e)| Instr::Vdecl(x, IrType::Object, e);
        let d = Decl::Fdecl {
            name: name(f),
            params,
            ty: IrType::Object,
            body: FnBody {
                instrs: first
                    .into_iter()
                    .chain((from..).zip(does).map(bind))
                    .collect(),
                term: Terminal::Ret(Arg::Var(last)),
            },
            info: info(last),
        };
        (name(f), Arc::new(d))
    };
    // (each call takes a reference of the closure)
    let inc = Instr::Inc {
        x: 1,
        n: 1,
        check: true,
        persistent: false,
    };
    let next = Decl::Extern {
        name: name("next"),
        params: vec![param(1, IrType::Erased)],
        ty: IrType::Object,
        ext: vec![ExternEntry::Standard(
            Name::from_dotted("c"),
            "jit_sessions_test_next".into(),
        )],
    };
    let ap = || Expr::Ap(1, vec![Arg::Var(2)]);
    let pair = Expr::Ctor(
        CtorInfo {
            name: name("pair"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        },
        vec![Arg::Var(3), Arg::Var(4)],
    );
    HashMap::from([
        (name("next"), Arc::new(next)),
        decl(
            "tick",
            vec![],
            None,
            vec![Expr::Fap(name("next"), vec![Arg::Erased])],
        ),
        decl(
            "look",
            vec![object(1)],
            None,
            vec![Expr::Fap(name("tick"), vec![])],
        ),
        decl(
            "twice",
            vec![object(1), object(2)],
            Some(inc),
            vec![ap(), ap(), pair],
        ),
        decl(
            "mk",
            vec![object(1)],
            None,
            vec![Expr::Pap(name("twice"), vec![Arg::Var(1)])],
        ),
    ])
}

/// The two that `c` gives, a closure over `At.twice` that lacks its last argument.
fn both(c: Obj) -> [usize; 2] {
    // SAFETY: a live closure, with a reference for the call; it gives a constructor object of two scalars.
    unsafe {
        abi::lean_inc(c);
        let r = abi::lean_apply_n(c, 1, [abi::lean_box(1)].as_mut_ptr());
        [0, 1].map(|i| abi::lean_unbox(abi::lean_ctor_get(r, i)))
    }
}

/// spec 015 FR9: a closure over a compiled function that runs a closure is an evaluation's of the environment that it was made in: of the one that's on, where
/// that's of the same one, which it goes straight into; else of one of its own, and then both calls of what it runs are in that. So it is whoever made it,
/// the interpreter or compiled code, in a session and without one, and once it's saved.
#[test]
fn a_closure_that_holds_its_environment_runs_there() {
    setup();
    abi::register_symbol("l_At_next___boxed", next_boxed as *const () as usize);
    slean_ir::interp::set_lean_env_factory(|a, b| {
        let of = [a as usize, b as usize];
        let all = all_of_objects().lock().unwrap();
        let its = all.iter().find(|e| e.0 == of).expect("of the test's");
        Arc::new(its.again())
    });
    let codes: Codes = Default::default();
    let env = OfObjects::new(ticks(), codes.clone());
    let other = OfObjects::new(ticks(), codes);
    let [look, twice, mk] =
        ["look", "twice", "mk"].map(|f| intern(&Name::from_dotted(&format!("At.{f}"))));
    let entry = |f: FnId| {
        let code = env.code(f).unwrap();
        slean_ir::jit::compile_hot(env.clone(), &code, &|_| None);
        code.jit_code()
    };
    assert!(entry(look).is_none(), "it reads what's another each time");
    entry(twice).expect("compiled");
    let mk = entry(mk).expect("compiled").unboxed;
    // SAFETY: native code of a function that takes and returns an object, kept for the process.
    let mk = unsafe { std::mem::transmute::<usize, extern "C" fn(Obj) -> Obj>(mk) };
    let now = || NEXT.load(Ordering::Relaxed);
    for session in [0, 81] {
        bind(session);
        let made = slean_ir::interp::with_interpreter(env.clone(), None, |i| {
            let looks = || i.pap(look, &mut []);
            let made = [i.pap(twice, &mut [looks()]), mk(looks())];
            // SAFETY: the interpreter's constant.
            let here = abi::lean_unbox(i.load_const(intern(&Name::from_dotted("At.tick"))) as Obj);
            for c in made {
                assert_eq!(slean_ir::interp::context_of(function_of(c)), 2);
                // SAFETY: a live closure.
                let first = unsafe { abi::lean_closure_get(c, 0) };
                assert_eq!(abi::lean_is_scalar(first), session != 0, "its number");
                assert_eq!(both(c), [here; 2], "in the evaluation that's on");
            }
            made
        });
        for c in made {
            let next = now();
            assert_eq!(both(c), [next; 2], "in one of its own");
            slean_ir::interp::with_interpreter(other.clone(), None, |i| {
                let tick = intern(&Name::from_dotted("At.tick"));
                let theirs = abi::lean_unbox(i.load_const(tick) as Obj);
                assert_eq!(both(c), [theirs + 1; 2], "not in another environment's");
            });
            // SAFETY: a live closure.
            let saved =
                unsafe { slean_ir::interp::stub_of_compiled(c) }.expect("the interpreter's");
            assert!(slean_ir::interp::is_stub_fn(function_of(saved)));
            let next = now();
            assert_eq!(both(saved), [next; 2], "in one of its own, too");
            slean_ir::interp::with_interpreter(env.clone(), None, |i| {
                let tick = intern(&Name::from_dotted("At.tick"));
                let here = abi::lean_unbox(i.load_const(tick) as Obj);
                assert_eq!([both(c), both(saved)], [[here; 2]; 2], "a later one");
            });
        }
    }
    bind(0);
}
