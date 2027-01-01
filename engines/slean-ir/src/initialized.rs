//! spec 015 FR101: the values that this process's initializers gave to `[init]` constants without native code
//! ([`crate::interp::run_init`]). A constant is known by its module, and a module can be built again before the process
//! imports it again. So each value is kept with the build of the constant's module, and with the initializer that gave it: an
//! import that has another one runs that, and each environment reads what its own build's gave.

use crate::code::{Code, FnId, FxMap, FxSet, HERE, World, has_all_of, intern};
use crate::interp::Env;
use crate::name::{Name, Owner};
use crate::own;
use crate::types::Decl;
use slean_base::sync::{Mutex, OnceLock, RwLock};
use slean_rt_core::init_did::Did;
use std::cell::RefCell;
use std::sync::Arc;

/// The modules that an environment imports, each in the build that it has there, but for those of Lean's own library: these
/// are the same for a whole process. Who holds it doesn't hold the environment, and the program may free the modules'
/// regions (spec 003 FR17): from then on they have no code.
pub trait Builds: Send + Sync {
    /// The world of the module `m`, if it's one of them.
    fn world(&self, m: FnId) -> Option<World>;
    /// Whether several modules have a function of the name `f`: then only the imports of the code that names it say which
    /// one it means.
    fn is_shared(&self, f: &Name) -> bool;
    /// The declaration of the function `f` that the module `m` has.
    fn declared(&self, m: FnId, f: &Name) -> Option<Arc<Decl>>;
    /// The function that the module `m` has as the initializer of its constant `c`.
    fn initializer(&self, m: FnId, c: &Name) -> Option<Name>;
}

/// An initializer that ran.
struct Ran {
    /// The world that the constant's module had there.
    world: World,
    by: Name,
    builds: Arc<dyn Builds>,
    /// The constant's value, boxed, persistent or the session's; or why there is none.
    gave: Result<usize, String>,
    did: Did,
    /// Whether the constant's initializer is the same code in other worlds of its module, once asked for.
    known: Mutex<FxMap<World, bool>>,
}

/// The initializers that ran in a session (spec 044 FR5), or outside any, by the constant that each is for, whose name says its module ([`Env::whose`]): the last one last. Nothing where
/// none did, which costs whoever asks no lock.
#[derive(Default)]
pub(crate) struct Its(OnceLock<RwLock<FxMap<Name, Vec<Arc<Ran>>>>>);

impl Its {
    /// Those that ran for the constant whose name is `whose`, if any did.
    fn of(&self, whose: &Name) -> Option<Vec<Arc<Ran>>> {
        self.0.get()?.read().unwrap().get(whose).cloned()
    }
}

/// The constant `code` of an environment, as its module declares it there.
struct Constant<'a> {
    env: &'a dyn Env,
    code: &'a Code,
    /// Its name, which says its module.
    whose: Name,
    /// Its module; `None` for one of Lean's own library, which is the same in every environment.
    home: Option<FnId>,
}

impl<'a> Constant<'a> {
    /// `None` for one of the module being elaborated, and for a loaded library's, which has its value there.
    fn of(env: &'a dyn Env, code: &'a Code) -> Option<Constant<'a>> {
        let whose = env.whose(code.id);
        let home = match whose.owner() {
            Some(Owner::Library) => None,
            Some(Owner::Module(m)) if code.world > HERE => Some(m),
            _ => return None,
        };
        Some(Constant {
            env,
            code,
            whose,
            home,
        })
    }

    /// The initializers that ran for it in the bound session, or, when none did, outside any.
    fn ran(&self) -> Vec<Arc<Ran>> {
        own::find(|own| own.ran.of(&self.whose)).unwrap_or_default()
    }

    /// Whether `r` is what initializes it here: in the same build of its module, or one whose initializer for it is the same
    /// code.
    fn has(&self, r: &Ran) -> bool {
        let here = self.code.world;
        let Some(home) = self.home.filter(|_| !has_all_of(here, r.world)) else {
            return true;
        };
        if let Some(&known) = r.known.lock().unwrap().get(&here) {
            return known;
        }
        let is_same = |now: Arc<dyn Builds>| {
            let name = self.code.name.plain();
            let type_in = |b: &dyn Builds| Some(b.declared(home, &name)?.result_type().clone());
            let (Some(then), Some(ty)) = (type_in(&*r.builds), type_in(&*now)) else {
                return false;
            };
            let by = now.initializer(home, &name);
            then == ty && by.is_some_and(|by| self.is_the_same((&*r.builds, &r.by), (&*now, &by)))
        };
        // (the program may have freed what that import had, or do so meanwhile)
        let now = self.env.builds();
        let same = now.is_some_and(|now| slean_base::regions::reading(|| is_same(now)));
        r.known.lock().unwrap().insert(here, same);
        same
    }

    /// Whether the function `then` of the build `before` and `by`, which its module has here, are the same code, whatever
    /// names Lean made up for it: with every function that they call but for those of Lean's own library, and with what
    /// initializes each constant that they read. (What they read of a file or of a reference isn't asked.)
    fn is_the_same(
        &self,
        (before, then): (&dyn Builds, &Name),
        (now, by): (&dyn Builds, &Name),
    ) -> bool {
        let mut met: FxSet<(FnId, Name, Name)> = FxSet::default();
        let mut todo = Vec::new();
        // Whether `f` before is `g` now: two functions named in one place of the code. Those of a module that was built again
        // are to be compared.
        let mut are_one = |(f, g): (Name, Name), todo: &mut Vec<(FnId, Name, Name)>| {
            if before.is_shared(&f) || now.is_shared(&g) {
                return false;
            }
            let m = match self.env.whose(intern(&g)).owner() {
                Some(Owner::Library) => return f == g,
                Some(Owner::Module(m)) => m,
                _ => return false,
            };
            let (Some(then), Some(here)) = (before.world(m), now.world(m)) else {
                return false;
            };
            if has_all_of(here, then) {
                return f == g;
            }
            if met.insert((m, f.clone(), g.clone())) {
                todo.push((m, f, g));
            }
            true
        };
        let mut one = are_one((then.clone(), by.clone()), &mut todo);
        while one && let Some((m, f, g)) = todo.pop() {
            let (was, is) = (before.declared(m, &f), now.declared(m, &g));
            let (Some(was), Some(is)) = (was, is) else {
                return false;
            };
            let ((was, mut calls), (is, mut calls_now)) = (without_names(&was), without_names(&is));
            // (a constant that an initializer sets has no value of its own)
            calls.extend(before.initializer(m, &f));
            calls_now.extend(now.initializer(m, &g));
            one = was == is
                && calls.len() == calls_now.len()
                && calls
                    .into_iter()
                    .zip(calls_now)
                    .all(|pair| are_one(pair, &mut todo));
        }
        one
    }
}

/// `d` without its own name and those of the functions that it calls, and those.
fn without_names(d: &Decl) -> (Decl, Vec<Name>) {
    let (mut it, mut calls) = (d.clone(), Vec::new());
    if let Decl::Fdecl { body, .. } = d {
        body.callees(&mut calls);
    }
    it.map_callees(&|_, _| Name::anonymous());
    it.rename(Name::anonymous());
    (it, calls)
}

/// The value of the constant `code` in `env`, `Err` with why it has none; `None` when no initializer ran for it.
pub(crate) fn given(env: &dyn Env, code: &Code) -> Option<Result<usize, String>> {
    // (where none ran for anything, nobody asks whose this one is)
    own::find(|own| own.ran.0.get().map(|_| ()))?;
    let c = Constant::of(env, code)?;
    let ran = c.ran();
    if let Some(its) = ran.iter().find(|r| c.has(r)) {
        return Some(its.gave.clone());
    }
    // (a constant that has none here has its body)
    let has_one = !ran.is_empty() && env.has_init_attr(&code.name);
    has_one.then(|| {
        Err(
            "its module was built again with another initializer, which this process hasn't run"
                .to_string(),
        )
    })
}

/// spec 043 FR39: the values that initializers gave to constants in the bound session, or outside any, by their addresses: each with the constant's name.
pub fn values() -> Vec<(usize, Name)> {
    let of = |its: &Its| {
        let all = its.0.get()?.read().unwrap();
        let last = |(whose, ran): (&Name, &Vec<Arc<Ran>>)| {
            let gave = ran.last()?.gave.as_ref().ok()?;
            Some((*gave, whose.plain()))
        };
        Some(all.iter().filter_map(last).collect::<Vec<_>>())
    };
    let all = RefCell::new(Vec::new());
    own::find(|own| {
        all.borrow_mut().extend(of(&own.ran).unwrap_or_default());
        None::<()>
    });
    all.into_inner()
}

/// What ran of the initializers of a constant ([`crate::interp::init_ran`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum InitRan {
    /// The one that its module has here, or one that does the same.
    Its,
    /// Such a one, which registered something; and since then another build's, whose registration took the place of that.
    Replaced,
    /// None, or only those of other builds, of which the last one did this.
    Not(Did),
}

/// What ran for the constant `code` as `env` has it.
pub fn has_run(env: &dyn Env, code: &Code) -> InitRan {
    let Some(c) = Constant::of(env, code) else {
        return InitRan::Its;
    };
    let ran = c.ran();
    match ran.iter().position(|r| c.has(r)) {
        Some(i) if ran[i].did.registered && i + 1 < ran.len() => InitRan::Replaced,
        Some(_) => InitRan::Its,
        None => InitRan::Not(ran.last().map_or_else(Did::default, |r| r.did)),
    }
}

/// Keeps what the function `by`, run as the initializer of the constant `code`, gave in `env`, its value or why it failed,
/// and what else it `did`. The first value stays, as in stock Lean's `g_init_globals->insert`: `runInit` is anybody's to
/// call. (Of a module that was built again, one that fails is no more than an import's error: the next import runs it again.)
pub(crate) fn note(env: &dyn Env, code: &Code, by: &Name, gave: Result<usize, String>, did: Did) {
    let (Some(c), Some(builds)) = (Constant::of(env, code), env.builds()) else {
        return;
    };
    let before = c.ran();
    let its = before.iter().find(|r| c.has(r));
    let stays = match its {
        Some(r) => r.gave.is_ok() || gave.is_err(),
        None => gave.is_err() && !before.is_empty(),
    };
    if stays {
        return;
    }
    let r = Ran {
        world: code.world,
        by: by.plain(),
        builds,
        gave: gave.map_err(|why| format!("its initializer failed: {why}")),
        did,
        known: Default::default(),
    };
    own::with(|own| {
        let mut ran = own.ran.0.get_or_init(Default::default).write().unwrap();
        let of = ran.entry(c.whose.clone()).or_default();
        // (one that failed outside any session stays there)
        if let Some(failed) = its {
            of.retain(|r| !Arc::ptr_eq(r, failed));
        }
        of.push(Arc::new(r));
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi;
    use crate::code::{ReadFrom, SeenModule, compile, name_of, worlds};
    use crate::interp::{forget_session, session_stub_tests::bind};
    use crate::types::{Arg, DeclInfo, Expr, FnBody, Instr, IrType, LitVal, Nat, Terminal};

    /// A module in the build `nth`: its functions, without parameters, each with what it returns; and which of them
    /// initializes each `[init]` constant.
    #[derive(Clone)]
    struct Module {
        name: &'static str,
        nth: usize,
        functions: Vec<(&'static str, IrType, Expr)>,
        inits: Vec<(&'static str, &'static str)>,
    }

    fn name(s: &str) -> Name {
        Name::from_dotted(&format!("InitializedTests.{s}"))
    }

    fn number(n: u64) -> Expr {
        Expr::Lit(LitVal::Num(Nat::Small(n)), Default::default())
    }

    fn call(f: &str) -> Expr {
        Expr::Fap(name(f), Vec::new())
    }

    fn module(name: &'static str, nth: usize) -> Module {
        let (functions, inits) = (Vec::new(), Vec::new());
        Module {
            name,
            nth,
            functions,
            inits,
        }
    }

    impl Module {
        fn with(mut self, f: &'static str, gives: Expr) -> Module {
            self.functions.push((f, IrType::Object, gives));
            self
        }

        /// The constant `c`, set by `by`, which returns what `gives` says.
        fn constant(mut self, c: &'static str, by: &'static str, gives: Expr) -> Module {
            self.inits.push((c, by));
            self.with(c, number(0)).with(by, gives)
        }

        fn has(&self, f: &Name) -> Option<&(&'static str, IrType, Expr)> {
            self.functions.iter().find(|(g, ..)| name(g) == f.plain())
        }
    }

    /// The environment that imports these modules, each of which imports those before it. `lean.f` is a function of Lean's
    /// own library.
    #[derive(Clone)]
    struct Imports(Vec<Module>);

    fn imports<const N: usize>(modules: [Module; N]) -> Imports {
        abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .unwrap();
        Imports(modules.to_vec())
    }

    impl Imports {
        fn worlds(&self) -> Vec<World> {
            let id = |m: &Module| intern(&name(m.name));
            let seen = self.0.iter().enumerate().map(|(i, m)| SeenModule {
                name: id(m),
                version: Some((ReadFrom::Object(8 * m.nth), ReadFrom::Object(16))),
                imports: self.0[..i].iter().map(|m| id(m).into()).collect(),
                taken: Vec::new(),
                also: Vec::new(),
                library: 0,
                shown: false,
            });
            worlds(&seen.collect::<Vec<_>>())
        }

        fn constant(&self) -> Arc<Code> {
            self.code(intern(&name("c"))).expect("the constant")
        }

        fn given(&self) -> Result<usize, String> {
            given(self, &self.constant()).unwrap_or_else(|| Err("none ran".to_string()))
        }

        fn has_run(&self) -> InitRan {
            has_run(self, &self.constant())
        }

        /// The initializer of `c` ran, gave it `gave`, and did what `did` says.
        fn ran(&self, gave: Result<usize, &str>, did: Did) {
            let code = self.constant();
            let home = (self.0.iter()).find(|m| m.has(&code.name).is_some());
            let by = home.and_then(|m| self.initializer(intern(&name(m.name)), &code.name));
            note(self, &code, &by.unwrap(), gave.map_err(String::from), did);
        }
    }

    impl Builds for Imports {
        fn world(&self, m: FnId) -> Option<World> {
            let at = self.0.iter().position(|x| intern(&name(x.name)) == m)?;
            Some(self.worlds()[at])
        }
        fn is_shared(&self, f: &Name) -> bool {
            self.0.iter().filter(|m| m.has(f).is_some()).count() > 1
        }
        fn declared(&self, m: FnId, f: &Name) -> Option<Arc<Decl>> {
            let m = self.0.iter().find(|x| intern(&name(x.name)) == m)?;
            let (_, ty, gives) = m.has(f)?;
            Some(Arc::new(Decl::Fdecl {
                name: f.clone(),
                params: Vec::new(),
                ty: ty.clone(),
                body: FnBody {
                    instrs: vec![Instr::Vdecl(1, ty.clone(), gives.clone())],
                    term: Terminal::Ret(Arg::Var(1)),
                },
                info: DeclInfo {
                    max_var: 1,
                    ..Default::default()
                },
            }))
        }
        fn initializer(&self, m: FnId, c: &Name) -> Option<Name> {
            let m = self.0.iter().find(|x| intern(&name(x.name)) == m)?;
            let by = m.inits.iter().find(|(d, _)| name(d) == c.plain())?.1;
            Some(name(by))
        }
    }

    impl Env for Imports {
        fn code(&self, f: FnId) -> Option<Arc<Code>> {
            let f = name_of(f);
            let at = self.0.iter().position(|m| m.has(&f).is_some())?;
            let d = self.declared(intern(&name(self.0[at].name)), &f)?;
            let mut code = compile(&*d).unwrap();
            code.world = self.worlds()[at];
            Some(Arc::new(code))
        }
        fn whose(&self, f: FnId) -> Name {
            let plain = name_of(f);
            match self.0.iter().find(|m| m.has(plain).is_some()) {
                Some(m) => plain.of(Owner::Module(intern(&name(m.name)))),
                None if name("lean").is_prefix_of(plain) => plain.of(Owner::Library),
                None => plain.clone(),
            }
        }
        fn builds(&self) -> Option<Arc<dyn Builds>> {
            Some(Arc::new(self.clone()))
        }
        fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
            let by = |m: &Module| self.initializer(intern(&name(m.name)), f);
            self.0.iter().find_map(by)
        }
        fn has_init_attr(&self, f: &Name) -> bool {
            self.regular_init_fn_name(f).is_some()
        }
        fn symbol_stem(&self, f: &Name) -> String {
            f.to_string()
        }
        fn export_name(&self, _: &Name) -> Option<String> {
            None
        }
        fn sorry_dep(&self, _: &Name) -> Option<Name> {
            None
        }
        fn main_returns_uint32(&self) -> bool {
            false
        }
        fn identity(&self) -> (usize, usize) {
            (0, 0)
        }
        fn closure_ctx(&self) -> (abi::Obj, abi::Obj) {
            (abi::lean_box(0), abi::lean_box(0))
        }
    }

    fn none() -> InitRan {
        InitRan::Not(Did::default())
    }

    /// It has another initializer than any that ran.
    fn is_changed(of: &Imports) {
        let why = of.given().unwrap_err();
        let said = "another initializer, which this process hasn't run";
        assert!(why.contains(said) && of.has_run() != InitRan::Its, "{why}");
    }

    /// spec 015 FR101: two modules' constants of one name have a value each, of two imports as of one.
    #[test]
    fn a_constant_has_what_its_own_modules_initializer_gave() {
        let one = imports([module("One", 1).constant("c", "mk", number(1001))]);
        let two = imports([module("Two", 1).constant("c", "mk", number(2002))]);
        assert_eq!(one.has_run(), none());
        one.ran(Ok(1), Did::default());
        assert_eq!((one.given(), one.has_run()), (Ok(1), InitRan::Its));
        assert_eq!(
            (two.given(), two.has_run()),
            (Err("none ran".into()), none())
        );
        two.ran(Ok(2), Did::default());
        assert_eq!((one.given(), two.given()), (Ok(1), Ok(2)));
        // (`runInit` is anybody's to call: the first value stays)
        one.ran(Ok(3), Did::default());
        assert_eq!(one.given(), Ok(1));
    }

    /// spec 015 FR101: a module that was built again keeps what its initializer gave where that is the same code, whatever
    /// names Lean made up for its functions. Where it's another, or the constant's type is, the old value is never given: the
    /// new initializer's is, once it ran.
    #[test]
    fn a_module_built_again_has_the_value_of_the_initializer_it_has() {
        let build = |nth, by, helper, n| {
            let c = module("Again", nth).constant("c", by, call(helper));
            c.with(helper, number(n))
        };
        let first = imports([build(1, "init_1", "five_1", 5)]);
        let did = || Did {
            number: 7,
            wrote: true,
            ..Did::default()
        };
        first.ran(Ok(5), did());
        assert_eq!(first.given(), Ok(5));
        let renamed = imports([build(2, "init_2", "five_2", 5).with("other", number(9))]);
        assert_eq!((renamed.given(), renamed.has_run()), (Ok(5), InitRan::Its));

        let changed = imports([build(3, "init_1", "five_1", 6)]);
        is_changed(&changed);
        assert_eq!(changed.has_run(), InitRan::Not(did()));
        changed.ran(Err("it is there already"), Did::default());
        is_changed(&changed);
        assert_eq!(
            changed.has_run(),
            InitRan::Not(did()),
            "again at the next import"
        );
        changed.ran(Ok(6), Did::default());
        assert_eq!((changed.given(), first.given()), (Ok(6), Ok(5)));
        assert_eq!(
            (changed.has_run(), first.has_run()),
            (InitRan::Its, InitRan::Its)
        );

        let mut other_type = build(4, "init_1", "five_1", 5);
        other_type.functions[0].1 = IrType::UInt8;
        is_changed(&imports([other_type]));
        let mut ordinary = build(5, "init_1", "five_1", 5);
        ordinary.inits.clear();
        assert_eq!(
            imports([ordinary]).given(),
            Err("none ran".into()),
            "its body is its value"
        );
    }

    /// spec 015 FR101: an initializer is another one where a function of another module that it calls is, or what
    /// initializes a constant that it reads, or a constant of another module; and the same where these were only built again.
    /// Lean's own library is the same for a whole process.
    #[test]
    fn an_initializer_is_known_with_all_that_it_calls() {
        let of = |nth: usize, under: Module, over: Module| {
            let (under, over) = (Module { nth, ..under }, Module { nth: 1, ..over });
            imports([under, over])
        };
        let calls = || module("CallsOver", 1).constant("c", "init", call("f"));
        let f = |n: u64| {
            module("CallsUnder", 1)
                .with("f", call("g"))
                .with("g", number(n))
        };
        of(1, f(1), calls()).ran(Ok(1), Did::default());
        assert_eq!(of(2, f(1).with("more", number(1)), calls()).given(), Ok(1));
        is_changed(&of(3, f(2), calls()));

        let reads = || module("ReadsOver", 1).constant("c", "init", call("a"));
        let a = |n: u64| module("ReadsUnder", 1).constant("a", "init_a", number(n));
        of(1, a(5), reads()).ran(Ok(5), Did::default());
        assert_eq!(of(2, a(5).with("more", number(1)), reads()).given(), Ok(5));
        is_changed(&of(3, a(6), reads()));
        is_changed(&of(
            4,
            module("ReadsUnder", 1).with("a", number(0)),
            reads(),
        ));

        let one = |nth, n: u64| {
            let c = module("ReadsOne", nth).constant("c", "init_c", call("a"));
            imports([c.constant("a", "init_a", number(n))])
        };
        one(1, 5).ran(Ok(5), Did::default());
        assert_eq!(one(2, 5).given(), Ok(5));
        is_changed(&one(3, 6));

        let library = |nth, f| imports([module("Leans", nth).constant("c", "init", call(f))]);
        library(1, "lean.f").ran(Ok(5), Did::default());
        assert_eq!(library(2, "lean.f").given(), Ok(5));
        is_changed(&library(3, "lean.g"));

        // Two modules have the name: which one is meant isn't asked.
        let shared = |nth| {
            let c = module("Shared", nth).constant("c", "init", call("f"));
            imports([
                module("One", 1).with("f", number(1)),
                module("Two", 1).with("f", number(1)),
                c,
            ])
        };
        shared(1).ran(Ok(1), Did::default());
        assert_eq!(shared(1).given(), Ok(1));
        is_changed(&shared(2));
    }

    /// spec 044 FR5, FR59: a session has what its own initializers gave, else what those gave that ran outside any, and never another one's. What it had goes with it, and what's outside
    /// stays as it is, whatever a session does.
    #[test]
    fn each_session_has_what_its_own_initializers_gave() {
        let m = imports([module("InSessions", 1).constant("c", "mk", number(1))]);
        let none_ran = || Err("none ran".to_string());
        let failed = |why: &str| Err(format!("its initializer failed: {why}"));
        let in_session = |s: u64| {
            bind(s);
            let found = (m.given(), m.has_run());
            bind(0);
            found
        };
        let ran_in = |s: u64, gave| {
            bind(s);
            m.ran(gave, Did::default());
            bind(0);
        };
        ran_in(901, Ok(1));
        assert_eq!(in_session(901), (Ok(1), InitRan::Its));
        assert_eq!(in_session(902), (none_ran(), none()));
        assert_eq!(in_session(0), (none_ran(), none()));
        ran_in(902, Ok(2));
        ran_in(0, Err("no such file"));
        assert_eq!([901, 902].map(|s| in_session(s).0), [Ok(1), Ok(2)]);
        assert_eq!(in_session(903), (failed("no such file"), InitRan::Its));
        // (one that comes to a value where the one outside had failed)
        ran_in(903, Ok(3));
        assert_eq!(in_session(903).0, Ok(3));
        assert_eq!(in_session(0).0, failed("no such file"));
        forget_session(901);
        assert_eq!(in_session(901).0, failed("no such file"));
        ran_in(0, Ok(4));
        let all = [901, 902, 903, 904, 0].map(|s| in_session(s).0);
        assert_eq!(all, [Ok(4), Ok(2), Ok(3), Ok(4), Ok(4)]);
        for s in 901..=904 {
            forget_session(s);
        }
    }

    /// spec 044 FR59: whoever is at what one session has holds up nobody who works for another one. (With one table for all this stands still.)
    #[test]
    fn who_notes_for_one_session_holds_up_nobody_of_another() {
        let m = imports([module("BesideOthers", 1).constant("c", "mk", number(1))]);
        bind(921);
        m.ran(Ok(1), Did::default());
        bind(0);
        let one = own::of(921);
        let locked = one.ran.0.get().expect("one ran").write().unwrap();
        let (says, told) = std::sync::mpsc::channel();
        slean_base::thread::spawn(move || {
            bind(922);
            m.ran(Ok(2), Did::default());
            let _ = says.send(m.given());
        });
        let said = told.recv_timeout(std::time::Duration::from_secs(60));
        assert_eq!(said, Ok(Ok(2)));
        drop(locked);
        for s in [921, 922] {
            forget_session(s);
        }
    }

    /// spec 015 FR101: where an edit is undone, the first value is the constant's again; but not one that was registered,
    /// as what the other build's initializer registered has its place.
    #[test]
    fn what_was_registered_since_is_told_of() {
        for registered in [false, true] {
            let home = ["Undone", "UndoneRegistered"][usize::from(registered)];
            let build = |nth, n| imports([module(home, nth).constant("c", "init", number(n))]);
            let did = || Did {
                registered,
                ..Did::default()
            };
            build(1, 5).ran(Ok(5), did());
            build(2, 6).ran(Ok(6), did());
            let undone = [build(1, 5), build(3, 5)];
            let says = if registered {
                InitRan::Replaced
            } else {
                InitRan::Its
            };
            assert_eq!(
                undone.each_ref().map(Imports::has_run),
                [says.clone(), says]
            );
            assert_eq!(undone.map(|b| b.given()), [Ok(5), Ok(5)]);
            assert_eq!(
                (build(2, 6).has_run(), build(2, 6).given()),
                (InitRan::Its, Ok(6))
            );
        }
    }

    /// spec 015 FR101: an initializer that fails the first time leaves its constant without a value, and reading that says
    /// why, until one gives it one.
    #[test]
    fn an_initializer_that_failed_is_told_of() {
        let fails = imports([module("Fails", 1).constant("c", "mk", number(1))]);
        fails.ran(Err("no such file"), Did::default());
        assert_eq!(
            fails.given(),
            Err("its initializer failed: no such file".into())
        );
        assert_eq!(fails.has_run(), InitRan::Its, "once");
        fails.ran(Ok(1), Did::default());
        assert_eq!(fails.given(), Ok(1));
    }
}
