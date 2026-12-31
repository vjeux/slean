//! spec 031 FR151: an executable's root runs before its library's `needs` are made, once the modules that it imports are.
//!
//! `needs` of an executable (`needs = ["Lib"]`) are made before anything of it: its source isn't read before that, and where one fails, nothing of it is built. Mostly they are a library of the same
//! package, of which the root imports a few modules. Lake waits for all of it, and the roots, one after the other or together, come behind its last module.
//!
//! **What this does:** a root of an executable that the build is asked for runs its `lean` while its needs are made, as soon as those of its imports are built that anybody else has asked for. What
//! comes of that lies aside. Nobody sees it: nothing of it is written where a module lies, put into the build's store, or told to the monitor. As the module's own turn comes, behind its needs, Lake
//! does all that it does, up to where it would start `lean`; and there that run's result is taken, if it's what `lean` would make of it now ([`Early::taken`]). Else `lean` runs as ever.
//!
//! **That it's the same:** a run's result depends on what it was given and on what it asked of what's outside Lean (proofs/ChangedNames.lean: `same`, of which the module's record has all
//! questions). It was given a command line, variables, a setup file and the text of its source, and it imported packs, each by its contents. All of these are compared, each question is asked again,
//! and one of which nobody can say what it asked (`Record::whole`) isn't taken.
//!
//! **What it can't do:** change anything outside. Its session leaves before any function of its file's own runs and before any effect ([`Session::only_imports_run`], spec 044 FR62), as
//! somebody may do in it what's to be done once, and in an order with the needs. Then it's nothing, and `lean` runs at the module's turn. Nor does it take a slot that a module at its turn waits for:
//! it waits at priority 0, behind all of these.
//!
//! [`Session::only_imports_run`]: slean_rt::session::Session::only_imports_run

#![forbid(unsafe_code)]

use crate::build::ahead::{self, Key};
use crate::build::in_memory::Cx;
use crate::build::job_m::{JobM, Store};
use crate::build::job_monad::{is_done, wait};
use crate::build::lake_workers::{self, Ran};
use crate::build::module_imports::{self, OfLean};
use crate::build::native_slean::{self, Making};
use crate::build::{beyond, common, fetch, infos, job_basic, kept, library, nobodys, package};
use crate::config::config_target::{self, Finds};
use crate::config::module as md;
use crate::util::elog::Failed;
use lean_obj::external::{ExternalClass, ExternalValue};
use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePathApi as _;
use lean_types::init::system::io::{Output, OutputApi as _};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::part::Part;
use slean_base::sync::{Arc, Condvar, LazyLock, Mutex, MutexGuard};
use slean_pack::made_of::{self, Given};
use slean_rt::session::Session;
use std::path::PathBuf;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// What a build knows of its executables' roots; kept in its store.
#[derive(Default)]
struct Its(Mutex<Roots>);

#[derive(Default)]
struct Roots {
    /// The roots of the executables that the build is asked for.
    asked: Vec<Shared<Obj>>,
    /// Those that somebody has looked at. With the job of its source where it waits for a module that nobody has asked for yet: that one is looked at again.
    looked_at: FxHashMap<Key, Option<Shared<Obj>>>,
    /// Those whose turn has come.
    came: FxHashSet<Key>,
    /// All that ever waited for a slot.
    runs: FxHashMap<Key, Arc<Early>>,
    /// The build is over: none begins.
    is_over: bool,
}

impl ExternalValue for Its {}

impl Its {
    fn class() -> ExternalClass<Its> {
        static CLASS: LazyLock<ExternalClass<Its>> = LazyLock::new(ExternalClass::of);
        *CLASS
    }
}

fn with<R>(store: &Store, f: impl FnOnce(&mut Roots) -> R) -> R {
    let its = fetch::kept_in(store, "early", || Its::class().wrap(Its::default()));
    f(&mut lock(
        &Its::class().get(&its).expect("a build's roots").0,
    ))
}

/// The command of a run: the program, its arguments and its variables, but for the one that says where its pack is written.
#[derive(PartialEq)]
struct By(String, Vec<String>, Vec<(String, String)>);

impl By {
    fn of(lean: &str, args: &[String], env: &[(&str, String)]) -> By {
        let is_told =
            |(name, _): &&(&str, String)| *name != slean_base::env::SLEAN_INTERNAL_MADE_AT.name;
        let env = env.iter().filter(is_told);
        let env = env.map(|(name, value)| (name.to_string(), value.clone()));
        By(lean.to_string(), args.to_vec(), env.collect())
    }
}

/// A root's early run.
struct Early {
    by: By,
    given: Given,
    /// What its setup file says. (That's there while it runs, and no longer.)
    setup: String,
    state: Mutex<State>,
    ended: Condvar,
}

enum State {
    /// It waits for a slot.
    Waits,
    /// It runs: its session, once it has one, and whether anybody still wants what comes of it.
    Goes(Option<Arc<Session>>, bool),
    Done(Option<Made>),
    /// Somebody has it, or nobody ever will.
    Over,
}

/// What came of a run: what it said, the pack that it has made, and how many milliseconds it took.
struct Made {
    ran: Ran,
    making: Making,
    ms: u64,
}

impl Early {
    /// Nobody wants it any more: it doesn't begin, or leaves, and what it has made goes.
    fn ends(&self) {
        let (session, _gone) = match &mut *lock(&self.state) {
            State::Goes(session, is_wanted) => {
                *is_wanted = false;
                (session.clone(), None)
            }
            other => (None, Some(std::mem::replace(other, State::Over))),
        };
        if let Some(session) = session {
            let _ = session.is_told_to_leave("nobody wants it");
        }
    }

    /// Its state once it doesn't run, or doesn't any more.
    fn at_rest(&self) -> MutexGuard<'_, State> {
        let state = lock(&self.state);
        let goes = |state: &mut State| matches!(state, State::Goes(..));
        if !matches!(*state, State::Goes(..)) {
            return state;
        }
        drop(state);
        slean_base::desks::rests(|| {
            let state = self.ended.wait_while(lock(&self.state), goes);
            state.unwrap_or_else(|e| e.into_inner())
        })
    }

    /// Runs it; with the slot of a module.
    fn runs(&self, making: Making) {
        /// The run is over, by a panic too. What nobody wants, or has no result, is gone before that's said.
        struct Ends<'a> {
            of: &'a Early,
            making: Option<Making>,
            ran: Option<(Ran, u64)>,
        }
        impl Drop for Ends<'_> {
            fn drop(&mut self) {
                let its = || lock(&self.of.state);
                let ran = self.ran.take();
                let making = self.making.take();
                let made = ran
                    .zip(making)
                    .map(|((ran, ms), making)| Made { ran, making, ms });
                let mut state = its();
                if matches!(*state, State::Goes(_, true)) {
                    *state = State::Done(made);
                } else {
                    drop(state);
                    drop(made);
                    state = its();
                    *state = State::Over;
                }
                drop(state);
                self.of.ended.notify_all();
            }
        }
        match &mut *lock(&self.state) {
            state @ State::Waits => *state = State::Goes(None, true),
            _ => return,
        }
        let mut ends = Ends {
            of: self,
            making: Some(making),
            ran: None,
        };
        let Some(making) = &ends.making else {
            return;
        };
        let begun = |session: &Arc<Session>| match &mut *lock(&self.state) {
            State::Goes(its, is_wanted) => {
                *its = Some(session.clone());
                *is_wanted
            }
            _ => false,
        };
        let By(lean, args, env) = &self.by;
        // (beside the pack, by a name that's told from a user's: `made_of::is_in_the_making`)
        let name = Part::Setup.beside(
            &making
                .made
                .with_file_name(making.own.file_name().unwrap_or_default()),
        );
        let setup = Setup(slean_base::replace::beside(&name));
        let (Some(made), Some(at)) = (making.made.to_str(), setup.0.to_str()) else {
            return;
        };
        crate::plan::obs::mutate("write", &setup.0);
        if std::fs::write(&setup.0, &self.setup).is_err() {
            return;
        }
        let mut args = args.clone();
        if let Some(i) = args.iter().position(|arg| arg == "--setup") {
            args[i + 1] = at.to_string();
        }
        let mut env = env.clone();
        env.push((
            slean_base::env::SLEAN_INTERNAL_MADE_AT.name.into(),
            made.into(),
        ));
        let since = slean_rt::io::mono_ms();
        let ran = lake_workers::run_ahead(lean, &args, &env, &begun);
        let ms = slean_rt::io::mono_ms().saturating_sub(since);
        slean_base::logln!(
            "lake-ahead",
            "{}: ran early: {}",
            making.own.display(),
            ran.as_ref()
                .map_or("left".into(), |ran| ran.exit.to_string())
        );
        // (one that finds errors has no pack, and so nobody knows what it asked)
        ends.ran = ran.filter(|ran| ran.exit == 0).map(|ran| (ran, ms));
    }

    /// What came of it, once it's through, or none; and how long this waited.
    fn takes(&self) -> Option<(Made, u64)> {
        let since = slean_rt::io::mono_ms();
        let mut state = self.at_rest();
        let waited = slean_rt::io::mono_ms().saturating_sub(since);
        match std::mem::replace(&mut *state, State::Over) {
            State::Done(made) => Some((made?, waited)),
            _ => None,
        }
    }
}

/// The setup file of an early run: gone with this.
struct Setup(PathBuf);

impl Drop for Setup {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The build is asked for `infos`: the executables among them.
pub(crate) fn asked_for<'a>(store: &Store, infos: impl Iterator<Item = &'a Obj>) {
    if !kept::is_on() || !native_slean::own_lean() {
        return;
    }
    let exe = |info: &Obj| {
        // (`BuildInfo.facet`, of an executable by its kind)
        let facet = info.ctor().filter(|info| info.tag() == 1)?;
        config_target::is_an_exe(Name::cast_ref(facet.field(1))).then(|| facet.field(2).clone())
    };
    let roots: Vec<_> = (infos.filter_map(exe))
        .map(|exe| Shared::new(config_target::root(exe)))
        .collect();
    if !roots.is_empty() {
        with(store, |its| its.asked.extend(roots));
    }
}

/// Lake is about to wait for `needs`, the job of what's to be made before the module `m`: until that's there, nothing of `m` is asked for, nor of whatever comes behind it. If it's an executable's
/// root it runs early, and so do those of the others that the build is asked for, as far as that's possible by now.
pub(crate) fn while_waiting(m: &Obj, needs: &Obj, cx: &Cx<'_>) {
    if !kept::is_on()
        || !native_slean::own_lean()
        || !ahead::may_begin()
        || is_done(needs)
        || !config_target::is_a_root(m)
        || !ahead::are_lakes(cx.ctx)
    {
        return;
    }
    let left = |its: &mut Roots| {
        let asked = its.asked.iter().map(|m| m.get().clone());
        let all: Vec<Obj> = std::iter::once(m.clone()).chain(asked).collect();
        let is_left = |m: Obj| match its.looked_at.insert(ahead::module_key(&m), None) {
            None => Some((m, None)),
            Some(input) => input.map(|input| (m, Some(input))),
        };
        all.into_iter().filter_map(is_left).collect::<Vec<_>>()
    };
    // (whoever is on Lake's call stack asks for none of this)
    let nobody = Obj::boxed(0);
    let cx = &Cx {
        fetch: fetch::rec_fetch_closure(),
        stack: &nobody,
        ..*cx
    };
    for (m, input) in with(cx.store, left) {
        if let Some(input) = begins(&m, input, cx) {
            with(cx.store, |its| {
                its.looked_at.insert(ahead::module_key(&m), Some(input))
            });
        }
    }
}

/// The value of the job `job`, if it has one.
fn value(job: Obj) -> Option<Obj> {
    let done = wait(job);
    let done = done.ctor().expect("a JobResult");
    (done.tag() == 0).then(|| done.field(0).clone())
}

/// Begins with the root `m`: its source is read, by the job `input` or a new one, and it runs once the modules that it imports are there. Nothing of the module's own is asked of the build's store, which would keep it,
/// but made by itself; and of others only what's in the store. So where nobody has asked for one of them yet the job of the source comes back, and it's to be looked at again.
fn begins(m: &Obj, input: Option<Shared<Obj>>, cx: &Cx<'_>) -> Option<Shared<Obj>> {
    let package = field(field(m, 0), 0);
    let of_lakes_order = ahead::has_targets(m)
        || fetch::has(cx.store, &infos::module_lean_arts(m.clone()))
        || package::may_fetch_build_cache(package, cx.ctx)
        || beyond::is_noted(cx.store, m);
    if of_lakes_order {
        return None;
    }
    let input_job = input.unwrap_or_else(|| Shared::new(module_imports::input_job(m, cx)));
    let input = value(input_job.get().clone())?;
    let (finds, own) = (
        Finds::of(field(cx.ctx, 1)),
        Name::cast_ref(field(package, 2)),
    );
    let is_there = |m: &Obj| {
        fetch::has(cx.store, &infos::module_export_info(m.clone())) && !ahead::is_loaded(m, cx)
    };
    let may_go = LArray::<Obj>::cast_ref(field(&input, 3))
        .iter()
        .all(|import| {
            let name = Name::cast_ref(field(field(import, 0), 0));
            match LOption::<Obj>::cast_ref(field(import, 1)).get() {
                Some(_) => finds.imported(name, Some(own)).iter().all(is_there),
                None => nobodys::is_known(name, field(cx.ctx, 1)),
            }
        });
    if !may_go {
        return Some(input_job);
    }
    let no_log = || LArray::<Obj>::new().into_obj();
    let info_job = module_imports::import_info_of(m, field(&input, 2), cx, no_log()).ok()?;
    let needs = job_basic::nil(LString::new(&library::extra_dep_caption(field(m, 0))));
    let source = crate::build::trace::fields(field(&input, 1)).3;
    let none = LArray::<Obj>::new();
    let of = [needs, input_job.get().clone(), info_job.0];
    let (presetup, _) = module_imports::pre_setup_of(m, of, &none, cx, no_log()).ok()?;
    let m = Shared::new(m.clone());
    let body = move |jm: &mut JobM<'_>, presetup: Obj, _: &LOption<Obj>| {
        prepares(jm, m.get(), &presetup, source)?;
        Ok(Obj::boxed(0))
    };
    let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
    // (nobody waits for this job, nor hears what it says)
    let _ = common::map_job_kind_sync(
        Obj::boxed(0),
        presetup,
        body,
        false,
        cx.fetch.clone(),
        cx.pkg,
        cx.stack,
        cx.store,
        cx.ctx,
        &trace,
    );
    None
}

/// The root `m`, whose imports are there, and whose source has the hash `source`, waits for a slot, if Lake would run it. `presetup` is its own but for the trace of what it needs.
fn prepares(jm: &mut JobM<'_>, m: &Obj, presetup: &Obj, source: u64) -> Result<(), Failed> {
    let args = module_imports::lean_args_of(m);
    let of = (m, presetup);
    if common::artifact_cache_writable(jm, &md::module_pkg(m))
        || !kept::runs_for_sure(jm, of, &args)
    {
        return Ok(());
    }
    let OfLean {
        source: file,
        setup,
        arts,
        lean_path,
        lean,
        ..
    } = module_imports::of_lean(jm, m, presetup)?;
    let Some(making) = Making::early(m) else {
        return Ok(());
    };
    let setup_file = md::setup_file(m.clone());
    let args = args.into_iter().map(LString::from_obj).collect();
    let command = crate::build::actions::command_of(
        (&file, &setup, &setup_file, &arts),
        (&LArray::from_vec(args), &lean_path),
        None,
    );
    // (what's written beside its pack, or made of it later: no record tells of that)
    let has = |flag: &str| command.args.iter().any(|arg| arg == flag);
    if !has("-c") || has("-b") {
        return Ok(());
    }
    let setup = crate::build::actions::setup_text(setup.as_obj(), true);
    making.has_setup(setup.as_str());
    let Some(given) = making.is_given(source) else {
        return Ok(());
    };
    let early = Arc::new(Early {
        by: By::of(lean.to_string().as_str(), &command.args, &command.env),
        given,
        setup: setup.as_str().to_string(),
        state: Mutex::new(State::Waits),
        ended: Condvar::new(),
    });
    let is_wanted = |its: &mut Roots| {
        let key = ahead::module_key(m);
        let is = !its.is_over && !its.came.contains(&key);
        if is {
            its.runs.insert(key, early.clone());
        }
        is
    };
    if with(jm.store(), is_wanted) {
        let lake = slean_rt::session::current();
        lake_workers::enqueue_lean_job(0, move || {
            let _bound = lake.map(slean_rt::session::bind);
            early.runs(making);
        });
    }
    Ok(())
}

/// The turn of the module `m` has come: its early run, if it has one.
pub(crate) fn comes(store: &Store, m: &Obj) -> Option<Turn> {
    if !config_target::is_a_root(m) {
        return None;
    }
    let key = ahead::module_key(m);
    with(store, |its| {
        let early = its.runs.get(&key).cloned();
        its.came.insert(key).then_some(early)?.map(Turn)
    })
}

/// A root's early run, for the module's turn: where it isn't taken it ends with this.
pub(crate) struct Turn(Arc<Early>);

impl Drop for Turn {
    fn drop(&mut self) {
        self.0.ends();
    }
}

impl Turn {
    /// What the run has said, if `lean args` with the variables `env` would do the same now: then its pack is where `making` has it, for a source of the hash `source`. With it how much longer it took than this
    /// has waited for it.
    pub(crate) fn taken(
        &self,
        jm: &JobM<'_>,
        command: (&str, &[String], &[(&str, String)]),
        (making, source): (&Making, u64),
    ) -> Option<(Output, u64)> {
        let said = self.takes(jm, command, (making, source));
        let what = said.as_ref().err().copied().unwrap_or("taken");
        slean_base::logln!(
            "lake-ahead",
            "{}: its early run: {what}",
            making.own.display()
        );
        said.ok()
    }

    /// [`Turn::taken`], or why not.
    fn takes(
        &self,
        jm: &JobM<'_>,
        (lean, args, env): (&str, &[String], &[(&str, String)]),
        (making, source): (&Making, u64),
    ) -> Result<(Output, u64), &'static str> {
        let given = making.is_given(source).ok_or("no setup")?;
        if self.0.given != given {
            return Err("another source or setup");
        }
        if self.0.by != By::of(lean, args, env) {
            return Err("another command");
        }
        let (
            Made {
                ran,
                making: its,
                ms,
            },
            waited,
        ) = self.0.takes().ok_or("none")?;
        let read = made_of::read(&its.made).map_err(|_| "no pack")?;
        let record = read.asked.filter(|record| record.whole.is_empty());
        let record = record.ok_or("nobody knows what it asked")?;
        if read.given != given || !native_slean::names_of(jm.store()).are(&read.packs) {
            return Err("made of something else");
        }
        if kept::moved(jm, &record.in_short()).is_some() {
            return Err("something that it asked is another now");
        }
        let [stdout, stderr] = [ran.stdout, ran.stderr].map(String::from_utf8);
        let (Ok(stdout), Ok(stderr)) = (stdout, stderr) else {
            return Err("it says what's no text");
        };
        slean_base::replace::place(&its.made, &making.made).map_err(|_| "its pack is gone")?;
        let said = Output::mk(ran.exit, LString::new(&stdout), LString::new(&stderr));
        Ok((said, ms.saturating_sub(waited)))
    }
}

/// The build whose store is `store` is over: who runs early still, or has run for nobody, goes. Nothing of it is left behind as this returns: each leaves at once, but for one that writes its pack just now, which
/// ends by itself.
pub(crate) fn ends(store: &Store) {
    if !kept::is_on() {
        return;
    }
    let left = with(store, |its| {
        its.is_over = true;
        std::mem::take(&mut its.runs)
    });
    // order: each ends by itself
    left.values().for_each(|early| early.ends());
    left.values().for_each(|early| drop(early.at_rest()));
}
