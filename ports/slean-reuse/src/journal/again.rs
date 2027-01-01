//! spec 043 FR41: steps done again, each by the function that did it. What they're read from is their plain form ([`super::plain`]).

use super::plain::{Whole, has_own_code};
use super::{Done, as_said};
use crate::answers;
use lean_obj::closure::Closure;
use lean_obj::session::SessionLocal;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::{ConstantInfo, ConstantVal, Declaration};
use lean_types::lean::environment::{
    AddConstAsyncResult, AddConstAsyncResultApi as _, AsyncMode, ConstantKind, EnvExtension,
    KernelEnvironment, LeanEnvironment, PromiseCheckedResult, PromiseCheckedResultApi as _,
};
use lean_types::lean::meta::basic::SynthInstanceCacheKey;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_base::sync::Mutex;
use slean_lean::data::vocab::declaration::get_names;
use slean_lean::env::environment as env;
use slean_lean::env::journal::{
    Event, Kind, between, is_a_programs, made_names, made_of, realized_again,
};
use slean_lean::meta::synth_instance::cache::NewEntry;
use slean_lean::reuse::kept::same;
use slean_record::{Fp, Noted};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Whether the kernel looks at the constants that a step gives it, and when.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kernel {
    /// Each: what comes of it is a file's. But whoever goes on from the environment doesn't wait for that: a constant gets into it without a check, and a task has the kernel
    /// check it there (`slean_kernel_lean::open`). Whoever has to rely on the environment asks for what came out, or for what hasn't by then.
    ChecksBeside,
    /// Each, before anybody goes on.
    Checks,
    /// The same of what's worked out for a constant (`realizeConst`): Lean has some of it checked only when another environment takes it over.
    ChecksLater,
    /// None: it's only compared with something.
    Believes,
}

/// `on` after `steps`, in their plain form, those of a command that had read `of`, where that's known.
pub(crate) fn replay(
    on: LeanEnvironment,
    steps: &Obj,
    kernel: Kernel,
    of: Option<Arc<Noted>>,
) -> Done<LeanEnvironment> {
    Again {
        whole: Whole::new(),
        kernel,
        waits: kernel != Kernel::ChecksBeside,
        of,
        others: None,
    }
    .all(on, steps)
}

/// What isn't what it was where an old command's steps are done again on another environment, whatever comes of them ([`replay_and_tell`]).
#[derive(Default)]
pub(crate) struct Others {
    /// The constants of which the kernel makes something else.
    pub constants: Vec<Name>,
    /// The tables that a step changes by code of the file's own. That isn't run: it's the code of before the edit, and what it calls may take other things by now.
    pub tables: Vec<Fp>,
}

/// `on` after `steps`, believed, and what of it nobody can say. An error where one of them makes a constant that `on` has already: an edit has put another command before it.
///
/// It's only done to see what's otherwise, so nobody hears what a step says. One can find there what it was to put there, by another name, since a command of the edit's has come first: Lean's function says a panic then, and leaves
/// what's there (`mkSparseCasesOn`). That's the edit's own, and told of as that. And an import's function can print something as it puts an entry into its table.
pub(crate) fn replay_and_tell(on: LeanEnvironment, steps: &Obj) -> Done<(LeanEnvironment, Others)> {
    let again = Again {
        whole: Whole::new(),
        kernel: Kernel::Believes,
        waits: true,
        of: None,
        others: Some(RefCell::default()),
    };
    let all = || slean_rt::panics::unheard(|| again.all(on, steps));
    let now = slean_lean::env::isolated_streams::unheard(all)?;
    let others = again.others.map(RefCell::into_inner);
    Ok((now, others.unwrap_or_default()))
}

struct Again {
    whole: Whole,
    kernel: Kernel,
    /// Whether whoever does it may wait for what the kernel has: with [`Kernel::ChecksBeside`] only a task.
    waits: bool,
    /// What the command had read, where that's known: whoever is given what it had worked out has read that, too.
    of: Option<Arc<Noted>>,
    /// The constants that came out otherwise, for who wants to know ([`replay_and_tell`]); for anybody else that's an error.
    others: Option<RefCell<Others>>,
}

/// Why something was refused that a task did again in this run.
static REFUSED: SessionLocal<Mutex<Option<String>>> = SessionLocal::new();

/// Whether anything was, and why: asked by who has waited for the kernel's environment, for which each such task has ended.
pub(crate) fn refused() -> Option<String> {
    REFUSED
        .get()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
}

type Words = LArray<Obj>;

fn words(o: &Obj) -> Done<&Words> {
    match o.is_array() {
        true => Ok(Words::cast_ref(o)),
        false => Err("words that are none".into()),
    }
}

fn is_set(word: &Obj) -> bool {
    word.unbox() == Some(1)
}

/// A limit that slean's own code went by ([`env::journal`]).
fn limit(word: &Obj) -> Done<usize> {
    let its = Nat::cast_ref(word).to_u64();
    let its = its.and_then(|n| usize::try_from(n).ok());
    its.ok_or_else(|| "a limit that's none".into())
}

impl Kernel {
    /// Whether the kernel checks the declaration `decl`, which it `did` when the command ran. An error where nobody could tell by the constants themselves that they're right:
    /// what the command ran says so then.
    fn checks(self, did: bool, decl: &Declaration) -> Done<bool> {
        use lean_types::lean::declaration::DeclarationView;
        let is_axiom = matches!(decl.view(), DeclarationView::AxiomDecl { .. });
        match self {
            Kernel::Believes => Ok(false),
            _ if is_axiom => Err("it adds an axiom".into()),
            Kernel::ChecksLater => Ok(did),
            Kernel::Checks | Kernel::ChecksBeside if !did => {
                Err("the kernel didn't check a constant".into())
            }
            Kernel::Checks | Kernel::ChecksBeside => Ok(true),
        }
    }
}

impl Again {
    fn all(&self, on: LeanEnvironment, steps: &Obj) -> Done<LeanEnvironment> {
        let steps = words(steps)?;
        // (the places from which another environment branches off that a step names)
        let mut places = BTreeSet::new();
        for step in steps.iter() {
            let step = words(step)?;
            if step.get(0).and_then(Kind::numbered) == Some(Kind::TakeOver) {
                places.extend([2, 4].into_iter().filter_map(|i| step.get(i)?.unbox()));
            }
        }
        let mut kept: BTreeMap<usize, LeanEnvironment> = BTreeMap::new();
        let mut on = on;
        for (i, step) in steps.iter().enumerate() {
            if places.contains(&i) {
                kept.insert(i, on.clone());
            }
            on = self.one(on, words(step)?, &kept)?;
        }
        Ok(on)
    }

    fn one(
        &self,
        on: LeanEnvironment,
        step: &Words,
        kept: &BTreeMap<usize, LeanEnvironment>,
    ) -> Done<LeanEnvironment> {
        // (as it is, and what it stands for)
        let said = |i: usize| step.get(i).ok_or("a step that lacks a word");
        let kind = Kind::numbered(said(0)?).ok_or("a step of no kind")?;
        if matches!(kind, Kind::Branch | Kind::Command) {
            return Ok(on);
        }
        let on = env::set_exporting(on, is_set(said(1)?));
        let word = |i: usize| self.whole.of(said(i)?, &on);
        Ok(match kind {
            Kind::Write => {
                if let Some(others) = &self.others
                    && has_own_code(said(3)?, &on)
                {
                    let ext = env::ext_key(EnvExtension::<Obj>::cast_ref(&word(2)?));
                    others.borrow_mut().tables.push(ext);
                    return Ok(on);
                }
                let [ext, f, mode, decl] = [word(2)?, word(3)?, word(4)?, word(5)?];
                let mode = AsyncMode::from_obj(mode);
                let (decl, counts) = (Name::from_obj(decl), is_set(said(6)?));
                env::modify_state_core(EnvExtension::from_obj(ext), on, f, &mode, decl, counts)
            }
            Kind::LogChange => {
                let decl = Name::from_obj(word(2)?);
                env::log_decl_change(on, decl)
            }
            Kind::Kernel => {
                let f = word(2)?;
                env::change_kernel(on, f)
            }
            Kind::Declare => {
                use lean_types::init::prelude::ExceptView;
                let decl = Declaration::from_obj(word(2)?);
                self.is_new(&on, get_names(decl.clone()).iter())?;
                let (heartbeats, depth) = (limit(said(3)?)?, limit(said(4)?)?);
                let checks = self.kernel.checks(is_set(said(5)?), &decl)?;
                let token = LOption::<CancelToken>::none();
                let at_once = checks && self.kernel != Kernel::ChecksBeside;
                // (the limit is of this check alone, wherever it's made)
                let before = slean_leanobj::abi::heartbeats();
                slean_leanobj::abi::set_heartbeats(0);
                let made = env::add_decl_core(on, heartbeats, depth, &decl, &token, at_once);
                slean_leanobj::abi::set_heartbeats(before);
                match made.view() {
                    ExceptView::Ok { a0 } => {
                        if !same(&made_of(a0, &decl), said(6)?) {
                            let others = self.others.as_ref();
                            let others =
                                others.ok_or("the kernel makes something else of a type")?;
                            others.borrow_mut().constants.extend(made_names(a0, &decl));
                        }
                        if checks && !at_once {
                            checks_beside(a0, &decl);
                        }
                        a0.clone()
                    }
                    _ => return Err("the kernel refuses a constant".into()),
                }
            }
            Kind::Async => {
                let (name, exported) = (Name::from_obj(word(2)?), LOption::from_obj(word(4)?));
                self.is_new(&on, std::iter::once(&name))?;
                let kind = said(3)?.unbox().and_then(|k| u8::try_from(k).ok());
                let kind = kind.filter(|k| *k <= ConstantKind::Recursor as u8);
                let res = env::add_const_async(
                    on,
                    name,
                    ConstantKind::from_repr(kind.ok_or("a constant without a kind")?),
                    exported,
                    is_set(said(5)?),
                    is_set(said(6)?),
                )
                .map_err(as_said)?;
                let main = res.main_env().clone();
                self.events(said(7)?, 0, None, &Of::Constant(res))?;
                main
            }
            Kind::Checked => {
                let res = env::promise_checked(on);
                let main = res.main_env().clone();
                self.events(said(2)?, 0, None, &Of::Checked(res))?;
                main
            }
            Kind::Realize => {
                let names = [word(2)?, word(3)?].map(Name::from_obj);
                let [for_const, name] = names;
                if self.others.is_some() && run_own_code(said(4)?, &on)? {
                    return Err("code of the file's own has worked something out".into());
                }
                let kernel = match self.kernel {
                    Kernel::Believes => Kernel::Believes,
                    _ => Kernel::ChecksLater,
                };
                let of = self.of.clone();
                let again = Closure::from_fn_with([said(4)?.clone()], 3, move |held, args| {
                    let own = LeanEnvironment::cast_ref(&args[0]).clone();
                    // (a constant that isn't there is told by whoever looks for it)
                    let made = replay(own.clone(), &held[0], kernel, of.clone());
                    let made = made.unwrap_or_else(|why| {
                        slean_lean::reuse::batch::log(&format!("nothing is worked out: {why}"));
                        own
                    });
                    let nothing = crate::answers::nothing_said();
                    let made = Prod::<LeanEnvironment, Obj>::new(made, nothing).into_obj();
                    if let Some(of) = &of {
                        env::note_made_of(&made, of.clone());
                    }
                    made
                });
                // (who compares has a table of his own of what's worked out, and it's none of the run's)
                if self.others.is_none() {
                    realized_again(&on, &for_const, &name, said(4)?);
                }
                let made = env::realize_const(on, for_const, name, again.into_obj());
                made.map_err(as_said)?.fst().clone()
            }
            Kind::TakeOver => {
                let beside = |place: usize, steps: usize| -> Done<LeanEnvironment> {
                    let place = said(place)?.unbox();
                    let from = place.and_then(|p| kept.get(&p));
                    // (one from which it has just come isn't among those that are kept)
                    self.all(from.unwrap_or(&on).clone(), said(steps)?)
                };
                let (old, new) = (beside(2, 3)?, beside(4, 5)?);
                env::replay_consts(on, old, new, is_set(said(6)?))
            }
            Kind::Enable => {
                let (opts, c) = (Options::from_obj(word(2)?), Name::from_obj(word(3)?));
                env::enable_realizations_for_const(on, opts, c)
            }
            Kind::Asked => {
                let [less, more] = [word(2)?, word(3)?].map(Nat::from_obj);
                let since = on.const_gen().sub(&less).add(&more);
                env::raise_recording_const_gen(on, since)
            }
            Kind::Answered => {
                use slean_lean::env::journal::answers::{Kept, with_answer};
                let (key, entry) = (SynthInstanceCacheKey::from_obj(word(3)?), word(4)?);
                let new = match Kept::numbered(said(2)?).ok_or("an answer of no kind")? {
                    Kept::New => NewEntry::Raw(key, answers::told_in(&on, entry)),
                    Kept::Shared => NewEntry::Shared(key, answers::shared_told_in(&on, entry)),
                    Kept::PutBack => {
                        let on = answers::put_back(on, key, entry);
                        return Ok(on.ok_or("an answer that isn't there is put back")?);
                    }
                };
                with_answer(on, &new)
            }
            Kind::Forgot => slean_lean::env::journal::answers::without_answers(on),
            Kind::Unlock => env::unlock_async(on),
            Kind::Otherwise => return Err("a step that nobody can do again".into()),
            Kind::Branch | Kind::Command => on,
        })
    }

    /// An error where `on` has one of these constants already that an old command made.
    fn is_new<'a>(
        &self,
        on: &LeanEnvironment,
        mut names: impl Iterator<Item = &'a Name>,
    ) -> Done<()> {
        match self.others.is_some() && names.any(|n| env::has_one_called(on, n)) {
            true => Err("an old command's constant is there already".into()),
            false => Ok(()),
        }
    }

    /// Goes through the `events` of the branch `of` from the one with the number `from` on, before which it was as `at` says.
    fn events(
        &self,
        events: &Obj,
        from: usize,
        mut at: Option<LeanEnvironment>,
        of: &Of,
    ) -> Done<()> {
        let own = of.own();
        for (i, event) in words(events)?.iter().enumerate().skip(from) {
            let event = words(event)?;
            let (first, given) = event
                .as_slice()
                .split_first()
                .ok_or("an event without a word")?;
            let kind = Event::numbered(first).ok_or("an event of no kind")?;
            if kind == Event::Signature {
                of.tell(kind, given, own.clone())?;
                continue;
            }
            let [given @ .., anew, steps] = given else {
                return Err("an event without its steps".into());
            };
            // (one of the second kind is only made for a task, which waits for what the kernel has)
            let is_a_tasks =
                || -> Done<bool> { Ok(matches!(of, Of::Checked(_)) || asks_the_kernel(steps)?) };
            if !self.waits && is_a_tasks()? {
                goes_on_beside(events, i, at, of, self.of.clone());
                return Ok(());
            }
            let given = given.iter().map(|word| self.whole.of(word, own));
            let given = given.collect::<Done<Vec<Obj>>>()?;
            let from = at.take().filter(|_| !is_set(anew));
            let now = self.all(from.unwrap_or_else(|| own.clone()), steps)?;
            of.tell(kind, &given, now.clone())?;
            at = Some(now);
        }
        Ok(())
    }
}

/// What a branch of an environment is made for.
enum Of {
    Constant(AddConstAsyncResult),
    Checked(PromiseCheckedResult),
}

impl Of {
    /// The environment that the branch begins with.
    fn own(&self) -> &LeanEnvironment {
        match self {
            Of::Constant(res) => res.async_env(),
            Of::Checked(res) => res.async_env(),
        }
    }

    /// Tells the other branch of an event, with what was `given`, and this one as it is.
    fn tell(&self, event: Event, given: &[Obj], now: LeanEnvironment) -> Done<()> {
        let res = match self {
            Of::Constant(res) => res.clone(),
            Of::Checked(res) => {
                env::promise_checked_result_commit_checked(res, now);
                return Ok(());
            }
        };
        let infos = |i: usize| {
            let info = given.get(i).ok_or("an event that lacks a word")?;
            Done::Ok(LOption::<ConstantInfo>::from_obj(info.clone()))
        };
        let done = match event {
            Event::Signature => {
                let sig = given.first().ok_or("a signature that isn't there")?;
                env::commit_signature(res, ConstantVal::from_obj(sig.clone()))
            }
            Event::Const => env::commit_const(res, now, infos(0)?, infos(1)?),
            Event::Check => env::commit_check_env(res, now),
        };
        done.map_err(as_said)
    }
}

/// Has a task check the constants of `decl`, which `now` has without a check.
fn checks_beside(now: &LeanEnvironment, decl: &Declaration) {
    let names = get_names(decl.clone());
    let held = vec![now.checked().get().clone().into_obj(), names.into_obj()];
    let check = Closure::from_fn_with(held, 1, |held, _| {
        let now = KernelEnvironment::from_obj(held[0].take());
        for name in List::<Name>::cast_ref(&held[1]).iter() {
            slean_kernel_lean::open::check_now(&now, name);
        }
        Obj::boxed(0)
    });
    let _ = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
        check.into_obj(),
        Nat::small(0),
    );
}

/// Whether one of `steps` is such a one, those of its branches and of what it worked out among them.
fn any_step(steps: &Obj, is: &dyn Fn(Kind, &Words) -> Done<bool>) -> Done<bool> {
    for step in words(steps)?.iter() {
        let step = words(step)?;
        let kind = step.get(0).and_then(Kind::numbered);
        let kind = kind.ok_or("a step of no kind")?;
        if is(kind, step)? {
            return Ok(true);
        }
        let word = |i: usize| step.get(i).ok_or("a step that lacks a word");
        let within = match kind {
            Kind::Async | Kind::Checked => {
                let events = step.as_slice().last().ok_or("a step that lacks a word")?;
                let mut lists = Vec::new();
                for event in words(events)?.iter() {
                    let event = words(event)?;
                    if event.get(0).and_then(Event::numbered) != Some(Event::Signature) {
                        lists.push(event.as_slice().last().ok_or("an event without a word")?);
                    }
                }
                lists
            }
            Kind::Realize => vec![word(4)?],
            Kind::TakeOver => vec![word(3)?, word(5)?],
            _ => Vec::new(),
        };
        for steps in within {
            if any_step(steps, is)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether one of `steps` gives the kernel a constant.
fn asks_the_kernel(steps: &Obj) -> Done<bool> {
    any_step(steps, &|kind, _| {
        Ok(matches!(
            kind,
            Kind::Declare | Kind::Realize | Kind::TakeOver
        ))
    })
}

/// What the step says of what others can see of it at once: of an asynchronous constant's its signature; of a change of a table only which table that is (where something stands in the text is in a
/// table as well). By this nobody knows what a step does, only whether it's likely that somebody has edited nothing but a proof.
pub(crate) fn outlined(step: &Obj) -> Obj {
    let is_a_signature = |event: &&Obj| {
        let first = Words::cast_ref(event).get(0);
        first.and_then(Event::numbered) == Some(Event::Signature)
    };
    let all = Words::cast_ref(step).as_slice();
    let kept = match (all.first().and_then(Kind::numbered), all) {
        (Some(Kind::Write), [kind, ext, ..]) => vec![kind.clone(), ext.clone()],
        (Some(Kind::Async | Kind::Checked), [given @ .., events]) => {
            let events = Words::cast_ref(events).iter().filter(is_a_signature);
            let events = Words::from_vec(events.cloned().collect()).into_obj();
            given.iter().cloned().chain([events]).collect()
        }
        _ => return step.clone(),
    };
    Words::from_vec(kept).into_obj()
}

/// Whether one of the steps from the list `was` to the list `now` made a branch, on which a task may still be at work.
pub(crate) fn has_branches(was: &Obj, now: &Obj) -> bool {
    let is = |(step, _): &(Words, Obj)| {
        let kind = step.get(0).and_then(Kind::numbered);
        matches!(kind, Some(Kind::Async | Kind::Checked))
    };
    between(was, now).is_none_or(|steps| steps.0.iter().any(is))
}

/// Whether the kernel made something of a declaration in one of `steps` that this doesn't say ([`made_of`]).
pub(crate) fn goes_by_the_kernel(steps: &Obj) -> Done<bool> {
    any_step(steps, &|kind, step| {
        Ok(kind == Kind::Declare && step.get(5).and_then(Obj::unbox) != Some(0))
    })
}

/// Whether one of `steps` has something worked out that a program's code has by now, in the file whose constants are in `env`. That's done once, by whoever asks first: Lean's own code makes the same of it
/// whoever that is, a program's needn't.
pub(crate) fn a_program_was_first(steps: &Obj, env: &LeanEnvironment) -> Done<bool> {
    any_step(steps, &|kind, step| {
        let word = |i: usize| step.get(i).filter(|_| kind == Kind::Realize);
        let Some((for_const, name)) = word(2).zip(word(3)) else {
            return Ok(false);
        };
        let whole = Whole::new();
        let [for_const, name] =
            [whole.of(for_const, env)?, whole.of(name, env)?].map(Name::from_obj);
        Ok(is_a_programs(env, &for_const, &name))
    })
}

/// Whether one of `steps` notes a change of a constant (`Environment.logDeclChange`) that `is_one` says yes to, in a file whose constants are in `env`.
pub(crate) fn note_a_change(
    steps: &Obj,
    env: &LeanEnvironment,
    is_one: &dyn Fn(&Name) -> bool,
) -> Done<bool> {
    any_step(steps, &|kind, step| {
        let Some(name) = step.get(2).filter(|_| kind == Kind::LogChange) else {
            return Ok(false);
        };
        let name = Whole::new().of(name, env)?;
        Ok(is_one(Name::cast_ref(&name)))
    })
}

/// Whether one of `steps` runs code of the file's own, whose constants are in `env`. They say which by its name: two that say the same can do different things.
pub(crate) fn run_own_code(steps: &Obj, env: &LeanEnvironment) -> Done<bool> {
    any_step(steps, &|kind, step| {
        let f = step.get(3).filter(|_| kind == Kind::Write);
        Ok(f.is_some_and(|f| has_own_code(f, env)))
    })
}

/// The rest of a branch's `events` ([`Again::events`]), done by a task once the kernel's environment is there that the branch begins with.
fn goes_on_beside(
    events: &Obj,
    from: usize,
    at: Option<LeanEnvironment>,
    of: &Of,
    read: Option<Arc<Noted>>,
) {
    let (is_checked, res) = match of {
        Of::Constant(res) => (false, res.as_obj()),
        Of::Checked(res) => (true, res.as_obj()),
    };
    let checked = of.own().checked().clone();
    let held = vec![
        events.clone(),
        Obj::boxed(from),
        LOption::from_option(at).into_obj(),
        Obj::boxed(is_checked.into()),
        res.clone(),
    ];
    let rest = Closure::from_fn_with(held, 2, move |held, _| {
        let of = match is_set(&held[3]) {
            false => Of::Constant(AddConstAsyncResult::from_obj(held[4].take())),
            true => Of::Checked(PromiseCheckedResult::from_obj(held[4].take())),
        };
        let at = LOption::<LeanEnvironment>::from_obj(held[2].take()).into_option();
        let again = Again {
            whole: Whole::new(),
            kernel: Kernel::ChecksBeside,
            waits: true,
            of: read.clone(),
            others: None,
        };
        let done = again.events(&held[0], held[1].unbox().unwrap_or(0), at, &of);
        if let Err(why) = done {
            let refused = REFUSED.get();
            refused
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_or_insert(why);
            // (whoever waits for the kernel's environment gets the one that's there)
            let _ = of.tell(Event::Check, &[], of.own().clone());
        }
        Obj::boxed(0)
    });
    let _ = lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
        rest.into_obj(),
        lean_obj::retype(checked),
        Nat::small(0),
        false,
    );
}
