//! spec 043 FR41: what a command does to the environment, written down as it does it, so that it can be done again without the command.
//!
//! **Where it's written.** An environment that has a journal carries it along: a list, its newest step first, in the states of its public view, of which
//! Lean says that nobody may look at them (`Environment.base`: "Any other data should be considered indeterminate"). So the journal goes with whatever a
//! command does with its environment: a state that's put back (`restoreState`) has the steps that led to it and no others, and an asynchronous branch has a
//! list of its own, which the one that began the branch has as one step.
//!
//! **What's written.** All that makes one environment out of another goes through a few functions of `environment.rs`. Each of them writes its own call down,
//! with what it was given. So a step done again is that same call, and what comes of it is that function's to say, never the one's that has it done (`slean-reuse`). It's done from its plain form, in which
//! a function is said by its name ([`By`]).
//!
//! A function that has no step of its own says so ([`Kind::Otherwise`]), and nobody has to know of the others: whoever makes an environment of another one by himself loads all its fields, which is
//! noted (`slean_record::Read::Whole`). What others may see (`isExporting`), and whether an answer's reads are noted (`isRecordingDeps`), is no step: it's a part of where the next command stands.
//!
//! That goes for what's kept for later as well: the answers of type class questions (`Environment.synthCache`), and since when one can depend on what's written
//! (`recordingConstGen`). A later command that found no answer there would work it out, and take more fresh names and more time than it does.

pub mod answers;
mod by;

pub use by::By;

use crate::env::environment as env;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::declaration::{ConstantInfo, ConstantVal, Declaration};
use lean_types::lean::environment::{
    AddConstAsyncResult, AddConstAsyncResultApi as _, AsyncMode, ConstantKind, EnvExtension,
    LeanEnvironment,
};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_base::names;
use slean_base::sync::Mutex;
use slean_rt::containers::const_map::ConstMapExt as _;

/// What a step is, its first word; its second is whether the environment was exporting. What follows is what the function was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub enum Kind {
    /// `EnvExtension.modifyStateCore`: the extension, the function, the mode, the declaration, whether it counts.
    Write,
    /// `Environment.logDeclChange`: the declaration.
    LogChange,
    /// A change of both kernel environments (`modifyCheckedAsync`): the function.
    Kernel,
    /// `Environment.addDeclCore`: the declaration, the heartbeats, the depth, whether it was checked, what the kernel made of it ([`made_of`]).
    Declare,
    /// `Environment.addConstAsync`: the name, the kind, the kind that others see, whether its states are told, whether the context may have it; its [`Branch`].
    Async,
    /// `Environment.promiseChecked`: its [`Branch`].
    Checked,
    /// `Environment.realizeConst`: for which constant, which one, and what the realization did ([`realized`]).
    Realize,
    /// `Environment.enableRealizationsForConst`: the options, the constant.
    Enable,
    /// `Environment.replayConsts`: the lists of the two environments whose difference it takes over, whether what's there already is passed over.
    TakeOver,
    /// The first step of a branch's own list: what's kept of it, a reference to its events.
    Branch,
    /// `markRecordingStart` and `raiseRecordingConstGen`: since when, by how many constants there have been since; or how many more than there are here, where
    /// that was on another branch.
    Asked,
    /// A type class answer is kept (`Environment.setSynthCache`): whether it's one that was there and is put back as of now, its key, the entry ([`crate::meta::cache_keys::told`]).
    Answered,
    /// None is kept any more (`resetSynthInstanceCache`).
    Forgot,
    /// A command begins, so that nobody takes the step before for the command's own.
    Command,
    /// `Environment.unlockAsync`, on a branch.
    Unlock,
    /// A function changed the environment that no other step is for: which one. Nobody does it again, and a command that has called it runs each time.
    Otherwise,
}

impl Kind {
    const ALL: [Kind; 16] = [
        Kind::Write,
        Kind::LogChange,
        Kind::Kernel,
        Kind::Declare,
        Kind::Async,
        Kind::Checked,
        Kind::Realize,
        Kind::Enable,
        Kind::TakeOver,
        Kind::Branch,
        Kind::Asked,
        Kind::Answered,
        Kind::Forgot,
        Kind::Command,
        Kind::Unlock,
        Kind::Otherwise,
    ];

    /// The one that a step's first word says.
    pub fn numbered(word: &Obj) -> Option<Kind> {
        Kind::ALL.get(word.unbox()?).copied()
    }
}

/// What became of a branch: each event with what the function was given, the branch's own list among it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
pub enum Event {
    /// `commitSignature`: the signature.
    Signature,
    /// `commitConst`: the constant, and as others see it; the list.
    Const,
    /// `commitCheckEnv` and `commitChecked`: the list.
    Check,
}

impl Event {
    /// The one that an event's first word says.
    pub fn numbered(word: &Obj) -> Option<Event> {
        let all = [Event::Signature, Event::Const, Event::Check];
        all.get(word.unbox()?).copied()
    }
}

fn words(first: usize, more: impl IntoIterator<Item = Obj>) -> LArray<Obj> {
    LArray::from_vec([Obj::boxed(first)].into_iter().chain(more).collect())
}

fn cons(step: LArray<Obj>, rest: Obj) -> Obj {
    Prod::<LArray<Obj>, Obj>::new(step, rest).into_obj()
}

/// The list of a journal in which nothing is written yet.
pub fn nothing_yet() -> Obj {
    Obj::boxed(0)
}

/// The list that `env` has: `None` for an environment without a journal.
fn list_of(env: &LeanEnvironment) -> Option<&Obj> {
    let states = env.base().public().extensions();
    // (one without has a state there for each extension, or none at all)
    (states.len() == 1).then(|| states.get(0)).flatten()
}

/// The list of `env`, for a step that names it.
pub fn kept_list(env: &LeanEnvironment) -> Option<Obj> {
    list_of(env).cloned()
}

fn with_list(env: LeanEnvironment, list: Obj) -> LeanEnvironment {
    let states = LArray::from_vec(vec![list]);
    env.update_base(|base| {
        base.update_public(|k| k.with_extensions(LArray::from_obj(states.into_obj())))
    })
}

/// `env` for the next command, with the journal that it has, or a new one.
pub fn next_command(env: LeanEnvironment) -> LeanEnvironment {
    let list = kept_list(&env).unwrap_or_else(nothing_yet);
    with_list(
        env,
        cons(words(Kind::Command as usize, [Obj::boxed(0)]), list),
    )
}

/// `env` without a journal.
pub fn without(env: LeanEnvironment) -> LeanEnvironment {
    match list_of(&env) {
        Some(_) => env.update_base(|base| base.update_public(|k| k.with_extensions(LArray::new()))),
        None => env,
    }
}

/// `env`, which something is worked out in, with a journal of its own.
pub(crate) fn aside(env: LeanEnvironment) -> LeanEnvironment {
    Branch::new().begin(env)
}

/// Whether `env` has a journal.
pub fn is_kept(env: &LeanEnvironment) -> bool {
    list_of(env).is_some()
}

/// What a function that changes the environment needs to know of the one it's given, before it does.
pub(crate) struct Before {
    list: Obj,
    exporting: bool,
}

impl Before {
    /// `None` where `env` has no journal.
    pub(crate) fn of(env: &LeanEnvironment) -> Option<Before> {
        let list = list_of(env)?.clone();
        Some(Before {
            list,
            exporting: env.is_exporting(),
        })
    }

    /// `now`, what the function made of the environment, with that step behind the ones from before: what it called itself wrote more, which goes.
    fn then(&self, now: LeanEnvironment, kind: Kind, given: Vec<Obj>) -> LeanEnvironment {
        let exporting = Obj::boxed(self.exporting.into());
        let step = words(kind as usize, [exporting].into_iter().chain(given));
        with_list(now, cons(step, self.list.clone()))
    }

    pub(crate) fn wrote(&self, now: LeanEnvironment, write: Write) -> LeanEnvironment {
        self.then(now, Kind::Write, write.0)
    }

    pub(crate) fn unlocked(&self, now: LeanEnvironment) -> LeanEnvironment {
        self.then(now, Kind::Unlock, Vec::new())
    }

    pub(crate) fn logged(&self, now: LeanEnvironment, decl: Name) -> LeanEnvironment {
        self.then(now, Kind::LogChange, vec![decl.into_obj()])
    }

    pub(crate) fn changed_kernel(&self, now: LeanEnvironment, f: Obj) -> LeanEnvironment {
        self.then(now, Kind::Kernel, vec![f])
    }

    pub(crate) fn declared(
        &self,
        now: LeanEnvironment,
        decl: &Declaration,
        limits: [usize; 2],
        checked: bool,
    ) -> LeanEnvironment {
        let [heartbeats, depth] = limits.map(|n| Nat::from_u64(n as u64).into_obj());
        let (checked, made) = (Obj::boxed(checked.into()), made_of(&now, decl));
        self.then(
            now,
            Kind::Declare,
            vec![decl.as_obj().clone(), heartbeats, depth, checked, made],
        )
    }

    /// The two branches of an asynchronous constant: the one that goes on, and the one that it's made on.
    pub(crate) fn split(
        &self,
        [main, own]: [LeanEnvironment; 2],
        constant: Constant,
    ) -> [LeanEnvironment; 2] {
        let events = Branch::new();
        let mut given = constant.0;
        given.push(events.0.as_obj().clone());
        [self.then(main, Kind::Async, given), events.begin(own)]
    }

    /// The two of `promiseChecked`.
    pub(crate) fn split_checked(&self, [main, own]: [LeanEnvironment; 2]) -> [LeanEnvironment; 2] {
        let events = Branch::new();
        let given = vec![events.0.as_obj().clone()];
        [self.then(main, Kind::Checked, given), events.begin(own)]
    }

    pub(crate) fn enabled(&self, now: LeanEnvironment, opts: Options, c: Name) -> LeanEnvironment {
        self.then(now, Kind::Enable, vec![opts.into_obj(), c.into_obj()])
    }

    pub(crate) fn asked(&self, now: LeanEnvironment, since: &Nat) -> LeanEnvironment {
        let here = now.const_gen();
        let by = [here.sub(since), since.sub(here)].map(Value::into_obj);
        // (most questions come right behind another one)
        let is_so = taken_apart(&self.list).is_some_and(|(last, _)| {
            let is = |i: usize, word: &Obj| {
                last.get(i)
                    .is_some_and(|its| crate::reuse::kept::same(its, word))
            };
            Kind::numbered(&last.as_slice()[0]) == Some(Kind::Asked)
                && is(2, &by[0])
                && is(3, &by[1])
        });
        match is_so {
            true => now,
            false => self.then(now, Kind::Asked, by.into()),
        }
    }

    pub(crate) fn answered(
        &self,
        now: LeanEnvironment,
        was_there: bool,
        [key, entry]: [Obj; 2],
    ) -> LeanEnvironment {
        let was_there = Obj::boxed(was_there.into());
        self.then(now, Kind::Answered, vec![was_there, key, entry])
    }

    pub(crate) fn forgot(&self, now: LeanEnvironment) -> LeanEnvironment {
        self.then(now, Kind::Forgot, Vec::new())
    }

    /// `replayConsts` took over what `new` has more than `old`: two environments of the same journal.
    pub(crate) fn took_over(
        &self,
        now: LeanEnvironment,
        [old, new]: [Option<Obj>; 2],
        skips: bool,
    ) -> LeanEnvironment {
        let lists = [old, new].map(|list| LOption::from_option(list).into_obj());
        let skips = Obj::boxed(skips.into());
        self.then(
            now,
            Kind::TakeOver,
            lists.into_iter().chain([skips]).collect(),
        )
    }

    pub(crate) fn realized(
        &self,
        now: LeanEnvironment,
        for_const: Name,
        name: Name,
    ) -> LeanEnvironment {
        let whose = whose(&now, &for_const);
        let did = LOption::from_option(realized(&whose, &name));
        let given = vec![for_const.into_obj(), name.into_obj(), did.into_obj()];
        self.then(now, Kind::Realize, given)
    }
}

/// The names of all that the kernel makes of the inductive types of `decl`, which `env` has: these, their constructors and their recursors, also of the types that they're nested in.
pub fn made_names(env: &LeanEnvironment, decl: &Declaration) -> Vec<Name> {
    use lean_types::lean::declaration::{ConstantInfoView, DeclarationView};
    let DeclarationView::InductDecl { types, .. } = decl.view() else {
        return Vec::new();
    };
    let mut all: Vec<Name> = crate::data::vocab::declaration::get_names(decl.clone())
        .iter()
        .cloned()
        .collect();
    let checked = env.checked().get();
    let first = types.iter().next().map(|t| t.name().clone());
    if let Some(first) = first
        && let Some(info) = checked.constants_unrecorded().find(&first)
        && let ConstantInfoView::InductInfo { val } = info.view()
    {
        let nested = (1u64..).zip(val.num_nested().cut().times());
        all.extend(
            nested.map(|(i, ())| Name::str(first.clone(), LString::new(&format!("rec_{i}")))),
        );
    }
    all
}

/// What the kernel made of the inductive types of `decl`, which `env` has, by its content: their recursors go by what the definitions unfold to that the types are over, so the same declaration can give
/// others in another environment. 0 for any other declaration: its constants are what it says.
pub fn made_of(env: &LeanEnvironment, decl: &Declaration) -> Obj {
    let names = made_names(env, decl);
    if names.is_empty() {
        return Obj::boxed(0);
    }
    let checked = env.checked().get();
    let find = |n: &Name| LOption::from_option(checked.constants_unrecorded().find(n).cloned());
    let all = LArray::from_vec(
        names
            .iter()
            .map(|n| find(n).into_obj())
            .collect::<Vec<Obj>>(),
    );
    let its = lean_obj::graph::Walk::new(usize::MAX).fingerprint(all.as_obj());
    let its = its.expect("a constant is data");
    lean_obj::LByteArray::from_slice(&its.to_le_bytes()).into_obj()
}

/// What `modifyStateCore` was given beside the environment.
pub(crate) struct Write(Vec<Obj>);

impl Write {
    pub(crate) fn of(
        ext: &EnvExtension<Obj>,
        f: &Obj,
        mode: &AsyncMode,
        decl: &Name,
        bump: bool,
    ) -> Write {
        Write(vec![
            ext.as_obj().clone(),
            f.clone(),
            mode.as_obj().clone(),
            decl.as_obj().clone(),
            Obj::boxed(bump.into()),
        ])
    }
}

/// What `addConstAsync` was given beside the environment.
pub(crate) struct Constant(Vec<Obj>);

impl Constant {
    pub(crate) fn of(
        name: &Name,
        kind: ConstantKind,
        exported: &LOption<Boxed<ConstantKind>>,
        reports: bool,
        checks: bool,
    ) -> Constant {
        Constant(vec![
            name.as_obj().clone(),
            Obj::boxed(kind as usize),
            exported.as_obj().clone(),
            Obj::boxed(reports.into()),
            Obj::boxed(checks.into()),
        ])
    }
}

/// The events of a branch, which come later than its step: a proof is made while the file goes on.
struct Branch(LeanRef<LArray<Obj>>);

/// Held while an event is written down: two threads can have the two ends of a branch.
static EVENTS: Mutex<()> = Mutex::new(());

impl Branch {
    fn new() -> Branch {
        let events = LeanRef::alloc(LArray::new());
        // (both branches have it)
        drop(lean_obj::Shared::new(events.as_obj().clone()));
        Branch(events)
    }

    /// The environment that the branch begins with, whose list has this one alone.
    fn begin(&self, own: LeanEnvironment) -> LeanEnvironment {
        let step = words(Kind::Branch as usize, [self.0.as_obj().clone()]);
        with_list(own, cons(step, nothing_yet()))
    }

    /// The branch that `env` is on, by the first step of its list.
    fn of(env: &LeanEnvironment) -> Option<Branch> {
        let mut at = list_of(env)?.clone();
        loop {
            let (step, rest) = taken_apart(&at)?;
            if rest.unbox().is_none() {
                at = rest;
                continue;
            }
            let is = step.get(0)?.unbox() == Some(Kind::Branch as usize);
            return is
                .then(|| LeanRef::new(step.get(1)?.clone()))
                .flatten()
                .map(Branch);
        }
    }

    fn note(&self, event: Event, given: Vec<Obj>) {
        let _held = EVENTS.lock().unwrap_or_else(|e| e.into_inner());
        self.0
            .set(self.0.get().push(words(event as usize, given).into_obj()));
    }
}

/// The newest step of a list and what's before it; `None` for the empty one.
pub fn taken_apart(list: &Obj) -> Option<(LArray<Obj>, Obj)> {
    if list.unbox().is_some() {
        return None;
    }
    let both = Prod::<LArray<Obj>, Obj>::cast_ref(list);
    Some((both.fst().clone(), both.snd().clone()))
}

/// `f` of `env`: what the function `name` of Lean's makes of it, by none of the ways that have a step of their own ([`Kind::Otherwise`]).
pub(crate) fn by_itself(
    env: LeanEnvironment,
    name: &str,
    f: impl FnOnce(LeanEnvironment) -> LeanEnvironment,
) -> LeanEnvironment {
    match Before::of(&env) {
        Some(before) => {
            let name = LString::new(name).into_obj();
            before.then(f(env), Kind::Otherwise, vec![name])
        }
        None => f(env),
    }
}

/// `commitSignature res sig` was called.
pub(crate) fn signed(res: &AddConstAsyncResult, sig: &ConstantVal) {
    if let Some(branch) = Branch::of(res.async_env()) {
        branch.note(Event::Signature, vec![sig.as_obj().clone()]);
    }
}

/// `commitConst res env info? exportedInfo?` was called.
pub(crate) fn committed(
    res: &AddConstAsyncResult,
    env: &LeanEnvironment,
    infos: [&LOption<ConstantInfo>; 2],
) {
    if let Some(branch) = Branch::of(res.async_env()) {
        let [info, exported] = infos.map(|i| i.as_obj().clone());
        let list = list_of(env).cloned();
        let list = LOption::from_option(list).into_obj();
        branch.note(Event::Const, vec![info, exported, list]);
    }
}

/// `commitCheckEnv res env` or `commitChecked res env` was called, on the branch that began with `own`.
pub(crate) fn checked(own: &LeanEnvironment, env: &LeanEnvironment) {
    if let Some(branch) = Branch::of(own) {
        let list = LOption::from_option(list_of(env).cloned()).into_obj();
        branch.note(Event::Check, vec![list]);
    }
}

/// The constant in whose table is what's realized for `for_const` in `env`: its own, or none's, for the imports' constants have one together.
fn whose(env: &LeanEnvironment, for_const: &Name) -> Name {
    match env::is_imported_const(env, for_const) {
        true => Name::anonymous(),
        false => for_const.clone(),
    }
}

/// What each realization of this run did, by the constant in whose table it is ([`whose`]) and its own name: the list of its branch, and what it answered; or its steps as plain data, where a
/// command that's given back had it worked out. Whoever asks for one that was made already gets the same constants.
static REALIZED: lean_obj::session::SessionLocal<
    Mutex<std::collections::HashMap<[names::Name; 2], lean_obj::Shared<Obj>>>,
> = lean_obj::session::SessionLocal::new();

/// Those of them that a program's code made, and not Lean's own.
static BY_A_PROGRAM: lean_obj::session::SessionLocal<
    Mutex<std::collections::HashSet<[names::Name; 2]>>,
> = lean_obj::session::SessionLocal::new();

/// A run begins: what an earlier one in this process realized is forgotten.
pub(crate) fn begins() {
    let all = REALIZED.get();
    all.lock().unwrap_or_else(|e| e.into_inner()).clear();
    BY_A_PROGRAM.with(|all| all.lock().unwrap_or_else(|e| e.into_inner()).clear());
}

fn key(env: &LeanEnvironment, for_const: &Name, name: &Name) -> [names::Name; 2] {
    [&whose(env, for_const), name].map(lean_types::names::kept)
}

/// A program's code works out `name` for `for_const` in `env`.
pub(crate) fn a_program_realizes(env: &LeanEnvironment, for_const: &Name, name: &Name) {
    let key = key(env, for_const, name);
    BY_A_PROGRAM.with(|all| {
        all.lock().unwrap_or_else(|e| e.into_inner()).insert(key);
    });
}

/// Whether a program's code has worked out `name` for `for_const` in `env`, and so whoever asked first decided what came of it.
pub fn is_a_programs(env: &LeanEnvironment, for_const: &Name, name: &Name) -> bool {
    BY_A_PROGRAM.with(|all| {
        let all = all.lock().unwrap_or_else(|e| e.into_inner());
        !all.is_empty() && all.contains(&key(env, for_const, name))
    })
}

/// The realization of `name` for `for_const` in `env` did `steps`, which are plain data already.
pub fn realized_again(env: &LeanEnvironment, for_const: &Name, name: &Name, steps: &Obj) {
    let key = key(env, for_const, name);
    let all = REALIZED.get();
    let mut all = all.lock().unwrap_or_else(|e| e.into_inner());
    all.entry(key)
        .or_insert_with(|| lean_obj::Shared::new(steps.clone()));
}

fn realized(whose: &Name, name: &Name) -> Option<Obj> {
    let all = REALIZED.get();
    let all = all.lock().unwrap_or_else(|e| e.into_inner());
    let key = [whose, name].map(lean_types::names::kept);
    all.get(&key).map(|did| did.get().clone())
}

/// `realize`, given to `realizeConst` for `name`, so that what it does on its branch is written down.
pub(crate) fn watched(env: &LeanEnvironment, for_const: &Name, name: &Name, realize: Obj) -> Obj {
    let whose = whose(env, for_const).into_obj();
    let caps = vec![realize, whose, name.as_obj().clone()];
    Closure::from_fn_with(caps, 3, |caps, args| {
        let made = Closure::cast_ref(&caps[0]).clone().into_apply(args);
        let both = Prod::<LeanEnvironment, Obj>::cast_ref(&made);
        if let Some(list) = list_of(both.fst()) {
            let did = Prod::<Obj, Obj>::new(list.clone(), both.snd().clone()).into_obj();
            let key = [1, 2].map(|i| lean_types::names::kept(Name::cast_ref(&caps[i])));
            let all = REALIZED.get();
            let mut all = all.lock().unwrap_or_else(|e| e.into_inner());
            all.insert(key, lean_obj::Shared::new(did));
        }
        made
    })
    .into_obj()
}

/// Steps in the order in which they were done, each with the list that it ends.
pub struct Steps(pub Vec<(LArray<Obj>, Obj)>);

/// The steps from the list `was` to the list `now`; `None` where `now` doesn't come of it.
pub fn between(was: &Obj, now: &Obj) -> Option<Steps> {
    let mut steps = Vec::new();
    let mut at = now.clone();
    while !at.ptr_eq(was) {
        let (step, rest) = taken_apart(&at)?;
        steps.push((step, at));
        at = rest;
    }
    steps.reverse();
    Some(Steps(steps))
}
