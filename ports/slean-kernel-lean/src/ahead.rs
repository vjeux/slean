//! Theorems checked beside one another (spec 014 FR107).
//!
//! A file's declarations get into its environment one after another, and each check waits for the one before it. But Lean hands a
//! theorem over as soon as it's elaborated ([`ask`]). Where the checks are the slower part, theorems stand in a row that could be
//! checked side by side. So while one is checked in its turn, tasks check some of those that wait, in the same environment
//! ([`Theorems::help`]): that has every constant that an earlier check of the file has accepted. A yes is kept with all that its check asked
//! of the environment ([`Asked`]). When the theorem's turn comes, it stands for the check if the environment has the very same constants by
//! then ([`turn`]). Whatever else came of it is forgotten, and the theorem is checked in its turn.
//!
//! So nothing is said, and no environment made, that wouldn't be with each check in its turn: `proofs/kernel-beside`.

use crate::environment::{Environment, Imports};
use crate::interrupt::{self, Scopes};
use crate::open::Open;
use crate::records::{Read, Record, Records};
use lean_obj::closure::Closure;
use lean_obj::session::SessionLocal;
use lean_obj::{Nat, Obj, Shared, Value as _};
use lean_types::lean::declaration::{Declaration, DeclarationView};
use slean_base::concurrency;
use slean_base::hash::Digest;
use slean_base::hash::table::FxHashMap;
use slean_base::sync::{Condvar, Mutex, MutexGuard, OnceLock};
use slean_kernel::nbe::Gate;
use slean_rt::containers::regions;
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// What a yes comes with: what the kernel read of the declaration's constants, and what's to be asked of them yet.
type Yes = (Vec<Read>, Option<Arc<Open>>);

/// A check: the kernel's yes to a declaration in an environment, or `None`, whatever else it came to ([`crate::nbe_bridge::yes`]).
type Check = fn(&Environment, &Declaration) -> Option<Yes>;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// What a check asked its environment for: constants of the file's own, by the fingerprints of their names, and what was there. (The
/// imported ones are the same wherever the imports are.)
#[derive(Default)]
pub(crate) struct Asked(Mutex<Notes>);

#[derive(Default)]
struct Notes {
    of: FxHashMap<Digest, Option<Arc<Record>>>,
    /// Somebody looked at all of them, so an answer holds in no other environment.
    all: bool,
    /// Constants that the declaration names and that aren't there yet.
    missing: Vec<Digest>,
}

impl Asked {
    /// The environment was asked for the constant `name`, and had `found`.
    pub(crate) fn note(&self, name: Digest, found: Option<&Arc<Record>>) {
        let mut notes = lock(&self.0);
        notes.of.entry(name).or_insert_with(|| found.cloned());
    }

    /// The environment was asked for all that it has.
    pub(crate) fn all(&self) {
        lock(&self.0).all = true;
    }

    /// The declaration names the constant `name`, which isn't there: its check comes to nothing, and stops.
    pub(crate) fn lacks(&self, name: Digest) {
        interrupt::give_up(true);
        lock(&self.0).missing.push(name);
    }
}

/// A yes that was found ahead of its turn.
pub(crate) struct Found {
    /// The imported constants of the environment that it was found in ([`Imports::imports_identity`]).
    imports: Shared<Obj>,
    asked: FxHashMap<Digest, Option<Arc<Record>>>,
    pub(crate) says: Yes,
}

impl Found {
    /// Whether the check says the same in `env`: that one has each constant that was asked for, the very same, and none where there was none.
    fn holds_in(&self, env: &Environment) -> bool {
        let same = |(n, was): (&Digest, &Option<Arc<Record>>)| match (env.own().get(n), was) {
            (Some(r), Some(was)) => Arc::ptr_eq(r, was),
            (r, was) => r.is_none() && was.is_none(),
        };
        env.imports_identity().ptr_eq(self.imports.get()) && self.asked.iter().all(same)
    }
}

/// How far a theorem's check is.
enum State {
    /// Nobody has begun it. It's to be begun once the environment has each of these.
    Waits(Vec<Digest>),
    /// Somebody is at it.
    AtWork,
    /// Its turn has to decide.
    Nothing,
    Found(Found),
}

impl State {
    /// Whether it can be begun in an environment of the constants `own`.
    fn is_ready(&self, own: &Records) -> bool {
        matches!(self, State::Waits(names) if names.iter().all(|n| own.get(n).is_some()))
    }
}

/// A theorem that waits for its turn, and the limits that its check has then.
struct Waiting {
    /// Its number, in the order in which they were handed over.
    number: usize,
    decl: Shared<Declaration>,
    limits: [usize; 2],
    cancel_tk: Option<Shared<Obj>>,
    check: Check,
    state: Mutex<State>,
    /// Somebody who was at it isn't any more.
    done: Condvar,
    /// Nobody waits for who is at it any more.
    left: AtomicBool,
}

impl Waiting {
    /// Whether somebody may begin it, now or once more constants are there.
    fn is_open(&self) -> bool {
        matches!(*lock(&self.state), State::Waits(_))
    }

    /// Whether it can be begun in an environment of the constants `own`.
    fn is_ready(&self, own: &Records) -> bool {
        lock(&self.state).is_ready(own)
    }

    /// Begins it, if it can be begun there. (By one look: its turn, which waited for somebody who was at it, can go on in between, and then it was
    /// checked twice.)
    fn begins(&self, own: &Records) -> bool {
        let mut state = lock(&self.state);
        let is_ready = state.is_ready(own);
        if is_ready {
            *state = State::AtWork;
        }
        is_ready
    }

    /// Its turn has come: nobody begins it from now on, and what was found is in its state, unless somebody is at it.
    fn comes(&self) {
        let mut state = lock(&self.state);
        if matches!(*state, State::Waits(_)) {
            *state = State::Nothing;
        }
    }

    /// What its check in `env` comes to, before its turn.
    fn check(self: &Arc<Self>, env: &Environment, gate: Option<Gate>) -> State {
        let asked = Arc::new(Asked::default());
        let cancel_tk = self.cancel_tk.as_ref().map(Shared::get);
        let scopes = Scopes::new(self.limits[0], self.limits[1], cancel_tk);
        let of = self.clone();
        AHEAD.set(Some(Ahead { of, gate }));
        // (whoever waits for it is told in any case)
        let check = || (self.check)(&env.asking(asked.clone()), self.decl.get());
        let says = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check));
        drop(AHEAD.take());
        drop(scopes);
        interrupt::give_up(false);
        let notes = std::mem::take(&mut *lock(&asked.0));
        match says {
            Ok(Some(says)) if !notes.all => State::Found(Found {
                imports: Shared::new(env.imports_identity()),
                asked: notes.of,
                says,
            }),
            _ if !notes.missing.is_empty() => State::Waits(notes.missing),
            _ => State::Nothing,
        }
    }

    /// What was found of it, now that its turn has come ([`Waiting::comes`]). Somebody may be at it: that's waited for, unless the turn goes by
    /// nothing of it.
    fn found(&self, alone: bool) -> Option<Found> {
        let is_at_work = |s: &mut State| matches!(s, State::AtWork);
        let mut state = lock(&self.state);
        if is_at_work(&mut state) {
            if alone {
                self.left.store(true, Ordering::Relaxed);
                return None;
            }
            // (another worker runs what's queued meanwhile, as for a task that waits for another one)
            let wait = || self.done.wait_while(state, is_at_work);
            state = slean_rt::task::blocking_always(wait).unwrap_or_else(|e| e.into_inner());
        }
        match std::mem::replace(&mut *state, State::Nothing) {
            State::Found(found) => Some(found),
            _ => None,
        }
    }
}

/// The check that this thread makes ahead of its turn.
struct Ahead {
    of: Arc<Waiting>,
    gate: Option<Gate>,
}

thread_local! {
    static AHEAD: std::cell::RefCell<Option<Ahead>> = const { std::cell::RefCell::new(None) };
}

slean_base::noted! {
    /// The check that this thread makes ahead of its turn, noted before an evaluation (`slean_base::scoped`).
    pub fn note { ahead: none(AHEAD) }
}

/// Whether the check of this thread is made ahead of a turn that has come by now, and nobody waits for it.
pub(crate) fn is_left() -> bool {
    let is_left = |a: &Ahead| a.of.left.load(Ordering::Relaxed);
    AHEAD.with(|a| a.borrow().as_ref().is_some_and(is_left))
}

/// For a check that's made ahead of its turn: what the checks like it may hold together, and its number among them.
pub(crate) fn share() -> Option<(Gate, usize)> {
    let share = |a: &Ahead| Some((a.gate.clone()?, a.of.number));
    AHEAD.with(|a| a.borrow().as_ref().and_then(share))
}

/// The most helpers.
const HELPERS: usize = 16;

/// The least that the waiting checks have to take together, by the last ones, for another helper to be worth its task.
const WORTH: Duration = Duration::from_millis(3);

/// What a check is taken to need as long as a session has made none. (The first one of a file may be a long one, and others wait.)
const UNKNOWN: Duration = Duration::from_millis(1);

/// How many of the theorems that may be begun are looked at: the others wait behind these.
const LOOKED_AT: usize = 4 * HELPERS;

/// How many helpers a session has at most, where somebody asks for a number (`SLEAN_TUNE=theorems-ahead`), whatever else the machine does.
fn most_ahead() -> Option<usize> {
    static MOST: OnceLock<Option<usize>> = OnceLock::new();
    *MOST.get_or_init(|| slean_base::tune("theorems-ahead"))
}

/// The theorems of a session that wait, and those who help with them.
#[derive(Default)]
struct Row {
    /// By the addresses of their declarations.
    all: FxHashMap<usize, Arc<Waiting>>,
    /// Those of them that somebody may begin, in the order in which they were handed over.
    open: VecDeque<Arc<Waiting>>,
    /// Those that somebody is at.
    at_work: Vec<Arc<Waiting>>,
    /// How many were handed over.
    count: usize,
    /// How many stayed when it was looked last whether each still has a turn to come.
    stayed: usize,
    /// What a theorem's check takes, by the last ones if there were any; and since when the one of the turn that it is runs.
    pace: Option<Duration>,
    turn: Option<Instant>,
    /// The helpers that were begun and haven't ended.
    helpers: usize,
    /// How many processors had nothing to do when the system was asked last, less the helpers begun since, and when that was.
    idle: usize,
    looked: Option<Instant>,
    /// The environment of the turn that it is, or of the last one if some wait still.
    env: Option<(Shared<Obj>, Records)>,
    /// What the checks that somebody is at may hold together, by the memory that there was at that time.
    gate: Option<(Gate, Instant)>,
    /// How many more the memory had room for then, less the helpers begun since.
    room: usize,
    /// How many regions had been freed when the first of them came ([`regions::generation`]).
    freed: u64,
}

impl Row {
    /// Lets go of what's held. Where a region was freed since the first came, that may lie in it: then it's forgotten.
    fn let_go(&mut self) {
        let at_work = self.at_work.iter();
        at_work.for_each(|w| w.left.store(true, Ordering::Relaxed));
        let theorems = (
            std::mem::take(&mut self.all),
            std::mem::take(&mut self.open),
        );
        let held = (theorems, self.env.take());
        if self.freed != regions::generation() {
            std::mem::forget(held);
        }
        self.freed = regions::generation();
    }

    /// The first ones that somebody may begin.
    fn first(&mut self) -> impl ExactSizeIterator<Item = &Arc<Waiting>> {
        // (those whose turn came before anybody began them are none any more)
        while self.open.front().is_some_and(|w| !w.is_open()) {
            self.open.pop_front();
        }
        self.open.iter().take(LOOKED_AT)
    }

    /// The first theorem that can be begun in an environment of the constants `own`, which is begun now.
    fn next(&mut self, own: &Records) -> Option<Arc<Waiting>> {
        let at = self.first().position(|w| w.begins(own))?;
        let w = self.open.remove(at)?;
        self.at_work.push(w.clone());
        Some(w)
    }

    /// `w`, which somebody was at, came to `state`.
    fn put(&mut self, w: Arc<Waiting>, state: State) {
        self.at_work.retain(|other| !Arc::ptr_eq(other, &w));
        let is_left = w.left.load(Ordering::Relaxed);
        let waits = matches!(state, State::Waits(_)) && !is_left;
        *lock(&w.state) = if is_left { State::Nothing } else { state };
        w.done.notify_all();
        if waits {
            let at = self.open.partition_point(|o| o.number < w.number);
            self.open.insert(at, w);
        }
    }

    /// How many helpers the theorems that wait are worth, besides those that are there, on the processors that have nothing to do.
    fn wants(&mut self) -> usize {
        let Some(own) = self.env.as_ref().map(|(_, own)| own.clone()) else {
            return 0;
        };
        let set = most_ahead();
        let most = set.unwrap_or(HELPERS.min(concurrency::share().saturating_sub(1)));
        // (a long check tells what they take before it's over)
        let turn = self.turn.map_or(Duration::ZERO, |from| from.elapsed());
        let (pace, helpers) = (self.pace.unwrap_or(UNKNOWN).max(turn / 2), self.helpers);
        let first = self.first();
        if helpers >= most || pace * (first.len() as u32) < WORTH {
            return 0;
        }
        let ready = first.filter(|w| w.is_ready(&own)).count();
        let each = WORTH.as_nanos().div_ceil(pace.as_nanos());
        let worth = ready / usize::try_from(each).unwrap_or(usize::MAX);
        let mut more = worth.min(most).saturating_sub(helpers);
        if more > 0 {
            more = more.min(self.room());
        }
        if more == 0 || set.is_some() {
            self.room -= more;
            return more;
        }
        // (the answer is some system calls away: once in a while is enough)
        if self.looked.is_none_or(|at| at.elapsed() >= WORTH) {
            // (of the machine's: that the process has no more threads than it was given is the task manager's to see to)
            self.idle = concurrency::idle(concurrency::processors()).unwrap_or(HELPERS);
            self.looked = Some(Instant::now());
        }
        let more = more.min(self.idle);
        self.idle -= more;
        self.room -= more;
        more
    }

    /// How many more checks beside one another the memory has room for.
    fn room(&mut self) -> usize {
        // (Who asks reads some files: once in a while is enough.)
        let is_old = |(_, at): &(Gate, Instant)| at.elapsed() >= Duration::from_secs(1);
        if self.gate.as_ref().is_none_or(is_old) {
            let gate = self.gate.take().map(|(gate, _)| gate);
            gate.iter().for_each(Gate::renew);
            let gate = gate.or_else(Gate::for_run);
            self.room = gate.as_ref().map_or(HELPERS, Gate::more_light_checks);
            self.gate = gate.map(|gate| (gate, Instant::now()));
        }
        self.room
    }

    /// A theorem's check took `time`.
    fn took(&mut self, time: Duration) {
        self.pace = Some(self.pace.map_or(time, |pace| (pace + time) / 2));
    }
}

impl Drop for Row {
    /// (With its session. What lies in a region that was freed is forgotten then, too.)
    fn drop(&mut self) {
        self.let_go();
    }
}

/// A session's [`Row`].
#[derive(Default)]
struct Theorems {
    row: Mutex<Row>,
    /// Somebody who was at a theorem isn't any more.
    done: Condvar,
}

static THEOREMS: SessionLocal<Theorems> = SessionLocal::new();

impl Theorems {
    fn row(&self) -> MutexGuard<'_, Row> {
        let mut row = lock(&self.row);
        if row.freed != regions::generation() {
            row.let_go();
        }
        row
    }

    fn ask(
        self: &Arc<Self>,
        decl: &Declaration,
        limits: [usize; 2],
        cancel_tk: Option<&Obj>,
        check: Check,
    ) {
        let mut row = self.row();
        // (one that nobody else has any more never gets its turn)
        if row.all.len() > 2 * row.stayed + LOOKED_AT {
            let has_turn = |w: &Arc<Waiting>| !w.decl.get().obj().is_likely_unshared();
            row.all.retain(|_, w| has_turn(w));
            row.open.retain(has_turn);
            row.stayed = row.all.len();
        }
        row.count += 1;
        let w = Arc::new(Waiting {
            number: row.count,
            decl: Shared::new(decl.clone()),
            limits,
            cancel_tk: cancel_tk.map(|tk| Shared::new(tk.clone())),
            check,
            state: Mutex::new(State::Waits(Vec::new())),
            done: Condvar::new(),
            left: AtomicBool::new(false),
        });
        row.all.insert(decl.obj().addr(), w.clone());
        row.open.push_back(w);
        // (the turn that it is now began with the helpers that it was worth then)
        self.begin(row);
    }

    /// [`turn`]
    fn turn<T>(
        self: &Arc<Self>,
        env: &Environment,
        decl: &Declaration,
        alone: bool,
        yes: impl FnOnce(Found) -> T,
        check: impl FnOnce() -> T,
    ) -> T {
        let found = self.take(env, decl, alone);
        let answer = match found.filter(|f| f.holds_in(env)) {
            Some(found) => yes(found),
            None if matches!(decl.view(), DeclarationView::ThmDecl { .. }) => {
                let from = Instant::now();
                self.row().turn = Some(from);
                let answer = check();
                let mut row = self.row();
                row.turn = None;
                row.took(from.elapsed());
                answer
            }
            None => check(),
        };
        self.is_over();
        answer
    }

    /// A turn is over. Its environment is held for those that wait, and for nobody else.
    fn is_over(&self) {
        let mut row = self.row();
        let env = match row.all.is_empty() {
            true => row.env.take(),
            false => None,
        };
        drop(row);
        drop(env);
    }

    /// What was found of `decl` before its turn, which has come, in `env`. (Meanwhile, and until the next turn, others help with the rest.)
    fn take(self: &Arc<Self>, env: &Environment, decl: &Declaration, alone: bool) -> Option<Found> {
        let mut row = self.row();
        if row.count == 0 {
            return None;
        }
        let w = row.all.remove(&decl.obj().addr());
        if let Some(w) = &w {
            w.comes();
        }
        // (An environment that this thread has for itself stays its own: shared, Lean copies a part of it at the next constant. One that a
        // theorem goes into came from another task.)
        if !alone && env.obj().rc() <= 0 {
            // (for those that are handed over while it's checked, too)
            let env = (Shared::new(env.obj().clone()), env.own().clone());
            let was = row.env.replace(env);
            self.begin(row);
            drop(was);
        } else {
            drop(row);
        }
        let w = w?;
        let found = w.found(alone || w.limits != interrupt::given());
        found.filter(|_| w.limits == interrupt::given() && !alone)
    }

    /// The turn of `decl` came and went without a check.
    fn past(&self, decl: &Declaration) {
        let w = self.row().all.remove(&decl.obj().addr());
        if let Some(w) = w {
            w.comes();
            w.left.store(true, Ordering::Relaxed);
            self.is_over();
        }
    }

    /// Checks the first theorem that waits and can be begun, in the environment that the last turn went into; whether there was one.
    fn check_next(&self) -> bool {
        let mut row = self.row();
        let env = row.env.as_ref().map(|(object, own)| {
            let imports = Imports::from_obj(object.get().clone());
            Environment::of_records(imports, own.clone())
        });
        let next = env.and_then(|env| Some((row.next(env.own())?, env)));
        let Some((w, env)) = next else {
            return false;
        };
        let from = Instant::now();
        let gate = row.gate.as_ref().map(|(gate, _)| gate.clone());
        drop(row);
        let state = w.check(&env, gate);
        drop(env);
        let mut row = lock(&self.row);
        if matches!(state, State::Found(_)) {
            row.took(from.elapsed());
        }
        row.put(w, state);
        self.done.notify_all();
        true
    }

    /// A helper: checks one theorem. Another one goes on after it, behind what the elaborator had to do meanwhile.
    fn help(self: &Arc<Self>) {
        let was_one = self.check_next();
        let mut row = self.row();
        row.helpers -= 1;
        // (this thread's processor, and its memory)
        row.idle += 1;
        row.room += 1;
        if was_one {
            self.begin(row);
        }
    }

    /// Begins as many helpers as the row is worth, each a task of Lean's.
    fn begin(self: &Arc<Self>, mut row: MutexGuard<'_, Row>) {
        let more = row.wants();
        row.helpers += more;
        drop(row);
        if more == 0 {
            return;
        }
        // (the elaborator's thread counts what it allocates, and these objects aren't its own)
        let heartbeats = slean_leanobj::abi::heartbeats();
        for _ in 0..more {
            let its = self.clone();
            let help = Closure::from_fn(1, move |_| {
                its.help();
                Obj::boxed(0)
            });
            let _ = lean_types::externs::init::system::io::base_io_as_task::<Obj>(
                help.into_obj(),
                Nat::small(0),
            );
        }
        slean_leanobj::abi::set_heartbeats(heartbeats);
    }

    /// [`let_go`]
    fn let_go(&self) {
        let mut row = lock(&self.row);
        row.let_go();
        drop(
            self.done
                .wait_while(row, |row: &mut Row| !row.at_work.is_empty()),
        );
    }
}

/// A theorem `decl` will be handed to the kernel in its turn, with these limits ([`Scopes`]).
pub fn ask(
    decl: &Declaration,
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: Option<&Obj>,
) {
    // (What a check reads is told to whoever records it: those are made in their turn. And a process that has a limit of memory, its own or the
    // system's, holds one check's at a time.)
    let is_theorem = matches!(decl.view(), DeclarationView::ThmDecl { .. });
    let alone = most_ahead().unwrap_or(concurrency::budget() - 1) == 0
        || !slean_rt::task::has_workers()
        || slean_record::active()
        || slean_rt::init::memory_limit().is_some()
        || slean_base::stack::is_limited();
    if is_theorem && !alone {
        let limits = [max_heartbeat, max_rec_depth];
        let check = crate::nbe_bridge::yes;
        THEOREMS.get().ask(decl, limits, cancel_tk, check);
    }
}

/// The turn of `decl` in `env`: the yes that was found ahead of it goes to `yes`, where it's the one that a check would give now; else it's what
/// `check` says, always if it's `alone`. Meanwhile helpers check some of the theorems that wait.
pub(crate) fn turn<T>(
    env: &Environment,
    decl: &Declaration,
    alone: bool,
    yes: impl FnOnce(Found) -> T,
    check: impl FnOnce() -> T,
) -> T {
    let alone = alone || slean_record::active();
    THEOREMS.get().turn(env, decl, alone, yes, check)
}

/// The turn of `decl` has come, and it's over before a check: cancelled, or out of heartbeats.
pub(crate) fn past(decl: &Declaration) {
    THEOREMS.get().past(decl);
}

/// Lets go of all that wait: a program frees a region ([`regions::at_free`]), in which what they hold may lie. Whoever is at one of them gives
/// up at the next poll, which is waited for.
pub(crate) fn let_go() {
    THEOREMS.get().let_go();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::records::tests::a_record;
    use lean_types::init::prelude::Name;
    use lean_types::lean::declaration::{ConstantVal, TheoremVal};
    use lean_types::lean::environment::Diagnostics;
    use lean_types::lean::expr::{Expr, ExprView};
    use lean_types::lean::level::Level;
    use lean_types::prelude::*;
    use slean_base::random::Random;
    use std::fmt::Write as _;

    /// A check, as a tree of questions: it says yes or no in the end, and goes on by whether the constant of a name is there, and whether that's
    /// an even or an odd one ([`a_check`]).
    enum Tree {
        Says(bool),
        /// It looks at all constants, and says yes.
        All,
        /// It takes Lean's object of the environment, and says yes.
        Object,
        Asks(u64, [Box<Tree>; 3]),
    }

    impl Tree {
        fn random(r: &mut Random, names: u64, depth: u32) -> Tree {
            if depth == 0 || r.chance(1, 5) {
                return match r.below(12) {
                    0..=2 => Tree::Says(false),
                    3 => Tree::All,
                    4 => Tree::Object,
                    _ => Tree::Says(true),
                };
            }
            let name = r.below(names);
            Tree::Asks(
                name,
                [0; 3].map(|_| Box::new(Tree::random(r, names, depth - 1))),
            )
        }

        /// As a term, which a declaration has as its proof.
        fn term(&self) -> Expr {
            let var = |i| Expr::bvar(Nat::from_u64(i));
            match self {
                Tree::Says(yes) => var(u64::from(*yes)),
                Tree::All => var(2),
                Tree::Object => var(3),
                Tree::Asks(name, on) => on
                    .iter()
                    .fold(var(4 + name), |f, next| Expr::app(f, next.term())),
            }
        }

        fn say(&self, to: &mut String) {
            let _ = match self {
                Tree::Says(false) => write!(to, "no "),
                Tree::Says(true) | Tree::All | Tree::Object => write!(to, "yes "),
                Tree::Asks(name, _) => write!(to, "ask {name} "),
            };
            if let Tree::Asks(_, on) = self {
                on.iter().for_each(|t| t.say(to));
            }
        }
    }

    /// The fingerprint of a name.
    fn key(name: u64) -> Digest {
        a_record(name, 0).fingerprint.name
    }

    /// The `which`th declaration, `name`, whose check is `tree`.
    fn a_theorem(name: u64, which: u8, tree: &Tree) -> Declaration {
        let n = Name::num(
            Name::num(Name::anonymous(), Nat::from_u64(name)),
            Nat::from_u64(which.into()),
        );
        let val = ConstantVal::mk(
            n,
            lean_types::List::from_vec(Vec::new()),
            Expr::sort(Level::zero()),
        );
        let all = lean_types::List::from_vec(Vec::new());
        Declaration::thm_decl(TheoremVal::mk(val, tree.term(), all))
    }

    /// What `d` is: its name, and which one it is.
    fn of(d: &Declaration) -> (u64, u8) {
        use lean_types::init::prelude::NameView::Num;
        let DeclarationView::ThmDecl { val } = d.view() else {
            unreachable!("a theorem")
        };
        let Num { pre, i: which } = val.to_constant_val().name().view() else {
            unreachable!("two numbers")
        };
        let Num { i: name, .. } = pre.view() else {
            unreachable!("two numbers")
        };
        let n = |n: &Nat| n.to_u64().expect("small");
        (n(name), n(which) as u8)
    }

    /// The constants of an environment, or those that a check was given: by their names, which ones.
    type Constants = Vec<(u64, Option<u8>)>;

    /// The yes that a check found ahead: of which declaration, in which environment, and what the kernel noted of it.
    struct Early {
        which: u8,
        env: usize,
        read: Constants,
    }

    /// Those of the row that is tested now, on each thread that helps with it.
    static EARLY: Mutex<Vec<Early>> = Mutex::new(Vec::new());

    /// The check of a declaration that has a [`Tree`] for its proof.
    fn a_check(env: &Environment, d: &Declaration) -> Option<Yes> {
        let DeclarationView::ThmDecl { val } = d.view() else {
            unreachable!("a theorem")
        };
        let (name, which) = of(d);
        let mut at = val.value().clone();
        loop {
            // (as the kernel's poll does; and others get on meanwhile)
            if interrupt::stop_at_start().is_some() {
                return None;
            }
            std::thread::yield_now();
            let mut on = Vec::new();
            while let ExprView::App { r#fn, arg } = at.view() {
                on.push(arg.clone());
                at = r#fn.clone();
            }
            let ExprView::Bvar { de_bruijn_index: i } = at.view() else {
                unreachable!("a tree")
            };
            let asks = match i.to_u64().expect("small") {
                0 => return None,
                says @ 1..=3 => {
                    match says {
                        2 => drop(env.own().clone()),
                        3 => drop(env.obj().clone()),
                        _ => {}
                    }
                    if let Some(asked) = env.asked() {
                        let notes = lock(&asked.0);
                        let which_is = |r: &Arc<Record>| r.fingerprint.statement[0];
                        // (the names are few)
                        let read = (0..NAMES).filter_map(|n| {
                            let read = notes.of.get(&key(n))?;
                            Some((n, read.as_ref().map(which_is)))
                        });
                        if !notes.all {
                            // (its address alone, which the check doesn't go by: as an environment's, that would be noted)
                            let env = Imports::obj(env).addr();
                            let read = read.collect();
                            lock(&EARLY).push(Early { which, env, read });
                        }
                    }
                    return Some((vec![a_record(name, which).read()], None));
                }
                i => i - 4,
            };
            let found = env.own_of(&key(asks)).cloned();
            // (a declaration names some of what it asks for: its check can't begin before those are there)
            if found.is_none()
                && asks % 3 == 0
                && let Some(asked) = env.asked()
            {
                asked.lacks(key(asks));
                return None;
            }
            // (the last one that was put there is the first of the three)
            at = match found.map(|r| r.fingerprint.statement[0] % 2) {
                None => on.swap_remove(2),
                Some(0) => on.swap_remove(1),
                Some(_) => on.swap_remove(0),
            };
        }
    }

    /// The names of the constants in a row.
    const NAMES: u64 = 6;

    /// Ends the helpers of a row, also where the test fails.
    struct End<'a>(&'a AtomicBool);

    impl Drop for End<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }

    /// An environment over the imported constants `imports`, as another object than any other one.
    fn an_environment(imports: &lean_types::compat::KernelConstants, own: Records) -> Environment {
        let no_objects = || lean_obj::LArray::<Obj>::from_vec(Vec::new());
        let header = lean_types::compat::env_header_mk(
            0,
            Name::anonymous(),
            false,
            lean_obj::LArray::from_vec(Vec::new()),
            lean_obj::LArray::from_vec(Vec::new()),
            lean_obj::LArray::from_vec(Vec::new()),
            lean_obj::LArray::from_vec(Vec::new()),
            slean_rt::containers::const_map::empty_const_mod_idx(),
            lean_obj::LArray::from_vec(Vec::new()),
            lean_obj::LArray::from_vec(Vec::new()),
        );
        let env = lean_types::compat::kernel_env_mk(
            imports.clone(),
            false,
            Diagnostics::mk(Obj::boxed(0), false),
            slean_rt::containers::const_map::empty_const_mod_idx(),
            no_objects(),
            no_objects(),
            lean_obj::LArray::from_vec(Vec::new()),
            Nat::small(0),
            header,
        );
        // (as one that comes from another task)
        let env = Shared::new(env.into_obj());
        Environment::of_records(Imports::from_obj(env.get().clone()), own)
    }

    fn say(constants: &Constants, to: &mut String) {
        for (name, which) in constants {
            let _ = match which {
                Some(which) => write!(to, "{name} {which} "),
                None => write!(to, "{name} none "),
            };
        }
    }

    /// spec 014 FR107, spec 006 FR19: what the row says of each theorem, whose checks several threads make ahead of their turns, is what
    /// `proofs/kernel-beside` proves right: `beside_right`, in stock Lean, on no axiom. Its model makes the same checks one after the other, and
    /// gives the same answers and the same constants at the end; and what the kernel notes of each yes that it finds ahead is what the
    /// theorem asks of it: what the check read, in an environment that gives that yes.
    #[test]
    fn the_row_is_the_proved_one() {
        let imports = slean_rt::containers::const_map::empty();
        let mut trace = String::new();
        let [mut used, mut unused, mut nothing] = [0; 3];
        for case in 0..400 {
            let r = &mut Random::of_case(107, case);
            lock(&EARLY).clear();
            let theorems = Arc::new(Theorems::default());
            let count = 4 + r.below(28u8);
            let decls: Vec<(u64, Tree)> = (0..count)
                .map(|_| (r.below(NAMES), Tree::random(r, NAMES, 4)))
                .collect();
            let objects: Vec<Shared<Declaration>> = (decls.iter().zip(0..))
                .map(|((name, tree), which)| Shared::new(a_theorem(*name, which, tree)))
                .collect();
            let limits = [1000, 100];
            let is_over = AtomicBool::new(false);
            let _ = writeln!(trace, "row {NAMES}");
            slean_base::sync::scope(|s| {
                for _ in 0..3 {
                    s.spawn(|| {
                        while !is_over.load(Ordering::Relaxed) {
                            if !theorems.check_next() {
                                std::thread::yield_now();
                            }
                        }
                    });
                }
                let _end = End(&is_over);
                let mut envs = vec![(an_environment(&imports, Records::default()), Vec::new())];
                let mut handed_over = 0;
                for (which, d) in (0u8..).zip(&objects) {
                    // some that come later are handed over, and some never are
                    while handed_over < objects.len() && r.chance(4, 5) {
                        if r.chance(9, 10) {
                            let d = objects[handed_over].get();
                            let heartbeats = slean_leanobj::abi::heartbeats();
                            theorems.ask(d, limits, None, a_check);
                            // (helpers run here at once: a test has no other thread for a task)
                            assert_eq!(slean_leanobj::abi::heartbeats(), heartbeats);
                        }
                        handed_over += 1;
                    }
                    if r.chance(1, 12) {
                        // (its turn comes, and is over before a check; or it never comes)
                        if r.chance(1, 2) {
                            theorems.past(d.get());
                        }
                        continue;
                    }
                    if r.chance(1, 2) {
                        for _ in 0..r.below(12) {
                            theorems.check_next();
                        }
                    }
                    let (env, there): &(Environment, Constants) = envs.last().expect("one");
                    let (alone, other) = (r.chance(1, 15), r.chance(1, 15));
                    let limits = if other { [2000, 100] } else { limits };
                    let scopes = Scopes::new(limits[0], limits[1], None);
                    let (name, tree) = &decls[usize::from(which)];
                    let was_found = std::cell::Cell::new(false);
                    let yes = |f: Found| {
                        was_found.set(true);
                        Some(f.says)
                    };
                    let says = theorems.turn(env, d.get(), alone, yes, || a_check(env, d.get()));
                    drop(scopes);
                    let is_used = was_found.get();
                    assert!(!is_used || !(alone || other), "nobody goes by it");
                    let _ = write!(trace, "turn {name} {which} ");
                    tree.say(&mut trace);
                    let word = if says.is_some() { "yes" } else { "no" };
                    let early = lock(&EARLY);
                    // (the last check of it: another one before that came to nothing)
                    let early = early
                        .iter()
                        .rfind(|e| e.which == which && !(alone || other));
                    match early {
                        None => {
                            assert!(!is_used, "somebody found it");
                            nothing += 1;
                            let _ = writeln!(trace, "nothing {word}");
                        }
                        Some(e) => {
                            [&mut unused, &mut used][usize::from(is_used)].add_assign(1);
                            let how = if is_used { "used" } else { "not" };
                            let _ = write!(trace, "ahead {how} {word} ");
                            say(&e.read, &mut trace);
                            let its =
                                |(env, _): &&(Environment, Constants)| env.obj().addr() == e.env;
                            let (_, there) = envs.iter().find(its).expect("one of the row's");
                            trace.push_str("/ ");
                            say(there, &mut trace);
                            trace.push('\n');
                        }
                    }
                    if let Some((read, _)) = says {
                        let record = a_record(*name, which);
                        assert_eq!(read[0].fingerprint, record.fingerprint, "another one's");
                        let mut there = there.clone();
                        there.retain(|(n, _)| n != name);
                        there.push((*name, Some(which)));
                        let own = env.own().with(record);
                        envs.push((an_environment(&imports, own), there));
                    }
                }
                trace.push_str("end ");
                say(&envs.last().expect("one").1, &mut trace);
                trace.push('\n');
            });
        }
        let (theorems, said) = slean_test_env::tied("kernel-beside", &trace);
        let of_nothing = "'KernelBeside.beside_right' does not depend on any axioms";
        assert!(
            matches!(&theorems[..], [t] if t.ends_with(of_nothing)),
            "{theorems:?}"
        );
        println!("{said}used {used}, not used {unused}, nothing found {nothing}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!([used, unused, nothing].iter().all(|&n| n > 500), "{said}");
    }

    use std::ops::AddAssign as _;
}
