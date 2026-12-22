//! Speculative parallel kernel checks (spec 014 FR41, DEC-18), on unless `SLEAN_TUNE=par-kernel-workers=0`.
//!
//! Lean's `addDecl` checks an asynchronously added declaration in a task mapped over
//! `Environment.checked`, the kernel environment that the previous check produces, so the checks
//! of a file run one after another, however many proofs elaborate in parallel. Here, as soon as
//! `addDecl` has created such a task, slean-env's kernel check hook hands the declaration to this
//! module, and a worker thread runs the same check right away. It checks against a speculative
//! environment: the latest checked environment seen, plus the declarations submitted since that a
//! speculative check accepted. While it runs, every answer the check gets from its environment is
//! recorded: each constant it looks up, by name, with the object found, and whether quotients are
//! initialized.
//!
//! So a speculative check never computes with a declaration no check has accepted, as Lean's kernel
//! never does: one that is wrong can make a check compute without end, or until memory runs out.
//! A declaration that names one not accepted yet is not checked ahead; its real check checks it.
//!
//! When the real check task reaches the kernel (`lean_elab_add_decl`), it uses the speculation
//! only if all of these hold:
//! - the speculation accepted the declaration;
//! - the real environment gives every recorded lookup the same answer: the same `ConstantInfo`
//!   object or none (a checked declaration is its own constant info, so only the same
//!   declaration matches);
//! - the limits and the cancellation token are the same, the token is not set, the tick count
//!   starts at zero as it did on the worker, diagnostics are off, and the stack has room for at
//!   least the depth the worker allowed itself.
//!
//! The kernel's work is a function of the declaration, the limits and those answers, so the real
//! check would repeat the speculation step for step, with the same `check_system` ticks. The real
//! call then adds the declaration without checking (exactly what a successful check adds),
//! charges the speculation's allocations to this thread's heartbeats, and leaves the tick count
//! where the check would have left it. In every other case, rejections included, the check runs
//! as before. Verdicts, messages, deterministic timeouts and recursion limits stay the
//! reference's.

use crate::environment::Environment;
use lean_obj::{LString, Obj, Value as _};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::declaration::{Declaration, DeclarationView, DefinitionSafety};
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_base::sync::{Arc, Condvar, Mutex, OnceLock};
use slean_leanobj::abi::{add_heartbeats, heartbeats, set_heartbeats};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;

/// The cap on speculation workers: `SLEAN_TUNE=par-kernel-workers=N` (0: none, no speculation),
/// else [`default_workers`].
pub(crate) fn workers() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| parse_workers(slean_base::tune("par-kernel-workers"), default_workers()))
}

fn parse_workers(tuned: Option<usize>, default: usize) -> usize {
    tuned.unwrap_or(default)
}

/// Whether speculation is on.
pub(crate) fn enabled() -> bool {
    workers() > 0
}

/// The default cap on workers: the process's thread budget (spec 010 FR58), each worker holding a
/// place in it while it lives (they start only as jobs wait, and only while the budget lends one).
fn default_workers() -> usize {
    slean_base::concurrency::budget()
}

/// spec 010 FR17: whether submitted declarations are frozen (`Shared::freeze`): their objects never
/// freed, their counts never touched again. The workers instantiate and compare the same
/// declarations' terms as the elaborating threads, and every reference they took and dropped to an
/// object shared with those threads bounced its count's cache line between cores: on a structure
/// of dependent fields (`big_struct_dep`), 8 workers retired 0.2 G instructions in 24 G cycles and
/// used 6 times the CPU of no speculation; frozen, the file takes a third of the time and a fifth
/// of the CPU. A batch elaboration keeps its declarations to the end (the environment it writes),
/// so freezing them costs no memory there, but for those of abandoned elaboration branches (+0.25%
/// max RSS on a deriving-heavy file whose submissions are a quarter abandoned). Only a batch elaboration freezes, as `lean_main` decides
/// from its options (`slean_rt::init::batch_elaboration`): a long-lived process (the language
/// server and its file workers, a `--run` script, the REPL, Lake) elaborates file after
/// file, or edit after edit, and would keep every version.
fn freeze_declarations() -> bool {
    // read at each call: `lean_main` sets it after the initializers, which may add declarations
    slean_rt::init::batch_elaboration()
}

/// The kernel's hook for the checks `addDecl` runs in tasks (spec 014 FR41: the speculative checks):
/// called with the declaration, the kernel environment its check task waits for when already
/// computed, the check's cancellation token and its limits (`maxHeartbeats` thousands,
/// `maxRecDepth`), once the task exists (its closure made them multi-threaded). slean-lean's
/// `env::add_decl` calls it.
pub type KernelCheckHook = fn(&lean_obj::Obj, Option<&lean_obj::Obj>, &lean_obj::Obj, usize, usize);

static KERNEL_CHECK_HOOK: OnceLock<KernelCheckHook> = OnceLock::new();

/// The registered [`KernelCheckHook`], if speculation is on.
pub fn kernel_check_hook() -> Option<KernelCheckHook> {
    KERNEL_CHECK_HOOK.get().copied()
}

/// Registers [`hook`] with `addDecl` when speculation is on.
pub(crate) fn install() {
    if enabled() {
        let _ = KERNEL_CHECK_HOOK.set(hook);
    }
}

/// The kernel check hook ([`KernelCheckHook`]).
fn hook(
    decl: &lean_obj::Obj,
    checked: Option<&lean_obj::Obj>,
    cancel_tk: &lean_obj::Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
) {
    let decl = from_handle(decl);
    let checked = checked.map(from_handle);
    let tk = from_handle(cancel_tk);
    submit(
        &decl,
        checked.as_ref(),
        Some(&tk),
        max_heartbeat,
        max_rec_depth,
    );
}

/// A new reference to a lean-obj handle's object.
fn from_handle(o: &lean_obj::Obj) -> Obj {
    o.clone()
}

/// A Lean object that threads may share: a scalar, a multi-threaded object (atomic counts) or a
/// persistent one (count never touched): lean-obj's `Shared` (spec 003 DEC-4).
type SharedObj = lean_obj::Shared<Obj>;

/// `o` as a [`SharedObj`] when it is already shareable (nothing is marked).
fn shared_of(o: &Obj) -> Option<SharedObj> {
    (o.rc() <= 0).then(|| lean_obj::Shared::new(o.clone()))
}

/// `o`, its object graph marked multi-threaded (`mark_mt`), as a [`SharedObj`].
fn share_mt(o: &Obj) -> SharedObj {
    lean_obj::Shared::new(o.clone())
}

/// One component of a name, as Rust data: recording a name takes no reference to it, so the
/// speculative check runs with the reference counts the real one would have.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Part {
    Str(Box<str>),
    Num(u64),
}

/// A name's components from the root, or `None` for a numeral above `u32` (never recorded).
fn name_parts(n: &Name) -> Option<Vec<Part>> {
    let mut parts = Vec::new();
    let mut c = n;
    loop {
        c = match c.view() {
            NameView::Str { pre, str } => {
                parts.push(Part::Str(str.as_str().into()));
                pre
            }
            NameView::Num { pre, i } => {
                let k = i.as_obj().unbox().filter(|&k| k <= u32::MAX as usize)?;
                parts.push(Part::Num(k as u64));
                pre
            }
            _ => break,
        };
    }
    parts.reverse();
    Some(parts)
}

/// Whether `n` has the components `parts`.
fn name_has_parts(n: &Name, parts: &[Part]) -> bool {
    let mut c = n;
    for p in parts.iter().rev() {
        c = match (p, c.view()) {
            (Part::Str(s), NameView::Str { pre, str }) if str.as_str() == &**s => pre,
            (Part::Num(k), NameView::Num { pre, i })
                if i.as_obj().unbox().is_some_and(|v| v as u64 == *k) =>
            {
                pre
            }
            _ => return false,
        };
    }
    matches!(c.view(), NameView::Anonymous)
}

/// The name with components `parts` (allocates: the caller restores the heartbeats).
fn mk_name_of_parts(parts: &[Part]) -> Name {
    parts.iter().fold(Name::anonymous(), |n, p| match p {
        Part::Str(s) => Name::str(n, LString::new(s)),
        Part::Num(k) => Name::num(n, lean_obj::Nat::from_u64(*k)),
    })
}

/// A recorded lookup: the name and the constant info found, if any.
struct Read {
    hash: u64,
    parts: Vec<Part>,
    found: Option<SharedObj>,
    /// Whether the check had the constant's value ([`record_value`]).
    value: bool,
}

/// What a speculative check read from its environment.
#[derive(Default)]
struct Recorder {
    reads: Vec<Read>,
    /// Indices into `reads` by name hash.
    by_hash: FxHashMap<u64, Vec<usize>>,
    quot: Option<bool>,
    /// A read that cannot be replayed (a numeral name component above `u32`, a constant info
    /// other threads may not share): the speculation is not used.
    poisoned: bool,
}

thread_local! {
    static RECORDING: Cell<bool> = const { Cell::new(false) };
    static RECORDER: RefCell<Recorder> = RefCell::new(Recorder::default());
}

/// Whether this thread runs a speculative check (whose environment reads are recorded).
#[inline]
pub(crate) fn recording() -> bool {
    RECORDING.with(|r| r.get())
}

/// Records `find(n)` of the speculative check running on this thread.
pub(crate) fn record_find(n: &Name, found: Option<&Obj>) {
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let hash = n.hash();
        if let Some(ids) = r.by_hash.get(&hash)
            && ids.iter().any(|&i| name_has_parts(n, &r.reads[i].parts))
        {
            // A check's environment never changes: a name gets the same answer each time.
            return;
        }
        let Some(parts) = name_parts(n) else {
            r.poisoned = true;
            return;
        };
        let found = match found.map(shared_of) {
            None => None,
            Some(Some(s)) => Some(s),
            Some(None) => {
                r.poisoned = true;
                return;
            }
        };
        let i = r.reads.len();
        r.reads.push(Read {
            hash,
            parts,
            found,
            value: false,
        });
        r.by_hash.entry(hash).or_default().push(i);
    });
}

/// Records that the speculative check running on this thread has the value of the constant `n`,
/// which it looked up ([`record_find`]).
pub(crate) fn record_value(n: &Name) {
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let Recorder { reads, by_hash, .. } = &mut *r;
        for &i in by_hash.get(&n.hash()).into_iter().flatten() {
            if name_has_parts(n, &reads[i].parts) {
                reads[i].value = true;
            }
        }
    });
}

/// Records `is_quot_initialized()` of the speculative check running on this thread.
pub(crate) fn record_quot(b: bool) {
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        match r.quot {
            Some(q) if q != b => r.poisoned = true,
            _ => r.quot = Some(b),
        }
    });
}

/// A speculative check that accepted its declaration.
struct Spec {
    /// Immutable imported-constants identity (`constants.map₁`) of the speculative environment.
    imports_id: SharedObj,
    /// Immutable header identity (`header`) of the speculative environment.
    header_id: SharedObj,
    reads: Vec<Read>,
    quot: Option<bool>,
    /// The Lean objects the check allocated (its heartbeats).
    allocs: u64,
    /// The `check_system` ticks it counted from zero.
    ticks: usize,
    /// The stack the worker allowed the check (bytes above its stack-check threshold).
    stack: usize,
    /// What the check gave, for the declaration to be added (spec 014 FR80).
    accepted: slean_kernel::Accepted,
}

enum State {
    /// Waiting for the engine thread.
    Submitted,
    /// Waiting for a worker.
    Queued,
    Running,
    /// `Err`: the speculation cannot be used (rejected, interrupted, poisoned), and why.
    Done(Result<Arc<Spec>, Why>),
    /// The real check took the declaration (it checks it itself).
    Taken,
}

/// A submitted declaration and its speculation.
struct Slot {
    decl: SharedObj,
    cancel_tk: Option<SharedObj>,
    max_heartbeat: usize,
    max_rec_depth: usize,
    state: Mutex<State>,
    done: Condvar,
    /// Whether its real check has started (`consume` took the slot).
    taken: std::sync::atomic::AtomicBool,
    /// Its place among the submissions the engine thread got.
    order: std::sync::atomic::AtomicUsize,
}

/// The submitted declarations by address (a slot keeps its declaration alive, so the address
/// identifies it), oldest first.
#[derive(Default)]
struct Slots {
    by_addr: FxHashMap<usize, Arc<Slot>>,
    order: VecDeque<usize>,
}

/// Slots kept for declarations whose real check never comes (abandoned elaboration branches).
const MAX_SLOTS: usize = 1 << 14;

fn slots() -> &'static Mutex<Slots> {
    static S: OnceLock<Mutex<Slots>> = OnceLock::new();
    S.get_or_init(|| Mutex::new(Slots::default()))
}

/// Whether the kernel checks `d` before adding it: axioms, definitions that are not unsafe,
/// theorems and opaque constants (as Lean's kernel's `add_*` do). An unsafe definition is
/// added before its value is checked, and mutual definitions, inductive types and quotients are
/// added in other ways.
fn speculable(d: &Declaration) -> bool {
    match d.view() {
        DeclarationView::AxiomDecl { .. }
        | DeclarationView::ThmDecl { .. }
        | DeclarationView::OpaqueDecl { .. } => true,
        DeclarationView::DefnDecl { val } => val.safety() != DefinitionSafety::Unsafe,
        _ => false,
    }
}

/// `addDecl` has created the task that checks `decl` (slean-env's kernel check hook): queues its
/// speculative check. `checked` is the kernel environment the task waits for, when already
/// computed; `cancel_tk` is the check's cancellation token. Allocates no Lean object on this
/// thread.
pub(crate) fn submit(
    decl: &Obj,
    checked: Option<&Obj>,
    cancel_tk: Option<&Obj>,
    max_heartbeat: usize,
    max_rec_depth: usize,
) {
    if !enabled() || !speculable(Declaration::cast_ref(decl)) {
        return;
    }
    // The kernel's persistent objects exist before a worker allocates (`initialize` takes its
    // own allocations out of this thread's heartbeats).
    crate::initialize();
    let Some(d) = shared_of(decl) else {
        return;
    };
    if freeze_declarations() {
        d.freeze();
    }
    let cancel_tk = match cancel_tk.map(shared_of) {
        None => None,
        Some(Some(t)) => Some(t),
        Some(None) => return,
    };
    let slot = Arc::new(Slot {
        decl: d,
        cancel_tk,
        max_heartbeat,
        max_rec_depth,
        state: Mutex::new(State::Submitted),
        done: Condvar::new(),
        taken: std::sync::atomic::AtomicBool::new(false),
        order: std::sync::atomic::AtomicUsize::new(0),
    });
    {
        let mut s = slots().lock().expect("speculation slots");
        let key = slot.decl.get().addr();
        s.by_addr.insert(key, slot.clone());
        s.order.push_back(key);
        while s.order.len() > MAX_SLOTS {
            if let Some(k) = s.order.pop_front() {
                s.by_addr.remove(&k);
            }
        }
    }
    let checked = checked.and_then(shared_of);
    let session = match slean_rt::session::current() {
        Some(s) => (s.id(), Some(Arc::downgrade(&s))),
        None => (0, None),
    };
    engine().push(Msg::Submit(Submission {
        slot,
        checked,
        session,
    }));
}

/// The engine thread's messages.
enum Msg {
    /// A declaration whose check task exists.
    Submit(Submission),
    /// A declaration of the session of this number that its speculative check accepted.
    Accepted(u64, Accepted),
}

/// A declaration a speculative check accepted, and what the check read.
#[derive(Clone)]
struct Accepted {
    slot: Arc<Slot>,
    spec: Arc<Spec>,
}

/// A submission for the engine thread.
struct Submission {
    slot: Arc<Slot>,
    checked: Option<SharedObj>,
    /// spec 044 FR3: the session the declaration was elaborated in (its number, 0 for none, and
    /// the session itself, to drop its speculative environment once it ends): each session's
    /// declarations are checked against its own speculative environment.
    session: (u64, Option<std::sync::Weak<slean_rt::session::Session>>),
}

/// A queue served by threads of its own.
struct Queue<T> {
    items: Mutex<VecDeque<T>>,
    ready: Condvar,
}

impl<T> Queue<T> {
    fn new() -> Queue<T> {
        Queue {
            items: Mutex::new(VecDeque::new()),
            ready: Condvar::new(),
        }
    }
    fn push(&self, t: T) {
        self.items.lock().expect("speculation queue").push_back(t);
        self.ready.notify_one();
    }
    fn pop(&self) -> T {
        let mut q = self.items.lock().expect("speculation queue");
        loop {
            if let Some(t) = q.pop_front() {
                return t;
            }
            q = self.ready.wait(q).expect("speculation queue");
        }
    }
}

/// The engine thread's queue: it keeps the speculative environment, hands each submitted declaration
/// with it to the workers, in submission order, and adds those they accept to it.
fn engine() -> &'static Queue<Msg> {
    static E: OnceLock<Queue<Msg>> = OnceLock::new();
    E.get_or_init(|| {
        std::thread::Builder::new()
            .name("slean-kernel-spec".into())
            .spawn(engine_main)
            .expect("failed to create the speculation engine thread");
        Queue::new()
    })
}

/// Which pending declarations a rebase keeps ([`SpecEnv::rebase`]), given for each, oldest
/// first, whether the checked environment has it and whether its real check has started: those
/// the checked environment lacks, but not one whose check has started if it has a declaration
/// submitted after it.
fn kept_at_rebase(pending: &[(bool, bool)]) -> Vec<bool> {
    let last = pending.iter().rposition(|&(checked, _)| checked);
    pending
        .iter()
        .enumerate()
        .map(|(i, &(checked, taken))| !checked && (last.is_none_or(|l| i > l) || !taken))
        .collect()
}

/// The speculative environment: a checked kernel environment, with the declarations submitted since
/// that a speculative check accepted. Each is added only where its check would be made again step for
/// step ([`validate`]): every constant in the environment is one a check accepts there.
#[derive(Default)]
struct SpecEnv {
    /// The checked kernel environment `env` is built on.
    base: Option<SharedObj>,
    /// `base` with the declarations of `pending` (multi-threaded). A declaration that left `pending`
    /// for its age (see [`MAX_PENDING`]) stays in it until the next rebuild.
    env: Option<SharedObj>,
    /// In the order they were submitted, in which each comes after those its check read.
    pending: VecDeque<Accepted>,
}

/// The most pending declarations the engine keeps, oldest first: a rebuild of the speculative
/// environment (`rebase`, `without`, `prune_cancelled`) adds each of them again, so the engine's
/// work per submission stays bounded however far the checks lag behind. An older one is a
/// declaration whose check has not reached the checked environment after this many newer
/// ones; the declarations that need it are checked ahead again once a checked environment has it.
const MAX_PENDING: usize = 256;

impl Slot {
    /// Whether the check's cancellation token is set (its elaboration was cancelled).
    fn cancelled(&self) -> bool {
        self.cancel_tk
            .as_ref()
            .is_some_and(|t| crate::interrupt::token_is_set(Some(t.get())))
    }

    fn name(&self) -> Name {
        decl_name(Declaration::cast_ref(self.decl.get())).clone()
    }

    /// Whether `env` holds this declaration (a checked declaration is its own constant info).
    fn in_env(&self, env: &Environment) -> bool {
        env.find(&self.name())
            .is_some_and(|i| i.obj().ptr_eq(self.decl.get()))
    }
}

impl Accepted {
    /// `env` with this declaration, if its check would accept it there too, and `env` has no constant
    /// of its name (spec 014 FR41: a rolled-back branch's declaration must never replace a checked
    /// constant or another branch's constant under the same name).
    fn add_to(&self, env: &Environment) -> Option<Environment> {
        if env.find(&self.slot.name()).is_some() || !validate(env, &self.spec) {
            return None;
        }
        let d = Declaration::cast_ref(self.slot.decl.get());
        env.add_checked(d, &self.spec.accepted).ok()
    }
}

impl SpecEnv {
    /// `base` with the pending declarations `keep` accepts added again; those added.
    fn build(
        base: &SharedObj,
        pending: impl IntoIterator<Item = Accepted>,
        mut keep: impl FnMut(&Environment, &Slot) -> bool,
    ) -> (Environment, VecDeque<Accepted>) {
        let mut env = Environment::from_obj(base.get().clone());
        let mut kept = VecDeque::new();
        for d in pending {
            if keep(&env, &d.slot)
                && let Some(e) = d.add_to(&env)
            {
                env = e;
                kept.push_back(d);
            }
        }
        (env, kept)
    }

    /// Builds on `checked`, a checked environment newer than `base`: the pending declarations it
    /// lacks are added again (but those of cancelled elaborations). Whether it moved.
    ///
    /// A pending declaration whose real check has started, and that `checked` lacks although it
    /// has a declaration submitted after it, never reaches it: its elaboration branch was
    /// abandoned (as when structural recursion tries an argument, or a deriving handler an
    /// instance: their checks run on their own branches) or its check failed. It leaves, with
    /// those `checked` has. Kept, such declarations piled up (a quarter of a deriving-heavy
    /// file's submissions), and every rebuild added all of them again. One whose check has not
    /// started stays: a theorem elaborated in parallel is submitted when its proof is done,
    /// possibly after declarations the chain checks later.
    fn rebase(&mut self, checked: &SharedObj) -> bool {
        if self
            .base
            .as_ref()
            .is_some_and(|b| b.get().ptr_eq(&checked.get()))
        {
            return false;
        }
        let checked_env = Environment::from_obj(checked.get().clone());
        let pending = std::mem::take(&mut self.pending);
        let flags: Vec<(bool, bool)> = pending
            .iter()
            .map(|d| {
                (
                    d.slot.in_env(&checked_env),
                    d.slot.taken.load(std::sync::atomic::Ordering::Acquire),
                )
            })
            .collect();
        let rest = pending
            .into_iter()
            .zip(kept_at_rebase(&flags))
            .filter_map(|(d, keep)| keep.then_some(d));
        let (env, kept) = SpecEnv::build(checked, rest, |env, s| !s.cancelled() && !s.in_env(env));
        self.base = Some(checked.clone());
        self.env = Some(share_mt(env.obj()));
        self.pending = kept;
        true
    }

    /// Drops the declarations of cancelled elaborations, so that nothing keeps them alive
    /// (olean/db's requirement for long-lived servers).
    fn prune_cancelled(&mut self) {
        if !self.pending.iter().any(|d| d.slot.cancelled()) {
            return;
        }
        let Some(base) = self.base.as_ref().map(SharedObj::clone) else {
            return;
        };
        let (env, kept) = SpecEnv::build(&base, std::mem::take(&mut self.pending), |_, s| {
            !s.cancelled()
        });
        self.env = Some(share_mt(env.obj()));
        self.pending = kept;
    }

    /// Adds a declaration its speculative check accepted ([`Accepted::add_to`]).
    fn push(&mut self, d: Accepted) {
        let Some(env) = &self.env else { return };
        if let Some(e) = d.add_to(&Environment::from_obj(env.get().clone())) {
            self.env = Some(share_mt(e.obj()));
            let place = |d: &Accepted| d.slot.order.load(std::sync::atomic::Ordering::Relaxed);
            let at = self.pending.partition_point(|p| place(p) < place(&d));
            self.pending.insert(at, d);
            if self.pending.len() > MAX_PENDING {
                self.pending.pop_front();
            }
        }
    }

    /// The speculative environment without the pending declarations named `name`, if the base
    /// lacks it.
    fn without(&self, name: &Name) -> Option<SharedObj> {
        let base = self.base.as_ref()?;
        if Environment::from_obj(base.get().clone())
            .find(name)
            .is_some()
        {
            return None;
        }
        let (env, _) = SpecEnv::build(base, self.pending.iter().cloned(), |_, s| &s.name() != name);
        Some(share_mt(env.obj()))
    }
}

/// Whether speculating on `slot` can pay for its CPU now: the machine has an idle core (fewer
/// runnable threads than CPUs), so that a build that keeps every core busy pays nothing for
/// speculation.
fn worth_speculating(_slot: &Slot) -> bool {
    idle_core()
}

/// Whether fewer threads are runnable than there are CPUs (`/proc/loadavg`'s fourth field),
/// read at most every 50 ms. True when unknown.
fn idle_core() -> bool {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    static LAST_MS: AtomicU64 = AtomicU64::new(0);
    static IDLE: AtomicBool = AtomicBool::new(true);
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    let now = START
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_millis() as u64
        + 1;
    let last = LAST_MS.load(Ordering::Relaxed);
    if last != 0 && now.saturating_sub(last) < 50 {
        return IDLE.load(Ordering::Relaxed);
    }
    LAST_MS.store(now, Ordering::Relaxed);
    let cpus = slean_base::concurrency::budget();
    let idle = std::fs::read_to_string("/proc/loadavg")
        .ok()
        .and_then(|s| runnable_threads(&s))
        .is_none_or(|r| r < cpus);
    IDLE.store(idle, Ordering::Relaxed);
    idle
}

/// The runnable threads in a `/proc/loadavg` line (`0.50 0.40 0.30 3/1200 4567`: 3).
fn runnable_threads(loadavg: &str) -> Option<usize> {
    loadavg
        .split_whitespace()
        .nth(3)?
        .split('/')
        .next()?
        .parse()
        .ok()
}

/// Hands `slot` to the workers with `env` and its `session`, unless the real check took it or its
/// elaboration was cancelled, or speculating cannot pay now (`worth_speculating`: the real check
/// takes it).
fn dispatch(
    slot: Arc<Slot>,
    env: &SharedObj,
    session: (u64, Option<std::sync::Weak<slean_rt::session::Session>>),
) {
    if slot.cancelled() || !worth_speculating(&slot) {
        return;
    }
    let submitted = {
        let mut st = slot.state.lock().expect("speculation slot");
        let submitted = matches!(*st, State::Submitted);
        if submitted {
            *st = State::Queued;
        }
        submitted
    };
    if submitted {
        pool().push(Job {
            slot,
            env: env.clone(),
            session,
        });
    }
}

/// How often (in submissions) the engine drops what cancelled elaborations left behind.
const PRUNE_EVERY: usize = 64;

fn engine_main() {
    // spec 044 FR3: a speculative environment per session, dropped once its session ended. A
    // process running several files at once (sessions of a Lake worker) interleaves their
    // submissions: one environment, rebased from one file's checked environment to another's at
    // nearly each of them, speculated against the wrong file (every such speculation refused at
    // use, the real check run after it) and rebuilt its pending declarations each time.
    type PerSession = (SpecEnv, Option<std::sync::Weak<slean_rt::session::Session>>);
    let mut spec_envs: FxHashMap<u64, PerSession> = FxHashMap::default();
    let mut submissions = 0usize;
    loop {
        let sub = match engine().pop() {
            Msg::Submit(sub) => sub,
            Msg::Accepted(session, d) => {
                if let Some((spec_env, _)) = spec_envs.get_mut(&session) {
                    spec_env.push(d);
                }
                continue;
            }
        };
        submissions += 1;
        sub.slot
            .order
            .store(submissions, std::sync::atomic::Ordering::Relaxed);
        if submissions.is_multiple_of(PRUNE_EVERY) {
            spec_envs
                .retain(|_, (_, session)| session.as_ref().is_none_or(|w| w.strong_count() > 0));
            for (spec_env, _) in spec_envs.values_mut() {
                spec_env.prune_cancelled();
            }
            let mut s = slots().lock().expect("speculation slots");
            s.by_addr.retain(|_, slot| !slot.cancelled());
            let Slots { by_addr, order } = &mut *s;
            order.retain(|k| by_addr.contains_key(k));
        }
        let (id, session) = sub.session;
        let (spec_env, _) = spec_envs
            .entry(id)
            .or_insert_with(|| (SpecEnv::default(), session.clone()));
        if let Some(c) = &sub.checked {
            spec_env.rebase(c);
        }
        let Some(mut env) = spec_env.env.as_ref().map(SharedObj::clone) else {
            continue;
        };
        let name = sub.slot.name();
        // Another declaration of the same name (one per branch: the auxiliary lemmas each proof
        // realizes on its own branch): check against the environment without it.
        if Environment::from_obj(env.get().clone())
            .find(&name)
            .is_some_and(|info| !info.obj().ptr_eq(sub.slot.decl.get()))
            && let Some(alt) = spec_env.without(&name)
        {
            env = alt;
        }
        if Environment::from_obj(env.get().clone()).diagnostics_enabled() {
            continue;
        }
        dispatch(sub.slot, &env, (id, session));
    }
}

struct Job {
    slot: Arc<Slot>,
    /// The speculative environment to check against.
    env: SharedObj,
    /// spec 044 FR3: the session the declaration was elaborated in, bound to the worker for the
    /// check, which then takes the session's stores of decoded constants (one set of imports
    /// each): unbound, the workers took the process's, which the sessions of other imports
    /// emptied for each other at nearly every check. With its number (0 for none).
    session: (u64, Option<std::sync::Weak<slean_rt::session::Session>>),
}

/// The workers' queue of speculative checks.
/// The workers' queue. Workers start as jobs wait for them, up to [`workers`], and stop after
/// [`IDLE_EXIT`] without work: a process that adds few declarations asynchronously (a `lake
/// build` runs many) keeps few threads.
struct Pool {
    state: Mutex<PoolState>,
    ready: Condvar,
}

#[derive(Default)]
struct PoolState {
    jobs: VecDeque<Job>,
    /// Workers running.
    threads: usize,
    /// Whether the worker started last ([`Pool::grow`]) has not come to the queue yet (0 or 1).
    starting: usize,
}

/// How long a worker waits for a job before it stops.
const IDLE_EXIT: std::time::Duration = std::time::Duration::from_secs(5);

impl Pool {
    /// Queues `job`: a first worker starts for it when none runs; more start only as the real
    /// checks show the workers falling behind ([`Pool::grow`]).
    fn push(&self, job: Job) {
        let mut st = self.state.lock().expect("speculation pool");
        st.jobs.push_back(job);
        if st.threads == 0 {
            st.starting = usize::from(Self::start(&mut st));
        }
        drop(st);
        self.ready.notify_one();
    }

    /// One more worker, while jobs wait: the real check came to a declaration the workers had not
    /// started, or had not finished, so that they fall behind the elaborator; and only once the
    /// worker started last came to the queue, so that it could catch up first (spec 010 FR58:
    /// speculation takes as many threads as keep ahead of the checks that use it, measured, rather
    /// than every thread the budget lends: on `big-proof`, more than 8 workers gave no time back and
    /// cost 5.5 MB and CPU each; workers doubled at once overshot what the checks needed).
    fn grow(&self) {
        let mut st = self.state.lock().expect("speculation pool");
        if st.jobs.is_empty() || st.starting > 0 {
            return;
        }
        st.starting = usize::from(Self::start(&mut st));
    }

    /// Starts a worker, under the cap ([`workers`]) and holding a place in the process's thread
    /// budget while it lives (spec 010 FR58); none starts while the budget has none left (the
    /// declarations are then checked without speculation until a worker can start). Whether one
    /// started.
    fn start(st: &mut PoolState) -> bool {
        // At most a session's share of the budget while sessions run (spec 010 FR58).
        if st.threads >= workers().min(slean_base::concurrency::share()) {
            return false;
        }
        if let Some(permit) = slean_base::concurrency::acquire_worker() {
            let i = st.threads;
            let spawned = std::thread::Builder::new()
                .name(format!("slean-kernel-spec-{i}"))
                .stack_size(slean_rt::init::thread_stack_size())
                .spawn(move || {
                    let _place = permit;
                    worker_main()
                })
                .is_ok();
            if spawned {
                st.threads += 1;
                return true;
            }
        }
        false
    }

    /// The next job, or `None` when this worker should stop; `first` until this worker came to
    /// the queue.
    fn pop(&self, first: &mut bool) -> Option<Job> {
        let mut st = self.state.lock().expect("speculation pool");
        if std::mem::take(first) {
            st.starting = st.starting.saturating_sub(1);
        }
        loop {
            if let Some(j) = st.jobs.pop_front() {
                return Some(j);
            }
            // Its place in the process's thread budget lent while it waits (spec 010 FR58).
            let (g, wait) = slean_base::concurrency::yielding(|| {
                self.ready
                    .wait_timeout(st, IDLE_EXIT)
                    .expect("speculation pool")
            });
            st = g;
            if wait.timed_out() && st.jobs.is_empty() {
                st.threads -= 1;
                return None;
            }
        }
    }
}

fn pool() -> &'static Pool {
    static P: OnceLock<Pool> = OnceLock::new();
    P.get_or_init(|| Pool {
        state: Mutex::new(PoolState::default()),
        ready: Condvar::new(),
    })
}

fn worker_main() {
    // A worker allows its checks a quarter of its stack less than the thread has, so that a check
    // it accepts also fits in the stack of the task that uses it (`consume` checks the room).
    crate::interrupt::set_stack_handicap(slean_rt::init::thread_stack_size() / 4);
    let mut first = true;
    while let Some(job) = pool().pop(&mut first) {
        {
            let mut st = job.slot.state.lock().expect("speculation slot");
            if !matches!(*st, State::Queued) {
                continue;
            }
            *st = State::Running;
        }
        let r = in_session(job.session.1.as_ref(), || speculate(&job)).map(Arc::new);
        let Job { slot, env, session } = job;
        drop(env);
        // For the declarations after it, before its real check is told: that one's end is what lets
        // the elaborator go on to them.
        if let Ok(spec) = &r {
            let (slot, spec) = (slot.clone(), spec.clone());
            engine().push(Msg::Accepted(session.0, Accepted { slot, spec }));
        }
        *slot.state.lock().expect("speculation slot") = State::Done(r);
        slot.done.notify_all();
    }
}

/// spec 014 FR41, spec 044 FR3: `f`, a declaration's speculative check, run in `session`, the
/// session the declaration was elaborated in, as a task of it runs (a worker that last ran another
/// session's check drops its thread's caches first): its checks take the session's stores of
/// decoded constants. Not run once that session ended; run unbound without one.
fn in_session<T>(
    session: Option<&std::sync::Weak<slean_rt::session::Session>>,
    f: impl FnOnce() -> Result<T, Why>,
) -> Result<T, Why> {
    match session.map(std::sync::Weak::upgrade) {
        None => f(),
        Some(Some(s)) => s
            .run(f)
            .unwrap_or_else(|e| Err(Why::Rejected(format!("{e:?}")))),
        Some(None) => Err(Why::Ended),
    }
}

/// Why a speculation cannot be used (for `SLEAN_LOG=par-kernel`).
#[derive(Debug)]
enum Why {
    /// The real check took the declaration before the engine thread handed it to a worker.
    Submitted,
    /// The real check took the declaration before a worker started it.
    Queued,
    /// The speculative check rejected the declaration (or was interrupted, timed out).
    Rejected(String),
    /// It named a constant the speculative environment does not have: one no check has accepted yet, most
    /// often.
    Unknown(String),
    /// A read could not be recorded.
    Poisoned,
    /// The declaration's session ended before a worker started it.
    Ended,
}

impl std::fmt::Display for Why {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Why::Submitted => write!(f, "submitted"),
            Why::Queued => write!(f, "queued"),
            Why::Rejected(e) => write!(f, "rejected ({e})"),
            Why::Unknown(n) => write!(f, "{n} not accepted yet"),
            Why::Poisoned => write!(f, "poisoned"),
            Why::Ended => write!(f, "its session ended"),
        }
    }
}

/// The recorded speculative check of `job`'s declaration.
fn speculate(job: &Job) -> Result<Spec, Why> {
    let slot = &job.slot;
    let env = Environment::from_obj(job.env.get().clone());
    let tk = slot.cancel_tk.as_ref().map(|t| t.get());
    crate::interrupt::reset_heartbeat();
    let scopes = crate::interrupt::Scopes::new(slot.max_heartbeat, slot.max_rec_depth, tk);
    let stack = crate::interrupt::stack_available();
    RECORDER.with(|r| *r.borrow_mut() = Recorder::default());
    RECORDING.with(|r| r.set(true));
    let hb0 = heartbeats();
    // The speculation is slean-kernel's check (spec 014 FR15), its lookups recorded; a verdict
    // other than acceptance leaves the real check to run.
    let accepted = crate::nbe_bridge::speculate_check(&env, Declaration::cast_ref(slot.decl.get()));
    let allocs = heartbeats() - hb0;
    let ticks = crate::interrupt::ticks();
    RECORDING.with(|r| r.set(false));
    let rec = RECORDER.with(|r| std::mem::take(&mut *r.borrow_mut()));
    drop(scopes);
    match (accepted, rec.poisoned) {
        (Some(accepted), false) => Ok(Spec {
            imports_id: share_mt(&env.imports_identity()),
            header_id: share_mt(&env.header_identity()),
            reads: rec.reads,
            quot: rec.quot,
            allocs,
            ticks,
            stack,
            accepted,
        }),
        (Some(_), true) => Err(Why::Poisoned),
        (None, _) => {
            // (Its own name is not there either: it is asked for first, to be free.)
            let name = slot.name();
            let unknown = |r: &&Read| r.found.is_none() && !name_has_parts(&name, &r.parts);
            Err(match rec.reads.iter().rfind(unknown) {
                Some(r) => Why::Unknown(crate::name::name_to_string(&mk_name_of_parts(&r.parts))),
                None => Why::Rejected(String::new()),
            })
        }
    }
}

/// Stack the consuming thread must have beyond what the worker allowed the check: the frames
/// between `consume` and the start of the check it stands in for.
const STACK_SLACK: usize = 256 * 1024;

/// The real check of `d` against `kenv` (`lean_elab_add_decl`, checking): `kenv` with `d` added,
/// when a valid speculation stands in for the check (see the module documentation), its
/// heartbeats charged and its ticks counted; `None`: run the check.
pub(crate) fn consume(
    kenv: &Environment,
    d: &Obj,
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: Option<&Obj>,
) -> Option<Environment> {
    if !enabled() || !speculable(Declaration::cast_ref(d)) {
        return None;
    }
    let slot = slots()
        .lock()
        .expect("speculation slots")
        .by_addr
        .remove(&(d.addr()));
    let Some(slot) = slot else {
        log(d, "miss: not submitted");
        return None;
    };
    slot.taken.store(true, std::sync::atomic::Ordering::Release);
    if !slot.decl.get().ptr_eq(d) {
        return None;
    }
    let start = logging().then(std::time::Instant::now);
    let (ran_ahead, running) = match *slot.state.lock().expect("speculation slot") {
        State::Done(_) => (true, false),
        State::Running => (false, true),
        _ => (false, false),
    };
    if running {
        // The real check waits for a worker still at it: the workers fall behind.
        pool().grow();
    }
    let spec = match take_spec(&slot) {
        Ok(s) => s,
        Err(why) => {
            if logging() {
                log(d, &format!("miss: {why}"));
            }
            if matches!(why, Why::Queued) {
                // The workers had not reached it: they fall behind.
                pool().grow();
            }
            return None;
        }
    };
    // For the log: whether the speculation had finished when the real check came, or how long
    // the real check waited for it.
    let waited = start.map(|s| s.elapsed().as_micros()).unwrap_or(0);
    let same_tk = match (&slot.cancel_tk, cancel_tk) {
        (Some(t), Some(c)) => t.get().ptr_eq(c),
        (None, None) => true,
        _ => false,
    };
    if !same_tk
        || slot.max_heartbeat != max_heartbeat
        || slot.max_rec_depth != max_rec_depth
        || crate::interrupt::cancel_requested()
        || crate::interrupt::ticks() != 0
        || crate::interrupt::stack_available() < spec.stack.saturating_add(STACK_SLACK)
    {
        log(d, "miss: limits, token, ticks or stack");
        return None;
    }
    // The validation's lookups allocate; they are not the check's.
    let hb = heartbeats();
    let valid = validate(kenv, &spec);
    if valid && slean_record::active() {
        record_reads(kenv, &spec.reads);
    }
    set_heartbeats(hb);
    if !valid {
        log(d, "miss: environment differs");
        return None;
    }
    let env = kenv
        .add_checked(Declaration::cast_ref(d), &spec.accepted)
        .ok()?;
    add_heartbeats(spec.allocs);
    crate::interrupt::set_ticks(spec.ticks);
    if logging() {
        log(
            d,
            &if ran_ahead {
                "hit".to_string()
            } else {
                format!("hit after waiting {waited} us")
            },
        );
    }
    Some(env)
}

/// The name of a declaration the kernel speculates on (an axiom, definition, theorem or opaque
/// constant).
fn decl_name(d: &Declaration) -> &Name {
    match d.view() {
        DeclarationView::AxiomDecl { val } => val.to_constant_val().name(),
        DeclarationView::DefnDecl { val } => val.to_constant_val().name(),
        DeclarationView::ThmDecl { val } => val.to_constant_val().name(),
        DeclarationView::OpaqueDecl { val } => val.to_constant_val().name(),
        _ => panic!("a declaration of one constant"),
    }
}

/// With `SLEAN_LOG=par-kernel[=<file>]`, writes each real check's use of its speculation (a hit,
/// or why not), for measuring how often speculation helps.
fn log(d: &Obj, what: &str) {
    if let Some(t) = log_target() {
        let name = crate::name::name_to_string(decl_name(Declaration::cast_ref(d)));
        // One write per line: processes share a log.
        t.write(&format!("{what}\t{name}\n"));
    }
}

fn log_target() -> Option<&'static slean_base::LogTarget> {
    static LOG: OnceLock<Option<slean_base::LogTarget>> = OnceLock::new();
    LOG.get_or_init(|| slean_base::log("par-kernel")).as_ref()
}

/// Whether `SLEAN_LOG` has `par-kernel`.
fn logging() -> bool {
    log_target().is_some()
}

/// The speculation of `slot`, waiting for a running one; why there is none to use otherwise. A
/// queued declaration is taken from the workers: the real check runs it.
fn take_spec(slot: &Slot) -> Result<Arc<Spec>, Why> {
    let mut st = slot.state.lock().expect("speculation slot");
    loop {
        match &*st {
            // The real check waits for the worker at it: its place in the process's thread
            // budget lent meanwhile (spec 010 FR58).
            State::Running => {
                st = slean_base::concurrency::yielding(|| {
                    slot.done.wait(st).expect("speculation slot")
                })
            }
            State::Submitted | State::Queued | State::Done(_) | State::Taken => break,
        }
    }
    match std::mem::replace(&mut *st, State::Taken) {
        State::Done(r) => r,
        State::Submitted => Err(Why::Submitted),
        State::Queued | State::Running | State::Taken => Err(Why::Queued),
    }
}

/// Whether `kenv` answers every lookup of `spec` as the speculative environment did, and shares
/// the same imported-constants map (`imports_identity`) and header (`header_identity`).
fn validate(kenv: &Environment, spec: &Spec) -> bool {
    if kenv.diagnostics_enabled() {
        return false;
    }
    if !env_identities_match(
        &kenv.imports_identity(),
        &kenv.header_identity(),
        spec.imports_id.get(),
        spec.header_id.get(),
    ) {
        return false;
    }
    if let Some(q) = spec.quot
        && kenv.is_quot_initialized() != q
    {
        return false;
    }
    reads_match(&spec.reads, |r| {
        let n = mk_name_of_parts(&r.parts);
        debug_assert_eq!(n.hash(), r.hash);
        kenv.find(&n).map(|info| info.obj().addr())
    })
}

/// spec 031 FR88, spec 043 FR5: what the speculative check read of the file's constants (and those it
/// did not find), recorded in the frame of the command whose check it stands in for.
fn record_reads(kenv: &Environment, reads: &[Read]) {
    use lean_types::lean::declaration::ConstantInfo;
    for r in reads {
        let n = mk_name_of_parts(&r.parts);
        let found = r.found.as_ref().map(|o| ConstantInfo::cast_ref(o.get()));
        if found.is_some_and(|ci| kenv.is_imported_const(&n, ci)) {
            continue;
        }
        slean_record::record_local(
            slean_record::keyed::name_fp(&n),
            crate::nbe_bridge::part_read(found, r.value),
        );
    }
}

/// Whether the real environment's `imports_identity` and `header_identity` match the speculative
/// environment's by pointer identity (spec 014 FR41).
fn env_identities_match(
    real_imports: &Obj,
    real_header: &Obj,
    spec_imports: &Obj,
    spec_header: &Obj,
) -> bool {
    real_imports.ptr_eq(spec_imports) && real_header.ptr_eq(spec_header)
}

/// Whether `lookup` (a read to the address of the constant info its name now finds) gives each
/// read its recorded answer.
fn reads_match(reads: &[Read], mut lookup: impl FnMut(&Read) -> Option<usize>) -> bool {
    reads.iter().all(|r| {
        let found = lookup(r);
        match (found, &r.found) {
            (None, None) => true,
            (Some(a), Some(f)) => a == f.get().addr(),
            _ => false,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR41, spec 044 FR3: a speculation runs in its declaration's session (and takes
    /// that session's stores), unbound without one, and not at all once the session ended.
    #[test]
    fn a_speculation_runs_in_its_declarations_session() {
        let id = || Ok::<_, Why>(slean_rt::session::bound_session_id());
        let s = slean_rt::session::Session::new();
        let w = Arc::downgrade(&s);
        assert_eq!(in_session(Some(&w), id).ok(), Some(s.id()));
        assert_eq!(in_session(None, id).ok(), Some(0));
        drop(s);
        assert!(matches!(in_session(Some(&w), id), Err(Why::Ended)));
    }

    fn read(name: &[&str], found: Option<usize>) -> Read {
        Read {
            hash: 0,
            parts: name.iter().map(|s| Part::Str((*s).into())).collect(),
            found: found.map(|a| lean_obj::Shared::new(Obj::boxed(a))),
            value: false,
        }
    }

    fn slot(state: State) -> Slot {
        Slot {
            decl: lean_obj::Shared::new(Obj::boxed(1)),
            cancel_tk: None,
            max_heartbeat: 0,
            max_rec_depth: 0,
            state: Mutex::new(state),
            done: Condvar::new(),
            taken: std::sync::atomic::AtomicBool::new(false),
            order: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// spec 014 FR41: a speculation stands in for the real check only if the real environment
    /// answers every recorded lookup the same way: the same constant info, or none for none.
    #[test]
    fn reads_must_all_match() {
        let addr = |a: usize| Obj::boxed(a).addr();
        let reads = [read(&["Nat", "succ"], Some(7)), read(&["foo"], None)];
        let env = |r: &Read| match &r.parts[..] {
            [Part::Str(a), Part::Str(b)] if &**a == "Nat" && &**b == "succ" => Some(addr(7)),
            _ => None,
        };
        assert!(reads_match(&reads, env));
        // Another constant info under the same name: another declaration.
        assert!(!reads_match(&reads, |r: &Read| env(r).map(|_| addr(8))));
        // A constant the speculative environment lacked.
        assert!(!reads_match(&reads, |r: &Read| env(r).or(Some(addr(9)))));
        // A constant it had.
        assert!(!reads_match(&reads, |_: &Read| None));
    }

    /// spec 014 FR41: a rebase drops the pending declarations the checked environment has, and
    /// those of abandoned branches (their check started, the environment lacks them, and it has
    /// a later one), so the engine's rebuilds stay small; a declaration whose check has not
    /// started (a theorem elaborated in parallel) stays, however late.
    #[test]
    fn rebase_drops_abandoned_declarations() {
        // (in the checked environment, real check started)
        assert_eq!(
            kept_at_rebase(&[
                (true, true),   // checked
                (false, true),  // abandoned: a later one is checked, its own check ran elsewhere
                (false, false), // lagging: its check has not started
                (true, true),   // checked (the last one the environment has)
                (false, true),  // after the last checked: may still come
                (false, false),
            ]),
            [false, false, true, false, true, true]
        );
        // Nothing checked yet: everything stays.
        assert_eq!(
            kept_at_rebase(&[(false, true), (false, false)]),
            [true, true]
        );
        assert_eq!(kept_at_rebase(&[]), Vec::<bool>::new());
    }

    /// What slean-kernel's check of an axiom `p : Prop` gives: only a check makes one (spec 014 FR80).
    fn an_acceptance() -> slean_kernel::Accepted {
        use slean_term::decl::{AxiomVal, ConstantInfo, ConstantVal, ExportDecl};
        use slean_term::{LevelId, NameId, TermsMut as _};
        let store = slean_term::Store::new();
        let decls = {
            let mut b = store.builder();
            let n = b.mk_name_str(NameId::ANONYMOUS, "p");
            let prop = b.mk_sort(LevelId::ZERO);
            let ax = ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name: n,
                    level_params: Vec::new(),
                    ty: prop,
                },
                is_unsafe: false,
            }));
            vec![ax]
        };
        let store = store.freeze();
        let env = slean_kernel::build_env(&store, &decls).expect("the environment");
        let loading = slean_kernel::Loading::new(slean_kernel::NoLoader);
        let mut w: slean_kernel::nbe::Worker<'_> = slean_kernel::nbe::Worker::with_loader(
            &store,
            &env,
            slean_kernel::nbe::Buffers::small(),
            &loading,
        );
        w.check(&decls, 0).expect("an axiom of type Prop")
    }

    /// spec 014 FR41: the real check takes a declaration no worker started (and checks it
    /// itself), uses a finished speculation only when it accepted the declaration, and never uses
    /// one twice.
    #[test]
    fn take_spec_states() {
        let s = slot(State::Submitted);
        assert!(matches!(take_spec(&s), Err(Why::Submitted)));
        assert!(matches!(*s.state.lock().unwrap(), State::Taken));
        let s = slot(State::Queued);
        assert!(matches!(take_spec(&s), Err(Why::Queued)));
        assert!(matches!(*s.state.lock().unwrap(), State::Taken));
        let s = slot(State::Done(Err(Why::Poisoned)));
        assert!(take_spec(&s).is_err());
        let s = slot(State::Done(Ok(Arc::new(Spec {
            imports_id: lean_obj::Shared::new(Obj::boxed(1)),
            header_id: lean_obj::Shared::new(Obj::boxed(2)),
            reads: Vec::new(),
            quot: None,
            allocs: 3,
            ticks: 5,
            stack: 0,
            accepted: an_acceptance(),
        }))));
        assert!(take_spec(&s).is_ok_and(|sp| sp.allocs == 3 && sp.ticks == 5));
        assert!(take_spec(&s).is_err());
    }

    /// spec 014 FR41: a speculation stands in for the real check only when both `imports_identity`
    /// and `header_identity` match by pointer identity; a speculation produced against a different
    /// environment (e.g. after `setMainModule` or different imports) must be rejected.
    #[test]
    fn validate_rejects_different_imports_or_header_identity() {
        let imp_a = Obj::boxed(10);
        let imp_b = Obj::boxed(11);
        let hdr_a = Obj::boxed(20);
        let hdr_b = Obj::boxed(21);
        assert!(env_identities_match(&imp_a, &hdr_a, &imp_a, &hdr_a));
        assert!(!env_identities_match(&imp_b, &hdr_a, &imp_a, &hdr_a));
        assert!(!env_identities_match(&imp_a, &hdr_b, &imp_a, &hdr_a));
        assert!(!env_identities_match(&imp_b, &hdr_b, &imp_a, &hdr_a));
    }

    /// spec 014 FR41: speculation pays only with an idle core: the runnable thread count comes from
    /// `/proc/loadavg`'s fourth field.
    #[test]
    fn loadavg_runnable_threads() {
        assert_eq!(runnable_threads("0.50 0.40 0.30 3/1200 4567\n"), Some(3));
        assert_eq!(
            runnable_threads("33.61 94.47 127.70 166/21067 2089318"),
            Some(166)
        );
        assert_eq!(runnable_threads("garbage"), None);
    }

    /// spec 014 FR41: speculation is on by default; `SLEAN_TUNE=par-kernel-workers=N` runs at most
    /// N workers (0: none), the default number otherwise.
    #[test]
    fn workers_from_the_switch() {
        assert_eq!(parse_workers(None, 6), 6);
        assert_eq!(parse_workers(Some(0), 6), 0);
        assert_eq!(parse_workers(Some(1), 6), 1);
        assert_eq!(parse_workers(Some(12), 6), 12);
        assert_eq!(
            slean_base::env::tune_in::<usize>(
                Some(std::ffi::OsStr::new("par-kernel-workers=3")),
                "par-kernel-workers"
            ),
            Some(3)
        );
    }
}
