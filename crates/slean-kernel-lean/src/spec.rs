//! Speculative parallel kernel checks (spec 013 FR9, DEC-5), on unless `SLEAN_PAR_KERNEL=0`.
//!
//! Lean's `addDecl` checks an asynchronously added declaration in a task mapped over
//! `Environment.checked`, the kernel environment that the previous check produces, so the checks
//! of a file run one after another, however many proofs elaborate in parallel. Here, as soon as
//! `addDecl` has created such a task, slean-env's kernel check hook hands the declaration to this
//! module, and a worker thread runs the same check right away. It checks against a speculative
//! environment: the latest checked environment seen, plus the declarations submitted since, added
//! without checking. While it runs, every answer the check gets from its environment is recorded:
//! each constant it looks up, by name, with the object found, and whether quotients are
//! initialized.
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

use crate::declaration::{DeclKind, DefinitionSafety, decl_kind, decl_val};
use crate::environment::Environment;
use crate::name::{
    name_hash, name_is_anonymous, name_is_string, name_mk_num, name_mk_str, name_numeral,
    name_prefix, name_string,
};
use crate::nat::Nat;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, string_to_str};
use rustc_hash::FxHashMap;
use slean_leanobj::abi::{add_heartbeats, heartbeats, set_heartbeats};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex, OnceLock};

/// The cap on speculation workers: [`default_workers`] unless `SLEAN_PAR_KERNEL` says otherwise
/// (`0`: speculation off; `1`: the default; `N > 1`: `N`; anything else: the default).
pub fn workers() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        parse_workers(
            std::env::var("SLEAN_PAR_KERNEL").ok().as_deref(),
            default_workers(),
        )
    })
}

fn parse_workers(v: Option<&str>, default: usize) -> usize {
    match v.map(|s| s.trim().parse::<usize>()) {
        Some(Ok(0)) => 0,
        Some(Ok(1)) | Some(Err(_)) | None => default,
        Some(Ok(n)) => n,
    }
}

/// Whether speculation is on.
pub fn enabled() -> bool {
    workers() > 0
}

/// The default cap on workers: half the CPUs, at most 8 (they start only as jobs wait).
fn default_workers() -> usize {
    std::thread::available_parallelism()
        .map_or(4, |n| n.get() / 2)
        .clamp(1, 8)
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
/// server and its file workers, a `--run` script, the REPL, the daemon, Lake) elaborates file after
/// file, or edit after edit, and would keep every version. `SLEAN_SPEC_FREEZE=0` turns it off.
fn freeze_declarations() -> bool {
    // read at each call: `lean_main` sets it after the initializers, which may add declarations
    static OFF: OnceLock<bool> = OnceLock::new();
    slean_rt::init::batch_elaboration()
        && !*OFF.get_or_init(|| std::env::var("SLEAN_SPEC_FREEZE").as_deref() == Ok("0"))
}

/// Registers [`hook`] with `addDecl` when speculation is on.
pub fn install() {
    if enabled() {
        slean_env::add_decl::set_kernel_check_hook(hook);
    }
}

/// slean-env's kernel check hook (`slean_env::add_decl::KernelCheckHook`).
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
    o.is_shareable().then(|| lean_obj::Shared::new(o.clone()))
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
fn name_parts(n: &Obj) -> Option<Vec<Part>> {
    let mut parts = Vec::new();
    let mut c = n;
    while !name_is_anonymous(c) {
        if name_is_string(c) {
            parts.push(Part::Str(string_to_str(name_string(c)).into()));
        } else {
            let k = Nat::view(name_numeral(c));
            if !k.is_small() || k.get_small_value() > u32::MAX as usize {
                return None;
            }
            parts.push(Part::Num(k.get_small_value() as u64));
        }
        c = name_prefix(c);
    }
    parts.reverse();
    Some(parts)
}

/// Whether `n` has the components `parts`.
fn name_has_parts(n: &Obj, parts: &[Part]) -> bool {
    let mut c = n;
    for p in parts.iter().rev() {
        if name_is_anonymous(c) {
            return false;
        }
        let same = match p {
            Part::Str(s) => name_is_string(c) && string_to_str(name_string(c)) == &**s,
            Part::Num(k) => {
                !name_is_string(c) && {
                    let v = Nat::view(name_numeral(c));
                    v.is_small() && v.get_small_value() as u64 == *k
                }
            }
        };
        if !same {
            return false;
        }
        c = name_prefix(c);
    }
    name_is_anonymous(c)
}

/// The name with components `parts` (allocates: the caller restores the heartbeats).
fn mk_name_of_parts(parts: &[Part]) -> Obj {
    let mut n = Obj::nil();
    for p in parts {
        n = match p {
            Part::Str(s) => name_mk_str(&n, s),
            Part::Num(k) => name_mk_num(&n, *k as u32),
        };
    }
    n
}

/// A recorded lookup: the name and the constant info found, if any.
struct Read {
    hash: u64,
    parts: Vec<Part>,
    found: Option<SharedObj>,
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
pub(crate) fn record_find(n: &Obj, found: Option<&Obj>) {
    RECORDER.with(|r| {
        let mut r = r.borrow_mut();
        let hash = name_hash(n);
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
        r.reads.push(Read { hash, parts, found });
        r.by_hash.entry(hash).or_default().push(i);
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
    reads: Vec<Read>,
    quot: Option<bool>,
    /// The Lean objects the check allocated (its heartbeats).
    allocs: u64,
    /// The `check_system` ticks it counted from zero.
    ticks: usize,
    /// The stack the worker allowed the check (bytes above its stack-check threshold).
    stack: usize,
}

enum State {
    /// Waiting for the engine thread.
    Submitted,
    /// Waiting for a worker.
    Queued,
    Running,
    /// `Err`: the speculation cannot be used (rejected, interrupted, poisoned), and why.
    Done(Result<Spec, Why>),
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
    /// Speculations of this declaration that found a constant missing and waited for it.
    retries: std::sync::atomic::AtomicU32,
    /// Whether its real check has started (`consume` took the slot).
    taken: std::sync::atomic::AtomicBool,
}

/// How many times the speculation of a declaration that finds a constant missing (an earlier
/// declaration still elaborating) waits for it to be submitted and checks again.
const MAX_RETRIES: u32 = 3;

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
/// theorems and opaque constants (`Environment::check_before_add`). An unsafe definition is
/// added before its value is checked, and mutual definitions, inductive types and quotients are
/// added in other ways.
fn speculable(d: &Obj) -> bool {
    match decl_kind(d) {
        DeclKind::Axiom | DeclKind::Theorem | DeclKind::Opaque => true,
        DeclKind::Definition => decl_val(d).get_safety() != DefinitionSafety::Unsafe,
        DeclKind::Quot | DeclKind::MutualDefinition | DeclKind::Inductive => false,
    }
}

/// `addDecl` has created the task that checks `decl` (slean-env's kernel check hook): queues its
/// speculative check. `checked` is the kernel environment the task waits for, when already
/// computed; `cancel_tk` is the check's cancellation token. Allocates no Lean object on this
/// thread.
pub fn submit(
    decl: &Obj,
    checked: Option<&Obj>,
    cancel_tk: Option<&Obj>,
    max_heartbeat: usize,
    max_rec_depth: usize,
) {
    if !enabled() || !speculable(decl) {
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
        retries: std::sync::atomic::AtomicU32::new(0),
        taken: std::sync::atomic::AtomicBool::new(false),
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
    engine().push(Msg::Submit(Submission { slot, checked }));
}

/// The engine thread's messages.
enum Msg {
    /// A declaration whose check task exists.
    Submit(Submission),
    /// A speculation that found the constant named `parts` missing: dispatch it again once the
    /// speculative environment has it.
    Wait(Arc<Slot>, Vec<Part>),
}

/// A submission for the engine thread.
struct Submission {
    slot: Arc<Slot>,
    checked: Option<SharedObj>,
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

/// The engine thread's queue of submissions: it keeps the speculative environment and hands each
/// declaration with it to the workers, in submission order.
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

/// The speculative environment: a checked kernel environment with the declarations submitted
/// since added unchecked.
#[derive(Default)]
struct SpecEnv {
    /// The checked kernel environment `env` is built on.
    base: Option<SharedObj>,
    /// `base` with the declarations of `pending` added in order (multi-threaded). A declaration
    /// that left `pending` for its age (see [`MAX_PENDING`]) stays in it until the next rebuild.
    env: Option<SharedObj>,
    pending: VecDeque<Arc<Slot>>,
}

/// The most pending declarations the engine keeps, oldest first: a rebuild of the speculative
/// environment (`rebase`, `without`, `prune_cancelled`) adds each of them again, so the engine's
/// work per submission stays bounded however far the checks lag behind. An older one is a
/// declaration whose check has not reached the checked environment after this many newer
/// submissions; speculations that need it wait for a checked environment that has it.
const MAX_PENDING: usize = 256;

impl Slot {
    /// Whether the check's cancellation token is set (its elaboration was cancelled).
    fn cancelled(&self) -> bool {
        self.cancel_tk
            .as_ref()
            .is_some_and(|t| crate::interrupt::token_is_set(Some(t.get())))
    }

    fn name(&self) -> Obj {
        decl_val(&self.decl.get())
            .to_constant_val()
            .get_name()
            .clone()
    }

    /// Whether `env` holds this declaration (a checked declaration is its own constant info).
    fn in_env(&self, env: &Environment) -> bool {
        env.find(&self.name())
            .is_some_and(|i| i.0.ptr_eq(&self.decl.get()))
    }
}

impl SpecEnv {
    /// `base` with the pending declarations `keep` accepts added again, unchecked; those added.
    fn build(
        base: &SharedObj,
        pending: impl IntoIterator<Item = Arc<Slot>>,
        mut keep: impl FnMut(&Environment, &Slot) -> bool,
    ) -> (Environment, VecDeque<Arc<Slot>>) {
        let mut env = Environment::from_obj(base.get().clone());
        let mut kept = VecDeque::new();
        for s in pending {
            if !keep(&env, &s) {
                continue;
            }
            if let Ok(e) = env.add(&s.decl.get(), false) {
                env = e;
                kept.push_back(s);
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
            .map(|s| {
                (
                    s.in_env(&checked_env),
                    s.taken.load(std::sync::atomic::Ordering::Acquire),
                )
            })
            .collect();
        let rest = pending
            .into_iter()
            .zip(kept_at_rebase(&flags))
            .filter_map(|(s, keep)| keep.then_some(s));
        let (env, kept) = SpecEnv::build(checked, rest, |env, s| !s.cancelled() && !s.in_env(env));
        self.base = Some(checked.clone());
        self.env = Some(share_mt(env.obj()));
        self.pending = kept;
        true
    }

    /// Drops the declarations of cancelled elaborations, so that nothing keeps them alive
    /// (olean/db's requirement for long-lived servers).
    fn prune_cancelled(&mut self) {
        if !self.pending.iter().any(|s| s.cancelled()) {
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

    /// Adds the declaration of `slot`, unchecked.
    fn push(&mut self, slot: Arc<Slot>) {
        let Some(env) = &self.env else { return };
        if let Ok(e) = Environment::from_obj(env.get().clone()).add(&slot.decl.get(), false) {
            self.env = Some(share_mt(e.obj()));
            self.pending.push_back(slot);
            if self.pending.len() > MAX_PENDING {
                self.pending.pop_front();
            }
        }
    }

    /// The speculative environment without the pending declarations named `name`, if the base
    /// lacks it.
    fn without(&self, name: &Obj) -> Option<SharedObj> {
        let base = self.base.as_ref()?;
        if Environment::from_obj(base.get().clone())
            .find(name)
            .is_some()
        {
            return None;
        }
        let (env, _) = SpecEnv::build(base, self.pending.iter().cloned(), |_, s| {
            !crate::name::name_eq(&s.name(), name)
        });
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
    let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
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

/// Hands `slot` to the workers with `env`, unless the real check took it or its elaboration was
/// cancelled, or speculating cannot pay now (`worth_speculating`: the real check takes it).
fn dispatch(slot: Arc<Slot>, env: &SharedObj) {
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
        });
    }
}

/// Whether the speculative environment `env` has the constant named `parts`.
fn env_has(env: &SharedObj, parts: &[Part]) -> bool {
    Environment::from_obj(env.get().clone())
        .find(&mk_name_of_parts(parts))
        .is_some()
}

/// Dispatches a speculation again (after a wait): against the speculative environment without
/// its own declaration, which the first dispatch added to it.
fn redispatch(spec_env: &SpecEnv, slot: Arc<Slot>) {
    if let Some(env) = spec_env.without(&slot.name()) {
        dispatch(slot, &env);
    }
}

/// Whether a waiting speculation still matters: no real check took it, and its elaboration goes
/// on.
fn still_waiting(slot: &Slot) -> bool {
    !slot.cancelled()
        && matches!(
            *slot.state.lock().expect("speculation slot"),
            State::Submitted
        )
}

/// How often (in submissions) the engine drops what cancelled elaborations left behind.
const PRUNE_EVERY: usize = 64;

fn engine_main() {
    let mut spec_env = SpecEnv::default();
    // Speculations waiting for a missing constant.
    let mut waiting: Vec<(Arc<Slot>, Vec<Part>)> = Vec::new();
    let mut submissions = 0usize;
    loop {
        let sub = match engine().pop() {
            Msg::Submit(sub) => sub,
            Msg::Wait(slot, parts) => {
                match &spec_env.env {
                    Some(env) if env_has(env, &parts) => redispatch(&spec_env, slot),
                    _ => waiting.push((slot, parts)),
                }
                continue;
            }
        };
        submissions += 1;
        if submissions.is_multiple_of(PRUNE_EVERY) {
            spec_env.prune_cancelled();
            waiting.retain(|(s, _)| still_waiting(s));
            let mut s = slots().lock().expect("speculation slots");
            s.by_addr.retain(|_, slot| !slot.cancelled());
            let Slots { by_addr, order } = &mut *s;
            order.retain(|k| by_addr.contains_key(k));
        }
        if let Some(c) = &sub.checked
            && spec_env.rebase(c)
            && let Some(env) = spec_env.env.as_ref().map(SharedObj::clone)
        {
            // A newer checked environment may hold constants a waiting speculation missed.
            let (ready, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut waiting)
                .into_iter()
                .filter(|(s, _)| still_waiting(s))
                .partition(|(_, parts)| env_has(&env, parts));
            waiting = rest;
            for (s, _) in ready {
                redispatch(&spec_env, s);
            }
        }
        let Some(mut env) = spec_env.env.as_ref().map(SharedObj::clone) else {
            continue;
        };
        let name = sub.slot.name();
        // Another declaration of the same name (one per branch: the auxiliary lemmas each proof
        // realizes on its own branch): check against the environment without it.
        if Environment::from_obj(env.get().clone())
            .find(&name)
            .is_some_and(|info| !info.0.ptr_eq(&sub.slot.decl.get()))
            && let Some(alt) = spec_env.without(&name)
        {
            env = alt;
        }
        spec_env.push(sub.slot.clone());
        if Environment::from_obj(env.get().clone()).diagnostics_enabled() {
            continue;
        }
        dispatch(sub.slot, &env);
        // The speculations waiting for this declaration check again, against an environment
        // that has it.
        if !waiting.is_empty() {
            let (ready, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut waiting)
                .into_iter()
                .partition(|(_, parts)| name_has_parts(&name, parts));
            waiting = rest;
            for (s, _) in ready {
                redispatch(&spec_env, s);
            }
        }
        // Drop the waits the real checks took over.
        waiting.retain(|(s, _)| still_waiting(s));
    }
}

struct Job {
    slot: Arc<Slot>,
    /// The speculative environment to check against.
    env: SharedObj,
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
    /// Workers waiting for a job.
    idle: usize,
}

/// How long a worker waits for a job before it stops.
const IDLE_EXIT: std::time::Duration = std::time::Duration::from_secs(5);

impl Pool {
    fn push(&self, job: Job) {
        let mut st = self.state.lock().expect("speculation pool");
        st.jobs.push_back(job);
        if st.jobs.len() > st.idle && st.threads < workers() {
            let i = st.threads;
            let spawned = std::thread::Builder::new()
                .name(format!("slean-kernel-spec-{i}"))
                .stack_size(slean_rt::init::thread_stack_size())
                .spawn(worker_main)
                .is_ok();
            if spawned {
                st.threads += 1;
            }
        }
        drop(st);
        self.ready.notify_one();
    }

    /// The next job, or `None` when this worker should stop.
    fn pop(&self) -> Option<Job> {
        let mut st = self.state.lock().expect("speculation pool");
        loop {
            if let Some(j) = st.jobs.pop_front() {
                return Some(j);
            }
            st.idle += 1;
            let (g, wait) = self
                .ready
                .wait_timeout(st, IDLE_EXIT)
                .expect("speculation pool");
            st = g;
            st.idle -= 1;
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
    while let Some(job) = pool().pop() {
        {
            let mut st = job.slot.state.lock().expect("speculation slot");
            if !matches!(*st, State::Queued) {
                continue;
            }
            *st = State::Running;
        }
        let r = speculate(&job);
        let Job { slot, env } = job;
        drop(env);
        if let Err(Why::Missing(parts)) = &r
            && slot
                .retries
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
                < MAX_RETRIES
        {
            // An earlier declaration may still be elaborating: wait for it (a real check that
            // comes first takes the declaration and checks it itself).
            *slot.state.lock().expect("speculation slot") = State::Submitted;
            slot.done.notify_all();
            engine().push(Msg::Wait(slot, parts.clone()));
            continue;
        }
        *slot.state.lock().expect("speculation slot") = State::Done(r);
        slot.done.notify_all();
    }
}

/// Why a speculation cannot be used (for `SLEAN_PAR_KERNEL_LOG`).
#[derive(Debug)]
enum Why {
    /// The real check took the declaration before the engine thread handed it to a worker.
    Submitted,
    /// The real check took the declaration before a worker started it.
    Queued,
    /// The speculative check found the constant named so missing from its environment.
    Missing(Vec<Part>),
    /// The speculative check rejected the declaration (or was interrupted, timed out).
    Rejected(String),
    /// A read could not be recorded.
    Poisoned,
}

impl std::fmt::Display for Why {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Why::Submitted => write!(f, "submitted"),
            Why::Queued => write!(f, "queued"),
            Why::Missing(parts) => write!(f, "missing ({parts:?})"),
            Why::Rejected(e) => write!(f, "rejected ({e})"),
            Why::Poisoned => write!(f, "poisoned"),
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
    // With the fast kernel deciding, the speculation is slean-kernel's check (spec 014 FR15), its
    // lookups recorded the same way; a verdict other than acceptance leaves the real check to run.
    // With it deciding the reference's long checks (`Mode::Auto`), the speculation is the
    // reference's check within its handoff budget and slean-kernel's past it, as the real check
    // would be.
    let r = match crate::nbe_bridge::mode() {
        crate::nbe_bridge::Mode::Nbe => {
            crate::nbe_bridge::speculate_check(&env, &slot.decl.get()).then_some(Ok(()))
        }
        crate::nbe_bridge::Mode::Auto => {
            let decl = slot.decl.get();
            let t0 = crate::interrupt::ticks();
            let mut handled = true;
            let r = crate::interrupt::with_handoff(crate::nbe_bridge::handoff_budget(), || {
                env.check_before_add(&decl).unwrap_or_else(|| {
                    handled = false;
                    Ok(())
                })
            });
            match r {
                Err(e) if matches!(*e, crate::exception::KernelError::Handoff) => {
                    crate::interrupt::set_ticks(t0);
                    crate::nbe_bridge::speculate_check(&env, &decl).then_some(Ok(()))
                }
                r => handled.then_some(r),
            }
        }
        _ => env.check_before_add(&slot.decl.get()),
    };
    let allocs = heartbeats() - hb0;
    let ticks = crate::interrupt::ticks();
    RECORDING.with(|r| r.set(false));
    let rec = RECORDER.with(|r| std::mem::take(&mut *r.borrow_mut()));
    drop(scopes);
    match r {
        Some(Ok(())) if !rec.poisoned => Ok(Spec {
            reads: rec.reads,
            quot: rec.quot,
            allocs,
            ticks,
            stack,
        }),
        Some(Ok(())) => Err(Why::Poisoned),
        Some(Err(e)) => Err(match &*e {
            crate::exception::KernelError::UnknownConstant { name, .. } => match name_parts(name) {
                Some(parts) => Why::Missing(parts),
                None => Why::Poisoned,
            },
            e => Why::Rejected(if logging() {
                describe(e)
            } else {
                String::new()
            }),
        }),
        None => Err(Why::Rejected(String::new())),
    }
}

/// A kernel error's kind and name, for the log.
fn describe(e: &crate::exception::KernelError) -> String {
    use crate::exception::KernelError as K;
    let n = crate::name::name_to_string;
    match e {
        K::UnknownConstant { name, .. } => format!("unknown constant {}", n(name)),
        K::AlreadyDeclared { name, .. } => format!("already declared {}", n(name)),
        K::DeterministicTimeout => "deterministic timeout".into(),
        K::DeepRecursion => "deep recursion".into(),
        K::Interrupted => "interrupted".into(),
        K::Handoff => "handed off".into(),
        K::Other(s) => format!("other: {s}"),
        _ => "type error".into(),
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
    if !enabled() || !speculable(d) {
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
    let ran_ahead = logging()
        && matches!(
            *slot.state.lock().expect("speculation slot"),
            State::Done(_)
        );
    let spec = match take_spec(&slot) {
        Ok(s) => s,
        Err(why) => {
            if logging() {
                log(d, &format!("miss: {why}"));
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
    set_heartbeats(hb);
    if !valid {
        log(d, "miss: environment differs");
        return None;
    }
    let env = kenv.add(d, false).ok()?;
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

/// With `SLEAN_PAR_KERNEL_LOG=<file>`, appends each real check's use of its speculation to the
/// file (a hit, or why not), for measuring how often speculation helps.
fn log(d: &Obj, what: &str) {
    if let Some(f) = log_file() {
        use std::io::Write;
        let name = crate::name::name_to_string(decl_val(d).to_constant_val().get_name());
        // One write per line: processes share a log.
        let line = format!("{what}\t{name}\n");
        let _ = f
            .lock()
            .expect("speculation log")
            .write_all(line.as_bytes());
    }
}

fn log_file() -> Option<&'static Mutex<std::fs::File>> {
    static LOG: OnceLock<Option<Mutex<std::fs::File>>> = OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::var_os("SLEAN_PAR_KERNEL_LOG")?;
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok()
            .map(Mutex::new)
    })
    .as_ref()
}

/// Whether `SLEAN_PAR_KERNEL_LOG` is set.
fn logging() -> bool {
    log_file().is_some()
}

/// The speculation of `slot`, waiting for a running one; why there is none to use otherwise. A
/// queued declaration is taken from the workers: the real check runs it.
fn take_spec(slot: &Slot) -> Result<Spec, Why> {
    let mut st = slot.state.lock().expect("speculation slot");
    loop {
        match &*st {
            State::Running => st = slot.done.wait(st).expect("speculation slot"),
            State::Submitted | State::Queued | State::Done(_) | State::Taken => break,
        }
    }
    match std::mem::replace(&mut *st, State::Taken) {
        State::Done(r) => r,
        State::Submitted => Err(Why::Submitted),
        State::Queued | State::Running | State::Taken => Err(Why::Queued),
    }
}

/// Whether `kenv` answers every lookup of `spec` as the speculative environment did.
fn validate(kenv: &Environment, spec: &Spec) -> bool {
    if kenv.diagnostics_enabled() {
        return false;
    }
    if let Some(q) = spec.quot
        && kenv.is_quot_initialized() != q
    {
        return false;
    }
    reads_match(&spec.reads, |r| {
        let n = mk_name_of_parts(&r.parts);
        debug_assert_eq!(name_hash(&n), r.hash);
        kenv.find(&n).map(|info| info.0.addr())
    })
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

    fn read(name: &[&str], found: Option<usize>) -> Read {
        Read {
            hash: 0,
            parts: name.iter().map(|s| Part::Str((*s).into())).collect(),
            found: found.map(|a| lean_obj::Shared::new(Obj::boxed(a))),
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
            retries: std::sync::atomic::AtomicU32::new(0),
            taken: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// spec 013 FR9: a speculation stands in for the real check only if the real environment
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

    /// spec 013 FR9: a rebase drops the pending declarations the checked environment has, and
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

    /// spec 013 FR9: the real check takes a declaration no worker started (and checks it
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
        let s = slot(State::Done(Ok(Spec {
            reads: Vec::new(),
            quot: None,
            allocs: 3,
            ticks: 5,
            stack: 0,
        })));
        assert!(take_spec(&s).is_ok_and(|sp| sp.allocs == 3 && sp.ticks == 5));
        assert!(take_spec(&s).is_err());
    }

    /// spec 013 FR9: speculation pays only with an idle core: the runnable thread count comes from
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

    /// spec 013 FR9: speculation is on unless `SLEAN_PAR_KERNEL=0` (`N > 1`: at most N workers;
    /// unset, `1` or unparsable: the default number).
    #[test]
    fn workers_from_the_switch() {
        assert_eq!(parse_workers(None, 6), 6);
        assert_eq!(parse_workers(Some("0"), 6), 0);
        assert_eq!(parse_workers(Some(" 0 "), 6), 0);
        assert_eq!(parse_workers(Some("yes"), 6), 6);
        assert_eq!(parse_workers(Some("1"), 6), 6);
        assert_eq!(parse_workers(Some(" 12 "), 6), 12);
    }
}
