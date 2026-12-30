//! A check of many declarations (spec 014 FR4): the threads that share them, and their one verdict.
//!
//! Lean's kernel checks a file's declarations one after another and ends at the first wrong one. A
//! run says the same on any number of threads:
//!
//! - The declarations are taken one at a time, in the file's order, by whichever thread is free. So
//!   what a check unfolds has been accepted, or is still being checked.
//! - Once a declaration is found wrong, no check of a later one starts, and those under way give up
//!   at their next poll: one that unfolds the wrong declaration might never end.
//! - Those before it are checked to their end, for one of them may be wrong too. The run names the
//!   first in the file.
//! - A run that's asked for every failure ([`CheckOptions::keep_going`]) goes on after one, but not with what rests on it: a check
//!   ends since the terms that it computes with have their types, and nobody says so of what wasn't accepted.
//!
//! A thread keeps nothing from one check to the next that a verdict could depend on (spec 014 FR85,
//! DEC-24).

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::Ordering::{Relaxed, SeqCst};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};
use std::time::{Duration, Instant};

use slean_base::sync::{Mutex, MutexGuard, OnceLock, RwLock};
use slean_term::decl::*;
use slean_term::*;

use super::decl::Worker;
use super::heavy::{self, HeavyGate};
use crate::env::Env;
use crate::error::{Failure, KernelError, Limit};
use crate::loader::{EnvLoader, Loading, NoLoader};
use crate::names::Names;
use crate::{CheckError, CheckOptions, CheckReport};

/// Checks the declarations of an export selected by `opts`, on `opts.threads` threads.
pub fn check_export_nbe(store: &Frozen, decls: &[ExportDecl], opts: &CheckOptions) -> CheckReport {
    let env = match crate::constants_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            return CheckReport {
                result: Err(e.clone()),
                slowest: Vec::new(),
                errors: vec![e],
                left_out: Vec::new(),
                workers: 0,
            };
        }
    };
    let Some(taken) = crate::quotient_name_taken(store, &env, |k| k != QuotKind::Type) else {
        return check_nbe_with_env(store, &env, decls, opts);
    };
    // It is wrong whatever it says; a declaration before it that is wrong is the first.
    let all = || (0..decls.len()).collect();
    let mut before: Vec<usize> = opts.only.clone().unwrap_or_else(all);
    before.retain(|&k| k < taken.decl);
    let opts = CheckOptions {
        only: Some(before),
        ..opts.clone()
    };
    let mut report = check_nbe_with_env(store, &env, decls, &opts);
    report.errors.push(taken.clone());
    let found = matches!(&report.result, Err(e) if e.error.failure() != Failure::Decline);
    if !found {
        report.result = Err(taken);
    }
    report
}

/// [`check_export_nbe`] in an environment already built from `decls` ([`crate::build_env`]).
pub fn check_nbe_with_env(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
) -> CheckReport {
    // Only a check with theorem values outside the store reads overlay terms (spec 014 FR12),
    // and a store with its expressions in one block is read with no test of its layout.
    let flat = store.expr_table().flat().is_some();
    let none = &|| NoLoader;
    match (opts.theorem_values.is_some(), flat) {
        (true, true) => run::<true, true, _, _>(store, env, decls, opts, none),
        (true, false) => run::<true, false, _, _>(store, env, decls, opts, none),
        (false, true) => run::<false, true, _, _>(store, env, decls, opts, none),
        (false, false) => run::<false, false, _, _>(store, env, decls, opts, none),
    }
}

/// [`check_nbe_with_env`] in an environment that holds only some of the constants the
/// declarations name (spec 014 FR16: `leanchecker` on a few modules of a large closure decodes
/// only theirs): each worker loads the others from a loader of its own (`make()`, wrapped in
/// a [`Loading`]), as the kernel on `addDecl` does ([`Worker::with_loader`], FR15).
pub fn check_nbe_with_loader<L: EnvLoader, F: Fn() -> L + Sync>(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
    make: &F,
) -> CheckReport {
    if store.expr_table().flat().is_some() {
        run::<true, true, L, F>(store, env, decls, opts, make)
    } else {
        run::<true, false, L, F>(store, env, decls, opts, make)
    }
}

/// spec 014 FR48: a check of fewer declarations than this (most of the Lean Kernel Arena's
/// tests) starts its workers past the first only once the first has checked for
/// [`CheckOptions::head_start`] without finishing: starting three more workers, each with its tables,
/// took longer than checking such an export.
const FEW_DECLARATIONS: usize = 64;

/// No declaration.
const NONE: usize = usize::MAX;

/// What a run's threads share.
struct Run<'a> {
    store: &'a Frozen,
    env: &'a Env<'a>,
    decls: &'a [ExportDecl],
    opts: &'a CheckOptions,
    /// The declarations to check, in the file's order, and how many of them were taken.
    todo: Vec<usize>,
    taken: AtomicUsize,
    /// The first declaration found wrong so far, or [`NONE`].
    wrong: AtomicUsize,
    /// The declaration each thread checks, or [`NONE`], and when it began, in milliseconds.
    checking: Vec<(AtomicUsize, AtomicU64)>,
    /// The declarations put off for their memory, each with the bytes it had reached, and the budget
    /// they wait for (spec 014 FR28). Each thread looks for one before it takes another declaration, and nearly always there's none: so they
    /// look at once, and only whoever takes one or puts one off has the list alone.
    put_off: RwLock<BTreeMap<usize, usize>>,
    gate: Option<Arc<HeavyGate>>,
    checked: AtomicUsize,
    /// Those that were found right.
    right: Vec<AtomicBool>,
    errors: Mutex<Vec<CheckError>>,
    /// In a run that goes on after a failure: who names whom, found at the first one; and of each declaration whether it rests on one that isn't
    /// accepted.
    named: OnceLock<Named>,
    left_out: Vec<AtomicBool>,
    start: Instant,
}

/// Which declarations rest on one directly.
struct Named {
    /// Of each declaration, the later ones that name it, in a term or as what belongs with them ([`ConstantInfo::related`]).
    by: Vec<Vec<u32>>,
    /// Those that the kernel asks for by itself ([`crate::builtins::asked_for`]), in their order: any later one may rest on them.
    by_the_kernel: Vec<usize>,
}

impl Named {
    fn of(run: &Run<'_>) -> Named {
        let at = |n: NameId| run.env.get(n).map(|e| e.order as usize);
        let its = |k: usize| run.decls.get(k).into_iter().flat_map(ExportDecl::constants);
        let of = |k: usize| {
            let mut local = Local::new(run.store);
            let (mut named, mut terms) = (Vec::new(), Vec::new());
            for c in its(k) {
                named.extend(c.related());
                terms.extend(c.exprs().filter(|&e| e != ExprId::NONE));
                // (one whose proof nobody can give isn't accepted by itself)
                if let (ConstantInfo::Thm(t), Some(values)) = (&c, &run.opts.theorem_values)
                    && t.value == ExprId::NONE
                {
                    terms.extend(values.0.value(c.name(), &mut local));
                }
            }
            let mut walk: crate::walk::Walk = crate::walk::Walk::over(&terms);
            while let Some(e) = walk.next(&local, |_, _| true) {
                if let ExprView::Const(c, _) | ExprView::Proj(c, ..) = local.expr_view(e) {
                    named.push(c);
                }
            }
            let mut named: Vec<usize> = named
                .into_iter()
                .filter_map(at)
                .filter(|&at| at < k)
                .collect();
            named.sort_unstable();
            named.dedup();
            named
        };
        let all = run.decls.len();
        let named = slean_base::desks::each(all, of);
        let mut by = vec![Vec::new(); all];
        for (k, named) in (0..).zip(named) {
            for at in named {
                by.get_mut(at)
                    .into_iter()
                    .for_each(|by: &mut Vec<u32>| by.push(k));
            }
        }
        let asked_for = crate::builtins::asked_for(&Names::new(&mut Local::new(run.store)));
        let mut by_the_kernel: Vec<usize> = asked_for.into_iter().filter_map(at).collect();
        by_the_kernel.sort_unstable();
        Named { by, by_the_kernel }
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|p| p.into_inner())
}

/// No verdict, for an error of the run's own.
fn internal(msg: String) -> KernelError {
    KernelError::Decline(format!("internal error: {msg}"))
}

/// A thread's note that it checks a declaration, taken back when the check ends, by a panic too.
struct Checking<'r, 'a>(&'r Run<'a>, usize, usize);

impl Drop for Checking<'_, '_> {
    fn drop(&mut self) {
        let &mut Checking(run, i, k) = self;
        if std::thread::panicking() {
            run.failed(k, internal("the kernel panicked".into()));
        }
        if let Some((at, _)) = run.checking.get(i) {
            at.store(NONE, SeqCst);
        }
    }
}

impl<'a> Run<'a> {
    fn new(
        store: &'a Frozen,
        env: &'a Env<'a>,
        decls: &'a [ExportDecl],
        opts: &'a CheckOptions,
    ) -> Run<'a> {
        let mut todo = (opts.only.clone()).unwrap_or_else(|| (0..decls.len()).collect());
        todo.sort_unstable();
        todo.dedup();
        let threads = opts.threads.max(1);
        Run {
            store,
            env,
            decls,
            opts,
            todo,
            taken: AtomicUsize::new(0),
            wrong: AtomicUsize::new(NONE),
            checking: (0..threads)
                .map(|_| (AtomicUsize::new(NONE), AtomicU64::new(0)))
                .collect(),
            put_off: RwLock::default(),
            // The heavy declarations of a run of many workers share a budget (spec 014 FR28).
            gate: (threads > 1).then(HeavyGate::for_run).map(Arc::new),
            checked: AtomicUsize::new(0),
            right: decls.iter().map(|_| AtomicBool::new(false)).collect(),
            errors: Mutex::default(),
            named: OnceLock::new(),
            left_out: match opts.keep_going {
                true => decls.iter().map(|_| AtomicBool::new(false)).collect(),
                false => Vec::new(),
            },
            start: Instant::now(),
        }
    }

    fn name(&self, k: usize) -> String {
        (self.decls.get(k).and_then(crate::decl_name))
            .map_or_else(String::new, |n| self.store.name_to_string(n))
    }

    /// Whether a declaration before `k` was found wrong.
    fn after_wrong(&self, k: usize) -> bool {
        k > self.wrong.load(Relaxed)
    }

    /// Whether nothing is to be said of `k`: a declaration before it was found wrong, or it rests on one that wasn't accepted.
    fn is_left_out(&self, k: usize) -> bool {
        self.after_wrong(k) || self.left_out.get(k).is_some_and(|k| k.load(SeqCst))
    }

    /// Leaves out all that rests on `k`, which isn't accepted.
    fn leave_out_after(&self, k: usize) {
        let named = self.named.get_or_init(|| Named::of(self));
        let mut todo = vec![k];
        while let Some(k) = todo.pop() {
            let its = named.by.get(k).into_iter().flatten().map(|&k| k as usize);
            // (what the kernel asks for by itself, no term need name)
            let all = match named.by_the_kernel.binary_search(&k) {
                Ok(_) => k + 1..self.decls.len(),
                Err(_) => 0..0,
            };
            let left_out = |k: &usize| self.left_out.get(*k).is_some_and(|k| !k.swap(true, SeqCst));
            todo.extend(its.chain(all).filter(left_out));
        }
    }

    /// The next declaration to check, and the bytes reserved for one that was put off; `None` once
    /// none is left. (One put off later is its own thread's to take again.)
    fn take(&self) -> Option<(usize, Option<usize>)> {
        loop {
            if let Some((k, bytes)) = self.take_put_off() {
                return Some((k, Some(bytes)));
            }
            while let Some(&k) = self.todo.get(self.taken.fetch_add(1, Relaxed)) {
                // (and so is each after it)
                if self.after_wrong(k) {
                    break;
                }
                if !self.is_left_out(k) {
                    return Some((k, None));
                }
            }
            if !self.has_put_off() {
                return None;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    /// Whether the check of `k` may take a text apart.
    fn may_look_into_texts(&self, k: usize) -> bool {
        self.opts.no_texts.binary_search(&k).is_err()
    }

    /// The first declaration being checked, or [`NONE`].
    fn first_checked(&self) -> usize {
        let at = self.checking.iter().map(|(k, _)| k.load(SeqCst));
        at.min().unwrap_or(NONE)
    }

    /// Whether a declaration is put off now.
    fn has_put_off(&self) -> bool {
        !(self.put_off.read())
            .unwrap_or_else(|p| p.into_inner())
            .is_empty()
    }

    /// A declaration put off earlier that the budget has room for now, or that is the first of the
    /// file left (spec 014 FR28), with the bytes reserved for it.
    fn take_put_off(&self) -> Option<(usize, usize)> {
        let gate = self.gate.as_deref()?;
        if !self.has_put_off() {
            return None;
        }
        let mut q = self.put_off.write().unwrap_or_else(|p| p.into_inner());
        q.retain(|&k, _| !self.is_left_out(k));
        heavy::take_put_off(&mut q, gate, self.first_checked())
    }

    /// Those of the declarations to check of which nothing is known: neither found right nor among the `errors`, or found right by a check that may have gone by one that wasn't.
    fn not_said(&self, errors: &[CheckError]) -> Vec<usize> {
        let is_right = |k: usize| self.right.get(k).is_some_and(|is| is.load(Relaxed));
        // (they're in their order)
        let is_error = |k: usize| errors.binary_search_by_key(&k, |e| e.decl).is_ok();
        let all = self.todo.iter().copied();
        all.filter(|&k| self.is_left_out(k) || !is_right(k) && !is_error(k))
            .collect()
    }

    /// Notes that declaration `k` is refused or not decided, and says so. One after a wrong declaration, or that rests on one, may have
    /// been given up: nothing is said of it.
    fn failed(&self, k: usize, error: KernelError) -> bool {
        if self.is_left_out(k) {
            return false;
        }
        if self.opts.keep_going {
            self.leave_out_after(k);
        }
        if error.failure() != Failure::Decline && !self.opts.keep_going {
            self.wrong.fetch_min(k, Relaxed);
        }
        lock(&self.errors).push(CheckError {
            decl: k,
            name: self.name(k),
            error,
        });
        true
    }

    /// Thread `i`: checks declarations until none is left. The slowest it checked, with their seconds.
    #[allow(clippy::indexing_slicing)] // `i` is a thread of this run
    fn work<const OVERLAY: bool, const FLAT: bool, L: EnvLoader>(
        &self,
        i: usize,
        make: &(impl Fn() -> L + Sync),
        stats: &Mutex<super::Stats>,
    ) -> Vec<(f64, usize)> {
        let (at, began) = &self.checking[i];
        // (sessions sized to its share, spec 014 FR17)
        let mut buffers =
            super::Buffers::for_workers_within(self.checking.len(), self.opts.session_budget);
        let give_up = || (self.is_left_out(at.load(Relaxed))).then_some(Limit::Cancelled);
        let mut slowest: Vec<(f64, usize)> = Vec::new();
        loop {
            // A loader of the thread's own (when the environment does not hold every constant), which
            // holds what its inductive blocks generate.
            let loading = Loading::new(make());
            let mut w =
                Worker::<OVERLAY, FLAT, L>::with_loader(self.store, self.env, buffers, &loading);
            w.set_theorem_values(self.opts.theorem_values.clone());
            w.set_stack_room(crate::limits::STACK_SIZE);
            w.set_limits(super::Limits {
                stop: Some(&give_up),
                ..Default::default()
            });
            w.set_heavy_gate(self.gate.clone());
            // What a check loaded stays as long as its worker. So it's the worker's last one: another one, with the buffers, goes on.
            let has_loaded = || L::LOADS && loading.loaded() > 0;
            while !has_loaded() {
                let Some((k, reserved)) = self.take() else {
                    lock(stats).add(w.stats());
                    return slowest;
                };
                let t = (self.opts.slowest > 0).then(Instant::now);
                began.store(self.start.elapsed().as_millis() as u64, Relaxed);
                at.store(k, SeqCst);
                let checking = Checking(self, i, k);
                w.set_texts(self.may_look_into_texts(k));
                let r = w.check_in_run(self.decls, k, reserved);
                let mut is_said = true;
                match r {
                    Ok(_) => self.right[k].store(true, Relaxed),
                    Err(e) => match w.take_put_off() {
                        Some(bytes) => {
                            let q = self.put_off.write();
                            q.unwrap_or_else(|p| p.into_inner()).insert(k, bytes);
                            continue;
                        }
                        None => is_said = self.failed(k, *e),
                    },
                }
                drop(checking);
                self.checked.fetch_add(usize::from(is_said), Relaxed);
                w.log_heavy(|| format!("{} (#{k})", self.name(k)));
                w.end_large_sessions();
                if let Some(t) = t {
                    slowest.push((t.elapsed().as_secs_f64(), k));
                    if slowest.len() >= 4 * self.opts.slowest + 64 {
                        crate::keep_slowest(&mut slowest, self.opts.slowest);
                    }
                }
            }
            lock(stats).add(w.stats());
            buffers = w.into_buffers();
        }
    }

    /// Prints what is being checked every `every` seconds until `finished`.
    fn progress(&self, every: u64, finished: &AtomicBool) {
        let mut last = Instant::now();
        while !finished.load(Relaxed) {
            std::thread::sleep(Duration::from_millis(100));
            if last.elapsed().as_secs() < every.max(1) {
                continue;
            }
            last = Instant::now();
            let now = self.start.elapsed().as_millis() as u64;
            let mut busy: Vec<(u64, usize)> = (self.checking.iter())
                .map(|(k, began)| (now.saturating_sub(began.load(Relaxed)), k.load(Relaxed)))
                .filter(|&(_, k)| k != NONE)
                .collect();
            // order: a report's; which of two that took as long comes first says nothing
            busy.sort_by_key(|b| std::cmp::Reverse(b.0));
            let names: Vec<String> = (busy.iter().take(3))
                .map(|&(ms, k)| format!("#{k} {} ({:.1} s)", self.name(k), ms as f64 / 1000.0))
                .collect();
            // What the heavy workers hold, of their budget (spec 014 FR28).
            let heavy = self.gate.as_ref().map_or_else(String::new, |g| {
                let (used, n) = g.held();
                let (used, budget) = (used >> 20, g.budget() >> 20);
                format!(", heavy: {n} holding {used} of {budget} MiB")
            });
            slean_base::eprintln!(
                "progress: {:.0} s, {}/{} declarations{heavy}, longest: {}",
                now as f64 / 1000.0,
                self.checked.load(Relaxed),
                self.todo.len(),
                names.join(", ")
            );
        }
    }
}

fn run<const OVERLAY: bool, const FLAT: bool, L: EnvLoader, F: Fn() -> L + Sync>(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
    make: &F,
) -> CheckReport {
    let run = Run::new(store, env, decls, opts);
    let threads = run.checking.len();
    for &k in &opts.not_accepted {
        run.leave_out_after(k);
    }
    let stats: Mutex<super::Stats> = Mutex::default();
    let finished = AtomicBool::new(false);
    let mut slowest = Vec::new();
    let mut workers = 0;
    slean_base::sync::scope(|s| {
        let (run, stats, finished) = (&run, &stats, &finished);
        if let Some(every) = opts.progress {
            s.spawn(move || run.progress(every, finished));
        }
        let mut handles: Vec<slean_base::thread::ScopedJoinHandle<'_, _>> = Vec::new();
        for i in 0..threads {
            // spec 014 FR48.
            if let [first] = &handles[..]
                && run.todo.len() < FEW_DECLARATIONS
            {
                let until = Instant::now() + opts.head_start;
                while !first.is_finished() && Instant::now() < until {
                    std::thread::sleep(Duration::from_micros(100));
                }
                if first.is_finished() {
                    break;
                }
            }
            let thread = slean_base::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(crate::limits::STACK_SIZE)
                .spawn_scoped(s, move || run.work::<OVERLAY, FLAT, L>(i, make, stats));
            match thread {
                Ok(h) => handles.push(h),
                // The system gives no more: those there are check every declaration (and with none,
                // nothing is accepted).
                Err(_) => break,
            }
        }
        workers = handles.len();
        for h in handles {
            // A panic is a check's failure ([`Checking`]).
            slowest.extend(h.join().into_iter().flatten());
        }
        finished.store(true, Relaxed);
    });
    // `SLEAN_LOG=nbe-stats`, or `nbe-stats-decl`, which implies it (spec 007 FR4).
    if let Some(t) = slean_base::log("nbe-stats").or_else(|| slean_base::log("nbe-stats-decl")) {
        t.write(&format!("nbe: {:?}\n", *lock(&stats)));
    }
    crate::keep_slowest(&mut slowest, opts.slowest);
    // Of those after the first wrong one, or that rest on one, the ones found meanwhile depend on the threads.
    let mut errors = std::mem::take(&mut *lock(&run.errors));
    errors.retain(|e| !run.is_left_out(e.decl));
    // order: a declaration has one error
    errors.sort_by_key(|e| e.decl);
    // Accepted means that every declaration was checked.
    let (checked, all) = (run.checked.load(Relaxed), run.todo.len());
    if errors.is_empty() && checked != all {
        errors.push(CheckError {
            decl: 0,
            name: String::new(),
            error: internal(format!("{checked} of {all} declarations were checked")),
        });
    }
    let first = (errors.iter())
        .find(|e| e.error.failure() != Failure::Decline)
        .or(errors.first());
    let result = first.map_or(Ok(()), |e| Err(e.clone()));
    if slean_base::rechecking() {
        recheck_run::<OVERLAY, FLAT, L, F>(&run, make, &errors);
    }
    CheckReport {
        result,
        slowest,
        left_out: run.not_said(&errors),
        errors,
        workers,
    }
}

/// What a check said of one declaration, for [`recheck_run`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Said {
    Accept,
    Reject,
    /// No verdict: a limit, or no check at all.
    Nothing,
}

/// Whether two checks of one declaration agree: a verdict against no verdict is no
/// disagreement.
fn verdicts_agree(first: Said, again: Said) -> bool {
    first == again || first == Said::Nothing || again == Said::Nothing
}

/// The steps by which a worker's first check finds whether `Nat`'s operations are Lean's, and some: its second one doesn't take them again.
const MADE_ONCE: u64 = 1 << 17;

/// spec 014 FR81: under `SLEAN_DEBUG=recheck`, each declaration the run gave a verdict (up to the
/// first wrong one) is checked again by a worker of its own, which has checked no other. A
/// different verdict panics, naming the declaration and both verdicts; a check that reaches a limit
/// the first one did not is reported on standard error.
fn recheck_run<const OVERLAY: bool, const FLAT: bool, L: EnvLoader, F: Fn() -> L + Sync>(
    run: &Run<'_>,
    make: &F,
    errors: &[CheckError],
) {
    let first = |k: usize| match errors.binary_search_by_key(&k, |e| e.decl) {
        Ok(i)
            if errors
                .get(i)
                .is_some_and(|e| e.error.failure() != Failure::Decline) =>
        {
            Said::Reject
        }
        Ok(_) => Said::Nothing,
        Err(_) => Said::Accept,
    };
    let todo: Vec<usize> = (run.todo.iter().copied())
        .filter(|&k| !run.is_left_out(k) && first(k) != Said::Nothing)
        .collect();
    let next = AtomicUsize::new(0);
    let one = || {
        while let Some(&k) = todo.get(next.fetch_add(1, Relaxed)) {
            let loading = Loading::new(make());
            let buffers = super::Buffers::small();
            let mut w =
                Worker::<OVERLAY, FLAT, L>::with_loader(run.store, run.env, buffers, &loading);
            w.set_theorem_values(run.opts.theorem_values.clone());
            w.set_stack_room(crate::limits::STACK_SIZE);
            w.set_texts(run.may_look_into_texts(k));
            // spec 014 FR111: this kernel's own way, for each `true` that the rules gave in the run to be held against it.
            w.ask_apart();
            let (r, steps, knows) = (w.check(run.decls, k), w.steps_taken(), w.knows());
            w.keep_all();
            let (as_lean, both, lean_knows) = (w.check(run.decls, k), w.steps_taken(), w.knows());
            // spec 014 FR109: both ways come to one answer, and know the same by then. (One that came to a limit says nothing.)
            let decided =
                |r: &super::R<()>| !matches!(r, Err(e) if e.failure() == Failure::Decline);
            if decided(&r) && decided(&as_lean) {
                let said = |r: &super::R<()>| r.as_ref().map_err(|e| e.to_string()).copied();
                assert_eq!(said(&r), said(&as_lean), "#{k} {}: two ways", run.name(k));
                if let Err(why) = knows.is_part_of(&lean_knows) {
                    let name = run.name(k);
                    panic!("slean recheck (spec 014 FR109): #{k} {name}: {why}");
                }
                // What isn't kept isn't worked out again either, but for a few steps. (Three right theorems took four to five times as many once, more than a
                // file's `maxHeartbeats` lets them. One that's refused is checked a second time, and its steps are counted anew.)
                let all = both.saturating_sub(steps);
                assert!(
                    r.is_err() || steps <= all.saturating_add(all / 4).saturating_add(MADE_ONCE),
                    "slean recheck (spec 014 FR109): #{k} {}: {steps} steps, and {all} where all is kept",
                    run.name(k)
                );
            }
            let (again, why) = match r {
                Ok(()) => (Said::Accept, String::new()),
                Err(e) if e.failure() != Failure::Decline => (Said::Reject, format!(" ({e})")),
                Err(e) => (Said::Nothing, format!(" ({e})")),
            };
            let name = run.name(k);
            assert!(
                verdicts_agree(first(k), again),
                "slean recheck (spec 014 FR81): #{k} {name}: {:?} by the run's check, {again:?} by a fresh one{why}",
                first(k),
            );
            if again == Said::Nothing {
                slean_base::eprintln!(
                    "slean recheck: #{k} {name}: the fresh check decided nothing{why}"
                );
            }
        }
    };
    slean_base::sync::scope(|s| {
        for i in 0..run.checking.len().min(todo.len().max(1)) {
            slean_base::thread::Builder::new()
                .name(format!("slean-recheck-{i}"))
                .stack_size(crate::limits::STACK_SIZE)
                .spawn_scoped(s, one)
                .expect("a recheck thread");
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR28: a thread that finds no declaration put off, as nearly always, has waited for none that only looks as well. (perf-kernel, Dec 29, 2026: at one
    /// mutex 160 threads that checked 219,337 small declarations waited for two thirds of their time.)
    #[test]
    fn whoever_looks_for_a_declaration_put_off_waits_for_nobody_who_looks() {
        let store = Names::new_store().freeze();
        let env = Env::new();
        let opts = CheckOptions {
            threads: 2,
            ..CheckOptions::default()
        };
        let run = Run::new(&store, &env, &[], &opts);
        let looks = run.put_off.read().expect("nobody panicked");
        slean_base::sync::scope(|s| {
            let (says, hears) = std::sync::mpsc::channel();
            let run = &run;
            s.spawn(move || says.send(run.take().is_none()));
            let found_none = hears.recv_timeout(Duration::from_secs(60));
            // (whoever still waits goes on now)
            drop(looks);
            assert_eq!(found_none, Ok(true));
        });
    }

    /// spec 014 FR81: two checks of one declaration disagree only when both decided, one
    /// accepting and the other rejecting.
    #[test]
    fn two_checks_disagree_only_where_both_decided() {
        use Said::*;
        for (first, again, agree) in [
            (Accept, Accept, true),
            (Reject, Reject, true),
            (Accept, Reject, false),
            (Reject, Accept, false),
            (Accept, Nothing, true),
            (Reject, Nothing, true),
            (Nothing, Accept, true),
            (Nothing, Reject, true),
        ] {
            assert_eq!(verdicts_agree(first, again), agree, "{first:?} {again:?}");
        }
    }
}
