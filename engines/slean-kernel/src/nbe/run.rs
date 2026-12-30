//! A check of many declarations (spec 014 FR4): how slean's threads share them ([`desks`]), and their one verdict.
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
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::Ordering::{Relaxed, SeqCst};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};
use std::time::Instant;

use slean_base::desks;
use slean_base::sync::{Condvar, Mutex, MutexGuard, OnceLock, RwLock};
use slean_term::decl::*;
use slean_term::*;

use super::decl::Worker;
use super::heavy::{self, HeavyGate};
use crate::env::Env;
use crate::error::{Failure, KernelError, Limit};
use crate::loader::{EnvLoader, Loading, NoLoader};
use crate::names::Names;
use crate::{CheckError, CheckOptions, CheckReport};

/// Checks the declarations of an export selected by `opts`.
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

/// No declaration.
const NONE: usize = usize::MAX;

/// What a run's threads share.
struct Run<'a> {
    store: &'a Frozen,
    env: &'a Env<'a>,
    decls: &'a [ExportDecl],
    opts: &'a CheckOptions,
    /// How many may check beside one another.
    threads: usize,
    /// The declarations to check, in the file's order, and how many of them were taken.
    todo: Vec<usize>,
    taken: AtomicUsize,
    /// The first declaration found wrong so far, or [`NONE`].
    wrong: AtomicUsize,
    /// What each of those checks that are at it ([`Run::work`]).
    checking: Mutex<Vec<Arc<Checks>>>,
    /// The declarations put off for their memory, each with the bytes it had reached, and the budget
    /// they wait for (spec 014 FR28). Each thread looks for one before it takes another declaration, and nearly always there's none: so they
    /// look at once, and only whoever takes one or puts one off has the list alone.
    put_off: RwLock<BTreeMap<usize, usize>>,
    gate: Option<Arc<HeavyGate>>,
    /// Whoever finds only such ones, and no room for any, waits until another one is through ([`Run::take`]): how many have been through with a declaration, and how many wait.
    through: AtomicUsize,
    waiting: AtomicUsize,
    waits: (Mutex<()>, Condvar),
    checked: AtomicUsize,
    /// Those that were found right.
    right: Vec<AtomicBool>,
    errors: Mutex<Vec<CheckError>>,
    /// In a run that goes on after a failure: who names whom, found at the first one; and of each declaration whether it rests on one that isn't
    /// accepted.
    named: OnceLock<Named>,
    left_out: Vec<AtomicBool>,
    start: Instant,
    /// When the next line of how far it is, is due ([`CheckOptions::progress`]), in milliseconds.
    next_line: AtomicU64,
    /// The slowest, with their seconds.
    slowest: Mutex<Vec<(f64, usize)>>,
    stats: Mutex<super::Stats>,
}

/// The declaration that a thread checks, or [`NONE`], and when it began, in milliseconds.
struct Checks {
    at: AtomicUsize,
    since: AtomicU64,
}

/// One of the threads that share a run, as long as it's at it.
struct AtIt<'r, 'a> {
    run: &'r Run<'a>,
    its: Arc<Checks>,
    /// Whether it's through with a declaration, and hasn't told those who wait ([`Run::take`]).
    is_through: bool,
    slowest: Vec<(f64, usize)>,
}

impl<'r, 'a> AtIt<'r, 'a> {
    fn new(run: &'r Run<'a>) -> AtIt<'r, 'a> {
        let its = Arc::new(Checks {
            at: AtomicUsize::new(NONE),
            since: AtomicU64::new(0),
        });
        lock(&run.checking).push(its.clone());
        AtIt {
            run,
            its,
            is_through: false,
            slowest: Vec::new(),
        }
    }

    /// Whoever waits looks again, if this one was through with a declaration since it last said so.
    fn tells(&mut self) {
        if std::mem::take(&mut self.is_through) {
            self.run.is_through();
        }
    }
}

/// It leaves: it checks nothing any more (nor where a panic ends it in the middle of a check), and nobody waits for it.
impl Drop for AtIt<'_, '_> {
    fn drop(&mut self) {
        self.is_through |= self.its.at.swap(NONE, SeqCst) != NONE;
        self.tells();
        lock(&self.run.slowest).append(&mut self.slowest);
    }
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
        let threads = slean_base::concurrency::budget();
        Run {
            store,
            env,
            decls,
            opts,
            threads,
            todo,
            taken: AtomicUsize::new(0),
            wrong: AtomicUsize::new(NONE),
            checking: Mutex::default(),
            put_off: RwLock::default(),
            // The heavy declarations that several check beside one another share a budget (spec 014 FR28).
            gate: (threads > 1).then(HeavyGate::for_run).map(Arc::new),
            through: AtomicUsize::new(0),
            waiting: AtomicUsize::new(0),
            waits: (Mutex::new(()), Condvar::new()),
            checked: AtomicUsize::new(0),
            right: decls.iter().map(|_| AtomicBool::new(false)).collect(),
            errors: Mutex::default(),
            named: OnceLock::new(),
            left_out: match opts.keep_going {
                true => decls.iter().map(|_| AtomicBool::new(false)).collect(),
                false => Vec::new(),
            },
            start: Instant::now(),
            next_line: AtomicU64::new(1000 * opts.progress.unwrap_or(0).max(1)),
            slowest: Mutex::default(),
            stats: Mutex::default(),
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

    /// The next declaration to check, and the bytes reserved for one that was put off, as `who` finds it; `None` once
    /// none is left. (One put off later is its own thread's to take again.)
    ///
    /// Where all that are left were put off and have no room, it waits until somebody is through: he has the room, or checks one before them. (Whoever waits checks none, so
    /// somebody does: the first of the file left has room whatever the others hold.) It keeps its place among the threads at work meanwhile, and doesn't say that it rests
    /// ([`desks::rests`]): another thread would come for it, with a worker's memory of its own, put the next declaration off, and wait as well.
    ///
    /// Whoever is through himself tells those who wait only once he has looked. So he goes on, if one can, whose memory is there, and not one of them, who would have to get his.
    fn take(&self, who: &mut AtIt<'_, '_>) -> Option<(usize, Option<usize>)> {
        loop {
            // (before it looks: who's through after that has perhaps left something)
            let through = self.through.load(SeqCst);
            let next = self.next();
            let since = self.start.elapsed().as_millis() as u64;
            who.its.since.store(since, Relaxed);
            who.its.at.store(next.map_or(NONE, |(k, _)| k), SeqCst);
            let is_done = next.is_none() && !self.has_put_off();
            who.tells();
            if next.is_some() || is_done {
                return next;
            }
            self.waiting.fetch_add(1, SeqCst);
            let (turn, again) = &self.waits;
            let is_nobody = |_: &mut ()| self.through.load(SeqCst) == through;
            drop(again.wait_while(lock(turn), is_nobody));
            self.waiting.fetch_sub(1, SeqCst);
        }
    }

    /// One that was put off and has room, or else the next one of the file.
    fn next(&self) -> Option<(usize, Option<usize>)> {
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
        None
    }

    /// The calling thread checks nothing any more, and holds no room: whoever waits for that looks again.
    fn is_through(&self) {
        // (one of the two sees what the other one did: `take` says that it waits, and then looks at this number once more)
        self.through.fetch_add(1, SeqCst);
        if self.waiting.load(SeqCst) > 0 {
            let (turn, again) = &self.waits;
            drop(lock(turn));
            again.notify_all();
        }
    }

    /// Whether the check of `k` may take a text apart.
    fn may_look_into_texts(&self, k: usize) -> bool {
        self.opts.no_texts.binary_search(&k).is_err()
    }

    /// The first declaration being checked, or [`NONE`].
    fn first_checked(&self) -> usize {
        let those = lock(&self.checking);
        let at = those.iter().map(|its| its.at.load(SeqCst));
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

    /// What one of the threads does that share the run: for each of `items` it checks a declaration to its end, whichever is the next one ([`Run::take`]). (An item says only that
    /// there's one more: taken by ranges, as the desks give them out, the declarations wouldn't be checked in the file's order.)
    fn work<const OVERLAY: bool, const FLAT: bool, L: EnvLoader>(
        &self,
        items: &mut desks::Given<'_>,
        make: &(impl Fn() -> L + Sync),
    ) {
        let mut own = AtIt::new(self);
        let its = own.its.clone();
        let stop = || {
            self.says_how_far();
            (self.is_left_out(its.at.load(Relaxed))).then_some(Limit::Cancelled)
        };
        // (sessions sized to its share, spec 014 FR17)
        let new = || super::Buffers::for_workers_within(self.threads, self.opts.session_budget);
        let mut buffers = None;
        let mut next = items.next();
        while next.is_some() {
            // A loader of the thread's own (when the environment does not hold every constant), which
            // holds what its inductive blocks generate.
            let loading = Loading::new(make());
            let buffers_ = buffers.take().unwrap_or_else(new);
            let mut w =
                Worker::<OVERLAY, FLAT, L>::with_loader(self.store, self.env, buffers_, &loading);
            w.set_theorem_values(self.opts.theorem_values.clone());
            w.set_stack_room(slean_base::stack::left());
            w.set_limits(super::Limits {
                stop: Some(&stop),
                ..Default::default()
            });
            w.set_heavy_gate(self.gate.clone());
            // What a check loaded stays as long as its worker. So it's the worker's last one: another one, with the buffers, goes on. And one that panicked has no use any more.
            let mut is_whole = true;
            while next.is_some() && is_whole && !(L::LOADS && loading.loaded() > 0) {
                is_whole = self.check_one(&mut w, &mut own);
                next = items.next();
            }
            lock(&self.stats).add(w.stats());
            buffers = is_whole.then(|| w.into_buffers());
        }
    }

    /// Checks the next declaration that's left to its end, by `w`: whether that can check another one.
    fn check_one<const OVERLAY: bool, const FLAT: bool, L: EnvLoader>(
        &self,
        w: &mut Worker<'_, OVERLAY, FLAT, L>,
        own: &mut AtIt<'_, '_>,
    ) -> bool {
        while let Some((k, reserved)) = self.take(own) {
            self.says_how_far();
            let t = (self.opts.slowest > 0).then(Instant::now);
            w.set_texts(self.may_look_into_texts(k));
            let r = catch_unwind(AssertUnwindSafe(|| w.check_in_run(self.decls, k, reserved)));
            let is_whole = r.is_ok();
            let r = r.unwrap_or_else(|_| Err(Box::new(internal("the kernel panicked".into()))));
            let mut is_said = true;
            let mut is_put_off = false;
            match r {
                Ok(()) => (self.right.get(k).into_iter()).for_each(|is| is.store(true, Relaxed)),
                Err(e) => match is_whole.then(|| w.take_put_off()).flatten() {
                    Some(bytes) => {
                        let q = self.put_off.write();
                        q.unwrap_or_else(|p| p.into_inner()).insert(k, bytes);
                        is_put_off = true;
                    }
                    None => is_said = self.failed(k, *e),
                },
            }
            own.its.at.store(NONE, SeqCst);
            if !is_whole {
                // (what its check held is free before anybody hears that it's through)
                w.set_heavy_gate(None);
            }
            if !is_put_off {
                self.checked.fetch_add(usize::from(is_said), Relaxed);
                w.log_heavy(|| format!("{} (#{k})", self.name(k)));
                w.end_large_sessions();
                if let Some(t) = t {
                    own.slowest.push((t.elapsed().as_secs_f64(), k));
                    if own.slowest.len() >= 4 * self.opts.slowest + 64 {
                        crate::keep_slowest(&mut own.slowest, self.opts.slowest);
                    }
                }
            }
            own.is_through = true;
            if !is_put_off {
                return is_whole;
            }
        }
        true
    }

    /// Prints what is being checked, if it's time for that ([`CheckOptions::progress`]): whoever comes by does, at a poll of his check or between two.
    fn says_how_far(&self) {
        let Some(every) = self.opts.progress else {
            return;
        };
        let now = self.start.elapsed().as_millis() as u64;
        let at = self.next_line.load(Relaxed);
        let after = now + 1000 * every.max(1);
        if now < at || (self.next_line.compare_exchange(at, after, Relaxed, Relaxed)).is_err() {
            return;
        }
        let mut busy: Vec<(u64, usize)> = (lock(&self.checking).iter())
            .map(|its| {
                (
                    now.saturating_sub(its.since.load(Relaxed)),
                    its.at.load(Relaxed),
                )
            })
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
            let (used, most) = (used >> 20, g.budget() >> 20);
            format!(", heavy: {n} holding {used} of {most} MiB")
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

fn run<const OVERLAY: bool, const FLAT: bool, L: EnvLoader, F: Fn() -> L + Sync>(
    store: &Frozen,
    env: &Env,
    decls: &[ExportDecl],
    opts: &CheckOptions,
    make: &F,
) -> CheckReport {
    let run = Run::new(store, env, decls, opts);
    for &k in &opts.not_accepted {
        run.leave_out_after(k);
    }
    let kind = desks::Kind::deep(crate::limits::STACK_SIZE);
    desks::each_by(kind, run.todo.len(), |items| {
        run.work::<OVERLAY, FLAT, L>(items, make)
    });
    // `SLEAN_LOG=nbe-stats`, or `nbe-stats-decl`, which implies it (spec 007 FR4).
    if let Some(t) = slean_base::log("nbe-stats").or_else(|| slean_base::log("nbe-stats-decl")) {
        t.write(&format!("nbe: {:?}\n", *lock(&run.stats)));
    }
    let mut slowest = std::mem::take(&mut *lock(&run.slowest));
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
        workers: lock(&run.checking).len(),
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
    // (steps are counted at each poll, so either of two numbers may be one poll behind)
    let uncounted = 2 * u64::from(super::Limits::default().poll_every);
    let kind = desks::Kind::deep(crate::limits::STACK_SIZE);
    desks::each_by(kind, todo.len(), |items| {
        for &k in items.filter_map(|i| todo.get(i)) {
            let loading = Loading::new(make());
            let buffers = super::Buffers::small();
            let mut w =
                Worker::<OVERLAY, FLAT, L>::with_loader(run.store, run.env, buffers, &loading);
            w.set_theorem_values(run.opts.theorem_values.clone());
            w.set_stack_room(slean_base::stack::left());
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
                    r.is_err() || steps <= all.saturating_add(all / 4).saturating_add(uncounted),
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
        let opts = CheckOptions::default();
        let run = Run::new(&store, &env, &[], &opts);
        let looks = run.put_off.read().expect("nobody panicked");
        // (it would never come back)
        assert!(run.take(&mut AtIt::new(&run)).is_none());
        drop(looks);
    }

    /// spec 014 FR28: whoever finds only declarations that were put off, and room for none, sleeps until somebody is through, and is woken then. So a run comes to its end
    /// and each declaration is checked once, whoever is how far. (The proof is proofs/LooksBeforeItTakes.lean. One that isn't woken sleeps for good, and so does this test.)
    /// And he keeps his place, so that nobody else comes for it: there are never more threads than the run was given, each with a worker's memory. (kernel-perf, Dec 30, 2026: 524
    /// for 64, and 42 GiB for 12.)
    #[test]
    fn whoever_waits_for_room_is_woken() {
        const ALL: usize = 60;
        const GIVEN: usize = 4;
        let (at_it, most) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let store = Names::new_store().freeze();
        let env = Env::new();
        let opts = CheckOptions {
            only: Some((0..ALL).collect()),
            ..CheckOptions::default()
        };
        for round in 0..400 {
            let mut run = Run::new(&store, &env, &[], &opts);
            // (room for one at a time or two, by what each had reached)
            let gate = Arc::new(HeavyGate::new(100));
            run.gate = Some(gate.clone());
            let checked: Vec<_> = (0..ALL).map(|_| AtomicUsize::new(0)).collect();
            let check = |items: &mut desks::Given<'_>| {
                most.fetch_max(at_it.fetch_add(1, SeqCst) + 1, SeqCst);
                let mut own = AtIt::new(&run);
                for _ in items {
                    while let Some((k, reserved)) = run.take(&mut own) {
                        // (long enough for others to come, some longer than others)
                        (0..(k + round) * 97 % 5000).for_each(|_| std::hint::spin_loop());
                        let is_put_off = reserved.is_none() && k % 3 != round % 3;
                        if is_put_off {
                            run.put_off.write().unwrap().insert(k, 20 + k % 40);
                        } else {
                            let its = checked.get(k).expect("one of them");
                            its.fetch_add(1, Relaxed);
                        }
                        own.its.at.store(NONE, SeqCst);
                        if let Some(bytes) = reserved {
                            gate.release(k, bytes);
                        }
                        own.is_through = true;
                        if !is_put_off {
                            break;
                        }
                    }
                }
                at_it.fetch_sub(1, SeqCst);
            };
            slean_test_env::on_threads(GIVEN, || {
                desks::each_by(desks::Kind::default(), ALL, check)
            });
            let checked: Vec<_> = checked.into_iter().map(AtomicUsize::into_inner).collect();
            assert_eq!(checked, [1; ALL], "{round}");
        }
        let most = most.into_inner();
        assert!((2..=GIVEN).contains(&most), "{most} at once");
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
