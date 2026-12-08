//! Checking declarations with the evaluation-based checker, and the parallel driver.
//!
//! Axioms, definitions, theorems and opaque constants are checked by [`Vk`]. Inductive
//! blocks, quotient constants and unsafe or partial definitions go to the reference port
//! ([`crate::tc::Checker`]), which each worker keeps next to its [`Vk`].

use slean_term::decl::*;
use slean_term::*;

use super::value::*;
use super::{Supports, Vk};
use crate::env::Env;
use crate::tc::{Checker, Failure, KernelError, R, reject};
use crate::{CheckError, CheckOptions, CheckReport};

/// Options of [`check_export_nbe`] (the same as the reference checker's).
pub type NbeOptions = CheckOptions;

/// Whether `SLEAN_NBE_STATS=decl` asks for the operation counts of each declaration.
fn per_decl_stats() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| std::env::var("SLEAN_NBE_STATS").as_deref() == Ok("decl"))
}

/// Whether `SLEAN_DEBUG_DECL` asks to print each declaration's type and value (read once:
/// a lookup of the environment per declaration is measurable on Mathlib).
fn debug_decl() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| std::env::var_os("SLEAN_DEBUG_DECL").is_some())
}

impl Vk<'_> {
    /// Starts checking a declaration with universe parameters `ps`.
    fn begin(&mut self, ps: &[NameId]) {
        let levels: Vec<LevelId> = ps.iter().map(|&p| self.st.mk_param(p)).collect();
        self.uparams = self.st.intern_levels(&levels);
        self.uparam_names = ps.to_vec();
        self.eager = false;
    }

    fn check_header(&mut self, cv: &ConstantVal) -> R<LevelId> {
        if self.decl(cv.name).is_some() {
            return reject(format!("already declared '{}'", self.name_str(cv.name)));
        }
        for (i, p) in cv.level_params.iter().enumerate() {
            if cv.level_params[..i].contains(p) {
                return reject(format!(
                    "failed to add declaration to environment, duplicate universe level parameter: '{}'",
                    self.name_str(*p)
                ));
            }
        }
        self.check_closed(cv.name, cv.ty)?;
        self.begin(&cv.level_params);
        let s = self.infer(cv.ty, EnvId::EMPTY, Sub::ID, false)?;
        self.ensure_sort(s)
    }

    fn check_closed(&self, n: NameId, e: ExprId) -> R<()> {
        let node = self.ex(e);
        if node.has_mvar() {
            return reject(format!(
                "declaration '{}' has metavariables",
                self.name_str(n)
            ));
        }
        if node.has_fvar() {
            return reject(format!(
                "declaration '{}' has free variables",
                self.name_str(n)
            ));
        }
        if node.loose_bvar_range() > 0 {
            return reject(format!(
                "declaration '{}' has loose bound variables",
                self.name_str(n)
            ));
        }
        Ok(())
    }

    fn check_value(&mut self, cv: &ConstantVal, value: ExprId) -> R<()> {
        self.check_closed(cv.name, value)?;
        let t = self.eval(cv.ty, EnvId::EMPTY, Sub::ID)?;
        let ok = if self.ex(value).kind() == ExprKind::Lam && self.node(t).tag == Tag::Pi {
            super::dbg_scope!(
                self,
                "check-value",
                self.check_lam(value, EnvId::EMPTY, Sub::ID, t)
            )?
        } else {
            let vt = super::dbg_scope!(
                self,
                "infer-value",
                self.infer(value, EnvId::EMPTY, Sub::ID, false)
            )?;
            super::dbg_scope!(self, "value-deq", self.def_eq(vt, t))?
        };
        if !ok {
            return reject(format!(
                "declaration type mismatch, '{}'",
                self.name_str(cv.name)
            ));
        }
        Ok(())
    }

    /// Checks an axiom, safe definition, theorem or safe opaque constant.
    pub(crate) fn check_constant(&mut self, c: &ConstantInfo) -> R<()> {
        let before = per_decl_stats().then_some(self.stats);
        let r = self.check_constant_inner(c);
        if let Some(b) = before {
            let s = self.stats;
            eprintln!(
                "nbe-decl {} evals {} eval_misses {} new_values {} pushes {} new_envs {} infers {} infer_misses {} def_eqs {} def_eq_misses {} whnfs {} unfolds {}",
                self.name_str(c.cval().name),
                s.evals - b.evals,
                s.eval_misses - b.eval_misses,
                s.new_values - b.new_values,
                s.pushes - b.pushes,
                s.new_envs - b.new_envs,
                s.infers - b.infers,
                s.infer_misses - b.infer_misses,
                s.def_eqs - b.def_eqs,
                s.def_eq_misses - b.def_eq_misses,
                s.whnfs - b.whnfs,
                s.unfolds - b.unfolds,
            );
        }
        if self.debug && !self.debug_unfold_counts.is_empty() {
            let mut counts: Vec<(u64, NameId)> = self
                .debug_unfold_counts
                .drain()
                .map(|(n, k)| (k, n))
                .collect();
            counts.sort_unstable_by(|a, b| b.cmp(a));
            eprintln!("unfolds in {}:", self.name_str(c.cval().name));
            for (k, n) in counts.iter().take(25) {
                eprintln!("  {k:>9}  {}", self.name_str(*n));
            }
        }
        r
    }

    fn check_constant_inner(&mut self, c: &ConstantInfo) -> R<()> {
        match c {
            ConstantInfo::Axiom(a) => {
                self.check_header(&a.cval)?;
                Ok(())
            }
            ConstantInfo::Defn(d) => {
                self.check_header(&d.cval)?;
                self.check_value(&d.cval, d.value)
            }
            ConstantInfo::Thm(t) => {
                let l = self.check_header(&t.cval)?;
                if !crate::level::LevelOps::normalizes_to_zero(&self.st, l) {
                    return reject(format!(
                        "theorem type is not Prop, '{}'",
                        self.name_str(t.cval.name)
                    ));
                }
                self.check_value(&t.cval, t.value)
            }
            ConstantInfo::Opaque(o) => {
                self.check_header(&o.cval)?;
                self.check_value(&o.cval, o.value)
            }
            _ => reject("internal error: not a constant for the evaluation-based checker"),
        }
    }
}

/// Whether the evaluation-based checker handles a declaration (otherwise the reference
/// port does).
fn handled(d: &ExportDecl) -> bool {
    match d {
        ExportDecl::Constant(c) => match c {
            ConstantInfo::Axiom(a) => !a.is_unsafe,
            ConstantInfo::Defn(d) => d.safety == DefinitionSafety::Safe,
            ConstantInfo::Thm(_) => true,
            ConstantInfo::Opaque(o) => !o.is_unsafe,
            _ => false,
        },
        ExportDecl::Inductive { .. } => false,
    }
}

/// One kernel thread: the evaluation-based checker and the reference port.
pub struct Worker<'a> {
    pub(crate) vk: Vk<'a>,
    pub(crate) tc: Checker<'a>,
}

/// Local terms the reference port keeps before starting a new session.
const REF_SESSION_EXPRS: usize = 1 << 22;

impl<'a> Worker<'a> {
    /// A worker for the declarations of `env` (built by [`crate::build_env`]), with its
    /// own table of term supports.
    pub fn new(store: &'a Frozen, env: &'a Env) -> Worker<'a> {
        Worker {
            vk: Vk::new(store, env),
            tc: Checker::new(store, env),
        }
    }

    /// A worker sharing `supports` (made for `store`) with the other workers of a check.
    pub fn with_supports(store: &'a Frozen, env: &'a Env, supports: &'a Supports) -> Worker<'a> {
        Worker {
            vk: Vk::with_supports(store, env, supports),
            tc: Checker::new(store, env),
        }
    }

    /// Declares the room left on the current thread's stack.
    pub fn set_stack_room(&mut self, bytes: usize) {
        self.vk.set_stack_room(bytes);
        self.tc
            .set_stack_room(bytes.saturating_sub(crate::tc::STACK_MARGIN));
    }

    /// Checks declaration `k` of an export whose constants are all in the environment.
    pub fn check(&mut self, decls: &[ExportDecl], k: usize) -> R<()> {
        if handled(&decls[k]) {
            if self.vk.session_full() {
                self.vk.reset_session();
            }
            self.vk.limit = k as u32;
            let ExportDecl::Constant(c) = &decls[k] else {
                unreachable!()
            };
            if debug_decl() {
                eprintln!("type: {}", self.tc.pp(c.cval().ty));
                if let Some(v) = c.value() {
                    eprintln!("value: {}", self.tc.pp(v));
                }
            }
            match self.vk.check_constant(c) {
                // The evaluation-based checker gave up (a recursion limit): the reference
                // port checks the declaration instead. The worker's state may be mid-way
                // through an operation, so it starts a new session.
                Err(e) if e.failure == Failure::Decline => {
                    self.vk.reset_session();
                    crate::check_decl(&mut self.tc, decls, k)
                }
                r => r,
            }
        } else {
            if self.tc.st.num_local_exprs() > REF_SESSION_EXPRS {
                self.tc.reset_session();
            }
            crate::check_decl(&mut self.tc, decls, k)
        }
    }

    /// Drops everything learnt (after a failure: later declarations may depend on it).
    pub fn reset(&mut self) {
        self.vk.reset_session();
        self.tc.reset_session();
    }
}

/// Checks the declarations of an export selected by `opts` with the evaluation-based
/// checker, on `opts.threads` threads (see [`crate::check_export_with`] for the verdict).
///
/// Each worker starts with a contiguous part of the declarations (a quarter with four
/// workers) and checks it in increasing order, so its caches serve the declarations that
/// follow (as gruszka does). A worker whose part is done takes the second half of the
/// largest part left, preferring one after the declarations it checked. A worker that
/// takes a declaration before one it already checked first drops everything it learnt:
/// its caches may hold facts about constants that declaration must not see (a term of
/// an invalid export can mention a constant declared after it).
pub fn check_export_nbe(store: &Frozen, decls: &[ExportDecl], opts: &CheckOptions) -> CheckReport {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let env = match crate::build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            return CheckReport {
                result: Err(e),
                slowest: Vec::new(),
            };
        }
    };
    let todo: Vec<usize> = match &opts.only {
        Some(v) => {
            let mut v = v.clone();
            v.sort_unstable();
            v.dedup();
            v
        }
        None => (0..decls.len()).collect(),
    };
    let threads = opts.threads.clamp(1, 1024);
    // Each worker starts with a contiguous part of the declarations.
    let chunks: Vec<Chunk> = (0..threads)
        .map(|i| {
            let c = Chunk::default();
            let (a, b) = (i * todo.len() / threads, (i + 1) * todo.len() / threads);
            if a < b {
                c.set(a, b);
            }
            c
        })
        .collect();
    let chunks = &chunks;
    let stop = AtomicBool::new(false);
    let errors: Mutex<Vec<CheckError>> = Mutex::new(Vec::new());
    let times: Mutex<Vec<(f64, usize)>> = Mutex::new(Vec::new());
    let stats: Mutex<super::Stats> = Mutex::new(super::Stats::default());
    // Per worker: the declaration in flight (index + 1, 0 when idle) and when it started.
    let current: Vec<AtomicUsize> = (0..threads).map(|_| AtomicUsize::new(0)).collect();
    let started: Vec<std::sync::atomic::AtomicU64> = (0..threads)
        .map(|_| std::sync::atomic::AtomicU64::new(0))
        .collect();
    let checked = AtomicUsize::new(0);
    let finished = AtomicBool::new(false);
    let supports = Supports::new(store);
    let supports = &supports;
    let t0 = std::time::Instant::now();
    std::thread::scope(|s| {
        if let Some(every) = opts.progress {
            let (current, started, checked, finished) = (&current, &started, &checked, &finished);
            let total = todo.len();
            s.spawn(move || {
                let mut last = std::time::Instant::now();
                while !finished.load(Ordering::Relaxed) {
                    std::thread::sleep(std::time::Duration::from_millis(100));
                    if last.elapsed().as_secs() < every.max(1) {
                        continue;
                    }
                    last = std::time::Instant::now();
                    let now = t0.elapsed().as_millis() as u64;
                    let mut busy: Vec<(u64, usize)> = Vec::new();
                    for (c, t) in current.iter().zip(started) {
                        let k = c.load(Ordering::Relaxed);
                        if k > 0 {
                            busy.push((now.saturating_sub(t.load(Ordering::Relaxed)), k - 1));
                        }
                    }
                    busy.sort_by_key(|b| std::cmp::Reverse(b.0));
                    let names: Vec<String> = busy
                        .iter()
                        .take(3)
                        .map(|&(ms, k)| {
                            let n = crate::decl_name(&decls[k])
                                .map_or_else(String::new, |n| store.name_to_string(n));
                            format!("#{k} {n} ({:.1} s)", ms as f64 / 1000.0)
                        })
                        .collect();
                    eprintln!(
                        "progress: {:.0} s, {}/{total} declarations, longest: {}",
                        now as f64 / 1000.0,
                        checked.load(Ordering::Relaxed),
                        names.join(", ")
                    );
                }
            });
        }
        let mut handles = Vec::new();
        for i in 0..threads {
            let (env, stop, errors, times, todo, stats) =
                (&env, &stop, &errors, &times, &todo, &stats);
            let (current, started, checked) = (&current[i], &started[i], &checked);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(crate::tc::STACK_SIZE)
                .spawn_scoped(s, move || {
                    let mut w = Worker::with_supports(store, env, supports);
                    w.set_stack_room(crate::tc::STACK_SIZE);
                    let mut mine: Vec<(f64, usize)> = Vec::new();
                    // The position (in `todo`) of the last declaration this worker checked.
                    let mut last: Option<usize> = None;
                    loop {
                        if stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let pos = match chunks[i].take() {
                            Some(p) => p,
                            None => {
                                // This worker's part is done: take half of the largest part
                                // left, or the last declaration of one.
                                match steal(chunks, i, last) {
                                    Some(p) => p,
                                    None => break,
                                }
                            }
                        };
                        if last.is_some_and(|l| pos < l) {
                            w.reset();
                        }
                        last = Some(pos);
                        let k = todo[pos];
                        {
                            let t = (opts.slowest > 0).then(std::time::Instant::now);
                            started.store(t0.elapsed().as_millis() as u64, Ordering::Relaxed);
                            current.store(k + 1, Ordering::Relaxed);
                            let r = w.check(decls, k);
                            current.store(0, Ordering::Relaxed);
                            checked.fetch_add(1, Ordering::Relaxed);
                            if let Some(t) = t {
                                mine.push((t.elapsed().as_secs_f64(), k));
                                if mine.len() >= 4 * opts.slowest + 64 {
                                    crate::keep_slowest(&mut mine, opts.slowest);
                                }
                            }
                            if let Err(e) = r {
                                let name = crate::decl_name(&decls[k])
                                    .map_or_else(String::new, |n| store.name_to_string(n));
                                if e.failure == Failure::Reject {
                                    stop.store(true, Ordering::Relaxed);
                                }
                                errors
                                    .lock()
                                    .unwrap_or_else(|p| p.into_inner())
                                    .push(CheckError {
                                        decl: k,
                                        name,
                                        error: *e,
                                    });
                                w.reset();
                            }
                            if stop.load(Ordering::Relaxed) {
                                break;
                            }
                        }
                    }
                    crate::keep_slowest(&mut mine, opts.slowest);
                    times.lock().unwrap_or_else(|p| p.into_inner()).extend(mine);
                    stats
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .add(&w.vk.stats);
                })
                .expect("spawn a kernel thread");
            handles.push(h);
        }
        for h in handles {
            if h.join().is_err() {
                errors
                    .lock()
                    .unwrap_or_else(|p| p.into_inner())
                    .push(CheckError {
                        decl: 0,
                        name: String::new(),
                        error: KernelError {
                            failure: Failure::Decline,
                            msg: "internal error: the kernel panicked".into(),
                        },
                    });
            }
        }
        finished.store(true, Ordering::Relaxed);
    });
    let errors = errors.into_inner().unwrap_or_else(|p| p.into_inner());
    if std::env::var_os("SLEAN_NBE_STATS").is_some() {
        eprintln!(
            "nbe: {:?}",
            stats.into_inner().unwrap_or_else(|p| p.into_inner())
        );
    }
    let best = errors
        .iter()
        .filter(|e| e.error.failure == Failure::Reject)
        .min_by_key(|e| e.decl)
        .or_else(|| errors.iter().min_by_key(|e| e.decl));
    let mut slowest = times.into_inner().unwrap_or_else(|p| p.into_inner());
    crate::keep_slowest(&mut slowest, opts.slowest);
    CheckReport {
        result: match best {
            Some(e) => Err(e.clone()),
            None => Ok(()),
        },
        slowest,
    }
}

/// A worker's part of the declarations (positions in the list to check): the next one
/// to take and the end, packed in one word, so that the owner taking declarations and
/// another worker taking half of the part never take the same one.
#[derive(Default)]
struct Chunk(std::sync::atomic::AtomicU64);

fn pack(next: usize, end: usize) -> u64 {
    debug_assert!(next <= end && end <= u32::MAX as usize);
    ((next as u64) << 32) | end as u64
}

fn unpack(w: u64) -> (usize, usize) {
    ((w >> 32) as usize, (w & 0xffff_ffff) as usize)
}

impl Chunk {
    /// Takes the next declaration of the part, if any is left.
    fn take(&self) -> Option<usize> {
        use std::sync::atomic::Ordering;
        let mut cur = self.0.load(Ordering::Acquire);
        loop {
            let (next, end) = unpack(cur);
            if next >= end {
                return None;
            }
            match self.0.compare_exchange_weak(
                cur,
                pack(next + 1, end),
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Some(next),
                Err(c) => cur = c,
            }
        }
    }

    /// Makes `start..end` the part (by its owner, when its previous part is done).
    fn set(&self, start: usize, end: usize) {
        self.0
            .store(pack(start, end), std::sync::atomic::Ordering::Release);
    }
}

/// For worker `me`, whose part is done: the second half of the largest part left, whose
/// first declaration it returns (the owner keeps the first half), or the last
/// declaration of a part; `None` when every part is done.
fn steal(chunks: &[Chunk], me: usize, last: Option<usize>) -> Option<usize> {
    use std::sync::atomic::Ordering;
    // A part after the last declaration checked first (no reset), then the largest.
    let key = |w: u64| {
        let (n, e) = unpack(w);
        (last.is_none_or(|l| n + (e - n) / 2 > l), e - n)
    };
    loop {
        let mut best: Option<(usize, u64)> = None;
        for (j, c) in chunks.iter().enumerate() {
            if j == me {
                continue;
            }
            let cur = c.0.load(Ordering::Acquire);
            let (n, e) = unpack(cur);
            if n < e && best.is_none_or(|(_, b)| key(cur) > key(b)) {
                best = Some((j, cur));
            }
        }
        let (j, cur) = best?;
        let (n, e) = unpack(cur);
        if e - n == 1 {
            if let Some(p) = chunks[j].take() {
                return Some(p);
            }
            continue;
        }
        let mid = n + (e - n) / 2;
        if chunks[j]
            .0
            .compare_exchange(cur, pack(n, mid), Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            chunks[me].set(mid + 1, e);
            return Some(mid);
        }
    }
}
