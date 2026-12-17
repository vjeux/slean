//! The slean type checker: Lean 4's kernel logic (inductive types including nested and
//! mutual ones, recursors, quotients, `Nat` and `String` literal extensions, proof
//! irrelevance, eta for functions and structures, unit-like types) on hash-consed
//! terms.
//!
//! The kernel is a port of Lean 4's `src/kernel` (v4.36.0, Apache 2.0) onto
//! [`slean_term`]: caches are keyed by 32-bit ids and structural equality is id
//! equality.
//!
//! [`check_export`] checks the declarations of an export in order; each declaration
//! sees only the constants declared before it.
//!
//! Memory safety (SAFETY.md, spec 003 FR2): a tier-1 crate with an `unsafe` budget
//! (`cargo xtask unsafe-report --check`). Its `unsafe` is reads of the evaluation-based
//! checker's value and environment arenas, and the zero-page allocation of the shared
//! table of the constants each term names; every block states its invariant in a
//! `SAFETY:` comment.

#![warn(missing_docs)]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod alloc;
pub mod builtins;
mod copy;
pub mod ctx;
mod decl;
pub mod env;
mod expr;
pub mod inductive;
mod level;
pub mod loader;
pub mod names;
pub mod nbe;
pub mod tc;

pub use ctx::{Kernel, ReduceCtx};
pub use env::Env;
pub use expr::{expr_eqv, instantiate_rev, lift_loose_bvars, lower_loose_bvars};
pub use level::{mk_level_imax_prime, mk_level_max_prime};
pub use loader::{EnvLoader, Loading, NoLoader};
pub use tc::{Caches, Checker, CheckerSeed, Failure, KernelError, R, Session};

use slean_term::decl::*;
use slean_term::*;

/// Why an export was not accepted.
#[derive(Clone, Debug)]
pub struct CheckError {
    /// The index of the failing declaration in the export.
    pub decl: usize,
    /// The name of a constant of that declaration.
    pub name: String,
    /// The kernel error.
    pub error: KernelError,
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.name, self.error.msg)
    }
}

pub(crate) fn decl_name(d: &ExportDecl) -> Option<NameId> {
    match d {
        ExportDecl::Constant(c) => Some(c.name()),
        ExportDecl::Inductive { types, .. } => types.first().map(|t| t.cval.name),
    }
}

/// The environment of an export: every constant, with the index of its declaration as
/// its order.
pub fn build_env(store: &Frozen, decls: &[ExportDecl]) -> Result<Env, CheckError> {
    let mut env = Env::new();
    for (k, d) in decls.iter().enumerate() {
        let mut add = |info: ConstantInfo| -> Result<(), CheckError> {
            let n = info.name();
            if !env.add(info, k as u32) {
                return Err(CheckError {
                    decl: k,
                    name: store.name_to_string(n),
                    error: KernelError {
                        failure: Failure::Reject,
                        msg: format!(
                            "constant has already been declared '{}'",
                            store.name_to_string(n)
                        ),
                        detail: None,
                    },
                });
            }
            Ok(())
        };
        match d {
            ExportDecl::Constant(c) => add(c.clone())?,
            ExportDecl::Inductive { types, ctors, recs } => {
                for t in types {
                    add(ConstantInfo::Induct(t.clone()))?;
                }
                for c in ctors {
                    add(ConstantInfo::Ctor(c.clone()))?;
                }
                for r in recs {
                    add(ConstantInfo::Rec(r.clone()))?;
                }
            }
        }
    }
    check_quot_names(store, &env)?;
    Ok(env)
}

/// In an export that holds the quotient package, `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`
/// are its constants of their kinds (spec 014 FR20): Lean's kernel declares the four together
/// (`add_quot`), each name free then, so a constant of one of these names declared as anything
/// else beside the package was declared before it (which then cannot be added) or after it
/// (declared twice). Without the package (a `prelude` file that never initializes it) the
/// names are free, as in Lean.
fn check_quot_names(store: &Frozen, env: &Env) -> Result<(), CheckError> {
    if !env.iter().any(|e| matches!(e.info, ConstantInfo::Quot(_))) {
        return Ok(());
    }
    let mut l = slean_term::Local::new(store);
    let names = names::Names::new(&mut l);
    for n in [names.quot, names.quot_mk, names.quot_lift, names.quot_ind] {
        let Some(e) = env.get(n) else {
            continue;
        };
        let want = builtins::quot_kind_of(&names, n);
        if !matches!(&e.info, ConstantInfo::Quot(q) if Some(q.kind) == want) {
            return Err(CheckError {
                decl: e.order as usize,
                name: store.name_to_string(n),
                error: KernelError {
                    failure: Failure::Reject,
                    msg: format!(
                        "'{}' is a name of the quotient package and is declared as something else",
                        store.name_to_string(n)
                    ),
                    detail: None,
                },
            });
        }
    }
    Ok(())
}

/// Local terms a worker keeps before starting a new session.
const SESSION_EXPRS: usize = 1 << 22;

/// Checks declaration `k` of an export with `tc`, whose environment holds the whole
/// export.
pub fn check_decl(tc: &mut Checker<'_>, decls: &[ExportDecl], k: usize) -> R<()> {
    decline_if_too_deep(&tc.st, &decls[k])?;
    tc.limit = k as u32;
    match &decls[k] {
        ExportDecl::Constant(c) => {
            let mut block = Vec::new();
            if let ConstantInfo::Defn(d) = c
                && d.safety != DefinitionSafety::Safe
            {
                for &n in &d.all {
                    if n == d.cval.name {
                        continue;
                    }
                    let Some(m) = tc.own_or_env(n) else {
                        continue;
                    };
                    // Lean adds a mutual block at once (`add_mutual`): definitions of the same
                    // safety and universe parameters, of that block (spec 014 FR20). Any other name
                    // of `all` is not of the block: the kernel does not read `all` (Lean's replay
                    // adds each definition alone), and Mathlib's `compile_inductive` gives its
                    // partial definitions their inductive types' `all`.
                    if let ConstantInfo::Defn(md) = &m
                        && md.safety == d.safety
                        && md.cval.level_params == d.cval.level_params
                        && md.all == d.all
                    {
                        block.push(m);
                    }
                }
            }
            tc.check_constant(c, &block)
        }
        ExportDecl::Inductive { types, ctors, recs } => {
            tc.check_inductive_block(types, ctors, recs)
        }
    }
}

/// What [`check_export_with`] checks and measures.
#[derive(Clone, Debug)]
pub struct CheckOptions {
    /// Kernel threads.
    pub threads: usize,
    /// Check only these declarations (indices into the export's declarations); all
    /// declarations are still in the environment.
    pub only: Option<Vec<usize>>,
    /// Report the time of this many slowest declarations.
    pub slowest: usize,
    /// Print the declarations in flight every this many seconds (evaluation-based checker).
    pub progress: Option<u64>,
    /// Check every declaration even after a rejection, and report every failure
    /// ([`CheckReport::errors`]; evaluation-based checker).
    pub keep_going: bool,
    /// Where the values of theorems left out of the store (`ExprId::NONE`) come from.
    pub theorem_values: Option<TheoremSource>,
    /// Lean 4.38's flags of the export's inductive types (spec 014 FR27): with them, the
    /// declarations are checked as Lean 4.38 checks them.
    pub renovation: Option<std::sync::Arc<env::Renovation>>,
    /// The values the evaluation-based checker's workers keep together before their sessions
    /// restart ([`nbe::session_values_within`], spec 014 FR17); `None`: its default budget. A
    /// check of many small declarations (an `.olean` closure's) is as fast with less.
    pub session_budget: Option<usize>,
}

/// Theorem values kept outside the store the declarations' terms are in (a slean-db database
/// keeps proofs apart, spec 018 FR8): a theorem whose value is `ExprId::NONE` gets it from
/// here, decoded into the overlay of the checker that needs it, which drops it with its
/// session, so a check holds only the proofs of the declarations in flight (spec 014 FR12).
pub trait TheoremValues: Send + Sync {
    /// The value of theorem `name`, decoded into `local`.
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String>;

    /// [`TheoremValues::value`] for a worker's session `session` (a number no other session of
    /// any worker has): a source MAY keep what it decoded into `local` for the session's later
    /// values, as the overlay's terms stay valid until the session ends (spec 014 FR26).
    fn value_in_session(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
        session: u64,
    ) -> Result<ExprId, String> {
        let _ = session;
        self.value(name, local)
    }

    /// Whether every value this source holds names only constants declared at or before its
    /// theorem (spec 014 FR26: a file read once shows it), so that a worker need not drop what it
    /// learnt before checking such a theorem after a later declaration ([`nbe`]'s workers
    /// otherwise do, not knowing what the value names before it is loaded).
    fn names_only_earlier(&self) -> bool {
        false
    }
}

/// A shared [`TheoremValues`].
#[derive(Clone)]
pub struct TheoremSource(pub std::sync::Arc<dyn TheoremValues>);

impl std::fmt::Debug for TheoremSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TheoremSource")
    }
}

impl Default for CheckOptions {
    fn default() -> Self {
        CheckOptions {
            threads: 1,
            only: None,
            slowest: 0,
            progress: None,
            keep_going: false,
            theorem_values: None,
            renovation: None,
            session_budget: None,
        }
    }
}

/// The outcome of [`check_export_with`].
#[derive(Debug)]
pub struct CheckReport {
    /// The verdict.
    pub result: Result<(), CheckError>,
    /// The slowest declarations, slowest first: (seconds, declaration index).
    pub slowest: Vec<(f64, usize)>,
    /// Every failure found, by declaration index (with [`CheckOptions::keep_going`], one
    /// per failing declaration; otherwise those found before the workers stopped).
    pub errors: Vec<CheckError>,
}

/// Checks every declaration of an export on `threads` kernel threads, each with a
/// large stack (see [`tc::STACK_SIZE`]).
pub fn check_export(
    store: &Frozen,
    decls: &[ExportDecl],
    threads: usize,
) -> Result<(), CheckError> {
    let opts = CheckOptions {
        threads,
        ..CheckOptions::default()
    };
    check_export_with(store, decls, &opts).result
}

/// Checks the declarations of an export selected by `opts`.
///
/// Workers take consecutive chunks of declarations from a shared counter, so each
/// worker checks its declarations in increasing order: a worker's caches only hold
/// facts about terms of earlier declarations, whose constants are all visible to later
/// ones. A rejection anywhere stops the others; the error reported is the rejection
/// of lowest index found (or a decline if nothing was rejected).
pub fn check_export_with(store: &Frozen, decls: &[ExportDecl], opts: &CheckOptions) -> CheckReport {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let mut env = match build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            return CheckReport {
                result: Err(e.clone()),
                slowest: Vec::new(),
                errors: vec![e],
            };
        }
    };
    env.set_renovation(opts.renovation.clone());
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
    const CHUNK: usize = 16;
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let errors: Mutex<Vec<CheckError>> = Mutex::new(Vec::new());
    let times: Mutex<Vec<(f64, usize)>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for i in 0..threads {
            let (env, next, stop, errors, times, todo) =
                (&env, &next, &stop, &errors, &times, &todo);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(tc::STACK_SIZE)
                .spawn_scoped(s, move || {
                    let mut tc = Checker::new(store, env);
                    tc.set_stack_room(tc::STACK_SIZE - tc::STACK_MARGIN);
                    let mut mine: Vec<(f64, usize)> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if start >= todo.len() || stop.load(Ordering::Relaxed) {
                            break;
                        }
                        for &k in &todo[start..(start + CHUNK).min(todo.len())] {
                            if tc.st.num_local_exprs() > SESSION_EXPRS {
                                // Giving back what a heavy declaration grew the overlay to.
                                tc.reset_declaration(SESSION_EXPRS);
                            }
                            let t = (opts.slowest > 0).then(std::time::Instant::now);
                            let r = check_decl(&mut tc, decls, k);
                            if let Some(t) = t {
                                mine.push((t.elapsed().as_secs_f64(), k));
                                if mine.len() >= 4 * opts.slowest + 64 {
                                    keep_slowest(&mut mine, opts.slowest);
                                }
                            }
                            if let Err(e) = r {
                                let name = decl_name(&decls[k])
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
                                // A worker's later declarations may depend on this one.
                                tc.reset_session();
                            }
                            if stop.load(Ordering::Relaxed) {
                                break;
                            }
                        }
                    }
                    keep_slowest(&mut mine, opts.slowest);
                    times.lock().unwrap_or_else(|p| p.into_inner()).extend(mine);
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
                            detail: None,
                        },
                    });
            }
        }
    });
    let errors = errors.into_inner().unwrap_or_else(|p| p.into_inner());
    let best = errors
        .iter()
        .filter(|e| e.error.failure == Failure::Reject)
        .min_by_key(|e| e.decl)
        .or_else(|| errors.iter().min_by_key(|e| e.decl));
    let mut slowest = times.into_inner().unwrap_or_else(|p| p.into_inner());
    keep_slowest(&mut slowest, opts.slowest);
    let result = match best {
        Some(e) => Err(e.clone()),
        None => Ok(()),
    };
    let mut errors = errors;
    errors.sort_by_key(|e| e.decl);
    CheckReport {
        result,
        slowest,
        errors,
    }
}

/// Whether `SLEAN_DEBUG=trace-delta` asks for a trace of lazy delta steps (diagnostics).
pub(crate) fn trace_delta() -> bool {
    static T: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *T.get_or_init(|| slean_config::debug("trace-delta"))
}

/// Keeps the `n` largest times, sorted slowest first.
pub(crate) fn keep_slowest(v: &mut Vec<(f64, usize)>, n: usize) {
    v.sort_by(|a, b| b.0.total_cmp(&a.0));
    v.truncate(n);
}

/// The index of the declaration (or inductive block member) named `name`.
pub fn find_decl(store: &Frozen, decls: &[ExportDecl], name: &str) -> Option<usize> {
    decls.iter().position(|d| match d {
        ExportDecl::Constant(c) => store.name_to_string(c.name()) == name,
        ExportDecl::Inductive { types, ctors, recs } => types
            .iter()
            .map(|t| t.cval.name)
            .chain(ctors.iter().map(|c| c.cval.name))
            .chain(recs.iter().map(|r| r.cval.name))
            .any(|n| store.name_to_string(n) == name),
    })
}

/// Declines a declaration with a term nested under 65,535 binders or more: the store keeps
/// loose bound variable ranges up to 65,534 and saturates beyond (`ExprNode`), so the
/// closedness of such a term cannot be read off its nodes (spec 014 FR6). Lean itself keeps
/// ranges below 2^20.
/// Why a declaration with a term nested too deep is declined.
pub(crate) const TOO_DEEP: &str = "a term of the declaration is nested under 65,535 binders or more, more than the store's loose bound variable ranges keep";

pub(crate) fn decline_if_too_deep<T: slean_term::Terms>(st: &T, d: &ExportDecl) -> R<()> {
    if nbe::decl_terms(d)
        .iter()
        .any(|&e| st.expr(e).loose_bvar_range() == u32::MAX)
    {
        return tc::decline(TOO_DEEP);
    }
    Ok(())
}
