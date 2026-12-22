//! slean-kernel on `addDecl` and the kernel queries (spec 014 FR15, FR29): the slean-term kernel that
//! decides definitional equality by evaluation checks a declaration the elaborator adds, and its
//! port of Lean's type checker decides what that one declines or does not handle: an inductive block's
//! generated terms, the quotient package, Lean's exception for a rejection (spec 014 FR31),
//! `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check`, and on a Lean version whose
//! kernel rules differ from the evaluation-based kernel's (v4.37) every declaration
//! ([`add_checked`]). An accepted declaration is added without checking. With
//! `SLEAN_LOG=fast-kernel-all[=<file>]`, every declaration decided gets a line ([`add_checked`]),
//! and the census ([`census`]) what could not be decided as Lean does.
//!
//! The declaration's own terms are decoded from the live objects into its checker's overlay
//! ([`decode_own`], through slean-kernel's `Worker::check_decoded` and
//! `Worker::add_inductive_decoded`), and go with the check; the constants slean-kernel builds
//! terms with ([`BUILTINS`]) into a slean-term store. Every other constant a
//! check needs is decoded when the check first needs it ([`Loader`], slean-kernel's `EnvLoader`,
//! for the evaluation-based checker and for its block checker, which checks inductive blocks): its
//! type, value and rules into the checker's overlay, the constants they name left for their own
//! first use. A constant loaded is then decoded into the store for the checks after it:
//! an imported one for good, one of this file's for the checks whose environment holds the same
//! object. Definitions', theorems' and opaque constants' values are left out of what is loaded and
//! kept: the kernel asks for one when a check unfolds the constant ([`Loader`]'s
//! `EnvLoader::value`), decoded into the checker's overlay for that check.
//!
//! The stores are shared by the threads that check one session's declarations ([`KNOWNS`]): a
//! check takes one and gives it back after, so that there are as many as checks run at once, not
//! one per thread that ever checked.

use crate::environment::Environment;
use crate::exception::R;
use lean_obj::{LString, Obj, Value as _};
use lean_types::List;
use lean_types::init::prelude::{Name, NameView as LNameView};
use lean_types::lean::declaration::{
    ConstantInfo as LInfo, ConstantInfoView as LInfoView, ConstantVal as LConstantVal,
    Declaration as LDecl, DeclarationView as LDeclView, DefinitionSafety as LSafety,
    DefinitionVal as LDefn, QuotKind as LQuotKind, ReducibilityHints as LHints,
    ReducibilityHintsView as LHintsView,
};
use lean_types::lean::expr::{BinderInfo as LBinderInfo, Expr, ExprView as LExprView, LiteralView};
use lean_types::lean::level::{Level, LevelView as LLevelView};
use lean_types::prelude::*;

/// A Lean object the stores' threads share: multi-threaded or persistent (lean-obj's `Shared`).
type SharedObj = lean_obj::Shared<Obj>;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_base::sync::{Mutex, OnceLock};
use slean_term::decl::{self as td, ConstantInfo, ExportDecl};
use slean_term::{
    BinderInfo as TBinderInfo, ExprId, ExprView, FVarId, KVMap, LevelId, LevelView, MDataId,
    NameId, NameView, Store, TermsMut,
};
use slean_term::{Frozen, Terms};
use std::time::Instant;

/// The fast kernel's verdict on a declaration.
#[derive(Clone, Debug)]
pub(crate) enum Verdict {
    Accept,
    /// Rejected by the kernel's check, with its message.
    Reject(String),
    /// Rejected by the bridge's own checks of the declaration before the kernel's (its names, a
    /// mutual block's own checks).
    Refused(Refusal),
    /// A resource limit or a value left out: no verdict.
    Decline(String),
    /// A declaration the bridge does not hand to the fast kernel.
    Unsupported(&'static str),
}

/// What the bridge's own checks refuse a declaration for: Lean's kernel's exception, of its kind
/// (spec 014 FR31: code that matches on it takes the case it takes on Lean's).
#[derive(Clone, Debug)]
pub(crate) enum Refusal {
    /// `already_declared_exception`: the environment has a constant of this name.
    AlreadyDeclared(Name),
    /// `unknown_constant_exception`: a term names a constant the environment lacks.
    UnknownConstant(Name),
    /// `kernel_exception`, with its message.
    Other(String),
}

impl Refusal {
    /// The exception, over the environment `env`.
    fn exception(&self, env: &Environment) -> Box<crate::exception::KernelError> {
        use crate::exception as ex;
        match self {
            Refusal::AlreadyDeclared(n) => ex::already_declared(env, n.obj()),
            Refusal::UnknownConstant(n) => ex::unknown_constant(env, n.obj()),
            Refusal::Other(m) => ex::other(env, m),
        }
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let name = crate::name::name_to_string;
        match self {
            Refusal::AlreadyDeclared(n) => {
                write!(f, "constant has already been declared '{}'", name(n))
            }
            Refusal::UnknownConstant(n) => write!(f, "unknown constant '{}'", name(n)),
            Refusal::Other(m) => f.write_str(m),
        }
    }
}

impl Verdict {
    fn label(&self) -> String {
        match self {
            Verdict::Accept => "accept".into(),
            Verdict::Reject(m) => format!("reject ({})", one_line(m)),
            Verdict::Refused(r) => format!("refuse ({})", one_line(&r.to_string())),
            Verdict::Decline(m) => format!("decline ({})", one_line(m)),
            Verdict::Unsupported(w) => format!("unsupported ({w})"),
        }
    }
}

fn one_line(s: &str) -> String {
    let s: String = s.chars().map(|c| if c == '\n' { ' ' } else { c }).collect();
    if s.len() > 200 {
        let mut end = 200;
        while !s.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}…", &s[..end])
    } else {
        s
    }
}

/// A disagreement's line (and, with `SLEAN_LOG=fast-kernel-all`, every declaration's): to
/// `SLEAN_LOG`'s `fast-kernel` area, on standard error when it is off (a disagreement is never
/// silent).
fn log_line(line: &str) {
    match slean_base::log("fast-kernel") {
        Some(t) => t.write(&format!("{line}\n")),
        None => eprintln!("{line}"),
    }
}

/// Where `SLEAN_LOG=fast-kernel-all[=<file>]` sends a line for every declaration slean-kernel
/// decides and the census.
fn log_all() -> Option<&'static slean_base::LogTarget> {
    static A: OnceLock<Option<slean_base::LogTarget>> = OnceLock::new();
    A.get_or_init(|| slean_base::log("fast-kernel-all"))
        .as_ref()
}

/// spec 014 FR15: with `SLEAN_LOG=fast-kernel-all[=<file>]`, a line for each declaration or query
/// slean-kernel could not decide as Lean does (`slean-kernel census: <what> <why>`, `what` a
/// declaration or an entry point: `Kernel.whnf`, `mkCasesOn`), the census none of Lean's tests or
/// library adds to but `mkCasesOn`'s entries.
pub(crate) fn census(line: impl FnOnce() -> (String, String)) {
    if let Some(t) = log_all() {
        let (what, why) = line();
        t.write(&format!("slean-kernel census: {what} {why}\n"));
    }
}

/// The kind of a declaration (`declaration_kind`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DeclKind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Quot,
    MutualDefinition,
    Inductive,
}

fn decl_kind(d: &LDecl) -> DeclKind {
    match d.view() {
        LDeclView::AxiomDecl { .. } => DeclKind::Axiom,
        LDeclView::DefnDecl { .. } => DeclKind::Definition,
        LDeclView::ThmDecl { .. } => DeclKind::Theorem,
        LDeclView::OpaqueDecl { .. } => DeclKind::Opaque,
        LDeclView::QuotDecl => DeclKind::Quot,
        LDeclView::MutualDefnDecl { .. } => DeclKind::MutualDefinition,
        _ => DeclKind::Inductive,
    }
}

/// The `ConstantVal` of an axiom, definition, theorem or opaque declaration.
fn decl_cval(d: &LDecl) -> Option<&LConstantVal> {
    match d.view() {
        LDeclView::AxiomDecl { val } => Some(val.to_constant_val()),
        LDeclView::DefnDecl { val } => Some(val.to_constant_val()),
        LDeclView::ThmDecl { val } => Some(val.to_constant_val()),
        LDeclView::OpaqueDecl { val } => Some(val.to_constant_val()),
        _ => None,
    }
}

/// `Name.anonymous`?
fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), LNameView::Anonymous)
}

/// A name's prefix (the anonymous name's own).
fn prefix(n: &Name) -> &Name {
    match n.view() {
        LNameView::Str { pre, .. } | LNameView::Num { pre, .. } => pre,
        _ => n,
    }
}

/// The name of a free variable, metavariable or level metavariable (one-field structures over
/// a name, which Lean represents as the name itself).
fn id_name<T: lean_obj::Value>(id: &T) -> &Name {
    lean_obj::retype_ref(id)
}

/// The name of a declaration's first constant, for messages.
pub(crate) fn decl_label(d: &LDecl) -> String {
    let n = match d.view() {
        LDeclView::QuotDecl => return "Quot".into(),
        LDeclView::MutualDefnDecl { defns } => match defns.iter().next() {
            Some(v) => v.to_constant_val().name(),
            None => return "(empty mutual block)".into(),
        },
        LDeclView::InductDecl { types, .. } => match types.iter().next() {
            Some(t) => t.name(),
            None => return "(empty inductive block)".into(),
        },
        _ => decl_cval(d).expect("a declaration of one constant").name(),
    };
    crate::name::name_to_string(n)
}

/// [`check_with_policy`], a panic of the fast kernel (a bug in it) logged and taken as no verdict,
/// so that it never takes the elaborator down.
fn check_caught<P: cache_access::CachePolicy>(env: &Environment, d: &LDecl) -> Verdict {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check_with_policy::<P>(env, d)
    })) {
        Ok(v) => v,
        Err(p) => {
            let msg = p
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| p.downcast_ref::<&str>().copied())
                .unwrap_or("a panic");
            log_line(&format!(
                "slean-kernel panic: {}: {}",
                decl_label(d),
                one_line(msg)
            ));
            Verdict::Decline(format!("panic: {}", one_line(msg)))
        }
    }
}

/// `env.add(d, true)`, slean-kernel deciding (spec 014 FR15): `speculated` is the addition a valid
/// speculative check stands in for (spec 014 FR41).
///
/// slean-kernel decides every declaration, in a batch elaboration (`lean` on one file, spec 010
/// FR17) as in a long-lived process (the language server's file workers, `--run`, the REPL,
/// Lake): its evaluation-based kernel, with the target version's kernel rules (spec 036 FR3), and
/// its port of Lean's type checker for an inductive block's generated terms and the quotient
/// package. A declaration's own terms go with its check, loaded constants come without their
/// values, and the stores are pooled across threads and bounded ([`with_known_for`]).
pub(crate) fn add_checked(
    env: &Environment,
    d: &LDecl,
    speculated: impl FnOnce() -> Option<Environment>,
) -> R<Environment> {
    let Some(log) = log_all() else {
        return decide(env, d, speculated);
    };
    // With `SLEAN_LOG=fast-kernel-all`, a line for the declaration: the verdict, the times and
    // what the evaluation-based kernel loaded (zero when it did not check it).
    PHASES.with(|p| p.set([0.0; 3]));
    DECODE_PHASES.with(|p| p.set([0.0; 3]));
    for c in [&LOADED, &VALUES, &HELD, &STORE, &KEPT] {
        c.with(|n| n.set(0));
    }
    let t = Instant::now();
    let r = decide(env, d, speculated);
    let verdict = match &r {
        Ok(_) => "accept",
        Err(e) => match **e {
            crate::exception::KernelError::DeterministicTimeout
            | crate::exception::KernelError::DeepRecursion
            | crate::exception::KernelError::ExcessiveMemory
            | crate::exception::KernelError::Interrupted => "stop",
            _ => "reject",
        },
    };
    log.write(&format!(
        "slean-kernel: {} fast={verdict} fast_ms={:.3} decode_ms={:.3} setup_ms={:.3} check_ms={:.3} thaw_ms={:.3} dec_ms={:.3} freeze_ms={:.3} loaded={} values={} held={} store={} kept={}\n",
        decl_label(d),
        t.elapsed().as_secs_f64() * 1e3,
        PHASES.with(|p| p.get()[0]),
        PHASES.with(|p| p.get()[1]),
        PHASES.with(|p| p.get()[2]),
        DECODE_PHASES.with(|p| p.get()[0]),
        DECODE_PHASES.with(|p| p.get()[1]),
        DECODE_PHASES.with(|p| p.get()[2]),
        LOADED.with(|n| n.get()),
        VALUES.with(|n| n.get()),
        HELD.with(|n| n.get()),
        STORE.with(|n| n.get()),
        KEPT.with(|n| n.get()),
    ));
    r
}

/// [`add_checked`]'s verdict; under `SLEAN_DEBUG=recheck`, checked again (spec 014 FR81).
fn decide(
    env: &Environment,
    d: &LDecl,
    speculated: impl FnOnce() -> Option<Environment>,
) -> R<Environment> {
    let (r, how) = decide_cached(env, d, speculated);
    if recheck() {
        recheck_decl(env, d, how);
    }
    r
}

/// How [`decide_cached`] decided a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decided {
    /// A valid speculative check stood in for it (spec 014 FR41).
    Speculated,
    Accepted,
    Rejected,
    /// A limit or a cancellation stopped it, or the kernel declined it: no verdict.
    Undecided,
}

/// `SLEAN_DEBUG=recheck` (spec 014 FR81).
fn recheck() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("recheck"))
}

/// [`decide`]'s verdict, on the caches and the speculation.
fn decide_cached(
    env: &Environment,
    d: &LDecl,
    speculated: impl FnOnce() -> Option<Environment>,
) -> (R<Environment>, Decided) {
    let kind = decl_kind(d);
    // Lean's kernel counts heartbeats from where this thread's are: past the scope's limit already
    // (`addDecl` adding a declaration whose check timed out as an axiom, on the same thread), its
    // first step stops with a deterministic timeout (spec 014 FR31).
    if heartbeats_spent() {
        return (
            Err(Box::new(
                crate::exception::KernelError::DeterministicTimeout,
            )),
            Decided::Undecided,
        );
    }
    // Under `diagnostics`, the check counts the definitions it unfolds (spec 014 FR15; their
    // counts are the evaluation-based kernel's, spec 001 DEC-6).
    let diag = env.get_diag().is_enabled();
    // A cancelled check stops as Lean's kernel stops one (spec 014 FR15).
    if crate::interrupt::cancel_requested() {
        return (
            Err(Box::new(crate::exception::KernelError::Interrupted)),
            Decided::Undecided,
        );
    }
    // slean-kernel's own speculative check, valid for this environment (which counted nothing).
    if !diag && let Some(e) = speculated() {
        return (Ok(e), Decided::Speculated);
    }
    if matches!(kind, DeclKind::Inductive | DeclKind::Quot) {
        return match nbe_inductive_caught(env, d, diag) {
            IndOutcome::Added(e) => (Ok(e), Decided::Accepted),
            IndOutcome::Stopped(ex) => (Err(ex), Decided::Undecided),
            IndOutcome::Rejected(ex) => (Err(ex), Decided::Rejected),
            IndOutcome::Declined(why) => (declined(env, d, &why), Decided::Undecided),
        };
    }
    let (mut v, mut counts) = counted_check(env, d, diag);
    // spec 014 FR31: out of this thread's stack, the check runs again on a thread with a large one.
    if matches!(&v, Verdict::Decline(why) if why == slean_kernel::nbe::OUT_OF_STACK) {
        (v, counts) = counted_check_on_big_stack(env, d, diag);
    }
    match v {
        Verdict::Accept => (
            match counts {
                Some(counts) => {
                    let diag = with_unfolds(env, &counts);
                    env.add_unchecked(d).map(|e| e.set_diag(&diag))
                }
                None => env.add_unchecked(d),
            },
            Decided::Accepted,
        ),
        // spec 014 FR31: the fast kernel's rejection is the verdict, reported from its check.
        Verdict::Reject(m) => (
            Err(rejection(
                env,
                d,
                &m,
                REJECTION.with(|r| r.borrow_mut().take()),
            )),
            Decided::Rejected,
        ),
        Verdict::Refused(r) => (Err(r.exception(env)), Decided::Rejected),
        // Lean's kernel's limits, where the evaluation-based kernel reaches its own (spec 001
        // DEC-6); otherwise out of its reach, which no declaration of Lean's tests or library
        // meets (spec 014 FR15): no second checker takes it.
        Verdict::Decline(why) => match limit_exception(&why) {
            Some(ex) => (Err(ex), Decided::Undecided),
            None => (
                declined(env, d, &Verdict::Decline(why).label()),
                Decided::Undecided,
            ),
        },
        other => (declined(env, d, &other.label()), Decided::Undecided),
    }
}

/// What a fresh check said of a declaration ([`fresh_check`]).
#[derive(Debug, PartialEq, Eq)]
enum Fresh {
    Accept,
    Reject,
    /// No verdict: a limit, a decline or a panic (its reason).
    Undecided(String),
}

/// spec 014 FR81: under `SLEAN_DEBUG=recheck`, the declaration `d`, decided `how` by the caches,
/// the stores and the speculation, is checked again on a store, buffers and session of its own
/// ([`fresh_check`]): the two verdicts differing, the process panics, naming the declaration and
/// both verdicts. A check that decided nothing is not checked again, and a
/// fresh check that decides nothing (a limit it reaches uncached) is logged.
fn recheck_decl(env: &Environment, d: &LDecl, how: Decided) {
    if how == Decided::Undecided {
        return;
    }
    let fresh = fresh_check(env, d);
    if let Err(msg) = recheck_agrees(how, &fresh) {
        let msg = format!("slean recheck (spec 014 FR81): '{}': {msg}", decl_label(d));
        log_line(&msg);
        panic!("{msg}");
    }
    if let Fresh::Undecided(why) = &fresh {
        log_line(&format!(
            "slean recheck: '{}': the fresh check decided nothing ({})",
            decl_label(d),
            one_line(why)
        ));
    }
}

/// Whether a check that decided `how` agrees with a fresh check's `fresh`, or why not.
fn recheck_agrees(how: Decided, fresh: &Fresh) -> Result<(), String> {
    match (how, fresh) {
        (_, Fresh::Undecided(_)) | (Decided::Undecided, _) => Ok(()),
        (Decided::Accepted | Decided::Speculated, Fresh::Accept)
        | (Decided::Rejected, Fresh::Reject) => Ok(()),
        (how, fresh) => Err(format!(
            "{} by the cached check, but a fresh check {}",
            match how {
                Decided::Speculated => "accepted (speculatively)",
                Decided::Accepted => "accepted",
                _ => "rejected",
            },
            match fresh {
                Fresh::Accept => "accepts it",
                _ => "rejects it",
            }
        )),
    }
}

/// `d` checked in `env` on a store, buffers and session of its own, with no
/// speculation ([`cache_access::FreshCache`]); a rejection checked again with every theorem's
/// value, as [`check_with_policy`] does. This thread's heartbeats and the check's thread-local
/// answers are left as they were.
fn fresh_check(env: &Environment, d: &LDecl) -> Fresh {
    let ticks = crate::interrupt::ticks();
    crate::interrupt::set_ticks(0);
    let rejection = REJECTION.with(|r| r.borrow_mut().take());
    let unfolds = UNFOLDS.with(|u| u.borrow_mut().take());
    let unsupported = UNSUPPORTED.with(|c| c.get());
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| fresh_check_in(env, d)));
    UNSUPPORTED.with(|c| c.set(unsupported));
    UNFOLDS.with(|u| *u.borrow_mut() = unfolds);
    REJECTION.with(|r| *r.borrow_mut() = rejection);
    crate::interrupt::set_ticks(ticks);
    r.unwrap_or_else(|p| {
        let msg = p
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| p.downcast_ref::<&str>().copied())
            .unwrap_or("a panic");
        Fresh::Undecided(format!("a panic: {}", one_line(msg)))
    })
}

fn fresh_check_in(env: &Environment, d: &LDecl) -> Fresh {
    let kind = decl_kind(d);
    if matches!(kind, DeclKind::Inductive | DeclKind::Quot) {
        if kind == DeclKind::Quot && env.is_quot_initialized() {
            return Fresh::Accept;
        }
        let mut known = Known::new(false);
        return match nbe_inductive_in::<cache_access::FreshCache>(&mut known, env, d, false) {
            IndOutcome::Added(_) => Fresh::Accept,
            IndOutcome::Rejected(_) => Fresh::Reject,
            IndOutcome::Stopped(_) => Fresh::Undecided("stopped".into()),
            IndOutcome::Declined(why) => Fresh::Undecided(why),
        };
    }
    let mut known = Known::new(false);
    let v = match check_with::<cache_access::FreshCache>(&mut known, env, d, kind) {
        Verdict::Reject(_) => {
            let mut known = Known::new(true);
            check_with::<cache_access::FreshCache>(&mut known, env, d, kind)
        }
        v => v,
    };
    match v {
        Verdict::Accept => Fresh::Accept,
        Verdict::Reject(_) | Verdict::Refused(_) => Fresh::Reject,
        other => Fresh::Undecided(other.label()),
    }
}

/// slean-kernel's check of `d` in `env` and, under `diagnostics` (`diag`), the definitions it
/// unfolded (spec 014 FR15).
fn counted_check(env: &Environment, d: &LDecl, diag: bool) -> (Verdict, Option<Vec<(Name, u64)>>) {
    UNFOLDS.with(|u| *u.borrow_mut() = diag.then(Vec::new));
    let v = check_caught::<cache_access::VerifiedCache>(env, d);
    let counts = UNFOLDS.with(|u| u.borrow_mut().take());
    (v, counts)
}

/// The stack of the thread a check runs on again when its own thread's stack is too small for it
/// (spec 014 FR31): Lean's tests/elab_bench/simp_congr checks a large inductive's auxiliary
/// definitions on a thread with less than the evaluation-based kernel's margin left.
const BIG_STACK: usize = 1 << 30;

/// [`counted_check`] on a thread of its own with a [`BIG_STACK`] stack, in this thread's kernel
/// scope, whose tick count it leaves where the check ends.
fn counted_check_on_big_stack(
    env: &Environment,
    d: &LDecl,
    diag: bool,
) -> (Verdict, Option<Vec<(Name, u64)>>) {
    let (shared_env, shared_d) = (
        SharedObj::new(env.obj().clone()),
        SharedObj::new(d.obj().clone()),
    );
    let scope = crate::interrupt::Scope::current();
    let run = || {
        let _scopes = scope.enter();
        let env = Environment::from_obj(shared_env.get().clone());
        let (v, counts) = counted_check(&env, LDecl::cast_ref(shared_d.get()), diag);
        let counts: Option<Vec<(SharedObj, u64)>> = counts.map(|c| {
            c.into_iter()
                .map(|(n, k)| (SharedObj::new(n.into_obj()), k))
                .collect()
        });
        (v, counts, crate::interrupt::ticks())
    };
    let joined = std::thread::scope(|s| {
        std::thread::Builder::new()
            .name("slean-kernel-deep".into())
            .stack_size(BIG_STACK)
            .spawn_scoped(s, run)
            .map(|h| h.join())
    });
    match joined {
        Ok(Ok((v, counts, ticks))) => {
            crate::interrupt::set_ticks(ticks);
            let counts = counts.map(|c| {
                c.into_iter()
                    .map(|(n, k)| (Name::from_obj(n.into_inner()), k))
                    .collect()
            });
            (v, counts)
        }
        // No such thread, or its check panicked (which `check_caught` catches): out of stack.
        _ => (
            Verdict::Decline(slean_kernel::nbe::OUT_OF_STACK.into()),
            None,
        ),
    }
}

/// Whether this thread's heartbeats are at the current scope's limit or past it: a check of Lean's
/// kernel would stop at its first step.
fn heartbeats_spent() -> bool {
    crate::interrupt::heartbeat_budget().is_some_and(|max| crate::interrupt::ticks() >= max)
}

/// Unfolding counts by constant of `st`, with Lean's names, in the order of the names.
fn named_counts(st: &impl Terms, counts: &[(NameId, u64)]) -> Vec<(Name, u64)> {
    let mut counts = counts.to_vec();
    counts.sort_unstable();
    let mut enc = Enc::new(st);
    counts.into_iter().map(|(n, k)| (enc.name(n), k)).collect()
}

/// The diagnostics of `env` with `counts`, the unfoldings of a check, recorded.
fn with_unfolds(env: &Environment, counts: &[(Name, u64)]) -> crate::environment::Diagnostics {
    let mut diag = env.get_diag();
    for (n, k) in counts {
        for _ in 0..*k {
            diag.record_unfold(n);
        }
    }
    diag
}

/// spec 014 FR31: the fast kernel's rejection of `d`, with message `m`, as Lean's kernel exception:
/// `lean`, the exception the check gave with its kind and terms (which already carries any
/// `sorryAx` term that actually appeared in the rejected mismatch, so `Lean/Log.lean` suppresses
/// genuine sorry cascades without swallowing unrelated rejections such as unsafe-declaration uses),
/// else `other` with the message.
fn rejection(
    env: &Environment,
    _d: &LDecl,
    m: &str,
    lean: Option<Box<crate::exception::KernelError>>,
) -> Box<crate::exception::KernelError> {
    lean.unwrap_or_else(|| crate::exception::other(env, m))
}

/// The name `parts` (`name{"A", "B"}`).
fn mk_name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// slean-kernel could not decide `d` (`why`): an error, which no declaration of Lean's tests or
/// library meets (the census, spec 014 FR15), marked `slean: unsupported:` (spec 040 FR3: the
/// oracle declines an item that meets one, a difference DIFFERENCES.md records).
fn declined(env: &Environment, d: &LDecl, why: &str) -> R<Environment> {
    census(|| (decl_label(d), format!("declined: {why}")));
    Err(crate::exception::other(
        env,
        &format!(
            "slean: unsupported: slean-kernel cannot check '{}' ({why})",
            decl_label(d)
        ),
    ))
}

/// An inductive block or the quotient package, checked by slean-kernel and its generated constants
/// added (with `unfolds`, the definitions its checks unfold counted).
fn inductive(env: &Environment, d: &LDecl, unfolds: bool) -> R<Environment> {
    match nbe_inductive_caught(env, d, unfolds) {
        IndOutcome::Added(e) => Ok(e),
        IndOutcome::Stopped(ex) => Err(ex),
        IndOutcome::Rejected(ex) => Err(ex),
        IndOutcome::Declined(why) => declined(env, d, &why),
    }
}

// ---------------------------------------------------------------------------------------
// Decoding live objects into a slean-term store.

/// The number with these little-endian 64-bit limbs, in time linear in their count: through
/// decimal text (as the bridge did), a numeral of 33 M bits (Mathlib's `norm_num` on
/// `2 ^ 2 ^ 25 % (2 ^ 25 - 1)`) took most of an hour to decode, a check the reference made in
/// seconds.
fn big_of_limbs(limbs: &[u64]) -> num_bigint::BigUint {
    let mut digits = Vec::with_capacity(2 * limbs.len());
    for &l in limbs {
        digits.push(l as u32);
        digits.push((l >> 32) as u32);
    }
    num_bigint::BigUint::new(digits)
}

/// A small natural number as a `u32`; `None` past it.
fn nat_u32(o: &lean_obj::Nat) -> Option<u32> {
    o.as_obj().unbox().and_then(|v| u32::try_from(v).ok())
}

/// The metadata objects of the store's and the loaded constants' terms (spec 014 FR15, FR29,
/// FR31): each object gets a slot, one for all of equal content, and its terms a marker map
/// `[(anonymous, slot)]` the kernel reads through like any other, which [`Enc`] gives back as the
/// object. A check's own terms, decoded for a term they give back, have markers of their own
/// ([`LOCAL_KV`]).
#[derive(Default)]
struct KvTable {
    objs: Vec<SharedObj>,
    /// The slots of the objects of each content hash ([`kvmap_hash`]).
    by_content: FxHashMap<u64, Vec<u64>>,
    /// The slots by address, of the objects whose address no other object can take while this is
    /// asked: those `objs` holds, and persistent ones.
    slots: FxHashMap<usize, u64>,
}

/// A hash of the Lean `KVMap` object `kv`'s content: the same for the maps [`kvmap_eq`] finds equal.
fn kvmap_hash(kv: &Obj) -> u64 {
    use lean_types::containers::ProdApi as _;
    use lean_types::lean::data::kv_map::{DataValueView, KVMap as LKVMap, KVMapApi as _};
    use std::hash::Hasher as _;
    let mut h = rustc_hash::FxHasher::default();
    if kv.is_scalar() {
        return h.finish();
    }
    for entry in LKVMap::cast_ref(kv).entries().iter() {
        h.write_u64(entry.fst().hash());
        match entry.snd().view() {
            DataValueView::OfString { v } => h.write(v.as_str().as_bytes()),
            DataValueView::OfBool { v } => h.write_u8(u8::from(v)),
            DataValueView::OfName { v } => h.write_u64(v.hash()),
            // (a value left out makes two maps' hashes one, for `kvmap_eq` to tell apart)
            DataValueView::OfNat { v } => {
                if let Some(n) = v.to_u64() {
                    h.write_u64(n);
                }
            }
            DataValueView::OfInt { .. } | DataValueView::OfSyntax { .. } => {}
        }
    }
    h.finish()
}

/// Structural equality of two Lean `KVMap` objects (`Lean.KVMap.entries` by `Name` + `DataValue`,
/// matching Lean's C++ `mdata_data(a) == mdata_data(b)` in `expr_eq_fn`).
fn kvmap_eq(a: &Obj, b: &Obj) -> bool {
    use lean_types::containers::ProdApi as _;
    use lean_types::derive::BEq as _;
    use lean_types::lean::data::kv_map::{DataValue, KVMap as LKVMap, KVMapApi as _};
    if a.ptr_eq(b) {
        return true;
    }
    if a.is_scalar() || b.is_scalar() {
        return false;
    }
    let mut ea = LKVMap::cast_ref(a).entries().iter();
    let mut eb = LKVMap::cast_ref(b).entries().iter();
    loop {
        match (ea.next(), eb.next()) {
            (None, None) => return true,
            (Some(pa), Some(pb)) => {
                if pa.fst() != pb.fst() || !DataValue::beq(pa.snd(), pb.snd()) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

impl KvTable {
    /// The canonical slot of the metadata object `kv`, deduplicated by `KVMap` content so
    /// structurally equal `KVMap`s share one `MDataId` while distinct payloads (`@&` vs `no_index`,
    /// etc.) remain distinct in `expr_eqv` (spec 014 FR15). An object this does not hold is found
    /// by its content each time, never recorded by its address: once freed, another map could be
    /// there, and got its slot.
    fn slot(&mut self, kv: &Obj) -> u64 {
        if let Some(&slot) = self.slots.get(&kv.addr()) {
            return slot;
        }
        let same = self.by_content.entry(kvmap_hash(kv)).or_default();
        let known = same
            .iter()
            .copied()
            .find(|&slot| kvmap_eq(self.objs[slot as usize].get(), kv));
        let slot = known.unwrap_or_else(|| {
            let slot = self.objs.len() as u64;
            self.objs.push(lean_obj::Shared::new(kv.clone()));
            same.push(slot);
            slot
        });
        if known.is_none() || kv.rc() == 0 {
            self.slots.insert(kv.addr(), slot);
        }
        slot
    }

    /// The metadata object stored at `slot`, if any.
    fn get(&self, slot: u64) -> Option<Obj> {
        if slot & LOCAL_KV != 0 {
            return None;
        }
        self.objs.get(slot as usize).map(|o| o.get().clone())
    }
}

/// Shared handle to a store's [`KvTable`] so Meta queries (`with_meta_checker` /
/// `with_persistent_meta_checker`) can resolve loaded-constant metadata markers without
/// holding a mutable borrow on [`Known`].
type SharedKvTable = std::sync::Arc<slean_base::sync::Mutex<KvTable>>;

/// The bit of the markers of a check's own metadata objects ([`Dec::mdatas`]): the others are
/// [`KvTable`]'s.
const LOCAL_KV: u64 = 1 << 63;

/// The marker map of metadata slot `slot`.
fn kv_marker(slot: u64) -> KVMap {
    KVMap(vec![(
        NameId::ANONYMOUS,
        slean_term::DataValue::Nat(slean_term::NatValue::Small(slot)),
    )])
}

/// What decoding remembers from one declaration to the next: the ids of the objects decoded
/// (by address), with the objects kept alive while they are in the tables.
#[derive(Default)]
struct Memo {
    names: FxHashMap<usize, NameId>,
    levels: FxHashMap<usize, LevelId>,
    exprs: FxHashMap<usize, ExprId>,
    fvars: FxHashMap<NameId, u32>,
    mdata: Option<MDataId>,
    /// Every object the tables key by address (a freed object's address is reused by the next
    /// allocation: a name made for a lookup and dropped gave its id to another name), marked
    /// multi-threaded: the stores are shared by the threads that check ([`KNOWNS`]).
    keep: Vec<SharedObj>,
    /// How many objects [`Memo::collect`] left in `keep`.
    collected: usize,
}

impl Memo {
    /// Keeps `o` alive while the tables key it by address; a persistent object (an imported
    /// module's, reference count 0) is never freed and needs no reference.
    fn retain(&mut self, o: &Obj) {
        if o.rc() != 0 {
            self.keep.push(lean_obj::Shared::new(o.clone()));
        }
    }

    /// [`Memo::collect`] once `keep` holds twice what the last one left (and at least
    /// [`COLLECT_MIN`] objects): each pass looks at every kept object, once for as many kept since.
    fn collect_grown(&mut self) {
        if self.keep.len() >= 2 * self.collected.max(COLLECT_MIN) {
            self.collect();
        }
    }

    /// Forgets the objects only the memo holds and releases them (spec 014 FR15): a long-lived
    /// process (the language server's file workers) decodes each version of its files anew, its
    /// constants new objects of terms the store holds already, and the memo kept every version's
    /// objects, by address, for the store's life. Newest first: decoding keeps a term after the
    /// parts it holds, so once a term is released, the parts that only it and the memo held are
    /// the memo's alone when the pass reaches them.
    fn collect(&mut self) {
        for i in (0..self.keep.len()).rev() {
            let o = self.keep[i].get();
            if !o.is_likely_unshared() {
                continue;
            }
            let addr = o.addr();
            self.names.remove(&addr);
            self.levels.remove(&addr);
            self.exprs.remove(&addr);
            // released now, so that its parts are only the memo's when the pass reaches them; a
            // scalar stands in until the pass ends (a kept object is never one)
            drop(std::mem::replace(
                &mut self.keep[i],
                lean_obj::Shared::new(Obj::boxed(0)),
            ));
        }
        self.keep.retain(|o| !o.get().is_scalar());
        self.collected = self.keep.len();
    }

    /// An empty memo for a scratch decode ([`Dec::scratch`]: a constant's load, a value, the
    /// declaration's own terms), with the room the thread's last one grew ([`SCRATCH_MEMO`]): each
    /// such decode has a memo of its own, its entries gone with it, and a new table regrown entry
    /// by entry for each constant cost more than the decode's own inserts.
    fn scratch() -> Memo {
        SCRATCH_MEMO.with(|m| std::mem::take(&mut *m.borrow_mut()))
    }

    /// Gives a scratch decode's memo back to [`SCRATCH_MEMO`], emptied; one grown past
    /// [`SCRATCH_ROOM`] entries is dropped instead (a large constant's room is not kept).
    fn give_back(mut self) {
        let room = self
            .names
            .capacity()
            .max(self.levels.capacity())
            .max(self.exprs.capacity());
        if room > SCRATCH_ROOM {
            return;
        }
        self.names.clear();
        self.levels.clear();
        self.exprs.clear();
        self.fvars.clear();
        self.mdata = None;
        self.keep.clear();
        SCRATCH_MEMO.with(|m| *m.borrow_mut() = self);
    }
}

/// The fewest kept objects a store's memo looks through for the ones only it holds
/// ([`Memo::collect_grown`]).
const COLLECT_MIN: usize = 1 << 12;

thread_local! {
    /// The last scratch decode's memo, emptied ([`Memo::scratch`]).
    static SCRATCH_MEMO: std::cell::RefCell<Memo> = std::cell::RefCell::new(Memo::default());
}

/// The most entries a table of a memo kept for the next scratch decode has room for.
const SCRATCH_ROOM: usize = 1 << 16;

struct Dec<'s, B: TermsMut> {
    b: &'s mut B,
    m: Memo,
    /// Decode theorems' values too (otherwise left out).
    theorems: bool,
    /// How deep the expressions decoded are nested (`approxDepth`: 255 for more).
    nested: u8,
    /// A decoding into a checker's overlay (a declaration's own terms, a loaded constant's): its
    /// memo is dropped after it, and the objects it decodes outlive it (the declaration or the
    /// environment holds them), so they need not be kept.
    scratch: bool,
    /// Definitions' values too: a constant loaded or kept for later checks leaves them out, for
    /// the kernel to ask when it unfolds one ([`Loader`], slean-kernel's `EnvLoader::value`).
    values: bool,
    /// Why the decoded terms are not the fast kernel's to check, if they are not (spec 014
    /// FR15): something the store's terms cannot hold as Lean's objects do, so that slean-kernel
    /// cannot check it (DIFFERENCES.md). A natural number literal holding a negative number (an
    /// `Int` cast to `Nat` by `unsafeCast`: lake's tests/challenge-olean-issue), which Lean's kernel
    /// computes with as the runtime does; a
    /// name's number past 2^64, a variable's or projection's index or a count past 2^32, which
    /// would be read as another (two names, or two indices, made one).
    unsupported: Option<&'static str>,
    /// Constants named by the decoded terms and not yet looked up.
    pending: Vec<Name>,
    /// Constants already queued or looked up.
    queued: FxHashSet<NameId>,
    /// The objects the decoded terms came from, by term: a query (`Kernel.whnf` and its kin) gives
    /// them back for the terms it returns ([`kernel_query`]).
    by_id: Option<FxHashMap<ExprId, Expr>>,
    /// Decoding a query's terms ([`kernel_query`]): a free variable is one of its context's (in
    /// `m.fvars`, the checker's own variables).
    query: bool,
    /// The free variables of a query's terms its context does not declare, by the checker's id
    /// ([`OUTSIDE_FVARS`] on).
    outside: Vec<(u32, Expr)>,
    /// Metadata kept as Lean's objects, for terms the fast kernel gives back ([`Enc`]): each
    /// metadata object (by address) as a marker the kernel reads through, `[(anonymous, n)]` for the
    /// n-th; otherwise every metadata node holds one empty map, as its contents never matter to
    /// the kernel.
    mdatas: Option<(Vec<Obj>, FxHashMap<usize, u64>)>,
    /// The store's and the loaded constants' metadata objects ([`KvTable`]): their terms' metadata
    /// gets markers there, for the terms the fast kernel gives back.
    kvt: Option<&'s SharedKvTable>,
    /// [`ANON_CONST_MARKER`]'s id, once asked for ([`Dec::anon_const`]).
    anon_const: Option<NameId>,
    /// The memo of the store a scratch decoding's overlay is over ([`Known::memo`], read only):
    /// a name or level it holds an id for has that id in the overlay too (the overlay interns
    /// over the store, `slean_term::Local`), so it is not decoded again (spec 014 FR15).
    base: Option<&'s Memo>,
    /// [`Dec::base`]'s expressions too: for a decoding that marks metadata as the store's does
    /// ([`Dec::kvt`], a loaded constant's terms), whose terms the store's ids are then; not for a
    /// declaration's own terms, whose metadata are its own ([`Dec::mdatas`]).
    base_exprs: bool,
}

impl<'s, B: TermsMut> Dec<'s, B> {
    fn new(b: &'s mut B, m: Memo, theorems: bool) -> Self {
        Dec {
            b,
            m,
            theorems,
            nested: 0,
            scratch: false,
            values: true,
            unsupported: None,
            pending: Vec::new(),
            queued: FxHashSet::default(),
            by_id: None,
            query: false,
            outside: Vec::new(),
            kvt: None,
            mdatas: None,
            anon_const: None,
            base: None,
            base_exprs: false,
        }
    }

    /// The id of the name object at `addr`, in this decoding's memo or the store's.
    #[inline]
    fn memo_name(&self, addr: usize) -> Option<NameId> {
        self.m
            .names
            .get(&addr)
            .or_else(|| self.base.and_then(|b| b.names.get(&addr)))
            .copied()
    }

    /// The id of the level object at `addr`, in this decoding's memo or the store's.
    #[inline]
    fn memo_level(&self, addr: usize) -> Option<LevelId> {
        self.m
            .levels
            .get(&addr)
            .or_else(|| self.base.and_then(|b| b.levels.get(&addr)))
            .copied()
    }

    /// The id of the expression object at `addr`, in this decoding's memo or (with
    /// [`Dec::base_exprs`]) the store's.
    #[inline]
    fn memo_expr(&self, addr: usize) -> Option<ExprId> {
        self.m
            .exprs
            .get(&addr)
            .or_else(|| {
                self.base
                    .filter(|_| self.base_exprs)
                    .and_then(|b| b.exprs.get(&addr))
            })
            .copied()
    }

    /// A variable's or projection's index, or a block's parameter count (a natural number
    /// object): past 2^32, not one the store's terms hold ([`Dec::unsupported`]).
    fn index(&mut self, o: &lean_obj::Nat) -> u32 {
        nat_u32(o).unwrap_or_else(|| {
            self.unsupported.get_or_insert(BIG_INDEX);
            0
        })
    }

    /// `s`, of fewer than `most` bytes: a longer one is not one the store holds, whose strings have
    /// 32-bit lengths ([`Dec::unsupported`]).
    fn string<'t>(&mut self, s: &'t str, most: u32) -> &'t str {
        if slean_term::number(s.len(), most).is_none() {
            self.unsupported.get_or_insert(BIG_STRING);
            return "";
        }
        s
    }

    /// The number of the next free variable of a declaration, a query or its context, below
    /// [`OUTSIDE_FVARS`]: past it, the declaration or the query is refused ([`Dec::unsupported`]).
    fn next_fvar(&mut self, at: usize) -> u32 {
        slean_term::number(at, OUTSIDE_FVARS).unwrap_or_else(|| {
            self.unsupported.get_or_insert(BIG_INDEX);
            0
        })
    }

    /// A projection's index; from 2^32 - 1 on, [`BIG_PROJ`], which no structure reaches (Lean
    /// v4.36's kernel takes 32-bit indices and refuses the others as invalid projections, as it
    /// refuses one past a structure's fields; [`Enc`] gives such a projection back only as the
    /// term it was decoded from).
    fn proj_index(&mut self, o: &lean_obj::Nat) -> u32 {
        nat_u32(o).filter(|&i| i < BIG_PROJ).unwrap_or(BIG_PROJ)
    }

    /// A count of a constant's record (parameters, indices, fields, ...): past 2^32, not one
    /// the store's records hold ([`Dec::unsupported`]).
    fn count(&mut self, o: &lean_obj::Nat) -> u32 {
        nat_u32(o).unwrap_or_else(|| {
            self.unsupported.get_or_insert(BIG_INDEX);
            0
        })
    }

    fn name(&mut self, n: &Name) -> NameId {
        if is_anonymous(n) {
            return NameId::ANONYMOUS;
        }
        if let Some(id) = self.memo_name(n.obj().addr()) {
            return id;
        }
        // The chain of prefixes, outermost last, down to one decoded already.
        let mut chain: smallvec::SmallVec<[&Name; 8]> = smallvec::smallvec![n];
        let mut p = prefix(n);
        let mut id = NameId::ANONYMOUS;
        while !is_anonymous(p) {
            if let Some(known) = self.memo_name(p.obj().addr()) {
                id = known;
                break;
            }
            chain.push(p);
            p = prefix(p);
        }
        for c in chain.into_iter().rev() {
            id = match c.view() {
                LNameView::Str { str, .. } => {
                    // Bijective root-segment NUL escaping (spec 014 FR20): any non-anonymous
                    // Lean name whose root string segment starts with `\0` gets one leading `\0`
                    // prepended (`\0...` -> `\0\0...`, length >= 2), leaving the 1-byte marker
                    // `"\0"` (`ANON_CONST_MARKER`) exclusively for `Dec::const_name(Name.anonymous)`.
                    // No user-authored Lean `Name` can ever collide with the anonymous constant.
                    let raw = self.string(str.as_str(), u32::MAX);
                    let sid = if id == NameId::ANONYMOUS {
                        let enc = encode_root_str(raw);
                        self.b.intern_str(&enc)
                    } else {
                        self.b.intern_str(raw)
                    };
                    self.b.intern_name(NameView::Str(id, sid))
                }
                LNameView::Num { i, .. } => {
                    // A numeral past 2^64 in a name is not one the store's names hold (two such
                    // would be one).
                    let v = i.to_u64().unwrap_or_else(|| {
                        self.unsupported.get_or_insert(BIG_NAME_NUMBER);
                        u64::MAX
                    });
                    self.b.intern_name(NameView::Num(id, v))
                }
                _ => unreachable!("a prefix of a name"),
            };
            // A name decoded since something unsupported was met is not remembered: its id
            // may stand for another name ([`Dec::unsupported`]: a number past 2^64), and a later
            // decoding that found it in a memo would not be refused ([`Dec::base`]).
            if self.unsupported.is_none() {
                self.m.names.insert(c.obj().addr(), id);
                // A scratch decoding's objects outlive its memo ([`Dec::scratch`]).
                if !self.scratch {
                    self.m.retain(c.obj());
                }
            }
        }
        id
    }

    /// The id of the constant name `n`: `Name.anonymous` maps to the collision-free 1-byte marker
    /// [`ANON_CONST_MARKER`] while every other Lean `Name` is encoded bijectively via [`Dec::name`]
    /// (spec 014 FR20).
    fn const_name(&mut self, n: &Name) -> NameId {
        if is_anonymous(n) {
            return self.anon_const();
        }
        self.name(n)
    }

    fn const_names(&mut self, l: &List<Name>) -> Vec<NameId> {
        l.iter().map(|n| self.const_name(n)).collect()
    }

    /// [`ANON_CONST_MARKER`]'s id.
    fn anon_const(&mut self) -> NameId {
        if let Some(id) = self.anon_const {
            return id;
        }
        let id = self.b.mk_name_str(NameId::ANONYMOUS, ANON_CONST_MARKER);
        self.anon_const = Some(id);
        id
    }

    fn names(&mut self, l: &List<Name>) -> Vec<NameId> {
        l.iter().map(|n| self.name(n)).collect()
    }

    fn level(&mut self, l: &Level) -> LevelId {
        if let Some(id) = self.memo_level(l.obj().addr()) {
            return id;
        }
        let v = match l.view() {
            LLevelView::Succ { a0 } => LevelView::Succ(self.level(a0)),
            LLevelView::Max { a0, a1 } => {
                let (a, b) = (self.level(a0), self.level(a1));
                LevelView::Max(a, b)
            }
            LLevelView::Imax { a0, a1 } => {
                let (a, b) = (self.level(a0), self.level(a1));
                LevelView::IMax(a, b)
            }
            LLevelView::Param { a0 } => LevelView::Param(self.name(a0)),
            LLevelView::Mvar { a0 } => LevelView::MVar(self.name(id_name(a0))),
            _ => LevelView::Zero,
        };
        let id = self.b.intern_level(v);
        // As a name's ([`Dec::name`]).
        if self.unsupported.is_none() {
            self.m.levels.insert(l.obj().addr(), id);
            if !self.scratch {
                self.m.retain(l.obj());
            }
        }
        id
    }

    /// Children first, with an explicit stack; a node's children's ids are the last ones on the
    /// `done` stack when it is built, a leaf (a variable, sort, constant or literal) built when it
    /// is first reached. A node with one reference (Lean's `is_likely_unshared`) has one parent,
    /// so a walk reaches it once: it is neither looked up nor entered in the memo.
    fn expr(&mut self, root: &Expr) -> ExprId {
        self.nested = self.nested.max(root.approx_depth());
        if let Some(id) = self.memo_expr(root.obj().addr()) {
            return id;
        }
        let mut stack: Vec<(&Expr, bool)> = vec![(root, false)];
        let mut done: Vec<ExprId> = Vec::new();
        while let Some((e, expanded)) = stack.pop() {
            let v = if !expanded {
                if !e.obj().is_likely_unshared()
                    && let Some(id) = self.memo_expr(e.obj().addr())
                {
                    done.push(id);
                    continue;
                }
                let view = e.view();
                let kids: [Option<&Expr>; 3] = match view {
                    LExprView::App { r#fn, arg } => [Some(r#fn), Some(arg), None],
                    LExprView::Lam {
                        binder_type, body, ..
                    }
                    | LExprView::ForallE {
                        binder_type, body, ..
                    } => [Some(binder_type), Some(body), None],
                    LExprView::LetE {
                        r#type,
                        value,
                        body,
                        ..
                    } => [Some(r#type), Some(value), Some(body)],
                    LExprView::Mdata { expr, .. } => [Some(expr), None, None],
                    LExprView::Proj { r#struct, .. } => [Some(r#struct), None, None],
                    _ => [None, None, None],
                };
                if kids[0].is_none() {
                    self.leaf(e, view)
                } else {
                    stack.push((e, true));
                    for k in kids.into_iter().flatten().rev() {
                        stack.push((k, false));
                    }
                    continue;
                }
            } else {
                self.interior(e, &mut done)
            };
            let id = self.b.intern_expr(v);
            // As a name's ([`Dec::name`]).
            if !e.obj().is_likely_unshared() && self.unsupported.is_none() {
                self.m.exprs.insert(e.obj().addr(), id);
                if !self.scratch {
                    self.m.retain(e.obj());
                }
            }
            if let Some(t) = &mut self.by_id {
                t.entry(id).or_insert_with(|| e.clone());
            }
            done.push(id);
        }
        done.pop().expect("the root's id")
    }

    /// The view of an expression with children, whose ids are the last ones on `done`
    /// ([`Dec::expr`]).
    fn interior(&mut self, e: &Expr, done: &mut Vec<ExprId>) -> ExprView {
        let view = e.view();
        let n = match view {
            LExprView::App { .. } | LExprView::Lam { .. } | LExprView::ForallE { .. } => 2,
            LExprView::LetE { .. } => 3,
            _ => 1,
        };
        let base = done.len() - n;
        let mut k = [ExprId::NONE; 3];
        k[..n].copy_from_slice(&done[base..]);
        done.truncate(base);
        match view {
            LExprView::App { .. } => ExprView::App(k[0], k[1]),
            LExprView::Lam {
                binder_name,
                binder_info,
                ..
            } => {
                let n = self.name(binder_name);
                ExprView::Lam(n, k[0], k[1], tbinder(binder_info))
            }
            LExprView::ForallE {
                binder_name,
                binder_info,
                ..
            } => {
                let n = self.name(binder_name);
                ExprView::Pi(n, k[0], k[1], tbinder(binder_info))
            }
            LExprView::LetE {
                decl_name, nondep, ..
            } => {
                let n = self.name(decl_name);
                ExprView::Let(n, k[0], k[1], k[2], nondep)
            }
            LExprView::Mdata { data_0, .. } => {
                let kv = data_0.obj();
                if let Some(t) = self.kvt {
                    let slot = t.lock().unwrap_or_else(|e| e.into_inner()).slot(kv);
                    let m = self.b.intern_mdata(kv_marker(slot));
                    ExprView::MData(m, k[0])
                } else if let Some((objs, slots)) = &mut self.mdatas {
                    let slot = if let Some(&s) = slots.get(&kv.addr()) {
                        s
                    } else if let Some(idx) = objs.iter().position(|o| kvmap_eq(o, kv)) {
                        let s = idx as u64;
                        slots.insert(kv.addr(), s);
                        s
                    } else {
                        let s = objs.len() as u64;
                        objs.push(kv.clone());
                        slots.insert(kv.addr(), s);
                        s
                    };
                    let m = self.b.intern_mdata(kv_marker(LOCAL_KV | slot));
                    ExprView::MData(m, k[0])
                } else {
                    // The kernel reads through metadata: its contents never matter.
                    let m = match self.m.mdata {
                        Some(m) => m,
                        None => {
                            let m = self.b.intern_mdata(KVMap(Vec::new()));
                            self.m.mdata = Some(m);
                            m
                        }
                    };
                    ExprView::MData(m, k[0])
                }
            }
            LExprView::Proj { type_name, idx, .. } => {
                let s = self.const_name(type_name);
                if self.queued.insert(s) {
                    self.pending.push(type_name.clone());
                }
                ExprView::Proj(s, self.proj_index(idx), k[0])
            }
            _ => unreachable!("an expression with children"),
        }
    }

    /// A leaf expression's view: a variable, sort, constant or literal.
    fn leaf(&mut self, e: &Expr, view: LExprView<'_>) -> ExprView {
        match view {
            LExprView::Bvar { de_bruijn_index } => ExprView::BVar(self.index(de_bruijn_index)),
            LExprView::Fvar { fvar_id } => {
                let n = self.name(id_name(fvar_id));
                if self.query && !self.m.fvars.contains_key(&n) {
                    // A variable the query's context does not declare: one the checker knows
                    // nothing of, as Lean's kernel takes it (reduced around, reported when its
                    // type is needed).
                    let id = OUTSIDE_FVARS + self.next_fvar(self.m.fvars.len());
                    self.outside.push((id, e.clone()));
                    self.m.fvars.insert(n, id);
                }
                let next = self.next_fvar(self.m.fvars.len());
                ExprView::FVar(FVarId(*self.m.fvars.entry(n).or_insert(next)))
            }
            LExprView::Mvar { mvar_id } => {
                if self.query {
                    self.unsupported.get_or_insert(QUERY_MVAR);
                }
                ExprView::MVar(self.name(id_name(mvar_id)))
            }
            LExprView::Sort { u } => ExprView::Sort(self.level(u)),
            LExprView::Const { decl_name, us } => {
                let n = self.const_name(decl_name);
                if self.queued.insert(n) {
                    self.pending.push(decl_name.clone());
                }
                let ls: smallvec::SmallVec<[LevelId; 4]> =
                    us.iter().map(|l| self.level(l)).collect();
                ExprView::Const(n, self.b.intern_levels(&ls))
            }
            LExprView::Lit { a0 } => match a0.view() {
                LiteralView::NatVal { val } => match val.limbs() {
                    None => ExprView::NatSmall(
                        val.as_obj()
                            .unbox()
                            .expect("a natural number without limbs is a scalar")
                            as u64,
                    ),
                    Some(_)
                        if lean_obj::Int::cast_ref(val.as_obj())
                            .parts()
                            .is_some_and(|(neg, _)| neg) =>
                    {
                        self.unsupported.get_or_insert(NEGATIVE_LITERAL);
                        ExprView::NatSmall(0)
                    }
                    // Below 2^64 (a big number object from 2^63 on): the store's literals
                    // below 2^64 are small ones, as the kernel's arithmetic makes them, so
                    // that equal literals are one term.
                    Some(&[v]) => ExprView::NatSmall(v),
                    Some(limbs) => ExprView::NatBig(self.b.intern_big_nat(big_of_limbs(limbs))),
                },
                LiteralView::StrVal { val } => {
                    let s = self.string(val.as_str(), u32::MAX);
                    ExprView::Str(self.b.intern_str(s))
                }
                _ => unreachable!("a literal"),
            },
            _ => unreachable!("a leaf expression"),
        }
    }

    fn queue_name(&mut self, n: &Name) {
        let id = self.const_name(n);
        if self.queued.insert(id) {
            self.pending.push(n.clone());
        }
    }

    fn cval(&mut self, v: &LConstantVal) -> td::ConstantVal {
        td::ConstantVal {
            name: self.const_name(v.name()),
            level_params: self.names(v.level_params()),
            ty: self.expr(v.r#type()),
        }
    }

    fn safety(s: LSafety) -> td::DefinitionSafety {
        match s {
            LSafety::Unsafe => td::DefinitionSafety::Unsafe,
            LSafety::Safe => td::DefinitionSafety::Safe,
            LSafety::Partial => td::DefinitionSafety::Partial,
        }
    }

    fn hints(h: &LHints) -> td::ReducibilityHints {
        match h.view() {
            LHintsView::Abbrev => td::ReducibilityHints::Abbrev,
            LHintsView::Regular { a0 } => td::ReducibilityHints::Regular(a0),
            _ => td::ReducibilityHints::Opaque,
        }
    }

    /// A definition value (`DefinitionVal`).
    fn defn(&mut self, v: &LDefn, with_value: bool) -> td::DefinitionVal {
        td::DefinitionVal {
            cval: self.cval(v.to_constant_val()),
            value: if with_value && self.values {
                self.expr(v.value())
            } else {
                ExprId::NONE
            },
            hints: Self::hints(v.hints()),
            safety: Self::safety(v.safety()),
            all: self.const_names(v.all()),
        }
    }

    /// A constant of the environment (its value left out for a theorem or opaque constant;
    /// the constants its inductive block holds queued).
    fn constant(&mut self, ci: &LInfo) -> ConstantInfo {
        match ci.view() {
            LInfoView::AxiomInfo { val } => ConstantInfo::Axiom(td::AxiomVal {
                cval: self.cval(val.to_constant_val()),
                is_unsafe: val.is_unsafe(),
            }),
            LInfoView::DefnInfo { val } => ConstantInfo::Defn(self.defn(val, true)),
            LInfoView::ThmInfo { val } => ConstantInfo::Thm(td::TheoremVal {
                cval: self.cval(val.to_constant_val()),
                value: if self.theorems && self.values {
                    self.expr(val.value())
                } else {
                    ExprId::NONE
                },
                all: self.const_names(val.all()),
            }),
            LInfoView::OpaqueInfo { val } => ConstantInfo::Opaque(td::OpaqueVal {
                cval: self.cval(val.to_constant_val()),
                value: ExprId::NONE,
                is_unsafe: val.is_unsafe(),
                all: self.const_names(val.all()),
            }),
            LInfoView::QuotInfo { val } => {
                let cval = self.cval(val.to_constant_val());
                let kind = match val.kind() {
                    LQuotKind::Ctor => td::QuotKind::Ctor,
                    LQuotKind::Lift => td::QuotKind::Lift,
                    LQuotKind::Ind => td::QuotKind::Ind,
                    LQuotKind::Type => td::QuotKind::Type,
                };
                ConstantInfo::Quot(td::QuotVal { cval, kind })
            }
            LInfoView::InductInfo { val } => {
                for n in val.all().iter() {
                    self.queue_name(n);
                }
                for n in val.ctors().iter() {
                    self.queue_name(n);
                }
                ConstantInfo::Induct(td::InductiveVal {
                    cval: self.cval(val.to_constant_val()),
                    num_params: self.count(val.num_params()),
                    num_indices: self.count(val.num_indices()),
                    all: self.const_names(val.all()),
                    ctors: self.const_names(val.ctors()),
                    num_nested: self.count(val.num_nested()),
                    is_rec: val.is_rec(),
                    is_unsafe: val.is_unsafe(),
                    is_reflexive: val.is_reflexive(),
                })
            }
            LInfoView::CtorInfo { val } => {
                self.queue_name(val.induct());
                ConstantInfo::Ctor(td::ConstructorVal {
                    cval: self.cval(val.to_constant_val()),
                    induct: self.const_name(val.induct()),
                    cidx: self.count(val.cidx()),
                    num_params: self.count(val.num_params()),
                    num_fields: self.count(val.num_fields()),
                    is_unsafe: val.is_unsafe(),
                })
            }
            LInfoView::RecInfo { val } => {
                for n in val.all().iter() {
                    self.queue_name(n);
                }
                let rules = val
                    .rules()
                    .iter()
                    .map(|r| {
                        self.queue_name(r.ctor());
                        td::RecursorRule {
                            ctor: self.const_name(r.ctor()),
                            nfields: self.count(r.nfields()),
                            rhs: self.expr(r.rhs()),
                        }
                    })
                    .collect();
                ConstantInfo::Rec(td::RecursorVal {
                    cval: self.cval(val.to_constant_val()),
                    all: self.const_names(val.all()),
                    num_params: self.count(val.num_params()),
                    num_indices: self.count(val.num_indices()),
                    num_motives: self.count(val.num_motives()),
                    num_minors: self.count(val.num_minors()),
                    rules,
                    k: val.k(),
                    is_unsafe: val.is_unsafe(),
                })
            }
            _ => unreachable!("a constant info"),
        }
    }

    /// Looks up the constants queued now in `env` and brings `known` up to date with each, not with
    /// those they name (the fast kernel loads those when a check first needs one, [`Loader`]): a
    /// constant decoded before from the same object is kept; one new or changed is decoded; one
    /// `env` no longer has is hidden.
    fn bring_queued(&mut self, env: &Environment, known: &mut Known, skip: &FxHashSet<NameId>) {
        for n in std::mem::take(&mut self.pending) {
            self.bring(env, known, skip, &n);
        }
        self.pending.clear();
    }

    /// Brings `known` up to date with the constant `n` of `env`. A constant of this file (not
    /// persistent: one Lean's elaborator can take back, or declare again in another branch) is
    /// kept for the current check only ([`Known::locals`]).
    fn bring(&mut self, env: &Environment, known: &mut Known, skip: &FxHashSet<NameId>, n: &Name) {
        let id = self.const_name(n);
        if skip.contains(&id) {
            return;
        }
        match env.find(n) {
            Some(ci) => {
                let is_imported = env.is_imported_const(n, &ci);
                if known
                    .objs
                    .get(&id)
                    .is_some_and(|(o, imp)| *imp == is_imported && o.get().ptr_eq(ci.obj()))
                {
                    return;
                }
                let c = self.constant(&ci);
                if known.env.get(id).is_some() {
                    known.env.replace(c);
                } else {
                    known.env.add(c, 0);
                }
                if !is_imported {
                    known.locals.push(id);
                }
                known
                    .objs
                    .insert(id, (lean_obj::Shared::new(ci.obj().clone()), is_imported));
            }
            None => {
                if known.objs.remove(&id).is_some() {
                    known.env.hide(id);
                }
            }
        }
    }
}

/// spec 014 FR15: the constants a check names that the store does not hold, decoded
/// from Lean's environment into the checker's overlay when the fast kernel first needs one (its
/// type to infer a term's, its value to unfold it), not before: a declaration's constants reach,
/// through definitions' values, much of what it imports.
struct Loader<'e> {
    env: &'e Environment,
    /// Theorems' values too ([`Known::theorems`]).
    theorems: bool,
    /// The declaration's own constants: never loaded (the check holds them).
    skip: &'e FxHashSet<NameId>,
    /// This file's constants decoded into the store by earlier checks ([`Known::locals_held`]).
    held: &'e FxHashMap<NameId, (SharedObj, ConstantInfo)>,
    /// Their serials ([`Known::serials`]), and the objects of the constants the store's environment
    /// holds ([`Known::objs`]).
    serials: &'e FxHashMap<NameId, u64>,
    objs: &'e FxHashMap<NameId, (SharedObj, bool)>,
    /// The serials of the constants this check loaded that the loader vouches for
    /// ([`slean_kernel::EnvLoader::serial`]).
    vouched: std::cell::RefCell<FxHashMap<NameId, u64>>,
    /// Lean's names of the store's name ids ([`Known::names`]).
    names: &'e std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
    /// The imported constants loaded (persistent objects, which their names keep for the rest of
    /// the process), for the store after the check.
    imported: std::cell::RefCell<Vec<Obj>>,
    /// This file's constants loaded without one held for their object, for the store
    /// after the check (name, constant).
    fresh: std::cell::RefCell<Vec<(Obj, Obj)>>,
    /// The values the kernel asked for ([`Loader::value`], for `SLEAN_LOG=fast-kernel-all`).
    values: std::cell::Cell<usize>,
    /// Their constants (name, constant), for the store after the check.
    asked: std::cell::RefCell<Vec<(Obj, Obj)>>,
    /// The metadata objects of the loaded constants' terms ([`Known::kvt`]).
    kvt: &'e SharedKvTable,
    /// The store's memo ([`Known::memo`], [`Dec::base`]).
    memo: &'e Memo,
    /// Where a constant the kernel environment lacks is looked up next (a Meta context's
    /// environment, whose constants the kernel has not received yet: [`with_meta_checker`]).
    fallback: Option<&'e dyn Fn(&Obj) -> Option<Obj>>,
    /// This file's constants loaded (and those whose values were), with the objects they were
    /// decoded from ([`take_meta_locals`]).
    locals_loaded: std::cell::RefCell<Vec<(NameId, Obj)>>,
}

impl Loader<'_> {
    /// `n`'s constant: the kernel environment's, else the fallback's.
    fn find(&self, n: &Name) -> Option<LInfo> {
        self.env
            .find(n)
            .or_else(|| self.fallback.and_then(|f| f(n.obj())).map(LInfo::from_obj))
    }
}

impl<'e> Loader<'e> {
    fn new(
        env: &'e Environment,
        theorems: bool,
        skip: &'e FxHashSet<NameId>,
        held: &'e FxHashMap<NameId, (SharedObj, ConstantInfo)>,
        serials: &'e FxHashMap<NameId, u64>,
        objs: &'e FxHashMap<NameId, (SharedObj, bool)>,
        names: &'e std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
        kvt: &'e SharedKvTable,
        memo: &'e Memo,
    ) -> Loader<'e> {
        Loader {
            kvt,
            memo,
            env,
            theorems,
            skip,
            held,
            serials,
            objs,
            vouched: Default::default(),
            names,
            imported: Default::default(),
            fresh: Default::default(),
            values: Default::default(),
            asked: Default::default(),
            fallback: None,
            locals_loaded: Default::default(),
        }
    }
}

/// Lean's name for `n`, made from its components in `t`: the store's names (whose ids stay what
/// they are for the life of the store) kept in `cache`, the overlay's made again each
/// time (the checker may start a new session between two loads, which drops its overlay's ids).
/// Encodes a non-anonymous Lean `Name`'s root string segment under the bijective NUL-escaping
/// scheme shared by `slean-kernel-lean` and `slean-lean`'s Meta bridge (spec 014 FR20): any root
/// segment starting with `'\0'` gets one leading `'\0'` prepended (`"\0..."` -> `"\0\0..."`,
/// length >= 2), leaving the 1-byte marker `"\0"` exclusively for `Dec::const_name(Name.anonymous)`.
#[inline]
pub fn encode_root_str(raw: &str) -> std::borrow::Cow<'_, str> {
    if raw.as_bytes().first() == Some(&0) {
        let mut escaped = String::with_capacity(raw.len() + 1);
        escaped.push('\0');
        escaped.push_str(raw);
        std::borrow::Cow::Owned(escaped)
    } else {
        std::borrow::Cow::Borrowed(raw)
    }
}

/// Decodes a root string segment `text` back to Lean's `Name` under the bijective NUL-escaping
/// encoding of [`encode_root_str`] / [`Dec::const_name`] (spec 014 FR20):
/// - `"\0"` (`ANON_CONST_MARKER`) -> `Name.anonymous`
/// - `"\0" + rest` (non-empty `rest`) -> `Name.str Name.anonymous rest`
/// - anything else -> `Name.str Name.anonymous text`
pub fn decode_root_str(text: &str) -> Name {
    if text == ANON_CONST_MARKER {
        Name::anonymous()
    } else if let Some(unescaped) = text.strip_prefix('\0') {
        Name::str(Name::anonymous(), LString::new(unescaped))
    } else {
        Name::str(Name::anonymous(), LString::new(text))
    }
}

/// Interns `NameView::Str(pre, raw)` into `st`, applying [`encode_root_str`] at the root
/// (spec 014 FR20).
#[inline]
pub fn intern_name_str<T: TermsMut>(st: &mut T, pre: NameId, raw: &str) -> NameId {
    let sid = if pre == NameId::ANONYMOUS {
        let enc = encode_root_str(raw);
        st.intern_str(&enc)
    } else {
        st.intern_str(raw)
    };
    st.intern_name(NameView::Str(pre, sid))
}

/// Decodes a Lean `Name` into `st` under the shared NUL-escaping root bijection (spec 014 FR20):
/// `None` for a name with a number component past 2^64, which no name of a store holds (two such
/// names would be one: spec 014 FR78).
pub fn dec_name_into<T: TermsMut>(st: &mut T, n: &Name) -> Option<NameId> {
    Some(match n.view() {
        LNameView::Anonymous => NameId::ANONYMOUS,
        LNameView::Str { pre, str } => {
            let p = dec_name_into(st, pre)?;
            intern_name_str(st, p, str.as_str())
        }
        LNameView::Num { pre, i } => {
            let p = dec_name_into(st, pre)?;
            st.mk_name_num(p, i.to_u64()?)
        }
    })
}

/// Encodes a `slean-term` `NameId` back to Lean's `Name` under the shared NUL-escaping root
/// bijection (spec 014 FR20).
pub fn enc_name_from<T: Terms>(st: &T, id: NameId) -> Name {
    match st.name(id).view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str(NameId::ANONYMOUS, s) => decode_root_str(st.str(s)),
        NameView::Str(p, s) => Name::str(enc_name_from(st, p), LString::new(st.str(s))),
        NameView::Num(p, k) => Name::num(enc_name_from(st, p), lean_obj::Nat::from_u64(k)),
    }
}

/// `n` as a Lean `Name`, the store's ids (names that do not carry `LOCAL_BIT`: fixed for what
/// they are for the life of the store) kept in `cache`, the overlay's made again each
/// time (the checker may start a new session between two loads, which drops its overlay's ids).
fn lean_name<T: Terms>(
    n: NameId,
    t: &T,
    cache: &std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
) -> Name {
    let held = n.0 & slean_term::LOCAL_BIT == 0;
    if held && let Some(o) = cache.borrow().get(&n) {
        return Name::from_obj(o.get().clone());
    }
    let o = match t.name(n).view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str(NameId::ANONYMOUS, s) => decode_root_str(t.str(s)),
        NameView::Str(p, s) => Name::str(lean_name(p, t, cache), LString::new(t.str(s))),
        NameView::Num(p, k) => Name::num(lean_name(p, t, cache), lean_obj::Nat::from_u64(k)),
    };
    if held {
        cache
            .borrow_mut()
            .insert(n, lean_obj::Shared::new(o.obj().clone()));
    }
    o
}

impl slean_kernel::EnvLoader for Loader<'_> {
    fn load(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<ConstantInfo>, String> {
        // The fast kernel's placeholder never resolves, whatever the environment declares
        // (spec 014 FR20).
        if name == NameId::ANONYMOUS || self.skip.contains(&name) {
            return Ok(None);
        }
        let n = lean_name(name, &*local, self.names);
        // spec 043 FR13: the check depends on the constant, whatever the environment holds of it.
        sink_const(&n);
        let Some(ci) = self.find(&n) else {
            record_read(&n, None, false);
            return Ok(None);
        };
        // Only a constant literally present in `constants.map₁` (`env.is_imported_const`) is an
        // immutable imported constant; any other constant (including a local declaration marked
        // persistent via `Runtime.markPersistent` with `rc() == 0`) is treated as local so it is
        // never permanently cached in `Known::env` without `spec::record_find`.
        let local_const = !self.env.is_imported_const(&n, &ci);
        if local_const
            && let Some((o, c)) = self.held.get(&name)
            && o.get().ptr_eq(ci.obj())
        {
            self.locals_loaded
                .borrow_mut()
                .push((name, ci.obj().clone()));
            if let Some(&s) = self.serials.get(&name) {
                self.vouched.borrow_mut().insert(name, s);
            }
            // With its value, when an earlier check asked for it: this one unfolds the constant
            // without asking.
            record_read(&n, Some(&ci), has_value(c));
            return Ok(Some(c.clone()));
        }
        if local_const {
            record_read(&n, Some(&ci), self.theorems);
        }
        // A memo of this load's own: the overlay's ids may not outlive the session. What the
        // store's memo holds has the store's ids, which every session's overlay has.
        let mut dec = Dec::new(local, Memo::scratch(), self.theorems);
        dec.scratch = true;
        dec.values = false;
        dec.kvt = Some(self.kvt);
        dec.base = Some(self.memo);
        dec.base_exprs = true;
        let c = dec.constant(&ci);
        let unsupported = dec.unsupported;
        std::mem::take(&mut dec.m).give_back();
        if let Some(why) = unsupported {
            return Err(why.into());
        }
        if local_const {
            let ci = ci.into_obj();
            self.locals_loaded.borrow_mut().push((name, ci.clone()));
            self.fresh.borrow_mut().push((n.into_obj(), ci));
        } else {
            // An imported constant is the same for the life of the process.
            self.vouched.borrow_mut().insert(name, 0);
            self.imported.borrow_mut().push(n.into_obj());
        }
        Ok(Some(c))
    }

    /// spec 014 FR63: 0 for an imported constant (fixed for the process); for one of this file's
    /// constants held in the store, the serial its object got when it was held: a constant Lean
    /// declares again (another branch, an edit) is another object, decoded afresh, with no serial
    /// until it is held under a new one.
    fn serial(&self, name: NameId) -> Option<u64> {
        if self.skip.contains(&name) {
            return None;
        }
        if let Some(&s) = self.vouched.borrow().get(&name) {
            return Some(s);
        }
        self.objs
            .get(&name)
            .filter(|(_, is_imported)| *is_imported)
            .map(|_| 0)
    }

    /// The value of the definition, theorem or opaque constant `name` the kernel unfolds, which
    /// its record left out (`Dec::values`): decoded from Lean's environment into the overlay.
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String> {
        let n = lean_name(name, &*local, self.names);
        sink_const(&n);
        let Some(ci) = self.find(&n) else {
            return Err("a value of a constant the environment no longer has".into());
        };
        let Some(value) = info_value(&ci) else {
            return Err("a value of a constant without one".into());
        };
        let mut dec = Dec::new(local, Memo::scratch(), self.theorems);
        dec.scratch = true;
        dec.kvt = Some(self.kvt);
        dec.base = Some(self.memo);
        dec.base_exprs = true;
        let e = dec.expr(value);
        let unsupported = dec.unsupported;
        std::mem::take(&mut dec.m).give_back();
        if let Some(why) = unsupported {
            return Err(why.into());
        }
        self.values.set(self.values.get() + 1);
        let local_const = !self.env.is_imported_const(&n, &ci);
        if local_const {
            record_read(&n, Some(&ci), true);
        }
        let ci = ci.into_obj();
        if local_const {
            self.locals_loaded.borrow_mut().push((name, ci.clone()));
        }
        self.asked.borrow_mut().push((n.into_obj(), ci));
        Ok(e)
    }
}

/// spec 043 FR13: a constant a check loaded, sunk (when the run sinks its reads of its imports'
/// state) as a read of its whole value: the store keeps an imported constant for the rest of the
/// session, so its first load in a file stands for every later use.
fn sink_const(n: &lean_types::init::prelude::Name) {
    if slean_record::import_reads::on() {
        slean_record::import_reads::record_imported(
            slean_record::keyed::name_fp(n),
            slean_record::ConstPart::Body,
        );
    }
}

/// spec 031 FR88, spec 043 FR5: records what a check reads of `n`, one of the file's constants
/// (`None`: a constant the environment lacks): all of it, or a theorem's statement alone unless the
/// check has its proof (`value`), which it asks for only to unfold the theorem. In the frame of the
/// command whose declaration is checked; a speculative check, which runs in none, keeps it for the
/// check it stands in for ([`crate::spec::consume`]).
fn record_read(n: &Name, ci: Option<&LInfo>, value: bool) {
    if crate::spec::recording() {
        if value {
            crate::spec::record_value(n);
        }
    } else if slean_record::active() {
        slean_record::record_local(slean_record::keyed::name_fp(n), part_read(ci, value));
    }
}

/// The part of the constant `ci` a check reads, with its value or without ([`record_read`]).
pub(crate) fn part_read(ci: Option<&LInfo>, value: bool) -> slean_record::ConstPart {
    use slean_record::ConstPart;
    match ci.map(LInfo::view) {
        None => ConstPart::Kind,
        Some(LInfoView::ThmInfo { .. }) if !value => ConstPart::Interface,
        Some(_) => ConstPart::Body,
    }
}

/// Whether a definition's, theorem's or opaque constant's record holds its value.
fn has_value(c: &ConstantInfo) -> bool {
    match c {
        ConstantInfo::Defn(d) => d.value != ExprId::NONE,
        ConstantInfo::Thm(t) => t.value != ExprId::NONE,
        ConstantInfo::Opaque(o) => o.value != ExprId::NONE,
        _ => false,
    }
}

/// The value of a definition, theorem or opaque constant.
fn info_value(c: &LInfo) -> Option<&Expr> {
    match c.view() {
        LInfoView::DefnInfo { val } => Some(val.value()),
        LInfoView::ThmInfo { val } => Some(val.value()),
        LInfoView::OpaqueInfo { val } => Some(val.value()),
        _ => None,
    }
}

/// The names slean-kernel builds terms with (literals, `Nat` and `String` operations,
/// quotients): looked up whenever the environment has them.
/// The constants of the quotient package, in the order `add_quot` declares them.
const QUOT_NAMES: [&[&str]; 4] = [
    &["Quot"],
    &["Quot", "mk"],
    &["Quot", "lift"],
    &["Quot", "ind"],
];

const BUILTINS: &[&[&str]] = &[
    &["Nat"],
    &["Nat", "zero"],
    &["Nat", "succ"],
    &["Bool"],
    &["Bool", "true"],
    &["Bool", "false"],
    &["String"],
    &["String", "ofList"],
    &["String", "mk"],
    &["Char"],
    &["Char", "ofNat"],
    &["List", "nil"],
    &["List", "cons"],
    &["Eq"],
];

/// Compile-time cache-access boundary between verified kernel checks and speculative checks
/// (spec 014 FR41): a speculative check ([`SpeculativeCache`](cache_access::SpeculativeCache)) drops
/// unverified local-declaration updates (`locals_next`, `values_next`), making speculative cache
/// poisoning a compile-time error. The buffers either hands the next check hold memory and what
/// depends on the terms alone, never a comparison or a reduction (spec 014 FR85).
mod cache_access {
    use super::Known;
    use lean_obj::Obj;
    use slean_kernel::nbe::Buffers;

    #[derive(Default)]
    pub(super) struct SharedBuffers(Option<Buffers>);

    impl SharedBuffers {
        fn take(&mut self) -> Buffers {
            self.0.take().unwrap_or_else(Buffers::small)
        }

        fn put(&mut self, buffers: Option<Buffers>) {
            self.0 = buffers.map(|mut b| {
                b.trim();
                b
            });
        }
    }

    pub(super) trait CachePolicy {
        fn checkout(known: &mut Known) -> Buffers;
        fn checkin(known: &mut Known, buffers: Option<Buffers>);
        fn record_loaded(
            known: &mut Known,
            imported: Vec<Obj>,
            fresh: Vec<(Obj, Obj)>,
            asked: Vec<(Obj, Obj)>,
        );
    }

    /// Policy for real, verified kernel checks (`addDecl`, `nbe_inductive`, `nbe_query`).
    pub(super) struct VerifiedCache;

    /// Policy for speculative checks on unchecked environments (`speculate_check`): zero write-back
    /// of speculative local constants.
    pub(super) struct SpeculativeCache;

    /// Policy for `SLEAN_DEBUG=recheck`'s checks (spec 014 FR81): buffers of their own, on a store of
    /// their own: nothing an earlier check left is read, and nothing is given back.
    pub(super) struct FreshCache;

    impl CachePolicy for VerifiedCache {
        fn checkout(known: &mut Known) -> Buffers {
            debug_assert!(
                !crate::spec::recording(),
                "VerifiedCache checkout must never run during speculation"
            );
            known.buffers.take()
        }

        fn checkin(known: &mut Known, buffers: Option<Buffers>) {
            known.buffers.put(buffers);
        }

        fn record_loaded(
            known: &mut Known,
            imported: Vec<Obj>,
            fresh: Vec<(Obj, Obj)>,
            asked: Vec<(Obj, Obj)>,
        ) {
            known.keep_loaded(imported, fresh, asked);
        }
    }

    impl CachePolicy for FreshCache {
        fn checkout(_known: &mut Known) -> Buffers {
            Buffers::small()
        }

        fn checkin(_known: &mut Known, _buffers: Option<Buffers>) {}

        fn record_loaded(
            known: &mut Known,
            imported: Vec<Obj>,
            fresh: Vec<(Obj, Obj)>,
            asked: Vec<(Obj, Obj)>,
        ) {
            // The store is the check's own, dropped after it.
            known.keep_loaded(imported, fresh, asked);
        }
    }

    impl CachePolicy for SpeculativeCache {
        fn checkout(known: &mut Known) -> Buffers {
            known.buffers.take()
        }

        fn checkin(known: &mut Known, buffers: Option<Buffers>) {
            known.buffers.put(buffers);
        }

        fn record_loaded(
            known: &mut Known,
            imported: Vec<Obj>,
            _fresh: Vec<(Obj, Obj)>,
            _asked: Vec<(Obj, Obj)>,
        ) {
            // Only immutable imported constants may persist from a speculative check; unverified
            // file-local constants and value-requests from `SpecEnv` are never promoted into
            // `Known::locals_next` / `Known::values_next`.
            known.keep_loaded(imported, Vec::new(), Vec::new());
        }
    }
}

/// The constants decoded so far, in a slean-term store that grows from one declaration to the
/// next (the imports a file's declarations name are decoded once), with the slean-kernel
/// environment over them: every constant at order 0, the declaration checked after them.
struct Known {
    /// Unique to this store's life ([`MetaArena`]).
    id: u64,
    /// The number of times the store was thawed: an overlay made before a thaw may hold
    /// objects the store gained since, under other ids ([`MetaArena`]).
    thaws: u64,
    /// Frozen between checks; thawed to decode more.
    store: Option<Frozen>,
    /// Theorems are decoded with their values.
    theorems: bool,
    memo: Memo,
    env: slean_kernel::Env<'static>,
    /// The object each constant was decoded from (kept alive), paired with whether it came from
    /// the immutable imported constants map (`constants.map₁`), by name.
    objs: FxHashMap<NameId, (SharedObj, bool)>,
    /// The last worker's large allocations, encapsulated behind [`cache_access::SharedBuffers`].
    buffers: cache_access::SharedBuffers,
    /// [`regions_epoch`] when this was made: once it moves, nothing held here is touched again.
    epoch: u64,
    /// Every constant of [`BUILTINS`] is decoded.
    builtins: bool,
    /// The constants of this file decoded for the current check ([`Dec::bring`]), hidden after it.
    locals: Vec<NameId>,
    /// The imported constants the last checks loaded ([`Loader`]), decoded into the store before
    /// the next check (their own constants still loaded when needed).
    persist: Vec<SharedObj>,
    /// This file's constants decoded into the store, by name, with the object each was decoded
    /// from: a check loads one from here when its environment holds the same object.
    locals_held: FxHashMap<NameId, (SharedObj, ConstantInfo)>,
    /// A serial for each of them, new each time one is held (spec 014 FR63: what the fast kernel
    /// found of a `Nat` operation's definition stays good while the constant keeps its serial), and
    /// the last given.
    serials: FxHashMap<NameId, u64>,
    next_serial: u64,
    /// This file's constants the last checks loaded with none held for their object (name,
    /// constant), decoded into the store before the next check.
    locals_next: Vec<(SharedObj, SharedObj)>,
    /// The constants whose values the last checks' kernel asked for (name, constant): each value
    /// decoded into the store before the next check, with its constant's record there.
    values_next: Vec<(SharedObj, SharedObj)>,
    /// Lean's names of the store's name ids, made for the loads ([`Loader`]).
    names: std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
    /// The imports the store's constants are of ([`Environment::imports_identity`]).
    imports: Option<SharedObj>,
    /// The metadata objects of the store's and the loaded constants' terms, for the terms the fast
    /// kernel gives back ([`KvTable`]).
    kvt: SharedKvTable,
}

/// How many times regions were freed (`Environment.freeRegions`, slean-lean's `env::free_regions`
/// counts them): a cache that holds objects across declarations (the fast kernel's decoder on
/// `addDecl`, spec 014 FR15) must not touch them again once this moves (it forgets them instead
/// of releasing them).
pub static REGIONS_FREED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// [`REGIONS_FREED`] now.
fn regions_epoch() -> u64 {
    REGIONS_FREED.load(std::sync::atomic::Ordering::SeqCst)
}

impl Drop for Known {
    /// After the imports' regions are freed (`Environment.freeRegions`: leanchecker, between
    /// modules), the objects held here may point into unmapped memory, and releasing one reads
    /// it: they are forgotten instead.
    fn drop(&mut self) {
        if self.epoch != regions_epoch() {
            std::mem::forget(std::mem::take(&mut self.objs));
            std::mem::forget(std::mem::take(&mut self.memo));
            std::mem::forget(std::mem::take(&mut self.persist));
            std::mem::forget(std::mem::take(&mut self.locals_held));
            std::mem::forget(std::mem::take(&mut self.locals_next));
            std::mem::forget(std::mem::take(&mut self.values_next));
            std::mem::forget(std::mem::take(self.names.get_mut()));
            std::mem::forget(self.imports.take());
            std::mem::forget(std::mem::take(
                &mut *self.kvt.lock().unwrap_or_else(|e| e.into_inner()),
            ));
        }
    }
}

thread_local! {
    /// Under Lean's `diagnostics`, the definitions the current check unfolded, by constant: `Some`
    /// (empty) asks the check to count them (spec 014 FR15).
    static UNFOLDS: std::cell::RefCell<Option<Vec<(Name, u64)>>> = const { std::cell::RefCell::new(None) };
    /// The last check's time decoding, setting up its worker and checking, in milliseconds (for
    /// `SLEAN_LOG=fast-kernel-all`).
    static PHASES: std::cell::Cell<[f64; 3]> = const { std::cell::Cell::new([0.0; 3]) };
    /// Within the last decoding: thawing the store, decoding, freezing it (milliseconds).
    static DECODE_PHASES: std::cell::Cell<[f64; 3]> = const { std::cell::Cell::new([0.0; 3]) };
    /// The constants the last check loaded ([`Loader`], for `SLEAN_LOG=fast-kernel-all`).
    static LOADED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The values of constants the last check asked for ([`Loader::value`], for
    /// `SLEAN_LOG=fast-kernel-all`).
    static VALUES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The constants the store held after the last check (for
    /// `SLEAN_LOG=fast-kernel-all`).
    static HELD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The expressions the store held after the last check (for
    /// `SLEAN_LOG=fast-kernel-all`): a check decodes its declaration's own terms into its checker's
    /// overlay, so only the constants it loaded grow it.
    static STORE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The objects of this file the store's memo kept alive after the last check (for
    /// `SLEAN_LOG=fast-kernel-all`).
    static KEPT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Why the current check's own terms are not the fast kernel's to check, if they are not
    /// ([`Dec::unsupported`]).
    static UNSUPPORTED: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// The current check's rejection as Lean's exception, its terms encoded while the check's own
    /// terms are there (spec 014 FR31): `Some` when the kernel gave its kind.
    static REJECTION: std::cell::RefCell<Option<Box<crate::exception::KernelError>>> = const { std::cell::RefCell::new(None) };
}

/// spec 014 FR15: the stores of the constants decoded so far, shared by the threads that check: a
/// check takes one (a new one when every store is in use) and gives it back after, so that there are
/// as many as checks have run at once, not one per thread that ever checked (up to 8 elaboration
/// and 8 speculation threads, each with its own copy of what the file's checks load). The Lean
/// objects a store holds are multi-threaded or persistent ([`SharedObj`]).
/// Boxed: a store is taken and given back at every check (each Step 3 question too), and moving
/// a box moves a pointer, not the store.
///
/// spec 044 FR3: each session has its own (the process's outside any session), dropped with the
/// session: a store holds one set of imports' constants and starts afresh for another
/// ([`adopt_imports`]), so the sessions of one process (a Lake worker's 8 files at once, each of its
/// imports) taking each other's stores emptied one at nearly every check and decoded its imported
/// constants again.
static KNOWNS: lean_obj::session::SessionLocal<Mutex<Vec<Box<Known>>>> =
    lean_obj::session::SessionLocal::new();

/// The stores of the checks that load theorems' values (a rejection checked again, [`check`]),
/// kept apart from [`KNOWNS`]: a store made for each such check and dropped after it took a
/// Mathlib-heavy file's checks a tenth of its page faults (10 of its 116 checks, perf-daemon).
static KNOWNS_THEOREMS: lean_obj::session::SessionLocal<Mutex<Vec<Box<Known>>>> =
    lean_obj::session::SessionLocal::new();

/// Runs `f` for a check in `env` with a store from [`KNOWNS`] (one of `env`'s imports when one
/// is free, a new one when none is), given back after it, unless it grew past
/// [`Known::too_big`].
fn with_known_for<T>(env: &Environment, f: impl FnOnce(&mut Known) -> T) -> T {
    with_known_in(&KNOWNS.get(), false, None, Some(env), f)
}

/// [`with_known_for`] with a store of `pool`, whose stores load theorems' values when `theorems`:
/// the store numbered `prefer` when it is free (a Step 3 arena's overlay is on it,
/// [`with_persistent_meta_checker`]), else the last given back of those holding the imports of
/// `env` (spec 014 FR15), else the first given back of the others. A store of other imports
/// starts afresh ([`adopt_imports`]: a new store, its imported constants decoded again): taking
/// the last one given back whatever its imports, the checks of a process whose files have
/// different imports (an in-process Lake build's speculative checks) emptied a store at nearly
/// every check, a new store (8 MB of zeroed tables and chunks) each time.
fn with_known_in<T>(
    pool: &Mutex<Vec<Box<Known>>>,
    theorems: bool,
    prefer: Option<u64>,
    env: Option<&Environment>,
    f: impl FnOnce(&mut Known) -> T,
) -> T {
    let imports = env.map(Environment::imports_identity);
    let free = take_free(
        &mut pool.lock().unwrap_or_else(|e| e.into_inner()),
        prefer,
        imports.as_ref(),
    );
    let mut known = free.unwrap_or_else(|| Box::new(Known::new(theorems)));
    let r = f(&mut known);
    known.memo.collect_grown();
    if known.too_big() {
        if let Some(t) = log_all() {
            t.write(&format!(
                "slean-kernel: a store dropped: exprs={} kept={}\n",
                known.store.as_ref().map_or(0, |s| s.expr_capacity()),
                known.memo.keep.len()
            ));
        }
    } else {
        pool.lock().unwrap_or_else(|e| e.into_inner()).push(known);
    }
    r
}

/// The store [`with_known_in`] takes from the free ones `p` (in the order they were given back):
/// the one numbered `prefer`, else the last one of `imports`, else the first one (of other
/// imports), else, with no imports to match, the last one.
fn take_free(
    p: &mut Vec<Box<Known>>,
    prefer: Option<u64>,
    imports: Option<&Obj>,
) -> Option<Box<Known>> {
    let same = |k: &Box<Known>| {
        imports.is_some_and(|i| k.imports.as_ref().is_some_and(|m| m.get().ptr_eq(i)))
    };
    let at = prefer
        .and_then(|id| p.iter().position(|k| k.id == id))
        .or_else(|| p.iter().rposition(same));
    match at {
        Some(i) => Some(p.swap_remove(i)),
        None if imports.is_some() && !p.is_empty() => Some(p.remove(0)),
        None => p.pop(),
    }
}

/// The most expressions a pooled store holds, and the most objects of this file its memo keeps
/// alive, before it is dropped for a new one: a long-lived process (the language server's file
/// workers, the REPL) elaborates version after version of its files, whose constants the checks
/// load and keep (its memo lets go of the objects only it holds, [`Memo::collect`], but not the
/// terms decoded into the store). A batch elaboration's stores stay far below (lean-bench
/// generated-data-heavy: 0.57 M expressions over all its stores; Mathlib's
/// `RingTheory.LaurentSeries`: 0.12 M).
const STORE_EXPRS_MAX: u32 = 1 << 22;
const KEPT_MAX: usize = 1 << 20;

impl Known {
    /// Whether this store is past what a pooled store may hold ([`STORE_EXPRS_MAX`],
    /// [`KEPT_MAX`]).
    fn too_big(&self) -> bool {
        self.store
            .as_ref()
            .is_some_and(|s| s.expr_capacity() > STORE_EXPRS_MAX)
            || self.memo.keep.len() > KEPT_MAX
    }
}
impl Known {
    fn new(theorems: bool) -> Known {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Known {
            id: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            thaws: 0,
            // With the kernel's names, which every checker on it then copies (spec 014 FR58).
            store: Some(slean_kernel::names::Names::new_store().freeze()),
            theorems,
            memo: Memo::default(),
            kvt: Default::default(),
            env: slean_kernel::Env::new(),
            objs: FxHashMap::default(),
            buffers: cache_access::SharedBuffers::default(),
            builtins: false,
            epoch: regions_epoch(),
            locals: Vec::new(),
            persist: Vec::new(),
            locals_held: FxHashMap::default(),
            serials: FxHashMap::default(),
            next_serial: 0,
            locals_next: Vec::new(),
            values_next: Vec::new(),
            names: Default::default(),
            imports: None,
        }
    }

    /// What a check loaded, for the store before the next check: the imported constants', this
    /// file's constants' and the asked values' objects, marked multi-threaded (the stores go from
    /// one checking thread to another, [`KNOWNS`]).
    fn keep_loaded(&mut self, imported: Vec<Obj>, fresh: Vec<(Obj, Obj)>, asked: Vec<(Obj, Obj)>) {
        let pair = |(n, o): (Obj, Obj)| (lean_obj::Shared::new(n), lean_obj::Shared::new(o));
        self.persist
            .extend(imported.into_iter().map(lean_obj::Shared::new));
        self.locals_next.extend(fresh.into_iter().map(pair));
        self.values_next.extend(asked.into_iter().map(pair));
    }
}

/// The fast kernel's verdict on adding `d` to `env` under cache policy `P`.
fn check_with_policy<P: cache_access::CachePolicy>(env: &Environment, d: &LDecl) -> Verdict {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot && env.is_quot_initialized() {
        return Verdict::Accept;
    }
    let v = with_known_for(env, |known| check_with::<P>(known, env, d, kind));
    match v {
        // A check without the values of theorems can miss an unfolding Lean's kernel does: a
        // rejection is checked again with every value (once, from scratch; rejections are rare).
        Verdict::Reject(_) => {
            with_known_in(&KNOWNS_THEOREMS.get(), true, None, Some(env), |known| {
                check_with::<P>(known, env, d, kind)
            })
        }
        v => v,
    }
}

fn check_with<P: cache_access::CachePolicy>(
    known: &mut Known,
    env: &Environment,
    d: &LDecl,
    kind: DeclKind,
) -> Verdict {
    let t0 = Instant::now();
    let decoded = prepare(known, env, d);
    let t_decode = t0.elapsed();
    let setup = std::cell::Cell::new(std::time::Duration::ZERO);
    let skip = match decoded {
        Ok(x) => x,
        Err(v) => return v,
    };
    let buffers = P::checkout(known);
    let frozen = known.store.as_ref().expect("frozen");
    let env_ref = &known.env;
    let theorems = known.theorems;
    // spec 014 FR15: the constants the check names beyond its own, loaded when it needs one.
    let loading = slean_kernel::Loading::new(Loader::new(
        env,
        theorems,
        &skip,
        &known.locals_held,
        &known.serials,
        &known.objs,
        &known.names,
        &known.kvt,
        &known.memo,
    ));
    let quot = kind == DeclKind::Quot;
    // Whether Lean's kernel's check goes past the recursion depth (spec 014 FR31).
    let too_deep = std::cell::Cell::new(false);
    UNSUPPORTED.with(|c| c.set(None));
    REJECTION.with(|r| *r.borrow_mut() = None);
    // On this thread: Lean's threads have 1 GB stacks, and a thread per declaration cost more than
    // most checks (its start, its runtime heap, its scheduling on a loaded machine). A check that
    // needs more stack than is left declines.
    let room =
        crate::interrupt::stack_available().saturating_sub(slean_kernel::limits::STACK_MARGIN);
    let run = || -> (slean_kernel::R<()>, Option<slean_kernel::nbe::Buffers>, Option<String>) {
                    if room < slean_kernel::limits::STACK_MARGIN {
                        return (
                            slean_kernel::error::decline(slean_kernel::nbe::OUT_OF_STACK),
                            Some(buffers),
                            None,
                        );
                    }
                    if kind == DeclKind::Inductive || quot {
                        // spec 014 FR9: the worker's block checker builds what the block
                        // generates, on the evaluation-based kernel.
                        let mut w =
                            slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                                frozen, env_ref, buffers, &loading,
                            );
                        w.set_stack_room(room);
                        w.set_limits(
                            crate::interrupt::heartbeat_budget().map(|h| h as u64),
                            Some(crate::interrupt::cancel_requested),
                        );
                        let r = if quot {
                            w.add_quot()
                        } else {
                            w.add_inductive_decoded(|local| {
                                decode_own_into(d, theorems, &known.memo, local)
                                    .1
                                    .expect("an inductive block")
                            })
                        };
                        return (r.map(|_| ()), Some(w.into_buffers()), None);
                    }
                    let t1 = Instant::now();
                    let mut w = slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                        frozen, env_ref, buffers, &loading,
                    );
                    w.set_stack_room(room);
                    // A runaway check stops (past the scope's heartbeat limit, counted in
                    // slean-kernel's steps) and a cancelled one too, both without a verdict: the
                    // reference then times out or stops as Lean does.
                    w.set_limits(
                        crate::interrupt::heartbeat_budget().map(|h| h as u64),
                        Some(crate::interrupt::cancel_requested),
                    );
                    setup.set(t1.elapsed());
                    // The declaration's constants, decoded into the worker's overlay at orders 1..
                    // (index 0 is never checked), and gone with the check.
                    let count = UNFOLDS.with(|u| u.borrow().is_some());
                    if count {
                        w.count_unfolds();
                    }
                    // The declaration's metadata, by the markers its decoding gave them, for the
                    // terms of its exception (spec 014 FR31).
                    let mut kvs: Vec<Obj> = Vec::new();
                    let mut fvars: Vec<(u32, NameId)> = Vec::new();
                    let r = w.check_decoded(|local| {
                        let mut dec = Dec::new(local, Memo::default(), theorems);
                        dec.scratch = true;
                        dec.base = Some(&known.memo);
                        dec.mdatas = Some((Vec::new(), FxHashMap::default()));
                        let (own, _) = decode_own(d, &mut dec);
                        too_deep.set(dec.past_the_depth_limit(&own));
                        if let Some(why) = dec.unsupported {
                            UNSUPPORTED.with(|c| c.set(Some(why)));
                        }
                        kvs = dec.mdatas.take().map(|(v, _)| v).unwrap_or_default();
                        fvars = dec.m.fvars.iter().map(|(&n, &i)| (i, n)).collect();
                        let mut decls = vec![own[0].clone()];
                        decls.extend(own);
                        decls
                    });
                    if count {
                        let mut named = Vec::new();
                        for (counts, st) in w.take_unfolds() {
                            named.extend(named_counts(st, &counts));
                        }
                        UNFOLDS.with(|u| *u.borrow_mut() = Some(named));
                    }
                    // spec 014 FR31: a declaration's own exception (its type mismatch, a theorem's type
                    // that is not a proposition, a metavariable or free variable in it) is Lean's, its
                    // terms encoded now: a program can match on its kind (Lean v4.37's
                    // tests/elab/12520_1).
                    if let Err(e) = &r
                        && e.failure == slean_kernel::Failure::Reject
                        && let Some(rej) = e.detail.as_deref()
                    {
                        let parts = (FxHashMap::default(), std::mem::take(&mut kvs), &known.kvt);
                        let lean =
                            encode_rejection(env, Some(d), w.terms(), &e.msg, rej, parts, None, &fvars);
                        REJECTION.with(|r| *r.borrow_mut() = lean);
                    }
                    (r, Some(w.into_buffers()), None)
    };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
    let total = t0.elapsed();
    PHASES.with(|p| {
        p.set([
            ms(t_decode),
            ms(setup.get()),
            ms(total.saturating_sub(t_decode + setup.get())),
        ])
    });
    // The imported constants the check loaded go to the store before the next.
    LOADED.with(|n| n.set(loading.loaded()));
    VALUES.with(|n| n.set(loading.loader().values.get()));
    HELD.with(|n| n.set(known.objs.len()));
    STORE.with(|n| n.set(frozen.expr_capacity() as usize));
    KEPT.with(|n| n.set(known.memo.keep.len()));
    let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
    let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
    let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
    drop(loading);
    P::record_loaded(known, imported, fresh, asked);
    let r = match r {
        Ok((r, buffers, mismatch)) => {
            // What one large check grew the buffers to is not kept for every check after it.
            P::checkin(known, buffers);
            if let Some(m) = mismatch {
                log_line(&format!(
                    "slean-kernel inductive mismatch: {}: {m}",
                    decl_label(d)
                ));
            }
            r
        }
        Err(p) => std::panic::resume_unwind(p),
    };
    if too_deep.get() {
        return Verdict::Decline(TOO_DEEP.into());
    }
    if let Some(why) = UNSUPPORTED.with(|c| c.get()) {
        return Verdict::Unsupported(why);
    }
    match r {
        Ok(()) => Verdict::Accept,
        Err(e) => match e.failure {
            slean_kernel::Failure::Reject => Verdict::Reject(e.msg.clone()),
            slean_kernel::Failure::Decline => Verdict::Decline(e.msg.clone()),
        },
    }
}

/// Brings `known` up to date for a check of `d` (into the store): the constants
/// slean-kernel builds terms with and those earlier checks loaded; the names `d` declares, which
/// the loader leaves out, as the set it returns; a verdict when one is known without checking.
/// `d`'s own terms are not decoded here: the checker decodes them into its overlay for the check
/// ([`decode_own`]), and they go with it.
fn decode(
    env: &Environment,
    d: &LDecl,
    store: &Store,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let mut b = store.builder();
    let kvt = known.kvt.clone();
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    dec.values = false;
    dec.kvt = Some(&kvt);
    let r = decode_with(env, d, &mut dec, known);
    known.memo = std::mem::take(&mut dec.m);
    drop(dec);
    // The builder reserved blocks of ids (up to 1,024 expressions): what this check did not use
    // goes back, so that the frozen store keeps no zeroed slots for it.
    b.give_back();
    r
}

/// The names of the constants `d` declares: an inductive block's types, their recursors and
/// constructors; the quotient package's four.
fn own_names(d: &LDecl) -> Vec<Name> {
    match d.view() {
        LDeclView::QuotDecl => QUOT_NAMES.iter().map(|p| mk_name(p)).collect(),
        LDeclView::MutualDefnDecl { defns } => defns
            .iter()
            .map(|v| v.to_constant_val().name().clone())
            .collect(),
        LDeclView::InductDecl { types, .. } => {
            let mut names = Vec::new();
            for t in types.iter() {
                names.push(t.name().clone());
                names.push(Name::str(t.name().clone(), LString::new("rec")));
                for c in t.ctors().iter() {
                    names.push(c.name().clone());
                }
            }
            names
        }
        _ => vec![
            decl_cval(d)
                .expect("a declaration of one constant")
                .name()
                .clone(),
        ],
    }
}

/// Decodes `d`'s own constants, or its inductive block, with `dec` (spec 014 FR15: into the
/// checker's overlay, with a memo of their own, the terms gone with the check: keeping every
/// declaration's terms for the rest of the file only grew the process). Nothing for the quotient
/// package, whose constants slean-kernel builds.
#[allow(clippy::type_complexity)]
fn decode_own<B: TermsMut>(
    d: &LDecl,
    dec: &mut Dec<'_, B>,
) -> (
    Vec<ExportDecl>,
    Option<slean_kernel::nbe::inductive::IndDecl>,
) {
    let mut own: Vec<ExportDecl> = Vec::new();
    let mut ind: Option<slean_kernel::nbe::inductive::IndDecl> = None;
    match d.view() {
        LDeclView::AxiomDecl { val } => {
            own.push(ExportDecl::Constant(ConstantInfo::Axiom(td::AxiomVal {
                cval: dec.cval(val.to_constant_val()),
                is_unsafe: val.is_unsafe(),
            })));
        }
        LDeclView::DefnDecl { val } => {
            let mut v = dec.defn(val, true);
            // `add_definition` checks a partial definition as a safe one, alone (`check_definition`:
            // the safe mode, itself not visible); slean-kernel's partial mode is `add_mutual`'s.
            if v.safety == td::DefinitionSafety::Partial {
                v.safety = td::DefinitionSafety::Safe;
            }
            own.push(ExportDecl::Constant(ConstantInfo::Defn(v)));
        }
        LDeclView::ThmDecl { val } => {
            let cval = dec.cval(val.to_constant_val());
            own.push(ExportDecl::Constant(ConstantInfo::Thm(td::TheoremVal {
                cval,
                value: dec.expr(val.value()),
                all: dec.const_names(val.all()),
            })));
        }
        LDeclView::OpaqueDecl { val } => {
            let cval = dec.cval(val.to_constant_val());
            own.push(ExportDecl::Constant(ConstantInfo::Opaque(td::OpaqueVal {
                cval,
                value: dec.expr(val.value()),
                is_unsafe: val.is_unsafe(),
                all: dec.const_names(val.all()),
            })));
        }
        LDeclView::MutualDefnDecl { defns } => {
            // `add_mutual` adds every member of the block before it checks any value, whatever
            // the members' `all` say: Mathlib's `compile_inductive` gives its partial
            // definitions (`Foo.rec✝`, `Foo.rec_1✝`, calling each other) their inductive types'
            // `all`, where slean-kernel looks for a partial definition's block.
            let block: Vec<NameId> = defns
                .iter()
                .map(|v| dec.const_name(v.to_constant_val().name()))
                .collect();
            for v in defns.iter() {
                let mut d = dec.defn(v, true);
                d.all = block.clone();
                own.push(ExportDecl::Constant(ConstantInfo::Defn(d)));
            }
        }
        LDeclView::InductDecl {
            lparams,
            nparams,
            types,
            is_unsafe,
        } => {
            let lparams = dec.names(lparams);
            let nparams = dec.index(nparams);
            let mut tys = Vec::new();
            for t in types.iter() {
                let mut ctors = Vec::new();
                for c in t.ctors().iter() {
                    ctors.push(slean_kernel::nbe::inductive::IndCtor {
                        name: dec.const_name(c.name()),
                        ty: dec.expr(c.r#type()),
                    });
                }
                tys.push(slean_kernel::nbe::inductive::IndType {
                    name: dec.const_name(t.name()),
                    ty: dec.expr(t.r#type()),
                    ctors,
                    // Lean v4.36's declarations have no flags (spec 014 FR27).
                });
            }
            ind = Some(slean_kernel::nbe::inductive::IndDecl {
                lparams,
                nparams,
                types: tys,
                is_unsafe,
            });
        }
        _ => {}
    }
    (own, ind)
}

impl<B: TermsMut> Dec<'_, B> {
    /// Whether Lean's kernel's calls to check `own`, the declaration just decoded, are nested past the
    /// scope's recursion depth ([`crate::depth`]): its types, then its values, as Lean checks them.
    fn past_the_depth_limit(&mut self, own: &[ExportDecl]) -> bool {
        let Some(limit) = crate::interrupt::rec_depth_budget() else {
            return false;
        };
        if usize::from(self.nested) < limit.min(usize::from(u8::MAX)) {
            return false;
        }
        let constants = || {
            own.iter().filter_map(|d| match d {
                ExportDecl::Constant(c) => Some(c),
                ExportDecl::Inductive { .. } => None,
            })
        };
        let types = constants().map(|c| c.cval().ty);
        let mut terms: Vec<ExprId> = types.chain(constants().filter_map(|c| c.value())).collect();
        terms.retain(|&e| e != ExprId::NONE);
        crate::depth::past_limit(self.b, &terms, limit)
    }
}

/// [`decode_own`] into a checker's overlay.
#[allow(clippy::type_complexity)]
fn decode_own_into(
    d: &LDecl,
    theorems: bool,
    base: &Memo,
    local: &mut slean_term::Local<'_>,
) -> (
    Vec<ExportDecl>,
    Option<slean_kernel::nbe::inductive::IndDecl>,
) {
    let mut dec = Dec::new(local, Memo::scratch(), theorems);
    dec.scratch = true;
    dec.base = Some(base);
    let r = decode_own(d, &mut dec);
    if let Some(why) = dec.unsupported {
        UNSUPPORTED.with(|c| c.set(Some(why)));
    }
    std::mem::take(&mut dec.m).give_back();
    r
}

/// Why a check whose terms hold a natural number literal with a negative number is refused
/// ([`Dec::unsupported`], DIFFERENCES.md).
const NEGATIVE_LITERAL: &str = "a natural number literal holding a negative number";
/// The checker's ids of the free variables a query's terms hold and its context does not declare
/// ([`Dec::outside`]): past any variable the checker makes.
const OUTSIDE_FVARS: u32 = 1 << 30;
/// Why a query whose terms hold a metavariable is refused (DIFFERENCES.md).
const QUERY_MVAR: &str = "a metavariable in a query";
/// Why a check whose terms hold a name with a number past 2^64 is refused
/// ([`Dec::unsupported`], DIFFERENCES.md).
const BIG_NAME_NUMBER: &str = "a name with a number past 2^64";
/// The projection index of every index from 2^32 - 1 on ([`Dec::proj_index`]).
const BIG_PROJ: u32 = u32::MAX;
/// Why a check whose terms hold an index or a count past 2^32 is refused
/// ([`Dec::unsupported`], DIFFERENCES.md).
const BIG_INDEX: &str = "an index or a count past 2^32";
/// Why a check whose terms hold a string of 2^32 - 1 bytes or more is refused
/// ([`Dec::unsupported`], DIFFERENCES.md).
const BIG_STRING: &str = "a string of 4 GiB or more";
/// Single-byte marker reserved exclusively for `Dec::const_name(Name.anonymous)` (spec 014 FR20).
/// Every non-anonymous Lean `Name` whose root string segment starts with `'\0'` is encoded by
/// [`Dec::name`] with an extra leading `'\0'` (length >= 2), forming a total collision-free
/// bijection between all Lean `Name`s and `slean-term` `NameId`s.
const ANON_CONST_MARKER: &str = "\0";

/// `add_mutual`'s own checks of a mutual block (`Declaration.mutualDefnDecl`), made by the bridge
/// in Lean's order with Lean's messages (spec 014 FR31; `src/kernel/environment.cpp` of Lean
/// v4.36.0): the block's emptiness and safety, then each member's safety, universe parameters,
/// name and header. A header naming a member is one Lean's kernel rejects: `add_mutual` checks
/// every member's type before any member is visible, where slean-kernel checks the members one
/// after another, the ones before visible (its `check_decl`, spec 014 FR20). The rest of a header,
/// and the values, are the fast kernel's.
fn mutual_rejection(env: &Environment, defns: &List<LDefn>) -> Option<Refusal> {
    let other = |m: &str| Some(Refusal::Other(format!("invalid mutual definition, {m}")));
    let members: Vec<&LDefn> = defns.iter().collect();
    let Some(first) = members.first() else {
        return Some(Refusal::Other("invalid empty mutual definition".into()));
    };
    let safety = first.safety();
    if safety == LSafety::Safe {
        return other("declaration is not tagged as unsafe/partial");
    }
    let names: Vec<&Name> = members.iter().map(|v| v.to_constant_val().name()).collect();
    for (j, v) in members.iter().enumerate() {
        let c = v.to_constant_val();
        if v.safety() != safety {
            return other("declarations must have the same safety annotation");
        }
        if !crate::environment::names_eq(c.level_params(), first.to_constant_val().level_params()) {
            return other("declarations must have the same universe level parameters");
        }
        let n = c.name();
        if names[..j].iter().any(|m| *m == n) {
            let n = crate::name::name_to_string(n);
            return other(&format!("duplicate declaration name '{n}'"));
        }
        if env.find(n).is_some() {
            return Some(Refusal::AlreadyDeclared(n.clone()));
        }
        if let Some(m) = named_member(c.r#type(), &names) {
            return Some(Refusal::UnknownConstant(m.clone()));
        }
    }
    None
}

/// The first of `names` `e` holds a constant of (each node visited once).
fn named_member<'a>(e: &Expr, names: &[&'a Name]) -> Option<&'a Name> {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e.obj().addr()) {
            continue;
        }
        match e.view() {
            LExprView::Const { decl_name, .. } => {
                if let Some(m) = names.iter().find(|m| **m == decl_name) {
                    return Some(m);
                }
            }
            LExprView::App { r#fn, arg } => stack.extend([r#fn, arg]),
            LExprView::Lam {
                binder_type, body, ..
            }
            | LExprView::ForallE {
                binder_type, body, ..
            } => stack.extend([binder_type, body]),
            LExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => stack.extend([r#type, value, body]),
            LExprView::Mdata { expr, .. } => stack.push(expr),
            LExprView::Proj { r#struct, .. } => stack.push(r#struct),
            _ => {}
        }
    }
    None
}

/// A declaration whose check by Lean's kernel goes past the scope's recursion depth
/// ([`Dec::past_the_depth_limit`], spec 014 FR31): `deepRecursion`. (spec 001 DEC-6: slean-kernel
/// may meet its own stack's end sooner, or pass where Lean's kernel's reductions meet the limit.)
const TOO_DEEP: &str = "a term nested past the scope's recursion depth";

fn decode_with<B: TermsMut>(
    env: &Environment,
    d: &LDecl,
    dec: &mut Dec<'_, B>,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let own_names = own_names(d);
    // spec 014 FR31: a mutual block's own checks, in Lean's order and with its messages.
    if let LDeclView::MutualDefnDecl { defns } = d.view()
        && let Some(r) = mutual_rejection(env, defns)
    {
        return Err(Verdict::Refused(r));
    }
    // A name the environment already has: Lean's kernel rejects the declaration, before it looks at
    // anything else of it. Of an inductive block (and the quotient package) it looks at each name
    // among the block's other checks, and a name the block itself declares twice is refused there
    // too: slean-kernel does as it does, and finds a constant the environment has.
    let block = matches!(d.view(), LDeclView::InductDecl { .. } | LDeclView::QuotDecl);
    let mut skip: FxHashSet<NameId> = FxHashSet::default();
    for n in &own_names {
        if env.find(n).is_none() {
            skip.insert(dec.const_name(n));
        } else if !block {
            return Err(Verdict::Refused(Refusal::AlreadyDeclared(n.clone())));
        }
    }
    // A constant decoded for an earlier declaration under one of these names (one the elaborator
    // added then took back) is out of reach.
    for &n in &skip {
        if known.objs.remove(&n).is_some() {
            known.env.hide(n);
            known.builtins = false;
        }
    }
    bring_base(env, dec, known, skip)
}

/// The rest of [`decode_with`], and what a query decodes ([`decode_query`]): the constants
/// slean-kernel builds terms with and those earlier checks loaded, into the store, but those of
/// `skip` (the names the declaration declares).
fn bring_base<B: TermsMut>(
    env: &Environment,
    dec: &mut Dec<'_, B>,
    known: &mut Known,
    skip: FxHashSet<NameId>,
) -> Result<FxHashSet<NameId>, Verdict> {
    // spec 014 FR15: the constants the declaration names are loaded when its check first needs one
    // ([`Loader`], inductive blocks' through slean-kernel's block checker): only the constants
    // slean-kernel builds terms with, and those earlier checks loaded, are decoded here, without
    // what they name.
    dec.pending.clear();
    dec.queued.clear();
    // The constants slean-kernel builds terms with, until every one is known.
    let builtins: Vec<NameId> = if known.builtins {
        Vec::new()
    } else {
        BUILTINS
            .iter()
            .map(|path| {
                let n = mk_name(path);
                sink_const(&n);
                dec.queue_name(&n);
                dec.name(&n)
            })
            .collect()
    };
    for n in std::mem::take(&mut known.persist) {
        dec.queue_name(Name::cast_ref(n.get()));
    }
    dec.bring_queued(env, known, &skip);
    // This file's constants the last checks loaded go to the store, for the checks after this one
    // to load from it while their environment holds the same objects.
    for (n, o) in std::mem::take(&mut known.locals_next) {
        let id = dec.name(Name::cast_ref(n.get()));
        if skip.contains(&id) {
            continue;
        }
        let c = dec.constant(LInfo::cast_ref(o.get()));
        known.locals_held.insert(id, (o, c));
        known.next_serial += 1;
        known.serials.insert(id, known.next_serial);
    }
    // The values the last checks' kernel asked for go to the store with their constants' records,
    // for the checks after this one to unfold them without decoding them again: a value the
    // kernel needed once it tends to need again, and most it never needs.
    for (n, o) in std::mem::take(&mut known.values_next) {
        let id = dec.name(Name::cast_ref(n.get()));
        if skip.contains(&id) {
            continue;
        }
        let imported = known
            .objs
            .get(&id)
            .is_some_and(|(h, is_imp)| *is_imp && h.get().ptr_eq(o.get()));
        let local = known
            .locals_held
            .get(&id)
            .is_some_and(|(h, _)| h.get().ptr_eq(o.get()));
        if !imported && !local {
            continue;
        }
        let Some(value) = info_value(LInfo::cast_ref(o.get())) else {
            continue;
        };
        let value = dec.expr(value);
        if imported {
            if let Some(e) = known.env.get(id) {
                let mut c = e.info.clone();
                set_value(&mut c, value);
                known.env.replace(c);
            }
        } else if let Some((_, c)) = known.locals_held.get_mut(&id) {
            set_value(c, value);
        }
    }
    dec.pending.clear();
    if !known.builtins && builtins.iter().all(|n| known.objs.contains_key(n)) {
        known.builtins = true;
    }
    Ok(skip)
}

/// `c`'s value, for a definition, theorem or opaque constant.
fn set_value(c: &mut ConstantInfo, value: ExprId) {
    match c {
        ConstantInfo::Defn(d) => d.value = value,
        ConstantInfo::Thm(t) => t.value = value,
        ConstantInfo::Opaque(o) => o.value = value,
        _ => {}
    }
}

/// Lean objects for slean-term terms: the constants slean-kernel generates for an inductive
/// declaration, added to the environment by the fast kernel (spec 014 FR15). `None` for a
/// term Lean's generated constants never hold (free variables, metavariables, metadata, numerals
/// past 2^64).
pub(crate) struct Enc<'t, T: Terms> {
    t: &'t T,
    names: FxHashMap<NameId, Name>,
    levels: FxHashMap<LevelId, Level>,
    exprs: FxHashMap<ExprId, Expr>,
    /// The objects of the free variables a query's answer may hold, by the checker's variable
    /// ([`kernel_query`]).
    fvars: FxHashMap<u32, Expr>,
    /// The metadata objects of the decoded terms, by the markers [`Dec::mdatas`] gave them.
    mdatas: Vec<Obj>,
    /// The store's and the loaded constants' metadata objects ([`KvTable`]).
    kvt: Option<&'t SharedKvTable>,
}

impl<'t, T: Terms> Enc<'t, T> {
    pub(crate) fn new(t: &'t T) -> Self {
        Enc {
            t,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            exprs: FxHashMap::default(),
            fvars: FxHashMap::default(),
            mdatas: Vec::new(),
            kvt: None,
        }
    }

    pub(crate) fn name(&mut self, n: NameId) -> Name {
        if let Some(o) = self.names.get(&n) {
            return o.clone();
        }
        let o = match self.t.name_view(n) {
            NameView::Anonymous => Name::anonymous(),
            NameView::Str(NameId::ANONYMOUS, s) => decode_root_str(self.t.str(s)),
            NameView::Str(p, s) => {
                let p = self.name(p);
                Name::str(p, LString::new(self.t.str(s)))
            }
            NameView::Num(p, k) => {
                let p = self.name(p);
                Name::num(p, lean_obj::Nat::from_u64(k))
            }
        };
        self.names.insert(n, o.clone());
        o
    }

    fn names(&mut self, ns: &[NameId]) -> List<Name> {
        let v: Vec<Name> = ns.iter().map(|&n| self.name(n)).collect();
        List::from_vec(v)
    }

    fn level(&mut self, l: LevelId) -> Option<Level> {
        if let Some(o) = self.levels.get(&l) {
            return Some(o.clone());
        }
        let o = match self.t.level_view(l) {
            LevelView::Zero => Level::zero(),
            LevelView::Succ(a) => Level::succ(self.level(a)?),
            LevelView::Max(a, b) => {
                let (a, b) = (self.level(a)?, self.level(b)?);
                Level::max(a, b)
            }
            LevelView::IMax(a, b) => {
                let (a, b) = (self.level(a)?, self.level(b)?);
                Level::imax(a, b)
            }
            LevelView::Param(n) => Level::param(self.name(n)),
            LevelView::MVar(_) => return None,
        };
        self.levels.insert(l, o.clone());
        Some(o)
    }

    fn levels(&mut self, ls: slean_term::LevelsId) -> Option<List<Level>> {
        let ids = self.t.levels(ls).to_vec();
        let mut v = Vec::with_capacity(ids.len());
        for l in ids {
            v.push(self.level(l)?);
        }
        Some(List::from_vec(v))
    }

    fn binder(bi: TBinderInfo) -> LBinderInfo {
        match bi {
            TBinderInfo::Default => LBinderInfo::Default,
            TBinderInfo::Implicit => LBinderInfo::Implicit,
            TBinderInfo::StrictImplicit => LBinderInfo::StrictImplicit,
            TBinderInfo::InstImplicit => LBinderInfo::InstImplicit,
        }
    }

    /// Children first, with an explicit stack (generated types nest as deep as their inputs).
    fn expr(&mut self, root: ExprId) -> Option<Expr> {
        let mut stack = vec![(root, false)];
        while let Some((e, expanded)) = stack.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let v = self.t.expr_view(e);
            if !expanded {
                stack.push((e, true));
                match v {
                    ExprView::App(f, a) => {
                        stack.push((a, false));
                        stack.push((f, false));
                    }
                    ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                        stack.push((b, false));
                        stack.push((t, false));
                    }
                    ExprView::Let(_, t, val, b, _) => {
                        stack.push((b, false));
                        stack.push((val, false));
                        stack.push((t, false));
                    }
                    ExprView::Proj(_, _, s) => stack.push((s, false)),
                    ExprView::MData(_, x) => stack.push((x, false)),
                    _ => {}
                }
                continue;
            }
            let get = |m: &FxHashMap<ExprId, Expr>, x: ExprId| m.get(&x).cloned();
            let nat_lit = |n: lean_obj::Nat| Expr::lit(lean_types::lean::expr::Literal::nat_val(n));
            let o = match v {
                ExprView::BVar(i) => Expr::bvar(lean_obj::Nat::from_u64(u64::from(i))),
                ExprView::Sort(l) => Expr::sort(self.level(l)?),
                ExprView::Const(c, ls) => {
                    let n = self.name(c);
                    Expr::r#const(n, self.levels(ls)?)
                }
                ExprView::App(f, a) => Expr::app(get(&self.exprs, f)?, get(&self.exprs, a)?),
                ExprView::Lam(n, t, b, bi) => {
                    let n = self.name(n);
                    Expr::lam(
                        n,
                        get(&self.exprs, t)?,
                        get(&self.exprs, b)?,
                        Self::binder(bi),
                    )
                }
                ExprView::Pi(n, t, b, bi) => {
                    let n = self.name(n);
                    Expr::forall_e(
                        n,
                        get(&self.exprs, t)?,
                        get(&self.exprs, b)?,
                        Self::binder(bi),
                    )
                }
                ExprView::Let(n, t, val, b, nondep) => {
                    let n = self.name(n);
                    Expr::let_e(
                        n,
                        get(&self.exprs, t)?,
                        get(&self.exprs, val)?,
                        get(&self.exprs, b)?,
                        nondep,
                    )
                }
                ExprView::NatSmall(k) => nat_lit(lean_obj::Nat::from_u64(k)),
                ExprView::NatBig(n) => {
                    let digits = self.t.nat(n).to_u64_digits();
                    nat_lit(lean_obj::Nat::from_limbs(&digits))
                }
                ExprView::Str(s) => Expr::lit(lean_types::lean::expr::Literal::str_val(
                    LString::new(self.t.str(s)),
                )),
                ExprView::Proj(s, i, x) => {
                    if i == BIG_PROJ {
                        return None;
                    }
                    let s = self.name(s);
                    Expr::proj(
                        s,
                        lean_obj::Nat::from_u64(u64::from(i)),
                        get(&self.exprs, x)?,
                    )
                }
                ExprView::FVar(FVarId(i)) => self.fvars.get(&i)?.clone(),
                ExprView::MData(m, x) => match self.t.mdata(m).0.as_slice() {
                    [(n, slean_term::DataValue::Nat(slean_term::NatValue::Small(k)))]
                        if *n == NameId::ANONYMOUS =>
                    {
                        let kv = if k & LOCAL_KV != 0 {
                            self.mdatas.get((k & !LOCAL_KV) as usize)?.clone()
                        } else {
                            self.kvt?
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .get(*k)?
                        };
                        Expr::mdata(lean_obj::Value::from_obj(kv), get(&self.exprs, x)?)
                    }
                    _ => return None,
                },
                _ => return None,
            };
            self.exprs.insert(e, o);
        }
        self.exprs.get(&root).cloned()
    }

    /// A constant as Lean's `ConstantInfo` (a generated one, or an export's: [`crate::exported_env`]).
    pub(crate) fn constant(&mut self, c: &ConstantInfo) -> Option<LInfo> {
        use lean_types::lean::declaration::{
            AxiomVal, ConstructorVal, InductiveVal, OpaqueVal, QuotVal, RecursorRule, RecursorVal,
            TheoremVal,
        };
        let cv = c.cval();
        let n = self.name(cv.name);
        let lps = self.names(&cv.level_params);
        let ty = self.expr(cv.ty)?;
        let nat = |x: u32| lean_obj::Nat::from_u64(u64::from(x));
        // The record's `ConstantVal` is made after the fields Lean's `mk*ValEx` takes, as its
        // allocations are ordered.
        Some(match c {
            ConstantInfo::Axiom(v) => {
                LInfo::axiom_info(AxiomVal::mk(LConstantVal::mk(n, lps, ty), v.is_unsafe))
            }
            ConstantInfo::Defn(v) => {
                let value = self.expr(v.value)?;
                let hints = match v.hints {
                    td::ReducibilityHints::Opaque => LHints::opaque(),
                    td::ReducibilityHints::Abbrev => LHints::abbrev(),
                    td::ReducibilityHints::Regular(h) => LHints::regular(h),
                };
                let safety = match v.safety {
                    td::DefinitionSafety::Unsafe => LSafety::Unsafe,
                    td::DefinitionSafety::Safe => LSafety::Safe,
                    td::DefinitionSafety::Partial => LSafety::Partial,
                };
                let all = self.names(&v.all);
                LInfo::defn_info(LDefn::mk(
                    LConstantVal::mk(n, lps, ty),
                    value,
                    hints,
                    safety,
                    all,
                ))
            }
            ConstantInfo::Thm(v) => {
                let value = self.expr(v.value)?;
                let all = self.names(&v.all);
                LInfo::thm_info(TheoremVal::mk(LConstantVal::mk(n, lps, ty), value, all))
            }
            ConstantInfo::Opaque(v) => {
                let value = self.expr(v.value)?;
                let all = self.names(&v.all);
                LInfo::opaque_info(OpaqueVal::mk(
                    LConstantVal::mk(n, lps, ty),
                    value,
                    v.is_unsafe,
                    all,
                ))
            }
            ConstantInfo::Induct(v) => {
                let all = self.names(&v.all);
                let ctors = self.names(&v.ctors);
                LInfo::induct_info(InductiveVal::mk(
                    LConstantVal::mk(n, lps, ty),
                    nat(v.num_params),
                    nat(v.num_indices),
                    all,
                    ctors,
                    nat(v.num_nested),
                    v.is_rec,
                    v.is_unsafe,
                    v.is_reflexive,
                ))
            }
            ConstantInfo::Ctor(v) => {
                let induct = self.name(v.induct);
                LInfo::ctor_info(ConstructorVal::mk(
                    LConstantVal::mk(n, lps, ty),
                    induct,
                    nat(v.cidx),
                    nat(v.num_params),
                    nat(v.num_fields),
                    v.is_unsafe,
                ))
            }
            ConstantInfo::Quot(v) => LInfo::quot_info(QuotVal::mk(
                LConstantVal::mk(n, lps, ty),
                match v.kind {
                    td::QuotKind::Type => LQuotKind::Type,
                    td::QuotKind::Ctor => LQuotKind::Ctor,
                    td::QuotKind::Lift => LQuotKind::Lift,
                    td::QuotKind::Ind => LQuotKind::Ind,
                },
            )),
            ConstantInfo::Rec(v) => {
                let all = self.names(&v.all);
                let mut rules = Vec::with_capacity(v.rules.len());
                for r in &v.rules {
                    let ctor = self.name(r.ctor);
                    let rhs = self.expr(r.rhs)?;
                    rules.push(RecursorRule::mk(ctor, nat(r.nfields), rhs));
                }
                let rules = List::from_vec(rules);
                LInfo::rec_info(RecursorVal::mk(
                    LConstantVal::mk(n, lps, ty),
                    all,
                    nat(v.num_params),
                    nat(v.num_indices),
                    nat(v.num_motives),
                    nat(v.num_minors),
                    rules,
                    v.k,
                    v.is_unsafe,
                ))
            }
        })
    }
}

/// Step 3 P2 (spec 027 FR22): runs `f` with a reference checker under `ctx` over the fast kernel's
/// store for `env`: its frozen base of decoded constants (for `env`'s imports, [`reset_for`]), a
/// fresh overlay, and a loader that decodes `env`'s other constants when the checker needs them,
/// asking `fallback` for a constant `env` lacks (one Meta's environment has that the kernel has
/// not received yet).
/// Nothing `f` decodes outlives it: the store is left as it was (nothing thawed, nothing kept for
/// the next check), and goes back to the pool. Used by slean-meta's shadow of its `whnf`.
pub fn with_meta_checker<C: slean_meta_arena::ctx::ReduceCtx, R>(
    env: &Environment,
    fallback: &dyn Fn(&Obj) -> Option<Obj>,
    ctx: C,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, C>) -> R,
) -> R {
    with_known_for(env, |known| {
        reset_for(known, env);
        if known.store.is_none() {
            *known = Known::new(known.theorems);
            known.imports = Some(lean_obj::Shared::new(env.imports_identity()));
        }
        let skip = FxHashSet::default();
        let frozen = known.store.as_ref().expect("a frozen store");
        let mut loader = Loader::new(
            env,
            known.theorems,
            &skip,
            &known.locals_held,
            &known.serials,
            &known.objs,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        loader.fallback = Some(fallback);
        let loading = slean_kernel::Loading::new(loader);
        let mut chk = slean_meta_arena::Checker::with_ctx(frozen, &known.env, ctx);
        chk.set_loader(&loading);
        let _kvt_guard = MetaKvtGuard::enter(known.kvt.clone());
        f(&mut chk)
    })
}

/// The room an emptied arena keeps for the next store's terms ([`with_persistent_meta_checker`]).
const ARENA_ROOM: usize = 1 << 16;

/// The Meta engine's arena between [`with_persistent_meta_checker`] calls: the checker's overlay
/// (the terms decoded or made in earlier calls) and the store it is on.
#[derive(Default)]
pub struct MetaArena {
    store: (u64, u64),
    parts: Option<(slean_term::LocalParts, slean_meta_arena::CheckerSeed)>,
}

impl MetaArena {
    /// The store the overlay is on, and its thaws (0: none yet). A caller's record of overlay
    /// ids holds while this stays the same.
    pub fn store_id(&self) -> (u64, u64) {
        self.store
    }
}

/// [`with_meta_checker`] on the overlay `arena` kept from earlier calls on the same store (a new
/// one when the store is another, was reset, or was thawed since: interning finds an object in
/// the store first, so an overlay must not hold what the store gained): what earlier calls
/// interned stays, with its ids.
/// `f` learns whether the overlay is the kept one (`false`: the caller's records of ids are void).
pub fn with_persistent_meta_checker<C: slean_meta_arena::ctx::ReduceCtx, R>(
    env: &Environment,
    fallback: &dyn Fn(&Obj) -> Option<Obj>,
    arena: &mut MetaArena,
    ctx: C,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, C>, bool) -> R,
) -> R {
    // The store the arena's overlay is on, when free: the overlay and the caller's records of it
    // are kept (another store empties them, and checks on other threads take and give back
    // stores between questions).
    let prefer = arena.parts.is_some().then_some(arena.store.0);
    with_known_in(&KNOWNS.get(), false, prefer, Some(env), |known| {
        reset_for(known, env);
        if known.store.is_none() {
            *known = Known::new(known.theorems);
            known.imports = Some(lean_obj::Shared::new(env.imports_identity()));
        }
        let skip = FxHashSet::default();
        let frozen = known.store.as_ref().expect("a frozen store");
        let mut loader = Loader::new(
            env,
            known.theorems,
            &skip,
            &known.locals_held,
            &known.serials,
            &known.objs,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        loader.fallback = Some(fallback);
        let loading = slean_kernel::Loading::new(loader);
        let same = arena.store == (known.id, known.thaws);
        let (kept, st, seed) = match arena.parts.take() {
            Some((p, seed)) if same => (true, slean_term::Local::from_parts(frozen, p), Some(seed)),
            // Another store's overlay: its ids mean nothing here. It is emptied (its room kept, up
            // to a bound) rather than dropped and made again.
            Some((p, _)) => {
                let mut st = slean_term::Local::from_parts(frozen, p);
                st.clear_and_shrink(ARENA_ROOM);
                (false, st, None)
            }
            None => (false, frozen.local(), None),
        };
        meta_locals_follow_overlay(kept);
        let mut chk = slean_meta_arena::Checker::with_ctx_on(st, &known.env, ctx, seed);
        chk.set_loader(&loading);
        let _kvt_guard = MetaKvtGuard::enter(known.kvt.clone());
        let r = f(&mut chk, kept);
        drop(_kvt_guard);
        let (st, seed) = chk.into_local();
        arena.parts = Some((st.into_parts(), seed));
        arena.store = (known.id, known.thaws);
        // The imported constants and the values this call decoded into the overlay go to the store
        // at the next check's thaw (which empties the overlay): the overlays after it find them
        // there instead of decoding them again.
        let locals = std::mem::take(&mut *loading.loader().locals_loaded.borrow_mut());
        META_LOCALS.with(|v| v.borrow_mut().extend(locals));
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        known.keep_loaded(imported, Vec::new(), asked);
        r
    })
}

/// Decodes `d` into `known` (its store thawed for the purpose and frozen again).
fn prepare(known: &mut Known, env: &Environment, d: &LDecl) -> Result<FxHashSet<NameId>, Verdict> {
    let t0 = Instant::now();
    let store = thaw_for(known, env);
    let t_thaw = t0.elapsed();
    let decoded = decode(env, d, &store, known);
    let t_decode = t0.elapsed();
    known.store = Some(store.freeze());
    let t_all = t0.elapsed();
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
    DECODE_PHASES.with(|p| {
        p.set([
            ms(t_thaw),
            ms(t_decode.saturating_sub(t_thaw)),
            ms(t_all.saturating_sub(t_decode)),
        ])
    });
    decoded
}

/// `known`'s store, thawed for a check in `env`: started afresh when regions were freed since or `env`
/// is of other imports, this file's constants the last check decoded dropped.
fn thaw_for(known: &mut Known, env: &Environment) -> Store {
    reset_for(known, env);
    known.thaws += 1;
    match known.store.take().map(Frozen::thaw) {
        Some(Ok(s)) => s,
        _ => {
            *known = Known::new(known.theorems);
            known
                .store
                .take()
                .expect("a new store")
                .thaw()
                .ok()
                .expect("a heap store thaws")
        }
    }
}

/// What `known` drops before it serves `env` (a check's [`thaw_for`], or [`with_meta_checker`]):
/// everything, when regions were freed since it was made or `env` is of other imports; else this
/// file's constants the last check decoded, which may be another elaboration branch's.
fn reset_for(known: &mut Known, env: &Environment) {
    // Regions freed since: start afresh (the old cache forgets its objects, [`Known`]'s drop).
    if known.epoch != regions_epoch() {
        *known = Known::new(known.theorems);
    }
    // A store holds the constants of one set of imports: a check uses an imported constant it
    // holds without asking the environment for it, so an environment of other imports (another
    // `importModules` or `mkEmptyEnvironment`: the REPL, a program's own environments) starts
    // afresh (spec 014 FR15).
    adopt_imports(known, env.imports_identity());
    // This file's constants the last check decoded go ([`Dec::bring`]): the environment of this
    // one may hold others under their names, which are loaded when needed.
    if !known.locals.is_empty() {
        for id in std::mem::take(&mut known.locals) {
            if known.objs.remove(&id).is_some() {
                known.env.hide(id);
            }
        }
        known.builtins = false;
    }
}

/// `known` for an environment of `imports` (`Environment::imports_identity`): as it is for its
/// own imports, afresh for others. A new store takes them as its own (spec 014 FR15): making
/// another one for it dropped the new one's tables, a store made and dropped for nothing each
/// time a store was made (14 of a Mathlib-heavy file's 24, perf-daemon).
fn adopt_imports(known: &mut Known, imports: Obj) {
    match &known.imports {
        Some(i) if i.get().ptr_eq(&imports) => {}
        None => known.imports = Some(lean_obj::Shared::new(imports)),
        Some(_) => {
            *known = Known::new(known.theorems);
            known.imports = Some(lean_obj::Shared::new(imports));
        }
    }
}

/// What slean-kernel makes of an inductive declaration when it decides.
enum IndOutcome {
    /// Checked, and its generated constants added to the environment.
    Added(Environment),
    /// Rejected, with Lean's exception from the check (spec 014 FR31).
    Rejected(Box<crate::exception::KernelError>),
    /// Stopped at one of Lean's kernel's limits, with its exception (a deterministic timeout,
    /// `deepRecursion`).
    Stopped(Box<crate::exception::KernelError>),
    /// Not decided, for this reason.
    Declined(String),
}

/// Checks the inductive declaration `d` (or the quotient package) with slean-kernel and adds the
/// constants it generates (spec 014 FR15), on this thread: Lean objects are made here. With
/// `unfolds`, the definitions both its checkers unfold go to the environment's diagnostics.
fn nbe_inductive(env: &Environment, d: &LDecl, unfolds: bool) -> IndOutcome {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot && env.is_quot_initialized() {
        return IndOutcome::Added(env.clone());
    }
    with_known_for(env, |known| {
        nbe_inductive_in::<cache_access::VerifiedCache>(known, env, d, unfolds)
    })
}

/// [`nbe_inductive`] with the store `known` and the buffers policy `P`.
fn nbe_inductive_in<P: cache_access::CachePolicy>(
    known: &mut Known,
    env: &Environment,
    d: &LDecl,
    unfolds: bool,
) -> IndOutcome {
    let kind = decl_kind(d);
    {
        let decoded = prepare(known, env, d);
        let skip = match decoded {
            Ok(skip) if matches!(kind, DeclKind::Inductive | DeclKind::Quot) => skip,
            Ok(_) => return IndOutcome::Declined("not an inductive block".into()),
            Err(Verdict::Refused(r)) => return IndOutcome::Rejected(r.exception(env)),
            Err(v) => return IndOutcome::Declined(format!("decoding: {}", v.label())),
        };
        let buffers = <P as cache_access::CachePolicy>::checkout(known);
        let Some(frozen) = known.store.as_ref() else {
            <P as cache_access::CachePolicy>::checkin(known, Some(buffers));
            return IndOutcome::Declined("no store".into());
        };
        // spec 014 FR15: the constants the block names, loaded when the check first needs one;
        // the block's own terms decoded into the checker's overlay, gone with the check.
        let theorems = known.theorems;
        UNSUPPORTED.with(|c| c.set(None));
        let loading = slean_kernel::Loading::new(Loader::new(
            env,
            theorems,
            &skip,
            &known.locals_held,
            &known.serials,
            &known.objs,
            &known.names,
            &known.kvt,
            &known.memo,
        ));
        let (outcome, buffers) = {
            // spec 014 FR9: the worker's block checker builds what the block generates, on the
            // evaluation-based kernel.
            let mut w = slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                frozen, &known.env, buffers, &loading,
            );
            // This thread's own stack, but a small buffer for the loader's calls into Lean (spec
            // 014 FR31): a check that needs more declines.
            let room = crate::interrupt::stack_available().saturating_sub(PORT_STACK_MARGIN);
            w.set_stack_room(room);
            w.set_limits(
                crate::interrupt::heartbeat_budget().map(|h| h as u64),
                Some(crate::interrupt::cancel_requested),
            );
            // Under diagnostics, the worker counts the definitions it unfolds (spec 014 FR15).
            if unfolds {
                w.count_unfolds();
            }
            // The block's metadata, for the generated constants that hold it (a constructor's type
            // with a `match`, its recursor's minor premise).
            let mut kvs: Vec<Obj> = Vec::new();
            let mut fvars: Vec<(u32, NameId)> = Vec::new();
            let decode = |local: &mut slean_term::Local<'_>| {
                let mut dec = Dec::new(local, Memo::scratch(), theorems);
                dec.scratch = true;
                dec.base = Some(&known.memo);
                dec.kvt = Some(&known.kvt);
                dec.mdatas = Some((Vec::new(), FxHashMap::default()));
                let (_, ind) = decode_own(d, &mut dec);
                if let Some(why) = dec.unsupported {
                    UNSUPPORTED.with(|c| c.set(Some(why)));
                }
                kvs = dec.mdatas.take().map(|(v, _)| v).unwrap_or_default();
                fvars = dec.m.fvars.iter().map(|(&n, &i)| (i, n)).collect();
                std::mem::take(&mut dec.m).give_back();
                ind.expect("an inductive block")
            };
            let r = if kind == DeclKind::Quot {
                w.add_quot()
            } else {
                w.add_inductive_decoded(decode)
            };
            let mut counts: Option<Vec<(Name, u64)>> = None;
            if unfolds {
                let mut named = Vec::new();
                for (c, st) in w.take_unfolds() {
                    named.extend(named_counts(st, &c));
                }
                counts = Some(named);
            }
            let st = w.block_terms();
            let r = if let Some(why) = UNSUPPORTED.with(|c| c.get()) {
                slean_kernel::error::decline(why)
            } else {
                r
            };
            let outcome = match r {
                Ok(generated) => {
                    let mut enc = Enc::new(st);
                    enc.mdatas = std::mem::take(&mut kvs);
                    enc.kvt = Some(&known.kvt);
                    let mut out = env.clone();
                    let mut all = true;
                    for c in &generated {
                        match enc.constant(c) {
                            Some(ci) => out.add_core(&ci),
                            None => {
                                all = false;
                                break;
                            }
                        }
                    }
                    if !all {
                        IndOutcome::Declined("a generated constant not given back".into())
                    } else {
                        if kind == DeclKind::Quot {
                            out.mark_quot_initialized_pub();
                        }
                        if let Some(all) = counts.take() {
                            out = out.set_diag(&with_unfolds(env, &all));
                        }
                        IndOutcome::Added(out)
                    }
                }
                // spec 014 FR31: Lean's exception, its kind and terms from this check; else its
                // message.
                Err(e) if e.failure == slean_kernel::Failure::Reject => {
                    let lean = e.detail.as_deref().and_then(|rej| {
                        let parts = (FxHashMap::default(), std::mem::take(&mut kvs), &known.kvt);
                        encode_rejection(env, Some(d), st, &e.msg, rej, parts, None, &fvars)
                    });
                    IndOutcome::Rejected(
                        lean.unwrap_or_else(|| crate::exception::other(env, &e.msg)),
                    )
                }
                // spec 014 FR31: past one of the checkers' limits, Lean's kernel's exception.
                Err(e) => match stopped_at_limit(&e) {
                    Some(ex) => IndOutcome::Stopped(ex),
                    None => IndOutcome::Declined(one_line(&e.msg)),
                },
            };
            (outcome, w.into_buffers())
        };
        // What the check loaded goes to the store before the next, as for any other check.
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        // What one large check grew the buffers to is not kept for every check after it.
        <P as cache_access::CachePolicy>::checkin(known, Some(buffers));
        known.keep_loaded(imported, fresh, asked);
        outcome
    }
}

/// [`nbe_inductive`], with a panic logged and taken as no verdict.
fn nbe_inductive_caught(env: &Environment, d: &LDecl, unfolds: bool) -> IndOutcome {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        nbe_inductive(env, d, unfolds)
    })) {
        Ok(o) => o,
        Err(p) => {
            let msg = p
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| p.downcast_ref::<&str>().copied())
                .unwrap_or("a panic");
            log_line(&format!(
                "slean-kernel panic: {}: {}",
                decl_label(d),
                one_line(msg)
            ));
            IndOutcome::Declined(format!("a panic: {}", one_line(msg)))
        }
    }
}

/// `add(d, false)`, the addition without checking (`addDeclWithoutChecking`, and the elaborator's
/// additions of what it already checked): a declaration is only added to the environment, except an
/// inductive block and the quotient package, which Lean's kernel checks and generates the constants
/// of either way (`add_inductive`, `add_quot`): slean-kernel does, as on `addDecl` (spec 014 FR15),
/// counting the definitions it unfolds under `diagnostics`.
pub(crate) fn add_unchecked(env: &Environment, d: &LDecl) -> R<Environment> {
    if matches!(decl_kind(d), DeclKind::Inductive | DeclKind::Quot) {
        return inductive(env, d, env.get_diag().is_enabled());
    }
    env.add_unchecked(d)
}

/// What `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` ask of the kernel (spec 014 FR29).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Query {
    Whnf,
    IsDefEq,
    Check,
}

impl Query {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Query::Whnf => "Kernel.whnf",
            Query::IsDefEq => "Kernel.isDefEq",
            Query::Check => "Kernel.check",
        }
    }
}

/// spec 014 FR29: `Kernel.whnf`, `Kernel.isDefEq` and `Kernel.check` (`q` of `args` in the local
/// context `lctx`, over the kernel environment `env`) answered by the evaluation-based kernel: a
/// term (Lean's objects, the original ones for the parts that came from `args` or `lctx`), a
/// `Bool`, or Lean's exception. `Err` when it cannot answer: a metavariable in the terms it reads,
/// a free variable `lctx` does not declare, a decline, or an answer slean-term's terms cannot give
/// back.
pub(crate) fn kernel_query(
    env: &Environment,
    lctx: &Obj,
    q: Query,
    args: &[&Expr],
) -> Result<Result<Obj, Box<crate::exception::KernelError>>, String> {
    if args.iter().any(|a| a.has_expr_mvar() || a.has_level_mvar()) {
        return Err(QUERY_MVAR.into());
    }
    let decls = query_decls(lctx, args).ok_or("a context index past 2^64")?;
    with_known_for(env, |known| {
        let store = thaw_for(known, env);
        let based = decode_query(env, &store, known);
        known.store = Some(store.freeze());
        based.map_err(|v| format!("decoding: {}", v.label()))?;
        let buffers = <cache_access::VerifiedCache as cache_access::CachePolicy>::checkout(known);
        let frozen = match known.store.as_ref() {
            Some(f) => f,
            None => {
                <cache_access::VerifiedCache as cache_access::CachePolicy>::checkin(
                    known,
                    Some(buffers),
                );
                return Err("no store".into());
            }
        };
        let skip = FxHashSet::default();
        let loading = slean_kernel::Loading::new(Loader::new(
            env,
            known.theorems,
            &skip,
            &known.locals_held,
            &known.serials,
            &known.objs,
            &known.names,
            &known.kvt,
            &known.memo,
        ));
        let theorems = known.theorems;
        let kvt = &known.kvt;
        let room =
            crate::interrupt::stack_available().saturating_sub(slean_kernel::limits::STACK_MARGIN);
        let env_ref = &known.env;
        let run = || -> (Result<Result<Obj, Box<crate::exception::KernelError>>, String>, Option<slean_kernel::nbe::Buffers>) {
            if room < slean_kernel::limits::STACK_MARGIN {
                return (Ok(Err(Box::new(crate::exception::KernelError::DeepRecursion))), Some(buffers));
            }
            let mut w = slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                frozen, env_ref, buffers, &loading,
            );
            w.set_stack_room(room);
            w.set_limits(
                crate::interrupt::heartbeat_budget().map(|h| h as u64),
                Some(crate::interrupt::cancel_requested),
            );
            let mut by_id: FxHashMap<ExprId, Expr> = FxHashMap::default();
            let mut fvars: FxHashMap<u32, Expr> = FxHashMap::default();
            let mut kvs: Vec<Obj> = Vec::new();
            let mut unsupported: Option<&'static str> = None;
            let kind = match q {
                Query::Whnf => slean_kernel::nbe::Query::Whnf,
                Query::Check => slean_kernel::nbe::Query::Check,
                Query::IsDefEq => slean_kernel::nbe::Query::IsDefEq,
            };
            let answer = w.query(kind, |local| {
                let mut dec = Dec::new(local, Memo::default(), theorems);
                dec.scratch = true;
                dec.base = Some(&known.memo);
                dec.query = true;
                dec.by_id = Some(FxHashMap::default());
                dec.mdatas = Some((Vec::new(), FxHashMap::default()));
                let mut terms = slean_kernel::nbe::QueryTerms::default();
                // The context's declarations as the query's locals, in the context's order: a
                // local's term is the free variable of its index.
                for (i, d) in decls.iter().enumerate() {
                    let ty = dec.expr(d.get_type());
                    let value = d.get_value().map(|v| dec.expr(&v));
                    let fv = dec.name(d.get_name());
                    let i = dec.next_fvar(i);
                    dec.m.fvars.insert(fv, i);
                    let t = dec.b.mk_fvar(slean_term::FVarId(i));
                    terms.locals.push((t, ty, value));
                    fvars.insert(i, d.mk_ref());
                }
                terms.args = args.iter().map(|a| dec.expr(a)).collect();
                unsupported = dec.unsupported;
                for (i, e) in std::mem::take(&mut dec.outside) {
                    fvars.insert(i, e);
                    terms.outside.push(dec.b.mk_fvar(slean_term::FVarId(i)));
                }
                by_id = dec.by_id.take().unwrap_or_default();
                kvs = dec.mdatas.take().map(|(v, _)| v).unwrap_or_default();
                terms
            });
            let r = if let Some(why) = unsupported {
                Err(why.into())
            } else {
                match answer {
                    Ok(slean_kernel::nbe::QueryAnswer::Term(e)) => {
                        let mut enc = Enc::new(w.terms());
                        enc.exprs = by_id;
                        enc.fvars = fvars;
                        enc.mdatas = kvs;
                        enc.kvt = Some(kvt);
                        enc.expr(e)
                            .map(|e| Ok(e.into_obj()))
                            .ok_or_else(|| "a term not given back".into())
                    }
                    Ok(slean_kernel::nbe::QueryAnswer::Bool(b)) => Ok(Ok(Obj::boxed(usize::from(b)))),
                    // spec 014 FR31: the evaluation-based kernel's rejection, as Lean's exception
                    // where it reported one (in the query's local context with the binders
                    // opened after it), else with its message.
                    Err(e) if e.failure == slean_kernel::Failure::Reject => match e.detail.as_deref() {
                        Some(rej) => {
                            let base = Some((lctx, fvars));
                            encode_rejection(env, None, w.terms(), &e.msg, rej, (by_id, kvs, kvt), base, &[])
                                .map(Err)
                                .ok_or_else(|| "a term not given back".into())
                        }
                        None => Ok(Err(crate::exception::other(env, &e.msg))),
                    },
                    Err(e) => match stopped_at_limit(&e) {
                        Some(ex) => Ok(Err(ex)),
                        None => Err(format!("declined: {}", e.msg)),
                    },
                }
            };
            (r, Some(w.into_buffers()))
        };
        let (r, buffers) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run))
            .unwrap_or_else(|_| (Err("a panic".into()), None));
        // The imported constants the query loaded go to the store before the next check.
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        <cache_access::VerifiedCache as cache_access::CachePolicy>::checkin(known, buffers);
        known.keep_loaded(imported, fresh, asked);
        r
    })
}

/// slean-term's binder information for Lean's.
fn tbinder(bi: LBinderInfo) -> TBinderInfo {
    match bi {
        LBinderInfo::Default => TBinderInfo::Default,
        LBinderInfo::Implicit => TBinderInfo::Implicit,
        LBinderInfo::StrictImplicit => TBinderInfo::StrictImplicit,
        LBinderInfo::InstImplicit => TBinderInfo::InstImplicit,
    }
}

/// The declarations of `lctx` that `args` name, with those their types and values name, in the
/// context's order; `None` when one is not `lctx`'s (the reference reports it).
fn query_decls(lctx: &Obj, args: &[&Expr]) -> Option<Vec<crate::local_ctx::LocalDecl>> {
    let l = crate::local_ctx::LocalCtx::from_obj(lctx.clone());
    let mut found: Vec<(u64, crate::local_ctx::LocalDecl)> = Vec::new();
    let mut names: Vec<Name> = Vec::new();
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: Vec<Expr> = args.iter().map(|a| (*a).clone()).collect();
    while let Some(root) = todo.pop() {
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            if !e.has_fvar() || !seen.insert(e.obj().addr()) {
                continue;
            }
            match e.view() {
                LExprView::Fvar { fvar_id } => {
                    let n = id_name(fvar_id);
                    if names.iter().any(|m| m == n) {
                        continue;
                    }
                    names.push(n.clone());
                    // A variable the context does not declare is the checker's unknown one.
                    let Some(d) = l.find_local_decl(n) else {
                        continue;
                    };
                    let k = d.index().as_obj().unbox()?;
                    todo.push(d.get_type().clone());
                    if let Some(v) = d.get_value() {
                        todo.push(v);
                    }
                    found.push((k as u64, d));
                }
                LExprView::App { r#fn, arg } => stack.extend([r#fn.clone(), arg.clone()]),
                LExprView::Lam {
                    binder_type, body, ..
                }
                | LExprView::ForallE {
                    binder_type, body, ..
                } => stack.extend([binder_type.clone(), body.clone()]),
                LExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => stack.extend([r#type.clone(), value.clone(), body.clone()]),
                LExprView::Mdata { expr, .. } => stack.push(expr.clone()),
                LExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
                _ => {}
            }
        }
    }
    found.sort_by_key(|(k, _)| *k);
    Some(found.into_iter().map(|(_, d)| d).collect())
}

/// What a query decodes into the store before its terms ([`bring_base`]: the constants
/// slean-kernel builds terms with, and those earlier checks loaded).
fn decode_query(
    env: &Environment,
    store: &Store,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let mut b = store.builder();
    let kvt = known.kvt.clone();
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    dec.values = false;
    dec.kvt = Some(&kvt);
    let r = bring_base(env, &mut dec, known, FxHashSet::default());
    known.memo = std::mem::take(&mut dec.m);
    drop(dec);
    b.give_back();
    r
}

/// Lean's kernel's exception where slean-kernel's checkers stop at one of their limits, declining
/// with `why` (spec 014 FR31, spec 001 DEC-6): past the scope's heartbeats (their step budgets,
/// [`slean_kernel::nbe::Worker::set_limits`]), a deterministic timeout, the thread's count left past
/// the limit as Lean's kernel leaves it, where the next check (the declaration `addDecl` then adds
/// as an axiom) stops at its first step; cancelled, an interruption; out of stack, or a
/// declaration's own term nested past the scope's recursion depth, `deepRecursion`.
fn limit_exception(why: &str) -> Option<Box<crate::exception::KernelError>> {
    use crate::exception::KernelError as K;
    use slean_kernel::nbe::{CANCELLED, OUT_OF_NUMBERS, OUT_OF_STACK, OUT_OF_STEPS};
    if why == OUT_OF_STEPS {
        if let Some(max) = crate::interrupt::heartbeat_budget() {
            crate::interrupt::set_ticks(crate::interrupt::ticks().max(max));
        }
        Some(Box::new(K::DeterministicTimeout))
    } else if why == CANCELLED {
        Some(Box::new(K::Interrupted))
    } else if why == OUT_OF_STACK || why == TOO_DEEP {
        Some(Box::new(K::DeepRecursion))
    } else if why == OUT_OF_NUMBERS {
        Some(Box::new(K::ExcessiveMemory))
    } else {
        None
    }
}

/// [`limit_exception`] of a checker's error: of a decline only.
fn stopped_at_limit(
    e: &slean_kernel::error::KernelError,
) -> Option<Box<crate::exception::KernelError>> {
    (e.failure == slean_kernel::Failure::Decline)
        .then(|| limit_exception(&e.msg))
        .flatten()
}

/// The first of `d`'s types and values, in the order Lean's kernel checks them for metavariables
/// (`check_no_metavar_no_fvar`: a block's types, then its values), that holds one.
fn own_term_with_mvar(d: &LDecl) -> Option<Expr> {
    let has = |e: &Expr| e.has_expr_mvar() || e.has_level_mvar();
    let pick = |ty: &Expr, value: Option<&Expr>| -> Option<Expr> {
        if has(ty) {
            Some(ty.clone())
        } else {
            value.filter(|v| has(v)).cloned()
        }
    };
    match d.view() {
        LDeclView::AxiomDecl { val } => pick(val.to_constant_val().r#type(), None),
        LDeclView::DefnDecl { val } => pick(val.to_constant_val().r#type(), Some(val.value())),
        LDeclView::ThmDecl { val } => pick(val.to_constant_val().r#type(), Some(val.value())),
        LDeclView::OpaqueDecl { val } => pick(val.to_constant_val().r#type(), Some(val.value())),
        LDeclView::MutualDefnDecl { defns } => defns
            .iter()
            .find_map(|v| pick(v.to_constant_val().r#type(), None))
            .or_else(|| {
                defns
                    .iter()
                    .find_map(|v| Some(v.value()).filter(|e| has(e)).cloned())
            }),
        _ => None,
    }
}

/// Stack slean-kernel's port leaves below its recursion, for the calls into Lean its loader makes:
/// like Lean's kernel, which checks its stack against a small buffer, it uses the rest of what the
/// thread has, and past it reports `deepRecursion` ([`limit_exception`]; spec 014 FR31). The
/// evaluation-based kernel keeps `STACK_MARGIN` (32 MiB) and declines below it, for the port.
const PORT_STACK_MARGIN: usize = 1 << 20;

/// Lean's exception for slean-kernel's rejection `rej` of `d` (its terms in `t`, the objects they
/// were decoded from in `by_id`, its metadata in `kvs`): the local context's variables named as the
/// reference names its own (`_kernel_fresh.<n>`), the environment with `d` for a rejection of a
/// value checked with its declaration visible.
#[allow(clippy::too_many_arguments)]
fn encode_rejection<T: Terms>(
    env: &Environment,
    d: Option<&LDecl>,
    t: &T,
    msg: &str,
    rej: &slean_kernel::error::Rejection,
    (by_id, kvs, kvt): (FxHashMap<ExprId, Expr>, Vec<Obj>, &SharedKvTable),
    base: Option<(&Obj, FxHashMap<u32, Expr>)>,
    decl_fvars: &[(u32, NameId)],
) -> Option<Box<crate::exception::KernelError>> {
    use crate::exception::KernelError as K;
    use slean_kernel::error::Detail as D;
    let mut enc = Enc::new(t);
    enc.exprs = by_id;
    enc.mdatas = kvs;
    enc.kvt = Some(kvt);
    // The declaration's own free variables (`declHasFVars`'s expression holds them: Lean's
    // tests/elab/issue14484.lean), as its decoding numbered them.
    for &(i, n) in decl_fvars {
        let n = enc.name(n);
        enc.fvars.insert(i, Expr::fvar(lean_obj::retype(n)));
    }
    let mut ex_env = if rej.in_value {
        env.add_unchecked(d?).ok()?
    } else {
        env.clone()
    };
    // An inductive block's types, constructors and recursors declared by then (the overlay holds
    // a checked definition's own constants too): Lean's kernel's environment at the rejection,
    // where the names its exception prints are resolved, in the order it declares them.
    let mut declared: Vec<&ConstantInfo> = rej
        .declared
        .iter()
        .filter(|c| {
            matches!(
                c,
                ConstantInfo::Induct(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_)
            )
        })
        .collect();
    let types: Vec<NameId> = declared
        .iter()
        .find_map(|c| match c {
            ConstantInfo::Induct(v) => Some(v.all.clone()),
            _ => None,
        })
        .unwrap_or_default();
    let place = |n: NameId| types.iter().position(|&t| t == n).unwrap_or(usize::MAX);
    declared.sort_by_key(|c| match c {
        ConstantInfo::Induct(v) => (0, place(v.cval.name), 0),
        ConstantInfo::Ctor(v) => (1, place(v.induct), v.cidx),
        _ => (2, usize::MAX, 0),
    });
    for c in declared {
        ex_env.add_core(&enc.constant(c)?);
    }
    // A query's local context holds the variables of the binders it opened after its own (spec 014
    // FR29), a declaration's only those.
    let mut lctx = match &base {
        Some((l, _)) => crate::local_ctx::LocalCtx::from_obj((*l).clone()),
        None => crate::local_ctx::LocalCtx::new(),
    };
    if let Some((_, fvars)) = base {
        enc.fvars = fvars;
    }
    let mut ngen = crate::local_ctx::NameGenerator::new(&mk_name(&["_kernel_fresh"]));
    for &(i, ld) in &rej.lctx {
        let n = ngen.next();
        let un = enc.name(ld.name);
        let ty = enc.expr(ld.ty)?;
        match ld.value {
            Some(v) => {
                let v = enc.expr(v)?;
                lctx.mk_let_decl_core(&n, &un, &ty, &v);
            }
            None => {
                lctx.mk_local_decl_core(&n, &un, &ty, Enc::<'_, T>::binder(ld.bi));
            }
        }
        enc.fvars.insert(i, Expr::fvar(lean_obj::retype(n)));
    }
    let o = |x: Expr| x.into_obj();
    Some(match rej.detail {
        D::UnknownConstant(n) => K::unknown_constant(&ex_env, enc.name(n).obj()),
        D::AlreadyDeclared(n) => K::already_declared(&ex_env, enc.name(n).obj()),
        D::DeclTypeMismatch(g) => K::definition_type_mismatch(&ex_env, d?.obj(), &o(enc.expr(g)?)),
        // The encoder holds no metavariable: the term is the declaration's own type or value
        // (`check_no_metavar_no_fvar`'s), the first of them in Lean's order with one.
        D::DeclHasMVars(n, e) => {
            let ex = match enc.expr(e) {
                Some(ex) => ex,
                None => own_term_with_mvar(d?)?,
            };
            K::declaration_has_metavars(&ex_env, enc.name(n).obj(), &o(ex))
        }
        D::DeclHasFVars(n, e) => {
            K::declaration_has_free_vars(&ex_env, enc.name(n).obj(), &o(enc.expr(e)?))
        }
        D::FunExpected(e) => K::function_expected(&ex_env, &lctx, &o(enc.expr(e)?)),
        D::TypeExpected(e) => K::type_expected(&ex_env, &lctx, &o(enc.expr(e)?)),
        D::LetTypeMismatch(n, g, x) => {
            let (n, g, x) = (enc.name(n), enc.expr(g)?, enc.expr(x)?);
            K::def_type_mismatch(&ex_env, &lctx, n.obj(), g.obj(), x.obj())
        }
        D::ExprTypeMismatch(e, x) => {
            let (e, x) = (enc.expr(e)?, enc.expr(x)?);
            K::expr_type_mismatch(&ex_env, &lctx, e.obj(), x.obj())
        }
        D::AppTypeMismatch(e, f, a) => {
            let (e, f, a) = (enc.expr(e)?, enc.expr(f)?, enc.expr(a)?);
            K::app_type_mismatch(&ex_env, &lctx, e.obj(), f.obj(), a.obj())
        }
        D::InvalidProj(e) => K::invalid_proj(&ex_env, &lctx, &o(enc.expr(e)?)),
        D::ThmTypeIsNotProp(n, ty) => {
            K::theorem_type_is_not_prop(&ex_env, enc.name(n).obj(), &o(enc.expr(ty)?))
        }
        D::Other => crate::exception::other(&ex_env, msg),
    })
}

/// With the fast kernel deciding, slean-kernel's speculative check of `d` against a speculative
/// environment (spec 014 FR41, spec 014 FR15), with the recursion budget of the speculation's
/// scope: whether it accepts.
pub(crate) fn speculate_check(env: &Environment, d: &LDecl) -> bool {
    if decl_kind(d) == DeclKind::Inductive {
        return false;
    }
    // Compile-time cache policy: speculative checks cannot write into `locals_next` or
    // `values_next` (spec 014 FR41).
    let v = check_caught::<cache_access::SpeculativeCache>(env, d);
    matches!(v, Verdict::Accept)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR81: a recheck agrees with the check it repeats when both accept (a speculative
    /// acceptance included) or both reject, and whenever either decided nothing; an acceptance
    /// against a rejection, either way, is a disagreement, which names both.
    #[test]
    fn a_recheck_disagrees_only_where_both_checks_decided() {
        let undecided = || Fresh::Undecided("a limit".into());
        for how in [Decided::Accepted, Decided::Speculated] {
            assert!(recheck_agrees(how, &Fresh::Accept).is_ok());
            let e = recheck_agrees(how, &Fresh::Reject).unwrap_err();
            assert!(e.contains("accepted") && e.contains("rejects"), "{e}");
            assert!(recheck_agrees(how, &undecided()).is_ok());
        }
        assert!(recheck_agrees(Decided::Rejected, &Fresh::Reject).is_ok());
        let e = recheck_agrees(Decided::Rejected, &Fresh::Accept).unwrap_err();
        assert!(e.contains("rejected") && e.contains("accepts"), "{e}");
        assert!(recheck_agrees(Decided::Rejected, &undecided()).is_ok());
        for fresh in [Fresh::Accept, Fresh::Reject, undecided()] {
            assert!(recheck_agrees(Decided::Undecided, &fresh).is_ok());
        }
    }

    /// spec 014 FR15, spec 044 FR3: the checks of one session take back the stores it gave back,
    /// and another session's checks get stores of their own (a store holds one set of imports'
    /// constants: sharing them across a Lake worker's sessions emptied one at nearly every check).
    #[test]
    fn each_session_checks_with_its_own_stores() {
        let take = || with_known_in(&KNOWNS.get(), false, None, None, |known| known.id);
        let (a, b) = (
            slean_rt::session::Session::new(),
            slean_rt::session::Session::new(),
        );
        let first = a.run(take).expect("a session's check");
        let again = a.run(take).expect("a session's check");
        let other = b.run(take).expect("another session's check");
        assert_eq!(first, again);
        assert_ne!(first, other);
        assert_ne!(take(), first);
    }

    /// spec 014 FR15: a check takes a free store of its environment's imports, the last given
    /// back; with none, the first given back of the others (which starts afresh for it).
    #[test]
    fn a_check_takes_a_store_of_its_imports() {
        let imports = |n: usize| Obj::boxed(n);
        let known = |n: usize| {
            let mut k = Box::new(Known::new(false));
            k.imports = Some(lean_obj::Shared::new(imports(n)));
            k
        };
        let ids = |p: &Vec<Box<Known>>| p.iter().map(|k| k.id).collect::<Vec<_>>();
        let mut p = vec![known(1), known(2), known(1), known(3)];
        let all = ids(&p);
        let k = take_free(&mut p, None, Some(&imports(1))).expect("a free store");
        assert_eq!(k.id, all[2], "the last one of the same imports");
        let k = take_free(&mut p, None, Some(&imports(4))).expect("a free store");
        assert_eq!(k.id, all[0], "the first one of other imports");
        let k = take_free(&mut p, Some(all[1]), Some(&imports(3))).expect("a free store");
        assert_eq!(k.id, all[1], "the preferred one first");
        let k = take_free(&mut p, None, None).expect("a free store");
        assert_eq!(k.id, all[3], "with no imports, the last one");
        assert!(take_free(&mut p, None, Some(&imports(1))).is_none());
    }

    /// spec 014 FR19: a scratch decode's memo starts empty, with the room the thread's last one
    /// grew; one grown past `SCRATCH_ROOM` entries is not kept.
    #[test]
    fn a_scratch_memo_starts_empty_with_the_last_ones_room() {
        let mut m = Memo::scratch();
        for a in 0..1000 {
            m.names.insert(a, NameId::ANONYMOUS);
        }
        let room = m.names.capacity();
        m.give_back();
        let m = Memo::scratch();
        assert!(m.names.is_empty() && m.names.capacity() >= room);
        let mut big = Memo::default();
        big.names.reserve(SCRATCH_ROOM + 1);
        big.give_back();
        assert!(Memo::scratch().names.capacity() <= SCRATCH_ROOM);
    }

    /// spec 014 FR20: bijective root-segment NUL escaping encodes `Name.anonymous` as the 1-byte
    /// marker `"\0"` and escapes every non-anonymous root segment starting with `'\0'` by
    /// prepending `'\0'`, so NO user-authored Lean `Name` (`«\0»`, `«\0».P`, `«\0anonymous»`,
    /// `«\0anonymous».P`, `foo.«\0bar»`) can ever collide with `Name.anonymous` or alias `_root_`.
    #[test]
    fn anonymous_stand_in_prefix_does_not_alias_root_constants() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let mut dec = Dec::new(&mut b, Memo::default(), false);

        let mk_str = |p: Name, s: &str| Name::str(p, LString::new(s));
        let cases: Vec<Name> = vec![
            Name::anonymous(),
            mk_str(Name::anonymous(), "P"),
            mk_str(Name::anonymous(), "\0"),
            mk_str(mk_str(Name::anonymous(), "\0"), "P"),
            mk_str(Name::anonymous(), "\0anonymous"),
            mk_str(mk_str(Name::anonymous(), "\0anonymous"), "P"),
            mk_str(Name::anonymous(), "\0\0"),
            mk_str(mk_str(Name::anonymous(), "foo"), "\0bar"),
        ];
        let ids: Vec<NameId> = cases.iter().map(|nm| dec.const_name(nm)).collect();
        assert!(dec.unsupported.is_none(), "no name may be refused");
        // Every distinct Lean `Name` must map to a distinct `NameId` (injectivity).
        let unique: FxHashSet<NameId> = ids.iter().copied().collect();
        assert_eq!(
            unique.len(),
            cases.len(),
            "collision in const_name encoding"
        );
        // None may map to `NameId::ANONYMOUS` (the kernel's dummy placeholder).
        assert!(!ids.contains(&NameId::ANONYMOUS));
        drop(dec);
        b.give_back();
        drop(b);
        let frozen = store.freeze();

        let to_parts = |mut nm: Name| -> Vec<String> {
            let mut out = Vec::new();
            loop {
                match nm.view() {
                    lean_types::init::prelude::NameView::Anonymous => break,
                    lean_types::init::prelude::NameView::Str { pre, str } => {
                        out.push(str.as_str().to_string());
                        nm = pre.clone();
                    }
                    lean_types::init::prelude::NameView::Num { pre, i } => {
                        out.push(format!("#{}", i.to_u64().unwrap()));
                        nm = pre.clone();
                    }
                }
            }
            out.reverse();
            out
        };

        let cache = std::cell::RefCell::new(FxHashMap::default());
        let mut local = slean_term::Local::new(&frozen);
        let mut enc = Enc::new(&mut local);
        for (expected, &id) in cases.iter().zip(&ids) {
            let want = to_parts(expected.clone());
            assert_eq!(to_parts(lean_name(id, &frozen, &cache)), want);
            assert_eq!(to_parts(enc.name(id)), want);
        }
    }

    /// spec 014 FR41: `SpeculativeCache` drops speculative local-declaration promotions
    /// (`locals_next`, `values_next`), while `VerifiedCache` preserves both.
    #[test]
    fn speculative_cache_policy_isolates_shared_known_caches() {
        use cache_access::{CachePolicy, SpeculativeCache, VerifiedCache};
        let mut known = Known::new(false);
        let bufs = SpeculativeCache::checkout(&mut known);
        SpeculativeCache::checkin(&mut known, Some(bufs));
        SpeculativeCache::record_loaded(
            &mut known,
            Vec::new(),
            vec![(Obj::boxed(1), Obj::boxed(2))],
            vec![(Obj::boxed(3), Obj::boxed(4))],
        );
        assert!(known.locals_next.is_empty());
        assert!(known.values_next.is_empty());

        let bufs = VerifiedCache::checkout(&mut known);
        VerifiedCache::checkin(&mut known, Some(bufs));
        VerifiedCache::record_loaded(
            &mut known,
            Vec::new(),
            vec![(Obj::boxed(1), Obj::boxed(2))],
            vec![(Obj::boxed(3), Obj::boxed(4))],
        );
        assert_eq!(known.locals_next.len(), 1);
        assert_eq!(known.values_next.len(), 1);
    }

    /// spec 014 FR31: `rejection` preserves the kernel's actual `Other` rejection (such as using
    /// an unsafe declaration) instead of fabricating a `definition_type_mismatch` holding a
    /// synthetic `sorryAx` found in a referenced constant's type.
    #[test]
    fn rejection_does_not_overwrite_kernel_error_with_synthetic_sorry() {
        let env = Environment::from_obj(Obj::boxed(0));
        let decl = LDecl::from_obj(Obj::boxed(0));
        let ex = rejection(
            &env,
            &decl,
            "invalid declaration, it uses unsafe declaration 'ax'",
            None,
        );
        assert!(matches!(*ex, crate::exception::KernelError::Other(_)));
    }

    /// spec 014 FR15: a store's memo forgets and releases the objects only it holds, a term's
    /// parts in the same pass as the term, and keeps the objects held elsewhere; it looks again
    /// only once it has doubled since.
    #[test]
    fn a_memo_lets_go_of_the_objects_only_it_holds() {
        let s = |x: &str| LString::new(x);
        let part = Name::str(Name::anonymous(), s("part"));
        let whole = Name::str(part.clone(), s("whole"));
        let held = Name::str(Name::anonymous(), s("held"));
        let addrs = [part.obj().addr(), whole.obj().addr(), held.obj().addr()];
        let mut m = Memo::default();
        // as decoding keys them: a term's parts first
        for n in [&part, &whole, &held] {
            m.names.insert(n.obj().addr(), NameId::ANONYMOUS);
            m.retain(n.obj());
        }
        drop(part);
        drop(whole);
        m.collect();
        assert_eq!(m.keep.len(), 1);
        assert!(m.keep[0].get().ptr_eq(held.obj()));
        assert!(!m.names.contains_key(&addrs[0]) && !m.names.contains_key(&addrs[1]));
        assert!(m.names.contains_key(&addrs[2]));
        // the next pass waits for the memo to double
        let first = Name::str(Name::anonymous(), s("first"));
        m.names.insert(first.obj().addr(), NameId::ANONYMOUS);
        m.retain(first.obj());
        drop(first);
        m.collected = COLLECT_MIN;
        m.collect_grown();
        assert_eq!(m.keep.len(), 2);
        m.collected = 1;
        m.collect_grown();
        assert_eq!(m.keep.len(), 2, "below COLLECT_MIN");
        m.collected = 0;
        for i in 0..2 * COLLECT_MIN {
            let n = Name::str(Name::anonymous(), s(&format!("n{i}")));
            m.names.insert(n.obj().addr(), NameId::ANONYMOUS);
            m.retain(n.obj());
        }
        m.collect_grown();
        assert_eq!(m.keep.len(), 1);
        assert_eq!(m.collected, 1);
    }

    /// spec 014 FR31: the checkers' declines at their limits are Lean's kernel's exceptions (out of
    /// steps a deterministic timeout, cancelled an interruption, out of stack or too deep
    /// `deepRecursion`), no other decline or rejection is, and the port keeps only a small buffer
    /// below its stack room.
    #[test]
    fn the_checkers_limits_are_lean_s_exceptions() {
        use crate::exception::KernelError as K;
        use slean_kernel::nbe::{CANCELLED, OUT_OF_NUMBERS, OUT_OF_STACK, OUT_OF_STEPS};
        let e = |r: slean_kernel::R<()>| r.expect_err("an error");
        let stop = |r| stopped_at_limit(&e(r)).map(|b| *b);
        assert!(matches!(
            stop(slean_kernel::error::decline(OUT_OF_STEPS)),
            Some(K::DeterministicTimeout)
        ));
        assert!(matches!(
            stop(slean_kernel::error::decline(CANCELLED)),
            Some(K::Interrupted)
        ));
        assert!(matches!(
            stop(slean_kernel::error::decline(OUT_OF_STACK)),
            Some(K::DeepRecursion)
        ));
        assert!(matches!(
            stop(slean_kernel::error::decline(TOO_DEEP)),
            Some(K::DeepRecursion)
        ));
        assert!(matches!(
            stop(slean_kernel::error::decline(OUT_OF_NUMBERS)),
            Some(K::ExcessiveMemory)
        ));
        assert!(stop(slean_kernel::error::decline("unsupported")).is_none());
        assert!(stop(slean_kernel::error::reject(OUT_OF_STACK)).is_none());
        assert!(PORT_STACK_MARGIN < slean_kernel::limits::STACK_MARGIN);
    }

    /// spec 014 FR78: Lean's numbers are decoded without loss. A name whose number is past 2^64 is
    /// no name of a store: `dec_name_into` gives none for `x.«2^64»`, which it decoded as `x.0`.
    /// A record's count past 2^32 makes the decoding unsupported, where it was read as 0.
    #[test]
    fn numbers_past_a_store_s_range_are_refused_not_wrapped() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let x = Name::str(Name::anonymous(), LString::new("x"));
        let two_64 = lean_obj::Nat::from_limbs(&[0, 1]);
        let x0 = Name::num(x.clone(), lean_obj::Nat::small(0));
        assert_eq!(
            dec_name_into(&mut b, &Name::num(x.clone(), two_64.clone())),
            None
        );
        assert!(dec_name_into(&mut b, &x0).is_some());
        let mut dec = Dec::new(&mut b, Memo::default(), false);
        assert_eq!(dec.count(&lean_obj::Nat::small(3)), 3);
        assert!(dec.unsupported.is_none());
        dec.count(&two_64);
        assert_eq!(dec.unsupported, Some(BIG_INDEX));
        dec.unsupported = None;
        assert_eq!(dec.string("abc", 4), "abc");
        assert_eq!(dec.next_fvar(OUTSIDE_FVARS as usize - 1), OUTSIDE_FVARS - 1);
        assert!(dec.unsupported.is_none());
        dec.string("abcd", 4);
        assert_eq!(dec.unsupported.take(), Some(BIG_STRING));
        dec.next_fvar(OUTSIDE_FVARS as usize);
        assert_eq!(dec.unsupported, Some(BIG_INDEX));
        drop(dec);
        b.give_back();
    }

    /// spec 014 FR15: a big numeral is decoded from its limbs: the value, whatever the limbs.
    #[test]
    fn big_numerals_are_decoded_from_their_limbs() {
        use num_bigint::BigUint;
        assert_eq!(big_of_limbs(&[0, 1]), BigUint::from(1u128 << 64));
        assert_eq!(
            big_of_limbs(&[u64::MAX, 3]),
            (BigUint::from(3u64) << 64u32) + BigUint::from(u64::MAX)
        );
        let n = (BigUint::from(1u64) << 4096u32) + BigUint::from(12345u64);
        assert_eq!(big_of_limbs(&n.to_u64_digits()), n);
    }

    /// spec 014 FR15: a store given back after a check is the next check's, whichever thread it
    /// runs on (the stores are as many as the checks running at once).
    #[test]
    fn a_store_goes_from_one_checking_thread_to_the_next() {
        let marker = NameId(0x1234_5678);
        std::thread::spawn(move || {
            with_known_in(&KNOWNS.get(), false, None, None, |k| k.locals.push(marker))
        })
        .join()
        .expect("the first thread");
        let found = std::thread::spawn(move || {
            with_known_in(&KNOWNS.get(), false, None, None, |k| {
                let found = k.locals.contains(&marker);
                k.locals.retain(|&n| n != marker);
                found
            })
        })
        .join()
        .expect("the second thread");
        assert!(found, "the second thread made a new store");
    }

    /// spec 014 FR15: a pooled store that grew past what one may hold is dropped rather than
    /// given back (a long-lived process would otherwise keep every version of its files'
    /// constants); a new one is not.
    #[test]
    fn a_store_past_its_bound_is_not_kept() {
        let mut known = Known::new(false);
        assert!(!known.too_big());
        known
            .memo
            .keep
            .extend((0..=KEPT_MAX).map(|_| lean_obj::Shared::new(Obj::boxed(0))));
        assert!(known.too_big());
    }

    /// spec 014 FR15: a new store takes the imports of its first check as its own, not made
    /// again for them; a store meeting other imports starts afresh.
    #[test]
    fn a_new_store_serves_its_first_imports_as_it_is() {
        let mut known = Known::new(false);
        known.next_serial = 5;
        adopt_imports(&mut known, Obj::boxed(1));
        assert_eq!(known.next_serial, 5, "the new store is kept");
        adopt_imports(&mut known, Obj::boxed(1));
        assert_eq!(known.next_serial, 5, "the same imports");
        adopt_imports(&mut known, Obj::boxed(2));
        assert_eq!(known.next_serial, 0, "other imports: afresh");
    }

    /// spec 014 FR15: the Meta checker's loaded constants are named by its overlay's ids: a check on
    /// an emptied overlay drops those of the overlay before (a later session looked them up in the
    /// new overlay, out of its bounds), a check on the kept overlay keeps them.
    #[test]
    fn an_emptied_overlay_drops_the_constants_loaded_on_the_one_before() {
        let local = (NameId(0x8000_002c), Obj::boxed(0));
        META_LOCALS.with(|v| v.borrow_mut().push(local.clone()));
        meta_locals_follow_overlay(true);
        assert_eq!(take_meta_locals().len(), 1, "the kept overlay keeps them");
        META_LOCALS.with(|v| v.borrow_mut().push(local));
        meta_locals_follow_overlay(false);
        assert!(
            take_meta_locals().is_empty(),
            "an emptied overlay drops them"
        );
    }

    /// spec 014 FR15: the address of a metadata object the table does not hold is another map's once
    /// it is freed: that map gets a slot of its own, not the freed one's (the kernel took two
    /// nested occurrences with other metadata for one, and accepted a recursor of the wrong type).
    #[test]
    fn a_freed_metadata_object_s_address_gives_no_slot() {
        use lean_types::containers::{ListApi as _, ProdApi as _};
        use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _, KVMap, KVMapApi as _};
        let map = |n: u64| {
            let n = DataValue::of_nat(lean_obj::Nat::from_u64(n));
            let entry = lean_types::Prod::new(mk_name(&["k"]), n);
            KVMap::mk(lean_types::List::from_vec(vec![entry])).into_obj()
        };
        let mut table = KvTable::default();
        let held = map(1);
        let one = table.slot(&held);
        let mut reused = 0;
        for n in 2..40 {
            // equal to the one held, in an object of its own, freed at once
            let equal = map(1);
            assert_eq!(table.slot(&equal), one, "one slot for equal content");
            let was = equal.addr();
            drop(equal);
            let other = map(n);
            reused += usize::from(other.addr() == was);
            let slot = table.slot(&other);
            assert_ne!(slot, one, "{{k := {n}}} where a {{k := 1}} was");
            assert!(kvmap_eq(&table.get(slot).unwrap(), &other));
            assert_eq!(table.slot(&other), slot);
        }
        assert!(reused > 0, "no address came back: nothing tested");
    }

    /// spec 027 FR20: `meta_kv_obj` resolves loaded-constant metadata markers
    /// `[(NameId::ANONYMOUS, Nat(slot))]` from the active Meta store's `KvTable` and rejects
    /// local-only or out-of-range slots.
    #[test]
    fn meta_kv_obj_resolves_loaded_constant_mdata_slots() {
        assert!(meta_kv_obj(0).is_none(), "inactive outside meta checker");
        let kvt: SharedKvTable = Default::default();
        let kv0 = Obj::boxed(11);
        let kv1 = Obj::boxed(29);
        let slot0 = kvt.lock().unwrap().slot(&kv0);
        let slot1 = kvt.lock().unwrap().slot(&kv1);
        let _guard = MetaKvtGuard::enter(kvt);
        assert_eq!(meta_kv_obj(slot0).unwrap().addr(), kv0.addr());
        assert_eq!(meta_kv_obj(slot1).unwrap().addr(), kv1.addr());
        assert!(meta_kv_obj(LOCAL_KV | slot0).is_none());
        assert!(meta_kv_obj(999).is_none());
        drop(_guard);
        assert!(meta_kv_obj(slot0).is_none(), "restored on guard drop");
    }
}

thread_local! {
    /// This file's constants the Meta checker loaded since [`take_meta_locals`] last ran, with the
    /// objects they were decoded from.
    static META_LOCALS: std::cell::RefCell<Vec<(NameId, Obj)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The active Meta checker store's [`KvTable`], set while [`with_meta_checker`] or
    /// [`with_persistent_meta_checker`] runs on this thread.
    static ACTIVE_META_KVT: std::cell::RefCell<Option<SharedKvTable>> =
        const { std::cell::RefCell::new(None) };
}

struct MetaKvtGuard(Option<SharedKvTable>);

impl MetaKvtGuard {
    fn enter(kvt: SharedKvTable) -> Self {
        let prev = ACTIVE_META_KVT.with(|c| c.borrow_mut().replace(kvt));
        Self(prev)
    }
}

impl Drop for MetaKvtGuard {
    fn drop(&mut self) {
        ACTIVE_META_KVT.with(|c| *c.borrow_mut() = self.0.take());
    }
}

/// Looks up the original Lean `KVMap` object recorded in the active Meta store's [`KvTable`] for a
/// loaded constant's `[(NameId::ANONYMOUS, Nat(slot))]` marker (`with_meta_checker` /
/// `with_persistent_meta_checker`). Returns `None` outside a Meta checker call or for local/unknown
/// slots.
pub fn meta_kv_obj(slot: u64) -> Option<Obj> {
    if slot & LOCAL_KV != 0 {
        return None;
    }
    ACTIVE_META_KVT.with(|c| {
        let guard = c.borrow();
        let kvt = guard.as_ref()?;
        kvt.lock().unwrap_or_else(|e| e.into_inner()).get(slot)
    })
}

/// The constants [`take_meta_locals`] gives are named by the overlay's ids: a check on an emptied
/// overlay (another store's, or none kept) drops those of the overlay before, which a session
/// continued later would otherwise look up in the new one (a check that leaves before taking them,
/// a declined question, hands them on).
fn meta_locals_follow_overlay(kept: bool) {
    if !kept {
        META_LOCALS.with(|v| v.borrow_mut().clear());
    }
}

/// This file's constants (and constants' values) the Meta checker loaded on this thread since
/// the last call, by the overlay's names, with the objects they were decoded from: a session
/// that keeps them for another environment checks that it holds the same objects.
pub fn take_meta_locals() -> Vec<(NameId, Obj)> {
    META_LOCALS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

/// Replaces this thread's `META_LOCALS` buffer with `locals`, returning the previous buffer.
/// Used by `Persist` so re-entrant Meta arena overlays on the same thread never mix their
/// overlay-local `NameId`s into another overlay's `GlueSession`.
pub fn swap_meta_locals(locals: Vec<(NameId, Obj)>) -> Vec<(NameId, Obj)> {
    META_LOCALS.with(|v| std::mem::replace(&mut *v.borrow_mut(), locals))
}
