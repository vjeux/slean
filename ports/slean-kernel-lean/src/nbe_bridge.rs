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

pub(crate) mod import_terms;

use crate::cases_on::mk_name;
use crate::environment::{Environment, Found, Imports, constants_of};
use crate::exception::{NOT_DECIDED, R};
use crate::in_memory::{As, Somebodys};
use crate::open::Open;
use crate::records::{Read, Record, changed, name_of};
use crate::stack::room_to_check;
use crate::unfit::made_of;
use import_terms::{Asked, Terms as ImportTerms};
use lean_obj::{LString, Obj, Value as _};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::{DataValue as LDataValue, DataValueView, KVMap as LKVMap};
use lean_types::lean::declaration::{
    ConstantInfo as LInfo, ConstantInfoView as LInfoView, ConstantVal as LConstantVal,
    ConstructorApi, Declaration as LDecl, DeclarationView as LDeclView,
    DefinitionSafety as LSafety, DefinitionVal as LDefn, InductiveTypeApi,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView as LExprView};
use lean_types::lean::level::Level;
use lean_types::prelude::*;

/// A Lean object the stores' threads share: multi-threaded or persistent (lean-obj's `Shared`).
type SharedObj = lean_obj::Shared<Obj>;
use crate::codec::{self, Carry};
use slean_base::hash::Digest;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::regions;
use slean_base::sync::{Mutex, OnceLock};
use slean_kernel::fingerprint::{Fingerprint, Fingerprints};
use slean_kernel::{KernelError, Limit};
use slean_leanobj::abi::OffTheCount;
use slean_leanobj::decl::{self as lift, Constant};
use slean_leanobj::form::{Kept, Objects, Term, binder_info_obj};
use slean_pages::{ByRow, Place};
use slean_term::decl::{self as td, ConstantInfo, ExportDecl, Valued};
use slean_term::form::{Form as _, View, ViewOf};
use slean_term::{
    ExprId, ExprView, FVarId, KVMap, LevelId, MDataId, NameId, NameView, NatValue, Store, StrId,
    TermsMut,
};
use slean_term::{Frozen, Terms};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

/// The fast kernel's verdict on a declaration.
#[derive(Clone)]
pub(crate) enum Verdict {
    /// Accepted, and what each of its constants says (spec 014 FR98).
    Accept(Vec<Read>, Option<Arc<Open>>),
    /// Rejected by the kernel's check, which says so in its own words, or whose exception is in
    /// [`REJECTION`].
    Reject(String),
    /// Rejected by the bridge's own checks of the declaration before the kernel's (its names, a
    /// mutual block's own checks), with Lean's kernel's message.
    Refused(String),
    /// Stopped at a limit: no verdict.
    Stopped(Limit),
    /// slean-kernel cannot decide, and why.
    Decline(String),
    /// A declaration the bridge does not hand to the fast kernel.
    Unsupported(&'static str),
}

impl Verdict {
    fn label(&self) -> String {
        match self {
            Verdict::Accept(..) => "accept".into(),
            Verdict::Reject(m) => format!("reject ({})", one_line(m)),
            Verdict::Refused(m) => format!("refuse ({})", one_line(m)),
            Verdict::Stopped(l) => format!("stopped ({l:?})"),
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
        None => slean_base::eprintln!("{line}"),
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

/// `env.add(d, true)`, slean-kernel deciding (spec 014 FR15).
///
/// slean-kernel decides every declaration, in a batch elaboration (`lean` on one file, spec 010
/// FR17) as in a long-lived process (the language server's file workers, `--run`, the REPL,
/// Lake): its evaluation-based kernel, with the target version's kernel rules (spec 036 FR3), and
/// its port of Lean's type checker for an inductive block's generated terms and the quotient
/// package. A declaration's own terms go with its check, loaded constants come without their
/// values, and the stores are pooled across threads and bounded ([`with_known_for`]).
pub(crate) fn add_checked(env: &Environment, d: &LDecl) -> R<Environment> {
    slean_base::step::spoils("a declaration");
    let Some(log) = log_all() else {
        return decide(env, d);
    };
    // With `SLEAN_LOG=fast-kernel-all`, a line for the declaration: the verdict, the times and
    // what the evaluation-based kernel loaded (zero when it did not check it).
    PHASES.with(|p| p.set([0.0; 3]));
    DECODE_PHASES.with(|p| p.set([0.0; 3]));
    for c in [&LOADED, &VALUES, &HELD, &STORE, &KEPT] {
        c.with(|n| n.set(0));
    }
    let t = Instant::now();
    let r = decide(env, d);
    let verdict = match &r {
        Ok(_) => "accept",
        Err(e) => match **e {
            crate::exception::KernelError::DeterministicTimeout
            | crate::exception::KernelError::DeepRecursion
            | crate::exception::KernelError::OutOfStack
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
fn decide(env: &Environment, d: &LDecl) -> R<Environment> {
    let (r, how) = decide_cached(env, d);
    if slean_base::rechecking() {
        recheck_decl(env, d, how);
    }
    r
}

/// How [`decide_cached`] decided a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decided {
    Accepted,
    Rejected,
    /// A limit or a cancellation stopped it, or the kernel declined it: no verdict.
    Undecided,
}

/// [`decide`]'s verdict, on the caches.
fn decide_cached(env: &Environment, d: &LDecl) -> (R<Environment>, Decided) {
    let kind = decl_kind(d);
    // Lean's kernel counts heartbeats from where this thread's are: past the scope's limit already
    // (`addDecl` adding a declaration whose check timed out as an axiom, on the same thread), its
    // first step stops with a deterministic timeout (spec 014 FR31).
    if heartbeats_spent() {
        crate::ahead::past(d);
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
    // A cancelled check, or one in a process past its memory limit, stops as Lean's kernel stops one
    // (spec 014 FR15, FR31).
    if let Some(l) = crate::interrupt::stop_at_start() {
        crate::ahead::past(d);
        return (Err(limit_exception(l)), Decided::Undecided);
    }
    if matches!(kind, DeclKind::Inductive | DeclKind::Quot) {
        return match nbe_inductive_caught(env, d, diag) {
            IndOutcome::Added(e) => (Ok(e), Decided::Accepted),
            IndOutcome::Stopped(ex) => (Err(ex), Decided::Undecided),
            IndOutcome::Rejected(ex) => (Err(ex), Decided::Rejected),
            IndOutcome::Declined(why) => (declined(env, d, &why), Decided::Undecided),
        };
    }
    let found = |found: crate::ahead::Found| {
        if let Some(log) = log_all() {
            log.write(&format!("slean-kernel ahead: {}\n", decl_label(d)));
        }
        let (read, open) = found.says;
        (Verdict::Accept(read, open), None)
    };
    let check = || counted_check(env, d, diag);
    let (v, counts) = crate::ahead::turn(env, d, diag, found, check);
    match v {
        Verdict::Accept(read, open) => (
            constants_of(env, d).map(|constants| {
                let e = env.with(each_with(constants, read), open);
                match counts {
                    Some(counts) => e.set_diag(&with_unfolds(env, &counts)),
                    None => e,
                }
            }),
            Decided::Accepted,
        ),
        // spec 014 FR31: the fast kernel's rejection is the verdict, reported from its check.
        Verdict::Reject(m) => {
            let lean = REJECTION
                .with(|r| r.borrow_mut().take())
                .and_then(regions::Kept::into_held);
            let why = match changed_since(env, d) {
                Some(why) => crate::exception::other(env, &why),
                None => rejection(env, d, &m, lean),
            };
            (Err(why), Decided::Rejected)
        }
        Verdict::Refused(m) => (Err(crate::exception::other(env, &m)), Decided::Rejected),
        // Lean's kernel's limits, where the evaluation-based kernel reaches its own (spec 001
        // DEC-6).
        Verdict::Stopped(l) => (Err(limit_exception(l)), Decided::Undecided),
        // Out of its reach, which no declaration of Lean's tests or library meets (spec 014 FR15): no
        // second checker takes it.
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

/// spec 014 FR81: under `SLEAN_DEBUG=recheck`, the declaration `d`, decided `how` by the caches and
/// the stores, is checked again on a store, buffers and session of its own ([`fresh_check`]): the
/// two verdicts differing, the process panics, naming the declaration and both verdicts. A check
/// that decided nothing is not checked again, and a fresh check that decides nothing (a limit it
/// reaches uncached) is logged.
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
        (Decided::Accepted, Fresh::Accept) | (Decided::Rejected, Fresh::Reject) => Ok(()),
        (how, fresh) => Err(format!(
            "{} by the cached check, but a fresh check {}",
            match how {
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

/// `d` checked in `env` on a store, buffers and session of its own ([`cache_access::FreshCache`]); a
/// rejection checked again with every theorem's value, as [`check_with_policy`] does. This thread's
/// heartbeats and the check's thread-local answers are left as they were.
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
        Verdict::Accept(..) => Fresh::Accept,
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

/// The kernel's yes to `d` in `env`, before `d`'s turn: what it read of it, and what's to be asked of it yet. `None` where it's no
/// yes, whatever else ([`crate::ahead`]).
pub(crate) fn yes(env: &Environment, d: &LDecl) -> Option<(Vec<Read>, Option<Arc<Open>>)> {
    if crate::interrupt::stop_at_start().is_some() {
        return None;
    }
    let v = counted_check(env, d, false).0;
    // (its exception holds the environment, and nobody asks this thread for it)
    drop(REJECTION.take());
    match v {
        Verdict::Accept(read, open) => Some((read, open)),
        _ => None,
    }
}

/// Whether this thread's heartbeats are at the current scope's limit or past it: a check of Lean's
/// kernel would stop at its first step.
fn heartbeats_spent() -> bool {
    let spent =
        crate::interrupt::heartbeat_budget().is_some_and(|max| crate::interrupt::ticks() >= max);
    if spent {
        slean_rt::containers::asked::met_the_limit();
    }
    spent
}

/// Unfolding counts by constant of `st`, with Lean's names. (They go into a map.)
fn named_counts(st: &impl TermsMut, counts: &[(NameId, u64)]) -> Vec<(Name, u64)> {
    let mut counts = counts.to_vec();
    // order: each constant is there once
    counts.sort_unstable_by_key(|&(n, _)| n.any_order());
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
    env: &Imports,
    _d: &LDecl,
    m: &str,
    lean: Option<Box<crate::exception::KernelError>>,
) -> Box<crate::exception::KernelError> {
    lean.unwrap_or_else(|| crate::exception::other(env, m))
}

/// slean-kernel could not decide `d` (`why`): an error, which no declaration of Lean's tests or
/// library meets (the census, spec 014 FR15), marked `slean: unsupported:` (spec 040 FR3: the
/// oracle declines an item that meets one, a difference DIFFERENCES.md records).
fn declined(env: &Environment, d: &LDecl, why: &str) -> R<Environment> {
    census(|| (decl_label(d), format!("declined: {why}")));
    Err(crate::exception::other(
        env,
        &format!(
            "{NOT_DECIDED} slean-kernel cannot check '{}' ({why})",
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

/// The metadata objects of the store's and the loaded constants' terms (spec 014 FR15, FR29, FR31,
/// FR84): each object gets a slot, one for all that nothing tells apart, and its terms a marker map
/// ([`slean_term::Kept`]), which [`Enc`] and Meta's engine give back as the object, and by whose first one like
/// it the kernel tells metadata apart as Lean's does. What only a check's own terms hold is in a table of the
/// check's ([`Reader::marker`], [`LOCAL_KV`]).
#[derive(Default)]
struct KvTable {
    /// The fields past a store's numbers that these terms' projections name, and those of a check's own.
    fields: codec::BigFields,
    /// Each with the slot of the first one like it, where that was asked for ([`KvTable::first`]).
    objs: Vec<(SharedObj, Option<u64>)>,
    /// The slots of the objects, by what they're made of.
    by_content: FxHashMap<Digest, u64>,
    /// The first ones met of those that Lean's `==` takes for the same, by their hash ([`kvmap_hash`]).
    firsts: FxHashMap<u64, Vec<u64>>,
    /// The slots by address, of the objects whose address no other object can take while this is
    /// asked: those `objs` holds, and persistent ones.
    slots: FxHashMap<usize, u64>,
}

/// A hash of the Lean `KVMap` object `kv`'s content: the same for the maps [`kvmap_eq`] finds equal.
pub fn kvmap_hash(kv: &Obj) -> u64 {
    use lean_types::containers::ProdApi as _;
    use lean_types::lean::data::kv_map::KVMapApi as _;
    use std::hash::Hasher as _;
    let mut h = slean_base::hash::table::FxHasher::default();
    if kv.is_scalar() {
        return h.finish();
    }
    for entry in LKVMap::cast_ref(kv).entries().iter() {
        h.write_u64(entry.fst().hash());
        match entry.snd().view() {
            DataValueView::OfString { v } => h.write(v.as_bytes()),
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
    use lean_types::lean::data::kv_map::KVMapApi as _;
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
                if pa.fst() != pb.fst() || !LDataValue::beq(pa.snd(), pb.snd()) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

/// A metadata object with what a [`KvTable`] finds it by, each worked out once it's asked for.
struct Metadata<'a> {
    kv: &'a Obj,
    made_of: std::cell::OnceCell<Digest>,
    hash: std::cell::OnceCell<u64>,
}

impl<'a> Metadata<'a> {
    fn new(kv: &'a Obj) -> Metadata<'a> {
        Metadata {
            kv,
            made_of: Default::default(),
            hash: Default::default(),
        }
    }

    fn made_of(&self) -> Digest {
        *self.made_of.get_or_init(|| made_of(self.kv))
    }

    fn hash(&self) -> u64 {
        *self.hash.get_or_init(|| kvmap_hash(self.kv))
    }
}

impl KvTable {
    /// Whether no term has anything that's here.
    fn is_empty(&self) -> bool {
        self.fields.is_empty() && self.objs.is_empty()
    }

    /// The slot of the object `m`: one for all that are made of the same (spec 014 FR15). An object this does not
    /// hold is found by its content each time, never recorded by its address: once freed, another map could be
    /// there, and got its slot.
    fn slot(&mut self, m: &Metadata<'_>) -> u64 {
        if let Some(slot) = self.met(m) {
            return slot;
        }
        let known = self.find(m);
        let slot = known.unwrap_or_else(|| {
            let slot = self.objs.len() as u64;
            self.objs.push((lean_obj::Shared::new(m.kv.clone()), None));
            self.by_content.insert(m.made_of(), slot);
            slot
        });
        if known.is_none() || m.kv.rc() == 0 {
            self.slots.insert(m.kv.addr(), slot);
        }
        slot
    }

    /// The slot of `m`, if this very object is one of those whose address no other object can take.
    fn met(&self, m: &Metadata<'_>) -> Option<u64> {
        self.slots.get(&m.kv.addr()).copied()
    }

    /// The slot of the objects that are made of what `m` is, if one is held.
    fn find(&self, m: &Metadata<'_>) -> Option<u64> {
        if self.by_content.is_empty() {
            return None;
        }
        self.by_content.get(&m.made_of()).copied()
    }

    /// The slot of the first object met that Lean's `==` takes for `m`, if one is held.
    fn like(&self, m: &Metadata<'_>) -> Option<u64> {
        if self.firsts.is_empty() {
            return None;
        }
        let equal = |&&slot: &&u64| kvmap_eq(self.objs[slot as usize].0.get(), m.kv);
        self.firsts.get(&m.hash())?.iter().find(equal).copied()
    }

    /// The same of `m`, whose slot is `slot`, and which is the first from now on if there was none.
    fn first(&mut self, m: &Metadata<'_>, slot: u64) -> u64 {
        if let Some(first) = self.objs[slot as usize].1 {
            return first;
        }
        let first = self.like(m).unwrap_or_else(|| {
            self.firsts.entry(m.hash()).or_default().push(slot);
            slot
        });
        self.objs[slot as usize].1 = Some(first);
        first
    }

    /// The metadata object stored at `slot`, if any.
    fn get(&self, slot: u64) -> Option<Obj> {
        if slot & LOCAL_KV != 0 {
            return None;
        }
        self.objs.get(slot as usize).map(|(o, _)| o.get().clone())
    }
}

/// Shared handle to a store's [`KvTable`] so Meta queries ([`with_persistent_meta_checker`]) can
/// resolve loaded-constant metadata markers without holding a mutable borrow on [`Known`].
type SharedKvTable = std::sync::Arc<slean_base::sync::Mutex<KvTable>>;

/// `table`, no other thread's while the guard is there.
fn locked(table: &SharedKvTable) -> slean_base::sync::MutexGuard<'_, KvTable> {
    table.lock().unwrap_or_else(|e| e.into_inner())
}

/// A check's own metadata objects: those of its declaration's or question's terms that the store's
/// table lacks, by the slots of their markers ([`LOCAL_KV`]); gone with the check.
type OwnKvTable = std::cell::RefCell<KvTable>;

/// The bit of the markers of a check's own metadata objects ([`OwnKvTable`]): the others are the
/// store's.
const LOCAL_KV: u64 = 1 << 63;

/// The marker map of the metadata object with the slot `object`, `like` being the first one's like it.
fn kv_marker((object, like): (u64, u64)) -> KVMap {
    let by = slean_term::Keeper::Declarations;
    let kept = slean_term::Kept { by, object, like };
    KVMap(vec![(NameId::ANONYMOUS, slean_term::DataValue::Kept(kept))])
}

/// What decoding remembers from one declaration to the next: the ids of the objects decoded
/// (by address), with the objects kept alive while they are in the tables.
#[derive(Default)]
struct Memo {
    names: FxHashMap<usize, NameId>,
    levels: FxHashMap<usize, LevelId>,
    exprs: FxHashMap<usize, ExprId>,
    fvars: FxHashMap<NameId, u32>,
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

    /// An empty memo for a scratch decode ([`Reader::scratch`]: a constant's load, a value, the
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
        self.keep.clear();
        SCRATCH_MEMO.with(|m| *m.borrow_mut() = self);
    }
}

/// The names a decoding remembers: in its own memo, over the store's ([`Reader::base`]).
struct MemoNames<'a> {
    own: &'a mut Memo,
    base: Option<&'a Memo>,
    /// Whether a name is kept alive with its id: a scratch decoding's objects outlive its memo
    /// ([`Reader::scratch`]).
    keep: bool,
}

impl crate::names::NameIds for MemoNames<'_> {
    /// (spec 014 FR98: else a module could be written whose importers don't find a constant by its name)
    const BY_HASH: bool = true;
    #[inline(always)]
    fn known(&self, addr: usize) -> Option<NameId> {
        let own = self.own.names.get(&addr);
        own.or_else(|| self.base.and_then(|b| b.names.get(&addr)))
            .copied()
    }
    #[inline]
    fn remember(&mut self, n: &Name, id: NameId) {
        self.own.names.insert(n.obj().addr(), id);
        if self.keep {
            self.own.retain(n.obj());
        }
    }
    #[inline]
    fn remember_at(&mut self, addr: usize, id: NameId) {
        self.own.names.insert(addr, id);
    }
}

/// The objects of the names of a store ([`Known::names`]), for its loaders: only the store's own names are
/// remembered. An overlay's ids don't last: the checker may start a new session between two loads.
struct StoreNames<'a>(&'a std::cell::RefCell<FxHashMap<NameId, SharedObj>>);

impl crate::names::NameObjs for StoreNames<'_> {
    fn known(&self, id: NameId) -> Option<Name> {
        let held = self.0.borrow().get(&id).map(|o| o.get().clone());
        held.map(Name::from_obj)
    }
    fn remember(&mut self, id: NameId, n: &Name) {
        if !id.is_local() {
            let o = lean_obj::Shared::new(n.obj().clone());
            self.0.borrow_mut().insert(id, o);
        }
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

/// Lean's terms into the store `b` ([`crate::codec`]).
struct Dec<'s, B: TermsMut> {
    b: &'s mut B,
    r: Reader<'s>,
}

impl<'s, B: TermsMut> std::ops::Deref for Dec<'s, B> {
    type Target = Reader<'s>;
    fn deref(&self) -> &Reader<'s> {
        &self.r
    }
}

impl<B: TermsMut> std::ops::DerefMut for Dec<'_, B> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.r
    }
}

/// What the kernel remembers of Lean's terms as it reads them, and what it makes of their variables, metavariables
/// and metadata.
struct Reader<'s> {
    m: Memo,
    /// Decode theorems' values too (otherwise left out).
    theorems: bool,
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
    /// computes with as the runtime does; a number in another form than Lean's, which is another number to it, there or in a name, and any other name
    /// that is none of a store's ([`crate::names::Unfit`]);
    /// a variable's index or a count past 2^32, which would be read as another (two indices made one);
    /// a level or a term whose object says something else of it than its parts make ([`Reader::by_parts`]).
    unsupported: Option<&'static str>,
    /// Take a level and a term for what its parts make, whatever its object says of it (spec 014 FR119): for a question of
    /// Meta's, whose answers are no proofs. What the kernel goes by has to say what its parts make, as Lean's kernel goes by that.
    by_parts: bool,
    /// Constants to be looked up, and those that the decoded terms name, where that's asked for.
    pending: Vec<Name>,
    /// Constants already queued or looked up.
    queued: FxHashSet<NameId>,
    /// Whether to say which constants a declaration names ([`Own::named`], [`Reader::pending`]).
    naming: bool,
    /// The objects the decoded terms came from, by term: a query (`Kernel.whnf` and its kin) gives
    /// them back for the terms it returns ([`kernel_query`]).
    by_id: Option<FxHashMap<ExprId, Expr>>,
    /// Decoding a query's terms ([`kernel_query`]): a free variable is one of its context's (in
    /// `m.fvars`, the checker's own variables).
    query: bool,
    /// What a query's terms name that has no type, by the checker's id ([`OUTSIDE_FVARS`] on): free
    /// variables its context does not declare, and metavariables.
    outside: Vec<(u32, Expr, slean_kernel::nbe::Stranger)>,
    /// The metavariables among them.
    mvars: FxHashMap<NameId, u32>,
    /// The store's and the loaded constants' metadata objects ([`KvTable`]).
    kvt: &'s SharedKvTable,
    /// The check's own ([`OwnKvTable`]), and whether these are its terms or a constant's it loads.
    own_kvs: Option<(&'s OwnKvTable, bool)>,
    /// The memo of the store a scratch decoding's overlay is over ([`Known::memo`], read only):
    /// a name or level it holds an id for has that id in the overlay too (the overlay interns
    /// over the store, `slean_term::Local`), so it is not decoded again (spec 014 FR15).
    base: Option<&'s Memo>,
    /// [`Reader::base`]'s expressions too: for a decoding that marks metadata as the store's does
    /// (a loaded constant's terms), whose terms the store's ids are then; not for a declaration's own
    /// terms, whose metadata may be its own ([`Reader::own_kvs`]).
    base_exprs: bool,
}

impl Reader<'_> {
    /// spec 014 FR84: the slot of the metadata object `kv`, and that of the first one met that Lean's `==` takes
    /// for the same: one for all of these in a check, whether its own terms hold them or a constant's.
    fn marker(&self, kv: &Obj) -> (u64, u64) {
        let (m, mut held) = (Metadata::new(kv), locked(self.kvt));
        let Some((own, mine)) = self.own_kvs else {
            let slot = held.slot(&m);
            return (slot, held.first(&m, slot));
        };
        let mut own = own.borrow_mut();
        let of_own = |slot| LOCAL_KV | slot;
        let object = own.met(&m).map(of_own).or_else(|| held.met(&m));
        // (A constant's, too, that the check's own terms hold: the store's table lacked it then.)
        let object = object.or_else(|| own.find(&m).map(of_own));
        let object = object.unwrap_or_else(|| match held.find(&m) {
            None if mine => of_own(own.slot(&m)),
            _ => held.slot(&m),
        });
        let like = own.like(&m).map(of_own).or_else(|| held.like(&m));
        let like = like.unwrap_or_else(|| match object & LOCAL_KV {
            0 => held.first(&m, object),
            _ => of_own(own.first(&m, object & !LOCAL_KV)),
        });
        (object, like)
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
    /// [`Reader::base_exprs`]) the store's.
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

    /// What is here for something the store can't hold as Lean has it: `why` is noted.
    fn unfit<T>(&mut self, why: &'static str, stand_in: T) -> T {
        self.unsupported.get_or_insert(why);
        stand_in
    }

    /// A variable's index, or a count of a constant's: past 2^32, not one the store's terms hold.
    fn index(&mut self, o: &lean_obj::Nat) -> u32 {
        codec::index(o).unwrap_or_else(|| self.unfit(BIG_INDEX, 0))
    }

    fn name_id(&mut self, st: &mut impl TermsMut, n: &Name) -> NameId {
        let ids = &mut MemoNames {
            own: &mut self.m,
            base: self.base,
            keep: !self.scratch,
        };
        let id = crate::names::name_id(st, n, ids);
        id.unwrap_or_else(|why| self.unfit(why.reason(), NameId::ANONYMOUS))
    }

    /// The number of the next free variable of a declaration, a query or its context, below
    /// [`OUTSIDE_FVARS`]: past it, the declaration or the query is refused ([`Reader::unsupported`]).
    fn next_fvar(&mut self, at: usize) -> u32 {
        slean_term::number(at, OUTSIDE_FVARS).unwrap_or_else(|| self.unfit(BIG_INDEX, 0))
    }

    /// The checker's variable for `e`, something a query's terms name that has no type.
    fn stranger(&mut self, e: &Expr, kind: slean_kernel::nbe::Stranger) -> u32 {
        let id = OUTSIDE_FVARS + self.next_fvar(self.outside.len());
        self.outside.push((id, e.clone(), kind));
        id
    }
}

/// Nothing stops it: what a store can't hold is noted ([`Reader::unsupported`]) and something else stands in its place.
///
/// A node with one reference (Lean's `is_likely_unshared`) has one parent, so it is met once: it's neither looked up
/// nor remembered.
impl<'o, B: TermsMut> Carry<Objects<'o>, B> for Reader<'_> {
    type Stop = std::convert::Infallible;

    /// (A term that has something which the store can't hold is read no further: none of it is remembered, and there can be
    /// more ways to a part of it than anyone counts.)
    #[inline]
    fn known(&mut self, _: &Objects<'o>, st: &mut B, e: Term<'o>) -> Option<ExprId> {
        let o = e.0.obj();
        let known = (!o.is_likely_unshared()).then(|| self.memo_expr(o.addr()));
        let over = || self.unsupported.map(|_| st.mk_sort(LevelId::ZERO));
        known.flatten().or_else(over)
    }

    /// (Each term that's read comes by here, its parts before it.)
    #[inline]
    fn found(&mut self, _: &B, e: Term<'o>, id: ExprId) -> Result<(), Self::Stop> {
        let o = e.0.obj();
        if !self.by_parts && !lean_types::computed::expr_is_as_it_says(e.0) {
            self.unfit(crate::names::Unfit::AnotherWord.reason(), ());
        }
        // (after something the store can't hold, a term isn't what Lean has: it answers for nothing later)
        if !o.is_likely_unshared() && self.unsupported.is_none() {
            self.m.exprs.insert(o.addr(), id);
            if !self.scratch {
                self.m.retain(o);
            }
        }
        if let Some(t) = &mut self.by_id {
            t.entry(id).or_insert_with(|| e.0.clone());
        }
        Ok(())
    }

    fn known_level(&mut self, _: &mut B, l: &'o Level) -> Option<LevelId> {
        let known = self.memo_level(l.obj().addr());
        known.or_else(|| self.unsupported.map(|_| LevelId::ZERO))
    }

    fn found_level(&mut self, l: &'o Level, id: LevelId) {
        if !self.by_parts && !lean_types::computed::level_is_as_it_says(l) {
            self.unfit(crate::names::Unfit::AnotherWord.reason(), ());
        }
        if self.unsupported.is_none() {
            self.m.levels.insert(l.obj().addr(), id);
            if !self.scratch {
                self.m.retain(l.obj());
            }
        }
    }

    fn name(&mut self, _: &Objects<'o>, st: &mut B, n: &'o Name) -> Result<NameId, Self::Stop> {
        Ok(self.name_id(st, n))
    }

    fn names(&mut self, _: &Objects<'o>, n: &'o Name, id: NameId) {
        if self.naming && self.queued.insert(id) {
            self.pending.push(n.clone());
        }
    }

    fn bvar(&mut self, _: &mut B, i: &'o lean_obj::Nat) -> Result<u32, Self::Stop> {
        Ok(self.index(i))
    }

    fn field(&mut self, _: &mut B, i: &'o lean_obj::Nat) -> Result<u32, Self::Stop> {
        let i = codec::field(i, |i| locked(self.kvt).fields.place(i));
        Ok(i.unwrap_or_else(|| self.unfit(BIG_INDEX, 0)))
    }

    fn nat(
        &mut self,
        _: &Objects<'o>,
        st: &mut B,
        _: Term<'o>,
        n: &'o lean_obj::Nat,
    ) -> Result<ExprView, Self::Stop> {
        let n = codec::nat_value(st, n);
        let n = n.unwrap_or_else(|why| {
            let why = match why {
                crate::names::Unfit::NegativeNumber => NEGATIVE_LITERAL,
                why => why.reason(),
            };
            self.unfit(why, NatValue::Small(0))
        });
        Ok(ExprView::Nat(n))
    }

    fn text(&mut self, _: &Objects<'o>, st: &mut B, s: &'o LString) -> Result<StrId, Self::Stop> {
        let id = codec::str_id(st, s);
        Ok(id.unwrap_or_else(|why| self.unfit(why.reason(), st.intern_str(""))))
    }

    fn fvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut B,
        e: Term<'o>,
        x: &'o Name,
    ) -> Result<ExprView, Self::Stop> {
        let n = self.name_id(st, x);
        if self.query && !self.m.fvars.contains_key(&n) {
            // A variable the query's context does not declare: one the checker knows nothing of, as Lean's
            // kernel takes it (reduced around, reported when its type is needed).
            let id = self.stranger(e.0, slean_kernel::nbe::Stranger::FreeVar);
            self.m.fvars.insert(n, id);
        }
        let next = self.next_fvar(self.m.fvars.len());
        Ok(ExprView::FVar(FVarId(
            *self.m.fvars.entry(n).or_insert(next),
        )))
    }

    fn mvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut B,
        e: Term<'o>,
        m: &'o Name,
    ) -> Result<ExprView, Self::Stop> {
        let n = self.name_id(st, m);
        if !self.query {
            return Ok(ExprView::MVar(n));
        }
        // As a variable of no declaration.
        let id = match self.mvars.get(&n) {
            Some(&id) => id,
            None => {
                let id = self.stranger(e.0, slean_kernel::nbe::Stranger::MetaVar);
                self.mvars.insert(n, id);
                id
            }
        };
        Ok(ExprView::FVar(FVarId(id)))
    }

    fn level_mvar(
        &mut self,
        _: &Objects<'o>,
        st: &mut B,
        m: &'o Name,
    ) -> Result<NameId, Self::Stop> {
        Ok(self.name_id(st, m))
    }

    fn mdata(
        &mut self,
        _: &Objects<'o>,
        st: &mut B,
        _: Term<'o>,
        m: &'o LKVMap,
    ) -> Result<Option<MDataId>, Self::Stop> {
        Ok(Some(st.intern_mdata(kv_marker(self.marker(m.obj())))))
    }
}

/// The same for a term of a file whose objects are made as somebody reads them, by its rows ([`ByRow`]). It's remembered by where the objects are, or
/// will be, so both ways find what either has read; they're never freed, and nothing holds them. What a store can't hold no file has either.
impl<B: TermsMut> Carry<ByRow, B> for Reader<'_> {
    type Stop = slean_pack::raw::Error;

    #[inline]
    fn known(&mut self, _: &ByRow, st: &mut B, e: Place<ExprId>) -> Option<ExprId> {
        let over = || self.unsupported.map(|_| st.mk_sort(LevelId::ZERO));
        self.memo_expr(e.at()).or_else(over)
    }

    #[inline]
    fn found(&mut self, _: &B, e: Place<ExprId>, id: ExprId) -> Result<(), Self::Stop> {
        if self.unsupported.is_none() {
            self.m.exprs.insert(e.at(), id);
        }
        Ok(())
    }

    fn known_level(&mut self, _: &mut B, l: Place<LevelId>) -> Option<LevelId> {
        let known = self.memo_level(l.at());
        known.or_else(|| self.unsupported.map(|_| LevelId::ZERO))
    }

    fn found_level(&mut self, l: Place<LevelId>, id: LevelId) {
        if self.unsupported.is_none() {
            self.m.levels.insert(l.at(), id);
        }
    }

    fn name(&mut self, f: &ByRow, st: &mut B, n: Place<NameId>) -> Result<NameId, Self::Stop> {
        let ids = &mut MemoNames {
            own: &mut self.m,
            base: self.base,
            keep: !self.scratch,
        };
        crate::names::name_id_by_row(st, f, n, ids)
    }

    fn names(&mut self, f: &ByRow, n: Place<NameId>, id: NameId) {
        if self.naming && self.queued.insert(id) {
            self.pending.push(Name::from_obj(f.name_object(n)));
        }
    }

    fn bvar(&mut self, _: &mut B, i: u32) -> Result<u32, Self::Stop> {
        Ok(i)
    }

    fn field(&mut self, _: &mut B, i: u32) -> Result<u32, Self::Stop> {
        Ok(match codec::small_field(i) {
            Some(i) => i,
            None => {
                let i = locked(self.kvt)
                    .fields
                    .place(&lean_obj::Nat::from_u64(i.into()));
                i.unwrap_or_else(|| self.unfit(BIG_INDEX, 0))
            }
        })
    }

    fn nat(
        &mut self,
        f: &ByRow,
        st: &mut B,
        _: Place<ExprId>,
        n: NatValue,
    ) -> Result<ExprView, Self::Stop> {
        Ok(ExprView::Nat(match n {
            NatValue::Small(n) => NatValue::Small(n),
            // (one that's below 2^64 is no big one in a file, either)
            NatValue::Big(n) => NatValue::Big(st.intern_big_nat(f.tables().nat(n.0)?)),
        }))
    }

    fn text(&mut self, f: &ByRow, st: &mut B, s: StrId) -> Result<StrId, Self::Stop> {
        Ok(st.intern_str(f.tables().str(s.0)?))
    }

    fn fvar(
        &mut self,
        f: &ByRow,
        st: &mut B,
        _: Place<ExprId>,
        x: FVarId,
    ) -> Result<ExprView, Self::Stop> {
        // (a file's free variable is its name)
        let n = Carry::<ByRow, B>::name(self, f, st, f.fvar_name(x))?;
        let next = self.next_fvar(self.m.fvars.len());
        let id = *self.m.fvars.entry(n).or_insert(next);
        Ok(ExprView::FVar(FVarId(id)))
    }

    fn mvar(
        &mut self,
        f: &ByRow,
        st: &mut B,
        _: Place<ExprId>,
        m: Place<NameId>,
    ) -> Result<ExprView, Self::Stop> {
        Ok(ExprView::MVar(Carry::<ByRow, B>::name(self, f, st, m)?))
    }

    fn level_mvar(
        &mut self,
        f: &ByRow,
        st: &mut B,
        m: Place<NameId>,
    ) -> Result<NameId, Self::Stop> {
        Carry::<ByRow, B>::name(self, f, st, m)
    }

    fn mdata(
        &mut self,
        f: &ByRow,
        st: &mut B,
        _: Place<ExprId>,
        m: MDataId,
    ) -> Result<Option<MDataId>, Self::Stop> {
        let kv = f.mdata(m)?;
        Ok(Some(st.intern_mdata(kv_marker(self.marker(&kv)))))
    }
}

/// A constant of Lean's into the store ([`Dec::into_store`]). What the store can't hold is noted
/// ([`Reader::unsupported`]) and something else stands in its place, so nothing fails.
struct Lifting<'a, 's, B: TermsMut> {
    dec: &'a mut Dec<'s, B>,
    /// Whether definitions, theorems and opaque constants get their values, or [`ExprId::NONE`].
    values: [bool; 3],
}

impl<B: TermsMut> td::Parts<&Name, &Expr, &lean_obj::Nat> for Lifting<'_, '_, B> {
    type Name = NameId;
    type Expr = ExprId;
    type Count = u32;
    type Error = std::convert::Infallible;
    fn name(&mut self, n: &Name) -> Result<NameId, Self::Error> {
        Ok(self.dec.name(n))
    }
    fn expr(&mut self, e: &Expr) -> Result<ExprId, Self::Error> {
        Ok(self.dec.expr(e))
    }
    fn value(&mut self, e: &Expr, of: Valued) -> Result<ExprId, Self::Error> {
        match self.values[of as usize] {
            true => self.expr(e),
            false => Ok(ExprId::NONE),
        }
    }
    fn count(&mut self, c: &lean_obj::Nat, _: &'static str) -> Result<u32, Self::Error> {
        Ok(self.dec.count(c))
    }
}

impl<'s, B: TermsMut> Dec<'s, B> {
    fn new(b: &'s mut B, m: Memo, theorems: bool, kvt: &'s SharedKvTable) -> Self {
        let r = Reader {
            m,
            theorems,
            scratch: false,
            values: true,
            unsupported: None,
            by_parts: false,
            pending: Vec::new(),
            queued: FxHashSet::default(),
            naming: false,
            by_id: None,
            query: false,
            outside: Vec::new(),
            mvars: FxHashMap::default(),
            kvt,
            own_kvs: None,
            base: None,
            base_exprs: false,
        };
        Dec { b, r }
    }

    /// A count of a constant's record (parameters, indices, fields, ...): past 2^32, not one
    /// the store's records hold ([`Reader::unsupported`]).
    fn count(&mut self, o: &lean_obj::Nat) -> u32 {
        self.r.index(o)
    }

    fn name(&mut self, n: &Name) -> NameId {
        self.r.name_id(self.b, n)
    }

    fn names(&mut self, l: &List<Name>) -> Vec<NameId> {
        l.iter().map(|n| self.name(n)).collect()
    }

    /// What `read` makes, and whether it met something that the store can't hold as Lean has it.
    fn noting<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> (T, bool) {
        let before = self.unsupported.take();
        let r = read(self);
        (
            r,
            std::mem::replace(&mut self.unsupported, before).is_some(),
        )
    }

    /// The term `root` in the store.
    fn expr(&mut self, root: &Expr) -> ExprId {
        if let Some(id) = self.r.memo_expr(root.obj().addr()) {
            return id;
        }
        // (A file's term by its rows, so that nobody makes the objects for this alone. But a query gives its objects back; and where a row can't be
        // read, reading its object ends the process with the file's name.)
        if self.by_id.is_none()
            && let Some((rows, root)) = ByRow::of(root.obj().addr())
            && let Ok(id) = codec::new_expr(&rows, self.b, root, &mut self.r)
        {
            return id;
        }
        let mut kept = Kept::default();
        let Ok(id) = codec::new_expr(&Objects::new(&mut kept), self.b, Term(root), &mut self.r);
        id
    }

    fn queue_name(&mut self, n: &Name) {
        let id = self.name(n);
        if self.queued.insert(id) {
            self.pending.push(n.clone());
        }
    }

    /// `c` in the store, with the values of definitions, theorems and opaque constants where `values` says so.
    fn into_store(&mut self, c: Constant<'_>, values: [bool; 3]) -> ConstantInfo {
        let Ok(c) = c.map(&mut Lifting { dec: self, values });
        c
    }

    /// A constant of the environment (its value left out for a theorem or opaque constant;
    /// the constants its inductive block holds queued).
    fn constant(&mut self, ci: &LInfo) -> ConstantInfo {
        let has_proofs = self.theorems && self.values;
        let c = match has_proofs {
            true => lift::constant(ci),
            false => lift::constant_as_stated(ci),
        };
        c.related().for_each(|n| self.queue_name(n));
        self.into_store(c, [self.values, has_proofs, false])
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
        let id = self.name(n);
        if skip.contains(&id) {
            return;
        }
        let found = env.find(n, || name_fingerprint(self.b, id));
        let is_imported = matches!(found, Some(Found::Imported(_)));
        if let Some(f) = &found
            && known.has_read(id, f.info().obj(), is_imported)
        {
            return;
        }
        // (One that isn't what got in any more is none here: the loader says so when a check needs it. Neither is an open one:
        // the loader has to know when a check goes by it, spec 014 FR103.)
        let is_open = matches!(&found, Some(Found::Own(r)) if r.open.is_some());
        let read = found.filter(|_| !is_open);
        let read = read.and_then(|f| {
            let c = self.believed(id, &f)?;
            Some((f, c))
        });
        match read {
            Some((found, c)) => {
                if known.env.get(id).is_some() {
                    known.env.replace(c);
                } else {
                    known.env.add(c, 0);
                }
                if !is_imported {
                    known.locals.push(id);
                }
                known.objs.insert(
                    id,
                    (
                        lean_obj::Shared::new(found.info().obj().clone()),
                        is_imported,
                    ),
                );
            }
            None => {
                if known.objs.remove(&id).is_some() {
                    known.env.hide(id);
                }
            }
        }
    }

    /// The constant `found` under the name `id`; `None` when it isn't what got into the environment (spec 014 FR98), or the
    /// store can't hold it.
    fn believed(&mut self, id: NameId, found: &Found<'_>) -> Option<ConstantInfo> {
        let (c, unfit) = self.noting(|dec| dec.constant(found.info()));
        let same = match found {
            Found::Own(r) => fingerprint(self.b, self.kvt, &c).statement == r.fingerprint.statement,
            Found::Imported(_) => c.name() == id,
        };
        (same && !unfit).then_some(c)
    }
}

/// spec 014 FR15: the constants a check names that the store does not hold, decoded
/// from Lean's environment into the checker's overlay when the fast kernel first needs one (its
/// type to infer a term's, its value to unfold it), not before: a declaration's constants reach,
/// through definitions' values, much of what it imports.
struct Loader<'e> {
    /// The imports of the environment that the check is in.
    imports: &'e Imports,
    constants: Constants<'e>,
    /// Theorems' values too ([`Known::theorems`]).
    theorems: bool,
    /// The declaration's own constants: never loaded (the check holds them).
    skip: &'e FxHashSet<NameId>,
    /// This file's constants decoded into the store by earlier checks ([`Known::locals_held`]).
    held: &'e FxHashMap<NameId, (Arc<Record>, ConstantInfo)>,
    /// Lean's names of the store's name ids ([`Known::names`]).
    names: &'e std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
    /// The imported constants loaded (name, constant), for the store after the check.
    imported: std::cell::RefCell<Vec<(Obj, Obj)>>,
    /// This file's constants loaded without one held for their object, for the store
    /// after the check (name, constant).
    fresh: std::cell::RefCell<Vec<(Obj, Arc<Record>)>>,
    /// Why the check comes to nothing: a constant isn't what got into the environment any more (spec 014 FR98).
    changed: std::cell::RefCell<Option<String>>,
    /// The open constants that the check asked for (spec 014 FR103).
    open: std::cell::RefCell<Vec<Arc<Record>>>,
    /// The values the kernel asked for ([`Loader::value`], for `SLEAN_LOG=fast-kernel-all`).
    values: std::cell::Cell<usize>,
    /// Their constants (name, constant), and whether it's the imports', for the store after the check.
    asked: std::cell::RefCell<Vec<(Obj, Obj, bool)>>,
    /// The metadata objects of the loaded constants' terms ([`Known::kvt`]).
    kvt: &'e SharedKvTable,
    /// Those the check's own terms hold ([`Reader::own_kvs`]).
    own_kvs: Option<&'e OwnKvTable>,
    /// The store's memo ([`Known::memo`], [`Reader::base`]).
    memo: &'e Memo,
}

/// Where a check's constants are read from.
#[derive(Clone, Copy)]
enum Constants<'e> {
    /// The environment that a declaration goes into, or that the kernel is asked about.
    Kernels(&'e Environment),
    /// The one that a question of Meta's is in when it asks ([`with_persistent_meta_checker`]), with what the kernel
    /// has not seen yet.
    Metas(&'e dyn MetaConstants),
}

/// Where a question of Meta's finds constants: the environment that it's in when it asks.
pub trait MetaConstants {
    fn find(&self, n: &Name) -> Option<Obj>;

    /// Whether the environment's own branch has `n`, not one that a proof was made on.
    fn is_own(&self, n: &Name) -> bool;

    /// Whether the environment has the constant `c`, this object, as far as that can be told at once.
    fn has(&self, c: &Obj) -> bool;
}

/// A constant that a loader found.
struct Loaded {
    info: LInfo,
    imported: bool,
    /// How it got into the environment, for one of this file's that the kernel reads.
    record: Option<Arc<Record>>,
}

impl Loader<'_> {
    /// The constant `n`, which is `name` in `t`.
    fn find(&self, t: &impl Terms, name: NameId, n: &Name) -> Option<Loaded> {
        Some(match self.constants {
            Constants::Kernels(env) => match env.find(n, || name_fingerprint(t, name))? {
                Found::Imported(c) => Loaded {
                    info: c.clone(),
                    imported: true,
                    record: None,
                },
                Found::Own(r) => {
                    if r.open.is_some() {
                        self.open.borrow_mut().push(r.clone());
                    }
                    Loaded {
                        info: r.info().clone(),
                        imported: false,
                        record: Some(r.clone()),
                    }
                }
            },
            Constants::Metas(all) => {
                let info = LInfo::from_obj(all.find(n)?);
                let same = |c: LInfo| c.obj().ptr_eq(info.obj());
                Loaded {
                    // Only a constant literally present in `constants.map₁` is an immutable imported constant; any
                    // other (including a local declaration marked persistent via `Runtime.markPersistent` with
                    // `rc() == 0`) is treated as local so it is never permanently cached in `Known::env`, where
                    // another environment's check finds it.
                    imported: self.imports.imported(n).is_some_and(same),
                    info,
                    record: None,
                }
            }
        })
    }

    /// An error unless what was read of the constant `n` is what got into the environment (spec 014 FR98): one of that
    /// name (`named`), and for a constant of this file's what its `record` says, as `same` finds.
    fn believe(
        &self,
        n: &Name,
        named: bool,
        record: &Option<Arc<Record>>,
        same: impl FnOnce(&Fingerprint) -> bool,
    ) -> Result<(), String> {
        if named && record.as_ref().is_none_or(|r| same(&r.fingerprint)) {
            return Ok(());
        }
        let why = changed(n);
        *self.changed.borrow_mut() = Some(why.clone());
        Err(why)
    }

    /// Why no check goes by the constant `ci`, `n`, which the store can't hold for `why`: for that where it got in so, else
    /// because it was changed since.
    fn not_held<B: TermsMut>(
        &self,
        dec: &mut Dec<'_, B>,
        n: &Name,
        ci: &LInfo,
        record: &Option<Arc<Record>>,
        why: &str,
    ) -> String {
        let got_in = |f: &Fingerprint| *f == says(dec, ci).1.fingerprint;
        match self.believe(n, true, record, got_in) {
            Ok(()) => why.into(),
            Err(changed) => changed,
        }
    }
}

impl<'e> Loader<'e> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        imports: &'e Imports,
        constants: Constants<'e>,
        theorems: bool,
        skip: &'e FxHashSet<NameId>,
        held: &'e FxHashMap<NameId, (Arc<Record>, ConstantInfo)>,
        names: &'e std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
        kvt: &'e SharedKvTable,
        memo: &'e Memo,
    ) -> Loader<'e> {
        Loader {
            kvt,
            own_kvs: None,
            memo,
            imports,
            constants,
            theorems,
            skip,
            held,
            names,
            imported: Default::default(),
            fresh: Default::default(),
            values: Default::default(),
            asked: Default::default(),
            changed: Default::default(),
            open: Default::default(),
        }
    }
}

impl slean_kernel::EnvLoader for Loader<'_> {
    fn load(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<ConstantInfo>, String> {
        let c = self.load_from(name, local)?;
        Ok(c.map(|(c, _)| c))
    }

    /// The value of the definition, theorem or opaque constant `name` the kernel unfolds, which
    /// its record left out (`Dec::values`): decoded from Lean's environment into the overlay.
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String> {
        let _reads = OffTheCount::from_here();
        crate::ahead::reading(|| self.read_value(name, local))
    }
}

/// For Meta's questions, whose sessions go on in other environments.
impl slean_meta_arena::checker::Loads<Obj> for Loader<'_> {
    fn load_info(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<(ConstantInfo, Option<Obj>)>, String> {
        self.load_from(name, local)
    }

    fn load_value(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<ExprId, String> {
        slean_kernel::EnvLoader::value(self, name, local)
    }

    fn has(&self, c: &Obj) -> bool {
        matches!(self.constants, Constants::Metas(all) if all.has(c))
    }
}

impl Loader<'_> {
    /// The constant `name`, if there's one, and for one of this file's the object that it was decoded from.
    fn load_from(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<(ConstantInfo, Option<Obj>)>, String> {
        let _reads = OffTheCount::from_here();
        if self.skip.contains(&name) {
            return Ok(None);
        }
        let n = crate::names::name_obj(&*local, name, &mut StoreNames(self.names));
        let Some(Loaded {
            info: ci,
            imported,
            record,
        }) = self.find(&*local, name, &n)
        else {
            self.record_read(&n, None, false);
            return Ok(None);
        };
        let local_const = !imported;
        if local_const
            && let Some((r, c)) = self.held.get(&name)
            // (By its object: what it says of metadata is only that it's there. The kernel's by what it says, too: an
            // object that was changed may have got into two environments, as another constant in each.)
            && r.info().obj().ptr_eq(ci.obj())
            && record.as_ref().is_none_or(|own| own.fingerprint == r.fingerprint)
        {
            // With its value, when an earlier check asked for it: this one unfolds the constant
            // without asking.
            self.record_read(&n, Some(&ci), has_value(c));
            return Ok(Some((c.clone(), Some(ci.into_obj()))));
        }
        let c = Loaded {
            info: ci,
            imported,
            record,
        };
        crate::ahead::reading(|| self.read_in(name, n, c, local))
    }

    /// spec 031 FR88, spec 043 FR5: records what a check or a question of Meta's reads of `n`, one of the file's constants
    /// (`None`: a constant the environment lacks): all of it, or a theorem's statement alone unless the
    /// check has its proof (`value`), which it asks for only to unfold the theorem. In the frame of the
    /// command whose declaration is checked.
    fn record_read(&self, n: &Name, ci: Option<&LInfo>, value: bool) {
        if !slean_record::active() {
            return;
        }
        let (name, part) = (slean_record::keyed::name_fp(n), part_read(ci, value));
        match self.constants {
            Constants::Kernels(_) if ci.is_some() => slean_record::record_checked(name, part, n),
            Constants::Metas(all) if ci.is_some() && all.is_own(n) => {
                slean_record::record_own(name, part)
            }
            _ => slean_record::record_local(name, part),
        }
    }

    /// The constant `name`, `n` to Lean, decoded into the overlay as Lean's environment has it.
    fn read_in(
        &self,
        name: NameId,
        n: Name,
        Loaded {
            info: ci,
            imported,
            record,
        }: Loaded,
        local: &mut slean_term::Local<'_>,
    ) -> Result<Option<(ConstantInfo, Option<Obj>)>, String> {
        let local_const = !imported;
        if local_const {
            self.record_read(&n, Some(&ci), self.theorems);
        }
        // A memo of this load's own: the overlay's ids may not outlive the session. What the
        // store's memo holds has the store's ids, which every session's overlay has.
        let mut dec = Dec::new(local, Memo::scratch(), self.theorems, self.kvt);
        dec.by_parts = matches!(self.constants, Constants::Metas(_));
        dec.scratch = true;
        dec.values = false;
        dec.own_kvs = self.own_kvs.map(|t| (t, false));
        dec.base = Some(self.memo);
        dec.base_exprs = true;
        let c = dec.constant(&ci);
        let read = record.is_some().then(|| fingerprint(dec.b, dec.kvt, &c));
        let unsupported = dec.unsupported;
        let unsupported = unsupported.map(|why| self.not_held(&mut dec, &n, &ci, &record, why));
        std::mem::take(&mut dec.m).give_back();
        if let Some(why) = unsupported {
            return Err(why);
        }
        self.believe(&n, c.name() == name, &record, |f| {
            Some(f.statement) == read.map(|r| r.statement)
        })?;
        if local_const {
            // (An open one holds an environment, which no store is to keep: it's decoded again.)
            if let Some(r) = record.filter(|r| r.open.is_none()) {
                self.fresh.borrow_mut().push((n.into_obj(), r));
            }
        } else {
            let its = (n.into_obj(), ci.obj().clone());
            self.imported.borrow_mut().push(its);
        }
        Ok(Some((c, local_const.then(|| ci.into_obj()))))
    }

    /// The value of the constant `name`, decoded into the overlay ([`Loader::value`]).
    fn read_value(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
    ) -> Result<ExprId, String> {
        let n = crate::names::name_obj(&*local, name, &mut StoreNames(self.names));
        let Some(Loaded {
            info: ci,
            imported,
            record,
        }) = self.find(&*local, name, &n)
        else {
            return Err("a value of a constant the environment no longer has".into());
        };
        let Some(value) = info_value(&ci) else {
            return Err("a value of a constant without one".into());
        };
        let mut dec = Dec::new(local, Memo::scratch(), self.theorems, self.kvt);
        dec.by_parts = matches!(self.constants, Constants::Metas(_));
        dec.scratch = true;
        dec.own_kvs = self.own_kvs.map(|t| (t, false));
        dec.base = Some(self.memo);
        dec.base_exprs = true;
        let named = dec.name(name_of(&ci)) == name;
        let e = dec.expr(value);
        let read = record
            .is_some()
            .then(|| value_fingerprint(dec.b, dec.kvt, e));
        let unsupported = dec.unsupported;
        let unsupported = unsupported.map(|why| self.not_held(&mut dec, &n, &ci, &record, why));
        std::mem::take(&mut dec.m).give_back();
        if let Some(why) = unsupported {
            return Err(why);
        }
        self.believe(&n, named, &record, |f| f.value == read)?;
        self.values.set(self.values.get() + 1);
        if !imported {
            self.record_read(&n, Some(&ci), true);
        }
        self.asked
            .borrow_mut()
            .push((n.into_obj(), ci.into_obj(), imported));
        Ok(e)
    }
}

/// The part of the constant `ci` a check reads, with its value or without ([`Loader::record_read`]).
fn part_read(ci: Option<&LInfo>, value: bool) -> slean_record::ConstPart {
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

/// What a check takes of what earlier checks left, and what it leaves the next one
/// ([`CachePolicy`](cache_access::CachePolicy)). The buffers it hands on hold memory and what depends
/// on the terms alone, never a comparison or a reduction (spec 014 FR85).
mod cache_access {
    use super::Known;
    use crate::records::Record;
    use lean_obj::Obj;
    use slean_kernel::nbe::Buffers;
    use std::sync::Arc;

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
        /// Whether a closed `Bool` is computed in both ways to their ends (spec 014 FR111).
        const ASKS_APART: bool;

        fn checkout(known: &mut Known) -> Buffers;
        fn checkin(known: &mut Known, buffers: Option<Buffers>);
        fn record_loaded(
            known: &mut Known,
            imported: Vec<(Obj, Obj)>,
            fresh: Vec<(Obj, Arc<Record>)>,
            asked: Vec<(Obj, Obj, bool)>,
        );
    }

    /// Policy for real, verified kernel checks (`addDecl`, `nbe_inductive`, `nbe_query`).
    pub(super) struct VerifiedCache;

    /// Policy for `SLEAN_DEBUG=recheck`'s checks (spec 014 FR81): buffers of their own, on a store of
    /// their own: nothing an earlier check left is read, and nothing is given back.
    pub(super) struct FreshCache;

    impl CachePolicy for VerifiedCache {
        const ASKS_APART: bool = false;

        fn checkout(known: &mut Known) -> Buffers {
            known.buffers.take()
        }

        fn checkin(known: &mut Known, buffers: Option<Buffers>) {
            known.buffers.put(buffers);
        }

        fn record_loaded(
            known: &mut Known,
            imported: Vec<(Obj, Obj)>,
            fresh: Vec<(Obj, Arc<Record>)>,
            asked: Vec<(Obj, Obj, bool)>,
        ) {
            known.keep_loaded(imported, fresh, asked);
        }
    }

    impl CachePolicy for FreshCache {
        const ASKS_APART: bool = true;

        fn checkout(_known: &mut Known) -> Buffers {
            Buffers::small()
        }

        fn checkin(_known: &mut Known, _buffers: Option<Buffers>) {}

        fn record_loaded(
            known: &mut Known,
            imported: Vec<(Obj, Obj)>,
            fresh: Vec<(Obj, Arc<Record>)>,
            asked: Vec<(Obj, Obj, bool)>,
        ) {
            // The store is the check's own, dropped after it.
            known.keep_loaded(imported, fresh, asked);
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
    /// [`regions_epoch`] when this was made: once it moves, no object held here is touched again.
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
    locals_held: FxHashMap<NameId, (Arc<Record>, ConstantInfo)>,
    /// This file's constants the last checks loaded with none held for their object (name,
    /// constant), decoded into the store before the next check.
    locals_next: Vec<(SharedObj, Arc<Record>)>,
    /// The constants whose values the last checks' kernel asked for (name, constant, whether it's the imports'): each value
    /// decoded into the store before the next check, with its constant's record there.
    values_next: Vec<(SharedObj, SharedObj, bool)>,
    /// Lean's names of the store's name ids, made for the loads ([`Loader`]).
    names: std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
    /// The imports the store's constants are of ([`Imports::imports_identity`]).
    imports: Option<SharedObj>,
    /// The metadata objects of the store's and the loaded constants' terms, for the terms the fast
    /// kernel gives back ([`KvTable`]).
    kvt: SharedKvTable,
    /// Where the constants of these imports are read for all files, and those that this store's checks have read by themselves (spec 014 FR118).
    for_all: Option<Arc<ImportTerms>>,
    asks: Vec<Asked>,
}

/// The runtime's count of regions freed (spec 003 FR17): a store that was in use when it moved
/// ([`let_go`] releases the others) forgets its objects, whose file may be another by now.
fn regions_epoch() -> u64 {
    slean_rt::containers::regions::generation()
}

impl Drop for Known {
    /// Once a region was freed, an object held here may lie in it, and releasing it reads what the
    /// file holds by now, if anything: the objects are forgotten instead.
    fn drop(&mut self) {
        if let Some(for_all) = self.for_all.take() {
            for_all.asks_for(self.epoch, std::mem::take(&mut self.asks));
        }
        let objects = (
            std::mem::take(&mut self.objs),
            std::mem::take(&mut self.memo),
            std::mem::take(&mut self.persist),
            std::mem::take(&mut self.locals_held),
            std::mem::take(&mut self.locals_next),
            std::mem::take(&mut self.values_next),
            std::mem::take(self.names.get_mut()),
            self.imports.take(),
            std::mem::take(&mut *locked(&self.kvt)),
        );
        slean_base::regions::let_go(self.epoch, objects);
    }
}

/// Lets go of the stores no check is using, the bound session's: a program frees a region
/// (`slean_rt::containers::regions::at_free`, spec 003 FR17), in which what they hold may lie.
pub(crate) fn let_go() {
    for pool in [KNOWNS.get(), KNOWNS_THEOREMS.get(), KNOWNS_AHEAD.get()] {
        let stores = std::mem::take(&mut *pool.lock().unwrap_or_else(|e| e.into_inner()));
        drop(stores);
    }
    crate::records::let_go();
    crate::ahead::let_go();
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
    /// ([`Reader::unsupported`]).
    static UNSUPPORTED: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// The current check's rejection as Lean's exception, its terms encoded while the check's own
    /// terms are there (spec 014 FR31): `Some` when the kernel gave its kind.
    static REJECTION: std::cell::RefCell<Option<regions::Kept<Box<crate::exception::KernelError>>>> = const { std::cell::RefCell::new(None) };
}

/// spec 014 FR15: the stores of the constants decoded so far, shared by the threads that check: a
/// check takes one (a new one when every store is in use) and gives it back after, so that there are
/// as many as checks have run at once, not one per thread that ever checked, each with its own copy
/// of what the file's checks load. The Lean objects a store holds are multi-threaded or persistent
/// ([`SharedObj`]).
/// Boxed: a store is taken and given back at every check (each Step 3 question too), and moving
/// a box moves a pointer, not the store.
///
/// One lock over the stores is enough while Meta answers its quick cases itself (spec 027 FR42).
/// lean-bench's library-search (30 searches over `import Mathlib`, 192 processors) asks 0.8 M
/// questions then and waits for this lock about 26,000 times. A place for each store, held without a
/// lock over them all, was tried where it asked 3.3 M: 1.1 s less of 17.4 s, and 1.8 GB more memory.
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

/// The stores of the checks that are made ahead of their turns ([`crate::ahead`]), kept apart from [`KNOWNS`]: the terms of another thread's
/// questions to Meta's engine lie on one of those, and a check that takes it empties them ([`with_persistent_meta_checker`]). The next question
/// makes them again, which costs heartbeats: a file's elaborator counted some more for each check made ahead.
static KNOWNS_AHEAD: lean_obj::session::SessionLocal<Mutex<Vec<Box<Known>>>> =
    lean_obj::session::SessionLocal::new();

/// Runs `f` for a check in `env` with a store from [`KNOWNS`] (one of `env`'s imports when one
/// is free, a new one when none is), given back after it, unless it grew past
/// [`Known::too_big`].
fn with_known_for<T>(env: &Imports, f: impl FnOnce(&mut Known) -> T) -> T {
    with_known_in(&KNOWNS.get(), false, None, Some(env), f)
}

/// [`with_known_for`] with a store of `pool`, whose stores load theorems' values when `theorems`:
/// the store numbered `prefer` when it is free (a Step 3 arena's overlay is on it,
/// [`with_persistent_meta_checker`]), else the last given back of those holding the imports of
/// `env` (spec 014 FR15), else the first given back of the others. A store of other imports
/// starts afresh ([`adopt_imports`]: a new store, its imported constants decoded again): taking
/// the last one given back whatever its imports, the checks of a process whose files have
/// different imports (an in-process Lake build's) emptied a store at nearly every check, a new store
/// (8 MB of zeroed tables and chunks) each time.
fn with_known_in<T>(
    pool: &Mutex<Vec<Box<Known>>>,
    theorems: bool,
    prefer: Option<u64>,
    env: Option<&Imports>,
    f: impl FnOnce(&mut Known) -> T,
) -> T {
    let imports = env.map(Imports::imports_identity);
    let free = take_free(
        &mut pool.lock().unwrap_or_else(|e| e.into_inner()),
        prefer,
        imports.as_ref(),
    );
    let mut known = free.unwrap_or_else(|| {
        Box::new(match imports {
            Some(imports) => Known::of(theorems, imports),
            None => Known::new(theorems),
        })
    });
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
            .is_some_and(|s| s.own_exprs() > STORE_EXPRS_MAX)
            || self.memo.keep.len() > KEPT_MAX
    }
}
impl Known {
    /// One for the constants of `imports` ([`Imports::imports_identity`]), which begins with those that were read for all files (spec 014 FR118).
    fn of(theorems: bool, imports: Obj) -> Known {
        let import = crate::records::given_by(&imports);
        let for_all = import.and_then(|import| import.terms.get().cloned());
        let begun = for_all.as_ref().and_then(|all| all.newest());
        let mut known = match begun {
            Some((store, env)) => Known::with(theorems, store, env),
            None => Known::new(theorems),
        };
        known.for_all = for_all;
        known.imports = Some(lean_obj::Shared::new(imports));
        known
    }

    /// Whether it has the constant `id` as it was read from `c`, which is its imports' constant of that name where `is_imported`. (So are those that it began with.)
    fn has_read(&self, id: NameId, c: &Obj, is_imported: bool) -> bool {
        match self.objs.get(&id) {
            Some((o, imported)) => *imported == is_imported && o.get().ptr_eq(c),
            None => is_imported && self.env.began_with(id),
        }
    }

    /// Whether it has a constant `id`.
    fn holds(&self, id: NameId) -> bool {
        self.objs.contains_key(&id) || self.env.began_with(id)
    }

    /// One that begins with nothing.
    fn new(theorems: bool) -> Known {
        // With the kernel's names, so that every checker on it finds them here.
        let store = slean_kernel::names::Names::new_store();
        Known::with(theorems, store, slean_kernel::Env::new())
    }

    /// One that begins with the constants `env`, whose terms are in `store`.
    fn with(theorems: bool, store: Store, env: slean_kernel::Env<'static>) -> Known {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Known {
            id: NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            thaws: 0,
            store: Some(store.freeze()),
            theorems,
            memo: Memo::default(),
            kvt: Default::default(),
            env,
            objs: FxHashMap::default(),
            buffers: cache_access::SharedBuffers::default(),
            builtins: false,
            epoch: regions_epoch(),
            locals: Vec::new(),
            persist: Vec::new(),
            locals_held: FxHashMap::default(),
            locals_next: Vec::new(),
            values_next: Vec::new(),
            names: Default::default(),
            imports: None,
            for_all: None,
            asks: Vec::new(),
        }
    }

    /// What a check loaded, for the store before the next check: the imported constants', this
    /// file's constants' and the asked values' objects, marked multi-threaded (the stores go from
    /// one checking thread to another, [`KNOWNS`]).
    fn keep_loaded(
        &mut self,
        imported: Vec<(Obj, Obj)>,
        fresh: Vec<(Obj, Arc<Record>)>,
        asked: Vec<(Obj, Obj, bool)>,
    ) {
        if self.for_all.is_some() {
            // (each by its constant's own name, which stays as long as the import)
            let name = |c: &Obj| lean_obj::Shared::new(name_of(LInfo::cast_ref(c)).obj().clone());
            let stated = imported.iter().map(|(_, c)| (name(c), false));
            let of_imports = asked.iter().filter(|(_, _, imported)| *imported);
            let valued = of_imports.map(|(_, c, _)| (name(c), true));
            self.asks.extend(stated.chain(valued));
        }
        let fresh = fresh
            .into_iter()
            .map(|(n, r)| (lean_obj::Shared::new(n), r));
        let names = imported.into_iter().map(|(n, _)| lean_obj::Shared::new(n));
        self.persist.extend(names);
        self.locals_next.extend(fresh);
        self.values_next
            .extend(asked.into_iter().map(|(n, c, imported)| {
                let shared = lean_obj::Shared::new;
                (shared(n), shared(c), imported)
            }));
    }
}

/// The fast kernel's verdict on adding `d` to `env` under cache policy `P`.
fn check_with_policy<P: cache_access::CachePolicy>(env: &Environment, d: &LDecl) -> Verdict {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot && env.is_quot_initialized() {
        return Verdict::Accept(Vec::new(), None);
    }
    let is_ahead = env.asked().is_some();
    let pool = match is_ahead {
        true => KNOWNS_AHEAD.get(),
        false => KNOWNS.get(),
    };
    let v = with_known_in(&pool, false, None, Some(env), |known| {
        check_with::<P>(known, env, d, kind)
    });
    match v {
        // A check without the values of theorems can miss an unfolding Lean's kernel does: a
        // rejection is checked again with every value (once, from scratch; rejections are rare), in the declaration's turn.
        Verdict::Reject(_) if !is_ahead => {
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
    let Some(room) = room_to_check() else {
        return Verdict::Stopped(Limit::Stack);
    };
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
    let own_kvs = OwnKvTable::default();
    let mut loader = Loader::new(
        env,
        Constants::Kernels(env),
        theorems,
        &skip,
        &known.locals_held,
        &known.names,
        &known.kvt,
        &known.memo,
    );
    loader.own_kvs = Some(&own_kvs);
    let loading = slean_kernel::Loading::new(loader);
    let quot = kind == DeclKind::Quot;
    // What the declaration's constants say, as the check reads them, and which open ones they name.
    let (mut read, mut open, mut is_safe) = (Vec::new(), Vec::new(), true);
    UNSUPPORTED.with(|c| c.set(None));
    REJECTION.with(|r| *r.borrow_mut() = None);
    let run = || -> (slean_kernel::R<()>, Option<slean_kernel::nbe::Buffers>, Option<String>) {
                    if kind == DeclKind::Inductive || quot {
                        // spec 014 FR9: the worker's block checker builds what the block
                        // generates, on the evaluation-based kernel.
                        let mut w =
                            slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                                frozen, env_ref, buffers, &loading,
                            );
                        w.set_stack_room(room);
                        w.set_limits(crate::interrupt::limits());
                        let r = if quot {
                            w.add_quot()
                        } else {
                            w.add_inductive_decoded(|local| {
                                decode_own_into(d, theorems, known, &own_kvs, local)
                                    .block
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
                    w.set_limits(crate::interrupt::limits());
                    if let Some(claim) = crate::ahead::claim() {
                        w.share(claim);
                    }
                    if P::ASKS_APART {
                        w.ask_apart();
                    }
                    setup.set(t1.elapsed());
                    // The declaration's constants, decoded into the worker's overlay at orders 1..
                    // (index 0 is never checked), and gone with the check.
                    let count = UNFOLDS.with(|u| u.borrow().is_some());
                    if count {
                        w.count_unfolds();
                    }
                    let mut fvars: Vec<(u32, NameId)> = Vec::new();
                    let r = w.check_decoded(kind == DeclKind::MutualDefinition, |local| {
                        let mut dec = Dec::new(local, Memo::default(), theorems, &known.kvt);
                        dec.scratch = true;
                        dec.base = Some(&known.memo);
                        dec.own_kvs = Some((&own_kvs, true));
                        dec.naming = env.asked().is_some() || env.own().any_open();
                        let Own {
                            decls: own,
                            read: says,
                            named,
                            safe,
                            ..
                        } = decode_own(d, &mut dec);
                        read = says;
                        open = open_among(env, dec.b, &named);
                        if let Some(asked) = env.asked() {
                            for n in &dec.pending {
                                let name = crate::names::says(n);
                                if env.find(n, || name).is_none() {
                                    asked.lacks(name);
                                }
                            }
                        }
                        is_safe = safe;
                        if let Some(why) = dec.unsupported {
                            UNSUPPORTED.with(|c| c.set(Some(why)));
                        }
                        fvars = dec.m.fvars.iter().map(|(&n, &i)| (i, n)).collect();
                        let mut decls = vec![own[0].clone()];
                        decls.extend(own);
                        decls
                    });
                    crate::ahead::holds(w.holds());
                    if let Some(asked) = env.asked() {
                        asked.ends(w.take_put_off());
                    }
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
                        && let Some(rej) = e.held()
                    {
                        let parts = (FxHashMap::default(), &known.kvt, &own_kvs);
                        let lean = encode_rejection(env, Some(d), w.terms(), rej, parts, None, &fvars);
                        REJECTION.with(|r| *r.borrow_mut() = lean.map(regions::Kept::new));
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
    let changed = loading.loader().changed.take();
    open.append(&mut loading.loader().open.borrow_mut());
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
    if let Some(why) = changed {
        return Verdict::Refused(why);
    }
    if let Some(why) = UNSUPPORTED.with(|c| c.get()) {
        return Verdict::Unsupported(why);
    }
    match r {
        Ok(()) => Verdict::Accept(read, Open::by_name(open).filter(|_| is_safe)),
        Err(e) => match *e {
            KernelError::Stopped(l) => Verdict::Stopped(l),
            KernelError::Decline(why) => Verdict::Decline(why),
            // (No declaration of the elaborator's is an export's block, which alone is malformed.)
            e @ (KernelError::Reject(_) | KernelError::Malformed(_)) => {
                Verdict::Reject(e.to_string())
            }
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
    let _reads = OffTheCount::from_here();
    let mut b = store.builder();
    let kvt = known.kvt.clone();
    let mut dec = Dec::new(
        &mut b,
        std::mem::take(&mut known.memo),
        known.theorems,
        &kvt,
    );
    dec.values = false;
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

/// A declaration, decoded ([`decode_own`]).
struct Own {
    /// Its constants.
    decls: Vec<ExportDecl>,
    /// What each of them says, as it stands in the declaration (spec 014 FR98).
    read: Vec<Read>,
    /// The constants that they name, where that's asked for ([`Reader::naming`]).
    named: Vec<NameId>,
    /// Whether each of them is one that a safe constant may name ([`is_safe`]).
    safe: bool,
    /// Its inductive block, whose constants slean-kernel makes.
    block: Option<slean_kernel::nbe::inductive::IndDecl>,
}

/// Decodes `d`'s own constants, or its inductive block, with `dec` (spec 014 FR15: into the
/// checker's overlay, with a memo of their own, the terms gone with the check: keeping every
/// declaration's terms for the rest of the file only grew the process). Nothing for the quotient
/// package, whose constants slean-kernel builds.
fn decode_own<B: TermsMut>(d: &LDecl, dec: &mut Dec<'_, B>) -> Own {
    let mut own = Own {
        decls: Vec::new(),
        read: Vec::new(),
        named: Vec::new(),
        safe: true,
        block: None,
    };
    // (`checked`: the constant as the check takes it)
    let mut add =
        |dec: &mut Dec<'_, B>, c: Constant<'_>, checked: &dyn Fn(&mut td::DefinitionVal)| {
            let mut c = dec.into_store(c, [true; 3]);
            own.read.push(match dec.naming {
                true => naming(dec.b, dec.kvt, &c, &mut own.named),
                false => keeping(dec.b, dec.kvt, &c),
            });
            own.safe &= is_safe(&c);
            if let ConstantInfo::Defn(v) = &mut c {
                checked(v);
            }
            own.decls.push(ExportDecl::Constant(c));
        };
    match d.view() {
        LDeclView::AxiomDecl { val } => add(dec, Constant::Axiom(lift::axiom(val)), &|_| {}),
        // `add_definition` checks a partial definition as a safe one, alone (`check_definition`:
        // the safe mode, itself not visible); slean-kernel's partial mode is `add_mutual`'s.
        LDeclView::DefnDecl { val } => add(dec, Constant::Defn(lift::definition(val)), &|v| {
            if v.safety == td::DefinitionSafety::Partial {
                v.safety = td::DefinitionSafety::Safe;
            }
        }),
        LDeclView::ThmDecl { val } => add(dec, Constant::Thm(lift::theorem(val)), &|_| {}),
        LDeclView::OpaqueDecl { val } => add(dec, Constant::Opaque(lift::opaque(val)), &|_| {}),
        LDeclView::MutualDefnDecl { defns } => {
            // `add_mutual` adds every member of the block before it checks any value, whatever
            // the members' `all` say: Mathlib's `compile_inductive` gives its partial
            // definitions (`Foo.rec✝`, `Foo.rec_1✝`, calling each other) their inductive types'
            // `all`, where slean-kernel looks for a partial definition's block.
            let names = defns.iter().map(|v| v.to_constant_val().name());
            let block: Vec<NameId> = names.map(|n| dec.name(n)).collect();
            for v in defns.iter() {
                add(dec, Constant::Defn(lift::definition(v)), &|v| {
                    v.all = block.clone();
                });
            }
        }
        LDeclView::InductDecl {
            lparams,
            nparams,
            types,
            is_unsafe,
        } => {
            let lparams = dec.names(lparams);
            let nparams = nparams.to_small();
            let mut tys = Vec::new();
            for t in types.iter() {
                let mut ctors = Vec::new();
                for c in t.ctors().iter() {
                    ctors.push(slean_kernel::nbe::inductive::IndCtor {
                        name: dec.name(c.name()),
                        ty: dec.expr(c.r#type()),
                    });
                }
                tys.push(slean_kernel::nbe::inductive::IndType {
                    name: dec.name(t.name()),
                    ty: dec.expr(t.r#type()),
                    ctors,
                    // Lean v4.36's declarations have no flags (spec 014 FR27).
                });
            }
            own.block = Some(slean_kernel::nbe::inductive::IndDecl {
                lparams,
                nparams,
                types: tys,
                is_unsafe,
            });
        }
        _ => {}
    }
    own
}

thread_local! {
    static FINGERPRINTS: std::cell::RefCell<Fingerprints> = std::cell::RefCell::default();
}

/// What the constant `c`, whose terms are `t`'s with what `kvt` has of them, says (spec 014 FR98).
fn fingerprint(t: &impl Terms, kvt: &SharedKvTable, c: &ConstantInfo) -> Fingerprint {
    let field = |i| codec::field_digits(i, |k| locked(kvt).fields.number(k));
    FINGERPRINTS.with(|f| f.borrow_mut().of(t, &field, c))
}

/// The same of a constant that gets into an environment.
fn keeping(t: &impl Terms, kvt: &SharedKvTable, c: &ConstantInfo) -> Read {
    let field = |i| codec::field_digits(i, |k| locked(kvt).fields.number(k));
    let (fingerprint, said) = FINGERPRINTS.with(|f| f.borrow_mut().keeping(t, &field, c));
    Read {
        fingerprint,
        said: said.map(Arc::new),
    }
}

/// [`keeping`]; and the constants that `c`'s terms name are added to `named`.
fn naming(t: &impl Terms, kvt: &SharedKvTable, c: &ConstantInfo, named: &mut Vec<NameId>) -> Read {
    let field = |i| codec::field_digits(i, |k| locked(kvt).fields.number(k));
    let (fingerprint, said, all) = FINGERPRINTS.with(|f| f.borrow_mut().naming(t, &field, c));
    named.extend(all);
    Read {
        fingerprint,
        said: said.map(Arc::new),
    }
}

/// The constants of `env`'s own among `named`, names of `t`'s, that are open (spec 014 FR103).
fn open_among(env: &Environment, t: &impl Terms, named: &[NameId]) -> Vec<Arc<Record>> {
    let mut seen = FxHashSet::default();
    let each = named.iter().filter(|n| seen.insert(**n));
    let own = each.filter_map(|&n| env.own_of(&name_fingerprint(t, n)));
    own.filter(|r| r.open.is_some()).cloned().collect()
}

/// Whether a safe constant may name `c`: the kernel refuses one that names an unsafe or a partial one, so nothing that a proof
/// rests on is wrong for it.
fn is_safe(c: &ConstantInfo) -> bool {
    match c {
        ConstantInfo::Defn(v) => v.safety == td::DefinitionSafety::Safe,
        ConstantInfo::Axiom(v) => !v.is_unsafe,
        ConstantInfo::Opaque(v) => !v.is_unsafe,
        ConstantInfo::Induct(v) => !v.is_unsafe,
        ConstantInfo::Ctor(v) => !v.is_unsafe,
        ConstantInfo::Rec(v) => !v.is_unsafe,
        ConstantInfo::Thm(_) | ConstantInfo::Quot(_) => true,
    }
}

/// What stands for the name `n` ([`Fingerprint::name`]).
fn name_fingerprint(t: &impl Terms, n: NameId) -> slean_base::hash::Digest {
    t.name_parts(n, slean_kernel::fingerprint::name_of)
}

/// What the value `v` says, as [`Fingerprint::value`] does.
fn value_fingerprint(t: &impl Terms, kvt: &SharedKvTable, v: ExprId) -> slean_base::hash::Digest {
    let field = |i| codec::field_digits(i, |k| locked(kvt).fields.number(k));
    FINGERPRINTS.with(|f| f.borrow_mut().value(t, &field, v))
}

/// `f` with a decoding that knows of nothing that was read before.
fn afresh<T>(env: &Imports, f: impl FnOnce(&mut Dec<'_, slean_term::Local<'_>>) -> T) -> T {
    with_known_for(env, |known| {
        let mut local = known.store.as_ref().expect("a store").local();
        let kvt = SharedKvTable::default();
        let mut dec = Dec::new(&mut local, Memo::default(), true, &kvt);
        dec.scratch = true;
        f(&mut dec)
    })
}

/// The constant `c` in the store, as it's read now, `None` where the store can't hold it; and what it says (spec 014 FR98). What
/// the store can't hold is told by what its objects are made of ([`crate::unfit`]): what stands in its place in the store is
/// what another constant says.
fn says<B: TermsMut>(dec: &mut Dec<'_, B>, c: &LInfo) -> (Option<ConstantInfo>, Read) {
    let read = |dec: &mut Dec<'_, B>, values| dec.into_store(lift::constant(c), values);
    let (held, false) = dec.noting(|dec| read(dec, [true; 3])) else {
        // (Each part by itself: after what the store can't hold, nothing is read.)
        let statement = match dec.noting(|dec| read(dec, [false; 3])) {
            (c, false) => fingerprint(dec.b, dec.kvt, &c).statement,
            (_, true) => made_of(c.obj()),
        };
        let value = info_value(c).map(|v| match dec.noting(|dec| dec.expr(v)) {
            (v, false) => value_fingerprint(dec.b, dec.kvt, v),
            (_, true) => made_of(v.obj()),
        });
        let fingerprint = Fingerprint {
            name: crate::names::says(name_of(c)),
            statement,
            value,
        };
        let said = None;
        return (None, Read { fingerprint, said });
    };
    let says = keeping(dec.b, dec.kvt, &held);
    (Some(held), says)
}

/// What each of `constants` says as it is now (spec 014 FR98).
pub(crate) fn read(env: &Imports, constants: &[LInfo]) -> Vec<Read> {
    afresh(env, |dec| {
        let one = |c| says(dec, c).1;
        constants.iter().map(one).collect()
    })
}

/// What the constant `c` says as it is now.
fn fingerprint_of(env: &Imports, c: &LInfo) -> Fingerprint {
    let mut says = read(env, std::slice::from_ref(c));
    says.pop().expect("one of each").fingerprint
}

/// What the constant `c` says as it is now, when it gets into `env` without a check, and what's to be asked of it yet (spec 014
/// FR103): nothing of one that no safe constant may name.
pub(crate) fn unchecked(env: &Environment, c: &LInfo) -> (Read, Option<Arc<Open>>) {
    let (safe, says) = afresh(env, |dec| {
        let (held, says) = says(dec, c);
        // (no check goes by one that the store can't hold, so it can be asked whatever it says of itself)
        (held.as_ref().is_none_or(is_safe), says)
    });
    let open = safe.then(|| Open::unchecked(env, c, says.fingerprint));
    (says, open)
}

/// What got into `env` under the name `n`, where it's of the environment's own.
pub(crate) fn got_in(env: &Environment, n: &Name) -> Option<Arc<Record>> {
    env.own().get(&crate::names::says(n)).cloned()
}

/// Whether `c`, what Lean's map has for `n` where no import has a constant of that name, says now what `got_in` under it
/// (spec 014 FR99).
pub(crate) fn says_what_got_in(
    env: &Environment,
    got_in: Option<&Record>,
    c: Option<&LInfo>,
) -> bool {
    if let (Some(said), Some(c)) = (got_in.and_then(Record::said), c)
        && crate::in_memory::says(said, c, As::Itself)
    {
        return true;
    }
    // (what a record says has the name in it)
    got_in.map(|r| r.fingerprint) == c.map(|c| fingerprint_of(env, c))
}

/// Constants that somebody has, held against those that got into an environment ([`written_otherwise`]).
pub(crate) struct Held<At> {
    /// The names of those that are missing or say another thing.
    pub(crate) otherwise: Vec<Name>,
    /// Those that a store can't hold.
    pub(crate) unfit: FxHashSet<At>,
    /// Those that are what the kernel read, as seen by comparing them with that.
    pub(crate) as_read: FxHashSet<At>,
}

/// Of each of the constants `of` among `all` what stands for its name, where it is what the kernel read of `env`'s own one of that name, in one of the ways `how`: on
/// as many threads as there are for it.
fn as_read<C: Somebodys + ?Sized>(
    env: &Environment,
    all: &C,
    of: &[C::At],
    how: &[As],
) -> Vec<Option<slean_base::hash::Digest>> {
    let own = env.own();
    slean_base::desks::each(of.len(), |i| {
        let name = all.name(of[i])?;
        let said = own.get(&name)?.said()?;
        let is_one = how.iter().any(|&how| all.is(of[i], said, how));
        is_one.then_some(name)
    })
}

/// Whether `whole`, of the constants `all`, are `env`'s own, all of them, each once and what the kernel read of it, and `shown` what a module shows of them, as seen
/// by comparing them with that alone. A yes is right; where it's no, [`written_otherwise`] says more.
pub(crate) fn are_as_read<C: Somebodys + ?Sized>(
    env: &Environment,
    all: &C,
    whole: &[C::At],
    shown: &[C::At],
) -> bool {
    let Some(names) = as_read(env, all, whole, &[As::Itself])
        .into_iter()
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let once: FxHashSet<_> = names.iter().copied().collect();
    let mut is = once.len() == names.len();
    env.own()
        .each(&mut |r| is &= once.contains(&r.fingerprint.name));
    is && as_read(env, all, shown, &[As::Shown, As::Itself])
        .iter()
        .all(Option::is_some)
}

/// Whether `whole`, of the constants `all`, are `env`'s own, all of them and each as it got in, and `shown`, some of them as a module shows
/// them to its importers, are right so (spec 014 FR99). Each is compared with what the kernel read, on as many threads as there are for it;
/// where that isn't a yes, it's read again, as the object that `object` gives.
pub(crate) fn written_otherwise<C: Somebodys + ?Sized, E>(
    env: &Environment,
    all: &C,
    whole: &[C::At],
    shown: &[C::At],
    mut object: impl FnMut(C::At) -> Result<LInfo, E>,
) -> Result<Held<C::At>, E> {
    use crate::unfit::constant as made_of;
    use slean_olean::agree::{code_of, shown as shown_as};
    let own = env.own();
    let (whole_read, shown_read) = (
        as_read(env, all, whole, &[As::Itself]),
        as_read(env, all, shown, &[As::Shown, As::Itself]),
    );
    let mut held = Held {
        otherwise: Vec::new(),
        unfit: FxHashSet::default(),
        as_read: FxHashSet::default(),
    };
    let mut names = FxHashSet::default();
    let mut read: FxHashMap<_, C::At> = FxHashMap::default();
    let mut left = Vec::new();
    for (&c, name) in whole.iter().zip(whole_read) {
        match name {
            None => left.push(c),
            Some(name) => {
                held.as_read.insert(c);
                read.insert(name, c);
                // (each of them once)
                if !names.insert(name) {
                    held.otherwise.push(name_of(&object(c)?).clone());
                }
            }
        }
    }
    afresh(env, |dec| {
        let mut right: FxHashMap<NameId, ConstantInfo> = FxHashMap::default();
        // Those that the store can't hold.
        let mut unfit: FxHashMap<_, LInfo> = FxHashMap::default();
        for c in left {
            let info = object(c)?;
            let (in_store, now) = says(dec, &info);
            let now = now.fingerprint;
            if in_store.is_none() {
                held.unfit.insert(c);
            }
            let got_in = own.get(&now.name).map(|r| r.fingerprint);
            if got_in != Some(now) || !names.insert(now.name) {
                held.otherwise.push(name_of(&info).clone());
                continue;
            }
            match in_store {
                Some(in_store) => drop(right.insert(in_store.name(), in_store)),
                None => drop(unfit.insert(now.name, info)),
            }
        }
        own.each(&mut |r| {
            if !names.contains(&r.fingerprint.name) {
                held.otherwise.push(name_of(r.info()).clone());
            }
        });
        for (&c, name) in shown.iter().zip(shown_read) {
            if name.is_some() {
                held.as_read.insert(c);
                continue;
            }
            let info = object(c)?;
            // (what it's held against is read again too, if it wasn't yet: the constant of its name, and on v4.33 `f._unsafe_rec`'s `f`)
            let prefix = match name_of(&info).view() {
                lean_types::init::prelude::NameView::Str { pre, .. } => Some(pre),
                _ => None,
            };
            for n in std::iter::once(name_of(&info)).chain(prefix) {
                if let Some(whole) = read.remove(&crate::names::says(n)) {
                    let whole = dec.into_store(lift::constant(&object(whole)?), [true; 3]);
                    right.insert(whole.name(), whole);
                }
            }
            let (now, is_unfit) =
                dec.noting(|dec| dec.into_store(lift::constant(&info), [true; 3]));
            if is_unfit {
                held.unfit.insert(c);
            }
            let source = match Terms::name_view(&*dec.b, now.name()) {
                NameView::Str(f, s) if dec.b.str(s) == "_unsafe_rec" => right.get(&f),
                _ => None,
            };
            let source = source.filter(|_| slean_base::lean_release::MINOR == 33);
            let code = |whole| source.is_some_and(|f| code_of(&now, whole, f));
            let same = match right.get(&now.name()).filter(|_| !is_unfit) {
                Some(whole) => shown_as(&now, whole) || code(whole),
                None => {
                    let whole = unfit.get(&crate::names::says(name_of(&info)));
                    whole.is_some_and(|w| shown_as(&made_of(&info), &made_of(w)))
                }
            };
            if !same {
                held.otherwise.push(name_of(&info).clone());
            }
        }
        Ok(held)
    })
}

/// Each of `constants` with what was `read` of it.
fn each_with(constants: Vec<LInfo>, read: Vec<Read>) -> Vec<(LInfo, Read)> {
    assert_eq!(constants.len(), read.len(), "a declaration's constants");
    std::iter::zip(constants, read).collect()
}

/// Why `d` may have been rejected in `env` though nothing is wrong with it (spec 014 FR98): one of the file's constants
/// that it names isn't what got into the environment any more, and whoever made `d` read it as it is now.
fn changed_since(env: &Environment, d: &LDecl) -> Option<String> {
    let named = afresh(env, |dec| {
        dec.naming = true;
        decode_own(d, dec);
        let names = std::mem::take(&mut dec.pending).into_iter();
        let own = names.filter_map(|n| match env.find(&n, || crate::names::says(&n))? {
            Found::Own(r) => Some((n, r.clone())),
            Found::Imported(_) => None,
        });
        own.collect::<Vec<_>>()
    });
    let (names, records): (Vec<Name>, Vec<Arc<Record>>) = named.into_iter().unzip();
    let infos: Vec<LInfo> = records.iter().map(|r| r.info().clone()).collect();
    let says = read(env, &infos);
    let mut of = names.iter().zip(records).zip(says);
    of.find(|((_, r), says)| r.fingerprint != says.fingerprint)
        .map(|((n, _), _)| changed(n))
}

/// [`decode_own`] into a checker's overlay.
fn decode_own_into(
    d: &LDecl,
    theorems: bool,
    known: &Known,
    own_kvs: &OwnKvTable,
    local: &mut slean_term::Local<'_>,
) -> Own {
    let mut dec = Dec::new(local, Memo::scratch(), theorems, &known.kvt);
    dec.scratch = true;
    dec.base = Some(&known.memo);
    dec.own_kvs = Some((own_kvs, true));
    let r = decode_own(d, &mut dec);
    if let Some(why) = dec.unsupported {
        UNSUPPORTED.with(|c| c.set(Some(why)));
    }
    std::mem::take(&mut dec.m).give_back();
    r
}

/// Why a check whose terms hold a natural number literal with a negative number is refused
/// ([`Reader::unsupported`], DIFFERENCES.md).
const NEGATIVE_LITERAL: &str = "a natural number literal holding a negative number";
/// The checker's ids of the free variables a query's terms hold and its context does not declare
/// ([`Reader::outside`]): past any variable the checker makes.
const OUTSIDE_FVARS: u32 = 1 << 30;
/// Why a check whose terms hold an index or a count past 2^32 is refused
/// ([`Reader::unsupported`], DIFFERENCES.md).
const BIG_INDEX: &str = "an index or a count past 2^32";

/// What `add_mutual` refuses a mutual block for before it looks at any of its definitions, with Lean's
/// messages (spec 014 FR31; `src/kernel/environment.cpp`, v4.36.0). The rest of its checks are the
/// kernel's ([`slean_kernel::nbe::Worker::check_decoded`]).
fn mutual_rejection(defns: &List<LDefn>) -> Option<&'static str> {
    match defns.iter().next() {
        None => Some("invalid empty mutual definition"),
        Some(v) if v.safety() == LSafety::Safe => {
            Some("invalid mutual definition, declaration is not tagged as unsafe/partial")
        }
        Some(_) => None,
    }
}

fn decode_with<B: TermsMut>(
    env: &Environment,
    d: &LDecl,
    dec: &mut Dec<'_, B>,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    if let LDeclView::MutualDefnDecl { defns } = d.view()
        && let Some(m) = mutual_rejection(defns)
    {
        return Err(Verdict::Refused(m.into()));
    }
    // A name the environment already has: the kernel rejects the declaration where Lean's reaches the
    // name, the environment's constant what it stands for until then.
    let mut skip: FxHashSet<NameId> = FxHashSet::default();
    for n in own_names(d) {
        let id = dec.name(&n);
        // (Asked by the name that was read: what `n` says of itself may have changed since the kernel knows it.)
        let n = crate::names::name_obj(&*dec.b, id, &mut ());
        if env.find(&n, || name_fingerprint(dec.b, id)).is_none() {
            skip.insert(id);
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
    crate::ahead::reading(|| bring_base(env, dec, known, skip))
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
    for (n, r) in std::mem::take(&mut known.locals_next) {
        let id = dec.name(Name::cast_ref(n.get()));
        if skip.contains(&id) {
            continue;
        }
        let Some(c) = dec.believed(id, &Found::Own(&r)) else {
            continue;
        };
        known.locals_held.insert(id, (r, c));
    }
    // The values the last checks' kernel asked for go to the store with their constants' records,
    // for the checks after this one to unfold them without decoding them again: a value the
    // kernel needed once it tends to need again, and most it never needs.
    for (n, o, of_imports) in std::mem::take(&mut known.values_next) {
        let id = dec.name(Name::cast_ref(n.get()));
        if skip.contains(&id) {
            continue;
        }
        let imported = of_imports && known.has_read(id, o.get(), true);
        let held = known.locals_held.get(&id).map(|(r, _)| r);
        let local = held.filter(|r| r.info().obj().ptr_eq(o.get())).cloned();
        if !imported && local.is_none() {
            continue;
        }
        let info = LInfo::cast_ref(o.get());
        let named = dec.name(name_of(info)) == id;
        let Some(value) = info_value(info) else {
            continue;
        };
        let (value, unfit) = dec.noting(|dec| dec.expr(value));
        let says =
            |r: Arc<Record>| r.fingerprint.value == Some(value_fingerprint(dec.b, dec.kvt, value));
        if !named || unfit || !local.is_none_or(says) {
            continue;
        }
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
    if !known.builtins && builtins.iter().all(|n| known.holds(*n)) {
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

/// Lean's terms for a store's: the constants slean-kernel generates for an inductive declaration, added to the
/// environment by the fast kernel (spec 014 FR15), and the answers to its queries. `None` for a term that no Lean
/// object is: a variable of the checker's own, or metadata or a field whose object it doesn't have.
pub(crate) struct Enc<'t, T: TermsMut> {
    t: &'t T,
    w: Writer<'t>,
    /// The types Lean's kernel stores for an inductive block's types and constructors, by name
    /// ([`stored_block_types`]): given back instead of the checker's terms.
    stored: Vec<(Name, Expr)>,
    /// The recursors Lean's kernel stores for the block ([`crate::stored_recursor`]): their types
    /// and rules' right-hand sides given back instead of the checker's terms.
    stored_recs: Vec<crate::stored_recursor::StoredRecursor>,
}

/// What [`Enc`] remembers of the objects it made.
#[derive(Default)]
struct Writer<'t> {
    names: FxHashMap<NameId, Name>,
    levels: FxHashMap<LevelId, Level>,
    exprs: FxHashMap<ExprId, Expr>,
    /// The objects of the free variables a query's answer may hold, by the checker's variable
    /// ([`kernel_query`]).
    fvars: FxHashMap<u32, Expr>,
    /// The metadata objects its terms may hold: the store's and the check's own ([`Reader::marker`]).
    kvs: Option<(&'t SharedKvTable, &'t OwnKvTable)>,
}

impl<'a, T: TermsMut> Carry<T, Objects<'a>> for Writer<'_> {
    /// No Lean object is this term.
    type Stop = ();

    fn known(&mut self, t: &T, g: &mut Objects<'a>, e: ExprId) -> Option<Term<'a>> {
        let known = self.exprs.get(&e).or_else(|| match t.expr_view(e) {
            ExprView::FVar(FVarId(i)) => self.fvars.get(&i),
            _ => None,
        });
        known.map(|x| g.term(x.clone()))
    }
    fn found(&mut self, _: &Objects<'a>, e: ExprId, x: Term<'a>) -> Result<(), ()> {
        self.exprs.insert(e, x.0.clone());
        Ok(())
    }
    fn known_level(&mut self, g: &mut Objects<'a>, l: LevelId) -> Option<&'a Level> {
        self.levels.get(&l).map(|x| g.keep(x.clone()))
    }
    fn found_level(&mut self, l: LevelId, x: &'a Level) {
        self.levels.insert(l, x.clone());
    }
    fn name(&mut self, t: &T, g: &mut Objects<'a>, n: NameId) -> Result<&'a Name, ()> {
        Ok(g.keep(crate::names::name_obj(t, n, &mut self.names)))
    }
    fn bvar(&mut self, g: &mut Objects<'a>, i: u32) -> Result<&'a lean_obj::Nat, ()> {
        Ok(g.mk_index(i))
    }
    fn field(&mut self, g: &mut Objects<'a>, i: u32) -> Result<&'a lean_obj::Nat, ()> {
        let Some((held, _)) = self.kvs else {
            // An export's: each field its own number.
            return Ok(g.mk_index(i));
        };
        let i = codec::field_number(i, |k| locked(held).fields.number(k));
        i.map(|i| g.keep(i)).ok_or(())
    }
    fn nat(
        &mut self,
        t: &T,
        g: &mut Objects<'a>,
        _: ExprId,
        n: NatValue,
    ) -> Result<ViewOf<Objects<'a>>, ()> {
        Ok(View::Nat(g.keep(codec::nat_obj(t, n))))
    }
    fn text(&mut self, t: &T, g: &mut Objects<'a>, s: StrId) -> Result<&'a LString, ()> {
        Ok(g.mk_str(t.str(s)))
    }
    fn fvar(
        &mut self,
        _: &T,
        _: &mut Objects<'a>,
        _: ExprId,
        _: FVarId,
    ) -> Result<ViewOf<Objects<'a>>, ()> {
        Err(())
    }
    fn mvar(
        &mut self,
        t: &T,
        g: &mut Objects<'a>,
        _: ExprId,
        m: NameId,
    ) -> Result<ViewOf<Objects<'a>>, ()> {
        Ok(View::MVar(self.name(t, g, m)?))
    }
    fn level_mvar(&mut self, t: &T, g: &mut Objects<'a>, m: NameId) -> Result<&'a Name, ()> {
        self.name(t, g, m)
    }
    fn mdata(
        &mut self,
        t: &T,
        g: &mut Objects<'a>,
        _: ExprId,
        m: MDataId,
    ) -> Result<Option<&'a LKVMap>, ()> {
        let kv = match t.mdata(m).0.as_slice() {
            // An export's.
            [] => LKVMap::mk(List::nil()),
            &[
                (
                    _,
                    slean_term::DataValue::Kept(slean_term::Kept {
                        by: slean_term::Keeper::Declarations,
                        object: k,
                        ..
                    }),
                ),
            ] => {
                let (held, own) = self.kvs.ok_or(())?;
                let kv = if k & LOCAL_KV != 0 {
                    own.borrow().get(k & !LOCAL_KV)
                } else {
                    locked(held).get(k)
                };
                lean_obj::Value::from_obj(kv.ok_or(())?)
            }
            _ => return Err(()),
        };
        Ok(Some(g.keep(kv)))
    }
}

impl<'t, T: TermsMut> Enc<'t, T> {
    pub(crate) fn new(t: &'t T) -> Self {
        Enc {
            t,
            w: Writer::default(),
            stored: Vec::new(),
            stored_recs: Vec::new(),
        }
    }

    pub(crate) fn name(&mut self, n: NameId) -> Name {
        crate::names::name_obj(self.t, n, &mut self.w.names)
    }

    fn expr(&mut self, e: ExprId) -> Option<Expr> {
        let mut kept = Kept::default();
        let x = codec::expr(self.t, &mut Objects::new(&mut kept), e, &mut self.w);
        x.ok().map(|x| x.0.clone())
    }

    /// A constant as Lean's `ConstantInfo` (a generated one, or an export's: [`crate::exported_env`]);
    /// `None` for one with a term that Lean's objects don't hold.
    pub(crate) fn constant(&mut self, c: &ConstantInfo) -> Option<LInfo> {
        let mut c = c.clone().map(self).ok()?;
        self.as_stored(&mut c);
        Some(lift::constant_obj(c))
    }

    /// Puts the terms that Lean's kernel stores for `c` in the place of the checker's ([`Enc::stored_as_lean`]).
    fn as_stored(&self, c: &mut td::ConstantInfo<Name, Expr, lean_obj::Nat>) {
        let (name, ty) = match c {
            td::ConstantInfo::Induct(v) => (&v.cval.name, &mut v.cval.ty),
            td::ConstantInfo::Ctor(v) => (&v.cval.name, &mut v.cval.ty),
            td::ConstantInfo::Rec(v) => {
                if let Some(r) = self.stored_recs.iter().find(|r| r.name == v.cval.name) {
                    v.cval.ty = r.ty.clone();
                    for (rule, rhs) in v.rules.iter_mut().zip(&r.rhs) {
                        rule.rhs = rhs.clone();
                    }
                }
                return;
            }
            _ => return,
        };
        if let Some((_, stored)) = self.stored.iter().find(|(n, _)| n == name) {
            *ty = stored.clone();
        }
    }

    /// Has what Lean's kernel stores for the block `d` given back instead of the checker's terms, of
    /// which `generated` are the block's constants; not for a block with nested occurrences, nor for one
    /// of which anything made here is another term than the checker's ([`Enc::keep_if_checked`]).
    fn stored_as_lean(&mut self, env: &Environment, d: &LDecl, generated: &[ConstantInfo]) {
        let nested = |c: &ConstantInfo| matches!(c, ConstantInfo::Induct(v) if v.num_nested > 0);
        if generated.iter().any(nested) {
            return;
        }
        // The motive's universe: the recursor's first level parameter when it has one more than the
        // block (`get_rec_lparams`), else zero.
        let rec_lps = generated.iter().find_map(|c| match c {
            ConstantInfo::Rec(v) => Some(v.cval.level_params.clone()),
            _ => None,
        });
        let Some(lps) = rec_lps else {
            return;
        };
        self.stored = stored_block_types(d);
        let block_lps = match d.view() {
            LDeclView::InductDecl { lparams, .. } => lparams.iter().count(),
            _ => 0,
        };
        let elim_level = if lps.len() > block_lps {
            Level::param(self.name(lps[0]))
        } else {
            Level::zero()
        };
        if let Some(recs) = crate::stored_recursor::stored_recursors(env, d, elim_level) {
            self.stored_recs = recs;
        }
        self.keep_if_checked(generated, slean_leanobj::expr_eq::all_equal);
    }

    /// Drops what [`Enc::stored_as_lean`] made for the constants `generated` unless every term of it is the
    /// checker's: `same`, which counts the names and the kinds of binders too (`Expr.equal`). It is made
    /// beside the check, and what goes into the environment is what later checks rely on: that has to be
    /// what was checked. (Lean's kernel compares nothing here: this thread's heartbeats are left as they
    /// were.)
    fn keep_if_checked(&mut self, generated: &[ConstantInfo], same: fn(&[(Expr, Expr)]) -> bool) {
        let heartbeats = slean_leanobj::abi::heartbeats();
        let kept = generated.iter().map(|c| self.kept_for(c));
        let kept: Option<Vec<_>> = kept.collect();
        let checked = kept.is_some_and(|kept| same(&kept.concat()));
        slean_leanobj::abi::set_heartbeats(heartbeats);
        if !checked {
            self.stored.clear();
            self.stored_recs.clear();
        }
    }

    /// Each term that is kept for the constant `c`, with what the checker made of it. `None`: not as many.
    fn kept_for(&mut self, c: &ConstantInfo) -> Option<Vec<(Expr, Expr)>> {
        let n = self.name(c.cval().name);
        let mut kept: Vec<(Expr, ExprId)> = Vec::new();
        if let ConstantInfo::Rec(v) = c {
            if let Some(r) = self.stored_recs.iter().find(|r| r.name == n) {
                if r.rhs.len() != v.rules.len() {
                    return None;
                }
                kept.push((r.ty.clone(), v.cval.ty));
                kept.extend(r.rhs.iter().cloned().zip(v.rules.iter().map(|r| r.rhs)));
            }
        } else if let Some((_, t)) = self.stored.iter().find(|(k, _)| *k == n) {
            kept.push((t.clone(), c.cval().ty));
        }
        let of = |(t, e)| Some((t, self.expr(e)?));
        kept.into_iter().map(of).collect()
    }
}

/// What a check has of each of the constants, or why the store can't hold it: read by the rows of their file, where they have one, and then again by their
/// objects, as if nothing had been read before. Both in one store, where equal terms have one id. For the tests.
#[doc(hidden)]
pub fn read_both_ways(
    constants: &[LInfo],
    between: impl FnOnce(),
) -> [Vec<Result<ConstantInfo, &'static str>>; 2] {
    let store = Store::new();
    let mut b = store.builder();
    let kvt = SharedKvTable::default();
    let mut read = |by_objects: bool| {
        let mut dec = Dec::new(&mut b, Memo::default(), true, &kvt);
        dec.by_id = by_objects.then(FxHashMap::default);
        let all = constants.iter().map(|c| {
            let c = dec.into_store(lift::constant(c), [true; 3]);
            dec.unsupported.take().map_or(Ok(c), Err)
        });
        all.collect()
    };
    let by_rows = read(false);
    between();
    let by_objects = read(true);
    b.give_back();
    [by_rows, by_objects]
}

/// Lean's constants into a store and back into objects, as a check reads them and an answer gives them back: `each` gets
/// the store and, for each of the constants, what it is there and what came back. For the tests: no check needs the way
/// back at once.
#[doc(hidden)]
pub fn there_and_back<'c>(
    constants: impl Iterator<Item = &'c LInfo>,
    mut each: impl FnMut(
        &'c LInfo,
        &slean_term::Builder<'_>,
        Result<(ConstantInfo, Option<LInfo>), &'static str>,
    ),
) {
    let store = Store::new();
    let mut b = store.builder();
    let (kvt, own_kvs) = (SharedKvTable::default(), OwnKvTable::default());
    let mut dec = Dec::new(&mut b, Memo::default(), true, &kvt);
    let read: Vec<_> = constants
        .map(|c| {
            let k = dec.into_store(lift::constant(c), [true; 3]);
            (c, dec.unsupported.take().map_or(Ok(k), Err))
        })
        .collect();
    let mut enc = Enc::new(&b);
    enc.w.kvs = Some((&kvt, &own_kvs));
    for (c, k) in read {
        let k = k.map(|k| {
            let back = enc.constant(&k);
            (k, back)
        });
        each(c, &b, k);
    }
    b.give_back();
}

impl<T: TermsMut> td::Parts<NameId, ExprId, u32> for Enc<'_, T> {
    type Name = Name;
    type Expr = Expr;
    type Count = lean_obj::Nat;
    type Error = ();
    fn name(&mut self, n: NameId) -> Result<Name, ()> {
        Ok(self.name(n))
    }
    fn expr(&mut self, e: ExprId) -> Result<Expr, ()> {
        self.expr(e).ok_or(())
    }
    fn count(&mut self, c: u32, _: &'static str) -> Result<lean_obj::Nat, ()> {
        Ok(lean_obj::Nat::from_u64(u64::from(c)))
    }
}

/// The room an emptied arena keeps for the next store's terms ([`with_persistent_meta_checker`]).
const ARENA_ROOM: usize = 1 << 16;

/// The Meta engine's arena between [`with_persistent_meta_checker`] calls: the checker's overlay
/// (the terms decoded or made in earlier calls) and the store it is on.
#[derive(Default)]
pub struct MetaArena {
    store: (u64, u64),
    overlay: Option<Box<slean_meta_arena::Overlay>>,
}

impl MetaArena {
    /// The store the overlay is on, and its thaws (0: none yet). A caller's record of overlay
    /// ids holds while this stays the same.
    pub fn store_id(&self) -> (u64, u64) {
        self.store
    }
}

/// Whether every question of Meta's engine starts on an empty overlay (`SLEAN_DEBUG=drop-native-caches`),
/// as one does after another thread's kernel check thawed the store: whether an overlay is kept depends
/// on the threads' timing, so nothing a question answers or leaves may (spec 023 FR83, spec 027 FR43).
fn drop_native_caches() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("drop-native-caches"))
}

/// Step 3 P2 (spec 027 FR22): runs `f` with a reference checker under `ctx` over the fast kernel's
/// store for `env`: its frozen base of decoded constants (for `env`'s imports, [`reset_for`]), and a
/// loader that decodes the other constants when the checker needs them, asking `constants` for them,
/// which looks in the environment the question is in at the time (Lean's code that the question
/// calls may leave another than `env`), Meta's constants the kernel has not received yet included.
///
/// The checker's overlay is `arena`'s, kept from earlier calls on the same store (a new one when the
/// store is another, was reset, or was thawed since: interning finds an object in the store first,
/// so an overlay must not hold what the store gained): what earlier calls interned stays, with its
/// ids. `f` learns whether the overlay is the kept one (`false`: the caller's records of ids are
/// void).
pub fn with_persistent_meta_checker<C: slean_meta_arena::ctx::ReduceCtx<Object = Obj>, R>(
    env: &Imports,
    constants: &dyn MetaConstants,
    arena: &mut MetaArena,
    ctx: Box<C>,
    f: impl FnOnce(&mut slean_meta_arena::Checker<'_, C>, bool) -> R,
) -> R {
    // The store the arena's overlay is on, when free: the overlay and the caller's records of it
    // are kept (another store empties them, and checks on other threads take and give back
    // stores between questions).
    let prefer = arena.overlay.is_some().then_some(arena.store.0);
    with_known_in(&KNOWNS.get(), false, prefer, Some(env), |known| {
        reset_for(known, env);
        if known.store.is_none() {
            *known = Known::of(known.theorems, env.imports_identity());
        }
        let skip = FxHashSet::default();
        let frozen = known.store.as_ref().expect("a frozen store");
        let loader = Loader::new(
            env,
            Constants::Metas(constants),
            known.theorems,
            &skip,
            &known.locals_held,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        let same = arena.store == (known.id, known.thaws) && !drop_native_caches();
        let kept = same && arena.overlay.is_some();
        // (Out of `arena` while the question runs: one that unwinds leaves none.)
        let mut overlay = arena.overlay.take().unwrap_or_default();
        if !kept {
            // Another store's overlay is emptied rather than dropped and made again.
            overlay.clear(frozen, ARENA_ROOM);
        }
        let r =
            slean_meta_arena::Checker::on_overlay(frozen, &mut overlay, &known.env, ctx, |chk| {
                chk.set_loader(&loader);
                let _kvt_guard = MetaKvtGuard::enter(known.kvt.clone());
                f(chk, kept)
            });
        arena.overlay = Some(overlay);
        arena.store = (known.id, known.thaws);
        // The imported constants and the values this call decoded into the overlay go to the store
        // at the next check's thaw (which empties the overlay): the overlays after it find them
        // there instead of decoding them again.
        let imported = std::mem::take(&mut *loader.imported.borrow_mut());
        let asked = std::mem::take(&mut *loader.asked.borrow_mut());
        drop(loader);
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
fn thaw_for(known: &mut Known, env: &Imports) -> Store {
    reset_for(known, env);
    known.thaws += 1;
    match known.store.take().map(Frozen::thaw) {
        Some(Ok(s)) => s,
        _ => {
            *known = Known::of(known.theorems, env.imports_identity());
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

/// What `known` drops before it serves `env` (a check's [`thaw_for`], or
/// [`with_persistent_meta_checker`]): everything, when regions were freed since it was made or `env`
/// is of other imports; else this file's constants the last check decoded, which may be another
/// elaboration branch's.
fn reset_for(known: &mut Known, env: &Imports) {
    // Regions freed since: start afresh (the old cache forgets its objects, [`Known`]'s drop).
    if known.epoch != regions_epoch() {
        *known = Known::of(known.theorems, env.imports_identity());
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

/// `known` for an environment of `imports` ([`Imports::imports_identity`]): as it is for its
/// own imports, afresh for others. A new store takes them as its own (spec 014 FR15): making
/// another one for it dropped the new one's tables, a store made and dropped for nothing each
/// time a store was made (14 of a Mathlib-heavy file's 24, perf-daemon).
fn adopt_imports(known: &mut Known, imports: Obj) {
    match &known.imports {
        Some(i) if i.get().ptr_eq(&imports) => {}
        None => known.imports = Some(lean_obj::Shared::new(imports)),
        Some(_) => *known = Known::of(known.theorems, imports),
    }
}

/// The types Lean's kernel stores for the types and constructors of an inductive block without
/// nested occurrences (src/kernel/inductive.cpp): `add_inductive` runs `elim_nested_inductive_fn`
/// first, which keeps each type's own term (`ind_type.get_type()`) and rebuilds each constructor's
/// ([`stored_ctor_type`]); `declare_inductive_types` and `declare_constructors` store those terms.
/// Their sharing is observable: v4.37's `Meta.Cache.inferType` is a `BudgetedCache` whose candidate
/// check (`Expr.equalBudgeted`, budget 64) finishes or not depending on it, and a miss mints fresh
/// names (spec 036 FR5). The checker's terms, encoded from the arena, are maximally shared.
fn stored_block_types(d: &LDecl) -> Vec<(Name, Expr)> {
    let LDeclView::InductDecl { nparams, types, .. } = d.view() else {
        return Vec::new();
    };
    let Some(nparams) = nparams.to_u64().map(|n| n as usize) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for t in types.iter() {
        out.push((t.name().clone(), t.r#type().clone()));
        for c in t.ctors().iter() {
            if let Some(ty) = crate::stored_recursor::stored_ctor_type(c.r#type(), nparams) {
                out.push((c.name().clone(), ty));
            }
        }
    }
    out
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
    let r = with_known_for(env, |known| {
        nbe_inductive_in::<cache_access::VerifiedCache>(known, env, d, unfolds)
    });
    match r {
        IndOutcome::Rejected(ex) => IndOutcome::Rejected(match changed_since(env, d) {
            Some(why) => crate::exception::other(env, &why),
            None => ex,
        }),
        r => r,
    }
}

/// [`nbe_inductive`] with the store `known` and the buffers policy `P`.
fn nbe_inductive_in<P: cache_access::CachePolicy>(
    known: &mut Known,
    env: &Environment,
    d: &LDecl,
    unfolds: bool,
) -> IndOutcome {
    let Some(room) = room_to_check() else {
        return IndOutcome::Stopped(Box::new(crate::exception::KernelError::OutOfStack));
    };
    let kind = decl_kind(d);
    {
        let decoded = prepare(known, env, d);
        let skip = match decoded {
            Ok(skip) if matches!(kind, DeclKind::Inductive | DeclKind::Quot) => skip,
            Ok(_) => return IndOutcome::Declined("not an inductive block".into()),
            Err(Verdict::Refused(m)) => {
                return IndOutcome::Rejected(crate::exception::other(env, &m));
            }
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
        let own_kvs = OwnKvTable::default();
        let mut loader = Loader::new(
            env,
            Constants::Kernels(env),
            theorems,
            &skip,
            &known.locals_held,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        loader.own_kvs = Some(&own_kvs);
        let loading = slean_kernel::Loading::new(loader);
        let (outcome, buffers) = {
            // spec 014 FR9: the worker's block checker builds what the block generates, on the
            // evaluation-based kernel.
            let mut w = slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                frozen, &known.env, buffers, &loading,
            );
            w.set_stack_room(room);
            w.set_limits(crate::interrupt::limits());
            // Under diagnostics, the worker counts the definitions it unfolds (spec 014 FR15).
            if unfolds {
                w.count_unfolds();
            }
            let mut fvars: Vec<(u32, NameId)> = Vec::new();
            let decode = |local: &mut slean_term::Local<'_>| {
                let mut dec = Dec::new(local, Memo::scratch(), theorems, &known.kvt);
                dec.scratch = true;
                dec.base = Some(&known.memo);
                dec.own_kvs = Some((&own_kvs, true));
                let Own { block, .. } = decode_own(d, &mut dec);
                if let Some(why) = dec.unsupported {
                    UNSUPPORTED.with(|c| c.set(Some(why)));
                }
                fvars = dec.m.fvars.iter().map(|(&n, &i)| (i, n)).collect();
                std::mem::take(&mut dec.m).give_back();
                block.expect("an inductive block")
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
                    enc.w.kvs = Some((&known.kvt, &own_kvs));
                    enc.stored_as_lean(env, d, &generated);
                    let (any_open, mut named) = (env.own().any_open(), Vec::new());
                    let made = |c| {
                        let says = match any_open {
                            true => naming(st, &known.kvt, c, &mut named),
                            false => keeping(st, &known.kvt, c),
                        };
                        Some((enc.constant(c)?, says))
                    };
                    match generated.iter().map(made).collect() {
                        None => IndOutcome::Declined("a generated constant not given back".into()),
                        Some(made) => {
                            let mut open = open_among(env, st, &named);
                            open.append(&mut loading.loader().open.borrow_mut());
                            let safe = generated.iter().all(is_safe);
                            let mut out = env.with(made, Open::by_name(open).filter(|_| safe));
                            if kind == DeclKind::Quot {
                                out = out.mark_quot_initialized();
                            }
                            if let Some(all) = counts.take() {
                                out = out.set_diag(&with_unfolds(env, &all));
                            }
                            IndOutcome::Added(out)
                        }
                    }
                }
                // spec 014 FR31: Lean's exception, its kind and terms from this check; else its
                // message.
                Err(e) => match *e {
                    // spec 014 FR31: past one of the checkers' limits, Lean's kernel's exception.
                    KernelError::Stopped(l) => IndOutcome::Stopped(limit_exception(l)),
                    KernelError::Reject(_) => {
                        let lean = e.held().and_then(|rej| {
                            let parts = (FxHashMap::default(), &known.kvt, &own_kvs);
                            encode_rejection(env, Some(d), st, rej, parts, None, &fvars)
                        });
                        IndOutcome::Rejected(
                            lean.unwrap_or_else(|| crate::exception::other(env, &e.to_string())),
                        )
                    }
                    e => IndOutcome::Declined(one_line(&e.to_string())),
                },
            };
            let outcome = match loading.loader().changed.take() {
                Some(why) => IndOutcome::Rejected(crate::exception::other(env, &why)),
                None => outcome,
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
/// counting the definitions it unfolds under `diagnostics`. What it doesn't check is open (spec 014 FR103).
pub(crate) fn add_unchecked(env: &Environment, d: &LDecl) -> R<Environment> {
    slean_base::step::spoils("a declaration");
    if matches!(decl_kind(d), DeclKind::Inductive | DeclKind::Quot) {
        return inductive(env, d, env.get_diag().is_enabled());
    }
    let constants = constants_of(env, d)?;
    // (Only an unsafe or a partial declaration has more than one, and none of those is open.)
    let one = |env: Environment, c: LInfo| {
        let (read, open) = unchecked(&env, &c);
        env.with(vec![(c, read)], open)
    };
    Ok(constants.into_iter().fold(env.clone(), one))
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
    slean_base::step::spoils("a question for the kernel");
    let Some(room) = room_to_check() else {
        return Ok(Err(Box::new(crate::exception::KernelError::OutOfStack)));
    };
    let decls = query_decls(lctx, args);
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
        let own_kvs = OwnKvTable::default();
        let mut loader = Loader::new(
            env,
            Constants::Kernels(env),
            known.theorems,
            &skip,
            &known.locals_held,
            &known.names,
            &known.kvt,
            &known.memo,
        );
        loader.own_kvs = Some(&own_kvs);
        let loading = slean_kernel::Loading::new(loader);
        let theorems = known.theorems;
        let kvt = &known.kvt;
        let env_ref = &known.env;
        let run = || -> (Result<Result<Obj, Box<crate::exception::KernelError>>, String>, Option<slean_kernel::nbe::Buffers>) {
            let mut w = slean_kernel::nbe::Worker::<true, false, Loader<'_>>::with_loader(
                frozen, env_ref, buffers, &loading,
            );
            w.set_stack_room(room);
            w.set_limits(crate::interrupt::limits());
            let mut by_id: FxHashMap<ExprId, Expr> = FxHashMap::default();
            let mut fvars: FxHashMap<u32, Expr> = FxHashMap::default();
            let mut unsupported: Option<&'static str> = None;
            let kind = match q {
                Query::Whnf => slean_kernel::nbe::Query::Whnf,
                Query::Check => slean_kernel::nbe::Query::Check,
                Query::IsDefEq => slean_kernel::nbe::Query::IsDefEq,
            };
            let answer = w.query(kind, |local| {
                let mut dec = Dec::new(local, Memo::default(), theorems, kvt);
                dec.scratch = true;
                dec.base = Some(&known.memo);
                dec.query = true;
                dec.by_id = Some(FxHashMap::default());
                dec.own_kvs = Some((&own_kvs, true));
                let mut terms = slean_kernel::nbe::QueryTerms::default();
                // The context's declarations as the query's locals, each after those it names: a
                // local's term is the free variable of its place among them.
                for (i, (name, d)) in decls.iter().enumerate() {
                    let ty = dec.expr(d.get_type());
                    let value = d.get_value().map(|v| dec.expr(&v));
                    let fv = dec.name(name);
                    let i = dec.next_fvar(i);
                    if dec.m.fvars.insert(fv, i).is_some() {
                        // (it was read before, as an unknown one, in a term that names it)
                        dec.m.exprs.clear();
                    }
                    let t = dec.b.mk_fvar(slean_term::FVarId(i));
                    terms.locals.push((t, ty, value));
                    fvars.insert(i, Expr::fvar(lean_obj::retype(name.clone())));
                }
                terms.args = args.iter().map(|a| dec.expr(a)).collect();
                for (i, e, kind) in std::mem::take(&mut dec.outside) {
                    fvars.insert(i, e);
                    let x = dec.b.mk_fvar(slean_term::FVarId(i));
                    terms.outside.push((x, kind));
                }
                // Each variable of no binder: a free variable of a number no other has.
                let mut loose: BTreeMap<u32, ExprId> = BTreeMap::new();
                let (b, r) = (&mut *dec.b, &mut dec.r);
                let mut filled = |e: &mut ExprId| {
                    *e = slean_kernel::fill_loose_bvars(b, *e, &mut |b, i| {
                        let at = r.m.fvars.len() + loose.len();
                        let new = || b.mk_fvar(slean_term::FVarId(r.next_fvar(at)));
                        *loose.entry(i).or_insert_with(new)
                    });
                };
                for (_, ty, value) in &mut terms.locals {
                    filled(ty);
                    value.iter_mut().for_each(&mut filled);
                }
                terms.args.iter_mut().for_each(&mut filled);
                terms.loose = loose.into_iter().map(|(i, x)| (x, i)).collect();
                unsupported = dec.unsupported;
                by_id = dec.by_id.take().unwrap_or_default();
                terms
            });
            let r = if let Some(why) = unsupported {
                Err(why.into())
            } else {
                match answer {
                    Ok(slean_kernel::nbe::QueryAnswer::Term(e)) => {
                        let mut enc = Enc::new(w.terms());
                        enc.w.exprs = by_id;
                        enc.w.fvars = fvars;
                        enc.w.kvs = Some((kvt, &own_kvs));
                        enc.expr(e)
                            .map(|e| Ok(e.into_obj()))
                            .ok_or_else(|| "a term not given back".into())
                    }
                    Ok(slean_kernel::nbe::QueryAnswer::Bool(b)) => Ok(Ok(Obj::boxed(usize::from(b)))),
                    // spec 014 FR31: the evaluation-based kernel's rejection, as Lean's exception
                    // where it reported one (in the query's local context with the binders
                    // opened after it), else with its message.
                    Err(e) => match *e {
                        KernelError::Stopped(l) => Ok(Err(limit_exception(l))),
                        KernelError::Reject(_) => match e.held() {
                            Some(rej) => {
                                let base = Some((lctx, fvars));
                                encode_rejection(env, None, w.terms(), rej, (by_id, kvt, &own_kvs), base, &[])
                                    .map(Err)
                                    .ok_or_else(|| "a term not given back".into())
                            }
                            None => Ok(Err(crate::exception::other(env, &e.to_string()))),
                        },
                        e => Err(format!("declined: {e}")),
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
        let changed = loading.loader().changed.take();
        drop(loading);
        <cache_access::VerifiedCache as cache_access::CachePolicy>::checkin(known, buffers);
        known.keep_loaded(imported, fresh, asked);
        match changed {
            Some(why) => Ok(Err(crate::exception::other(env, &why))),
            None => r,
        }
    })
}

/// The declarations of `lctx` that `args` name, with those that their types and values name, each after the ones that it names, by the name
/// that leads to it. (Lean's kernel looks a variable up by its name alone, and in a context that a program made one can name another further
/// down, and a name lead to a declaration of another one.) Where some of them name each other in a circle, one comes before what it names,
/// which is an unknown variable to it.
fn query_decls(lctx: &Obj, args: &[&Expr]) -> Vec<(Name, crate::local_ctx::LocalDecl)> {
    let l = crate::local_ctx::LocalCtx::from_obj(lctx.clone());
    let mut found = Vec::new();
    let mut names: FxHashSet<Name> = FxHashSet::default();
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    // What waits for the variables that it names, with the terms of it that are left: the query, and a declaration each.
    let args: Vec<Expr> = args.iter().map(|a| (*a).clone()).collect();
    let mut waiting: Vec<(Option<(Name, _)>, _)> = vec![(None, args)];
    while let Some((_, terms)) = waiting.last_mut() {
        let Some(e) = terms.pop() else {
            found.extend(waiting.pop().and_then(|(d, _)| d));
            continue;
        };
        if !e.has_fvar() || !seen.insert(e.obj().addr()) {
            continue;
        }
        match e.view() {
            LExprView::Fvar { fvar_id } => {
                let n = id_name(fvar_id);
                if !names.insert(n.clone()) {
                    continue;
                }
                // A variable the context does not declare is the checker's unknown one.
                if let Some(d) = l.find_local_decl(n) {
                    let value = d.get_value().into_iter();
                    let terms = value.chain([d.get_type().clone()]).collect();
                    waiting.push((Some((n.clone(), d)), terms));
                }
            }
            LExprView::App { r#fn, arg } => terms.extend([r#fn.clone(), arg.clone()]),
            LExprView::Lam {
                binder_type, body, ..
            }
            | LExprView::ForallE {
                binder_type, body, ..
            } => terms.extend([binder_type.clone(), body.clone()]),
            LExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => terms.extend([r#type.clone(), value.clone(), body.clone()]),
            LExprView::Mdata { expr, .. } => terms.push(expr.clone()),
            LExprView::Proj { r#struct, .. } => terms.push(r#struct.clone()),
            _ => {}
        }
    }
    found
}

/// What a query decodes into the store before its terms ([`bring_base`]: the constants
/// slean-kernel builds terms with, and those earlier checks loaded).
fn decode_query(
    env: &Environment,
    store: &Store,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let _reads = OffTheCount::from_here();
    let mut b = store.builder();
    let kvt = known.kvt.clone();
    let mut dec = Dec::new(
        &mut b,
        std::mem::take(&mut known.memo),
        known.theorems,
        &kvt,
    );
    dec.values = false;
    let r = bring_base(env, &mut dec, known, FxHashSet::default());
    known.memo = std::mem::take(&mut dec.m);
    drop(dec);
    b.give_back();
    r
}

/// Lean's kernel's exception where slean-kernel's checkers stop at the limit `l` (spec 014 FR31, spec 001
/// DEC-6): past the scope's heartbeats (their step budgets,
/// [`slean_kernel::nbe::Worker::set_limits`]), a deterministic timeout, the thread's count left past
/// the limit as Lean's kernel leaves it, where the next check (the declaration `addDecl` then adds
/// as an axiom) stops at its first step; cancelled, an interruption; a declaration's own term nested
/// past the scope's recursion depth, `deepRecursion`; out of stack, that too, once a large one has run
/// out ([`crate::exception::KernelError::OutOfStack`]).
fn limit_exception(l: Limit) -> Box<crate::exception::KernelError> {
    use crate::exception::KernelError as K;
    Box::new(match l {
        Limit::Steps => {
            slean_rt::containers::asked::met_the_limit();
            if let Some(max) = crate::interrupt::heartbeat_budget() {
                crate::interrupt::set_ticks(crate::interrupt::ticks().max(max));
            }
            K::DeterministicTimeout
        }
        Limit::Cancelled => K::Interrupted,
        Limit::Memory | Limit::Numbers => K::ExcessiveMemory,
        Limit::Stack => K::OutOfStack,
        Limit::RecDepth => K::DeepRecursion,
    })
}

/// Lean's exception for slean-kernel's rejection `rej` of `d` (its terms in `t`, the objects they
/// were decoded from in `by_id`, its metadata in `kvs`): the local context's variables named as the
/// reference names its own (`_kernel_fresh.<n>`), the environment with `d` for a rejection of a
/// value checked with its declaration visible.
#[allow(clippy::too_many_arguments)]
fn encode_rejection<T: TermsMut>(
    env: &Environment,
    d: Option<&LDecl>,
    t: &T,
    rej: &slean_kernel::error::Rejection,
    (by_id, kvt, own_kvs): (FxHashMap<ExprId, Expr>, &SharedKvTable, &OwnKvTable),
    base: Option<(&Obj, FxHashMap<u32, Expr>)>,
    decl_fvars: &[(u32, NameId)],
) -> Option<Box<crate::exception::KernelError>> {
    use crate::exception::KernelError as K;
    use slean_kernel::error::Detail as D;
    let mut enc = Enc::new(t);
    enc.w.exprs = by_id;
    enc.w.kvs = Some((kvt, own_kvs));
    // The declaration's own free variables (`declHasFVars`'s expression holds them: Lean's
    // tests/elab/issue14484.lean), as its decoding numbered them.
    for &(i, n) in decl_fvars {
        let n = enc.name(n);
        enc.w.fvars.insert(i, Expr::fvar(lean_obj::retype(n)));
    }
    let mut shown = match rej.in_value {
        true => constants_of(env, d?).ok()?,
        false => Vec::new(),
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
    // order: a type's place is its own, and a constructor's index within its type; recursors stay as they were declared
    declared.sort_by_key(|c| match c {
        ConstantInfo::Induct(v) => (0, place(v.cval.name), 0),
        ConstantInfo::Ctor(v) => (1, place(v.induct), v.cidx),
        _ => (2, usize::MAX, 0),
    });
    for c in declared {
        shown.push(enc.constant(c)?);
    }
    let ex_env = env.shown_with(shown);
    // A query's local context holds the variables of the binders it opened after its own (spec 014
    // FR29), a declaration's only those.
    let mut lctx = match &base {
        Some((l, _)) => crate::local_ctx::LocalCtx::from_obj((*l).clone()),
        None => crate::local_ctx::LocalCtx::new(),
    };
    if let Some((_, fvars)) = base {
        enc.w.fvars = fvars;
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
                lctx.mk_local_decl_core(&n, &un, &ty, binder_info_obj(ld.bi));
            }
        }
        enc.w.fvars.insert(i, Expr::fvar(lean_obj::retype(n)));
    }
    let o = |x: Expr| x.into_obj();
    Some(match rej.detail {
        D::UnknownConstant(n) => K::unknown_constant(&ex_env, enc.name(n).obj()),
        D::AlreadyDeclared(n) => K::already_declared(&ex_env, enc.name(n).obj()),
        D::DeclTypeMismatch(g) => K::definition_type_mismatch(&ex_env, d?.obj(), &o(enc.expr(g)?)),
        D::DeclHasMVars(n, e) => {
            K::declaration_has_metavars(&ex_env, enc.name(n).obj(), &o(enc.expr(e)?))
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
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR81: a recheck agrees with the check it repeats when both accept or both reject, and
    /// whenever either decided nothing; an acceptance against a rejection, either way, is a
    /// disagreement, which names both.
    #[test]
    fn a_recheck_disagrees_only_where_both_checks_decided() {
        let undecided = || Fresh::Undecided("a limit".into());
        assert!(recheck_agrees(Decided::Accepted, &Fresh::Accept).is_ok());
        let e = recheck_agrees(Decided::Accepted, &Fresh::Reject).unwrap_err();
        assert!(e.contains("accepted") && e.contains("rejects"), "{e}");
        assert!(recheck_agrees(Decided::Accepted, &undecided()).is_ok());
        assert!(recheck_agrees(Decided::Rejected, &Fresh::Reject).is_ok());
        let e = recheck_agrees(Decided::Rejected, &Fresh::Accept).unwrap_err();
        assert!(e.contains("rejected") && e.contains("accepts"), "{e}");
        assert!(recheck_agrees(Decided::Rejected, &undecided()).is_ok());
        for fresh in [Fresh::Accept, Fresh::Reject, undecided()] {
            assert!(recheck_agrees(Decided::Undecided, &fresh).is_ok());
        }
    }

    /// spec 036 FR5: what is made beside the check of an inductive block goes into the environment only
    /// where every term of it is the checker's.
    #[test]
    fn a_term_made_beside_the_check_is_stored_only_if_it_is_the_checked_one() {
        // A type `T`, its constructor `T.mk` and its recursor `T.rec` with one rule: `#0`, `#1`, and
        // `∀ (t : #0), #0` with `#2`. (Only the terms count here, not what they mean.)
        let store = slean_term::Store::new();
        let generated = {
            let mut b = store.builder();
            let t = b.mk_name_str(NameId::ANONYMOUS, "T");
            let (mk, rec) = (b.mk_name_str(t, "mk"), b.mk_name_str(t, "rec"));
            let x = b.mk_name_str(NameId::ANONYMOUS, "t");
            let [zero, one, two] = [0, 1, 2].map(|i| b.mk_bvar(i));
            let pi = b.mk_pi(x, zero, zero, slean_term::BinderInfo::Default);
            let cval = |name, ty| td::ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            [
                ConstantInfo::Induct(td::InductiveVal {
                    cval: cval(t, zero),
                    num_params: 0,
                    num_indices: 0,
                    all: vec![t],
                    ctors: vec![mk],
                    num_nested: 0,
                    is_rec: false,
                    is_unsafe: false,
                    is_reflexive: false,
                }),
                ConstantInfo::Ctor(td::ConstructorVal {
                    cval: cval(mk, one),
                    induct: t,
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                    is_unsafe: false,
                }),
                ConstantInfo::Rec(td::RecursorVal {
                    cval: cval(rec, pi),
                    all: vec![t],
                    num_params: 0,
                    num_indices: 0,
                    num_motives: 0,
                    num_minors: 1,
                    rules: vec![td::RecursorRule {
                        ctor: mk,
                        nfields: 0,
                        rhs: two,
                    }],
                    k: false,
                    is_unsafe: false,
                }),
            ]
        };
        let store = store.freeze();
        let store = store.local();
        let name = |s: &str| Name::str(Name::anonymous(), LString::new(s));
        let var = |i| Expr::bvar(lean_obj::Nat::from_u64(i));
        let pi = |x: &str, kind| Expr::forall_e(name(x), var(0), var(0), kind);
        // `Expr.equal` of the terms used here, whose functions on universe levels no unit test of this
        // crate has.
        fn text(e: &Expr) -> String {
            use lean_types::lean::expr::ExprView;
            match e.view() {
                ExprView::Bvar { de_bruijn_index } => format!("#{:?}", de_bruijn_index.to_u64()),
                ExprView::ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                } => {
                    use lean_types::init::prelude::NameView::Str;
                    let Str { str: x, .. } = binder_name.view() else {
                        unreachable!("a name of one part")
                    };
                    let (t, b) = (text(binder_type), text(body));
                    format!("({:?} {binder_info:?} {t} {b})", x.as_str())
                }
                _ => unreachable!("no other term here"),
            }
        }
        let kept = |ty: Expr, ctor_ty: Expr, rec_ty: Expr, rhs: Vec<Expr>| {
            let mut enc = Enc::new(&store);
            let under_t = |s: &str| Name::str(name("T"), LString::new(s));
            enc.stored = vec![(name("T"), ty), (under_t("mk"), ctor_ty)];
            enc.stored_recs = vec![crate::stored_recursor::StoredRecursor {
                name: under_t("rec"),
                ty: rec_ty,
                rhs,
            }];
            let heartbeats = slean_leanobj::abi::heartbeats();
            enc.keep_if_checked(&generated, |pairs| {
                slean_leanobj::abi::add_heartbeats(1);
                pairs.iter().all(|(a, b)| text(a) == text(b))
            });
            assert_eq!(slean_leanobj::abi::heartbeats(), heartbeats);
            (enc.stored.len(), enc.stored_recs.len())
        };
        let rec_ty = || pi("t", lean_types::lean::expr::BinderInfo::Default);
        assert_eq!(kept(var(0), var(1), rec_ty(), vec![var(2)]), (2, 1));
        let other = |what: &str, kept: (usize, usize)| assert_eq!(kept, (0, 0), "another {what}");
        other("type", kept(var(1), var(1), rec_ty(), vec![var(2)]));
        other("constructor", kept(var(0), var(0), rec_ty(), vec![var(2)]));
        other("recursor", kept(var(0), var(1), var(0), vec![var(2)]));
        other("rule", kept(var(0), var(1), rec_ty(), vec![var(1)]));
        other("number of rules", kept(var(0), var(1), rec_ty(), vec![]));
        let named = pi("u", lean_types::lean::expr::BinderInfo::Default);
        other("name", kept(var(0), var(1), named, vec![var(2)]));
        let implicit = pi("t", lean_types::lean::expr::BinderInfo::Implicit);
        other(
            "kind of binder",
            kept(var(0), var(1), implicit, vec![var(2)]),
        );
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

    /// spec 014 FR15: the file's own constants a check loaded, and the values it asked for, go to the
    /// store the next check takes.
    #[test]
    fn a_check_hands_on_what_it_loaded() {
        use crate::records::tests::a_record;
        use cache_access::{CachePolicy, VerifiedCache};
        let mut known = Known::new(false);
        let bufs = VerifiedCache::checkout(&mut known);
        VerifiedCache::checkin(&mut known, Some(bufs));
        VerifiedCache::record_loaded(
            &mut known,
            Vec::new(),
            vec![(Obj::boxed(1), a_record(1, 0))],
            vec![(Obj::boxed(3), Obj::boxed(4), true)],
        );
        assert_eq!(known.locals_next.len(), 1);
        assert_eq!(known.values_next.len(), 1);
    }

    /// spec 014 FR31: `rejection` preserves the kernel's actual `Other` rejection (such as using
    /// an unsafe declaration) instead of fabricating a `definition_type_mismatch` holding a
    /// synthetic `sorryAx` found in a referenced constant's type.
    #[test]
    fn rejection_does_not_overwrite_kernel_error_with_synthetic_sorry() {
        let env = Imports::from_obj(Obj::boxed(0));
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

    /// spec 014 FR31: where the checkers stop at a limit, Lean's kernel throws its exception: out of steps a
    /// deterministic timeout, cancelled an interruption, too deep `deepRecursion`, out of stack a check to
    /// make again.
    #[test]
    fn the_checkers_limits_are_lean_s_exceptions() {
        use crate::exception::KernelError as K;
        let at = |l| *limit_exception(l);
        assert!(matches!(at(Limit::Steps), K::DeterministicTimeout));
        assert!(matches!(at(Limit::Cancelled), K::Interrupted));
        assert!(matches!(at(Limit::Memory), K::ExcessiveMemory));
        assert!(matches!(at(Limit::Stack), K::OutOfStack));
        assert!(matches!(at(Limit::RecDepth), K::DeepRecursion));
        assert!(matches!(at(Limit::Numbers), K::ExcessiveMemory));
    }

    /// spec 014 FR78: Lean's numbers are decoded without loss. A name with a number of any size is
    /// itself; `x.«2^64»` was `x.0` once. A record's count past 2^32 makes the decoding unsupported,
    /// where it was read as 0, and so does a name that only unsafe code makes.
    #[test]
    fn numbers_past_a_store_s_range_are_refused_not_wrapped() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let x = Name::str(Name::anonymous(), LString::new("x"));
        let two_64 = lean_obj::Nat::from_limbs(&[0, 1]);
        let kvt = SharedKvTable::default();
        let mut dec = Dec::new(&mut b, Memo::default(), false, &kvt);
        let x0 = dec.name(&Name::num(x.clone(), lean_obj::Nat::small(0)));
        assert_ne!(dec.name(&Name::num(x.clone(), two_64.clone())), x0);
        assert!(dec.unsupported.is_none());
        let minus: lean_obj::Nat = lean_obj::retype(two_64.to_int().neg());
        dec.name(&Name::num(x, minus));
        let why = crate::names::Unfit::NegativeNumber.reason();
        assert_eq!(dec.unsupported.take(), Some(why));
        assert_eq!(dec.count(&lean_obj::Nat::small(3)), 3);
        assert!(dec.unsupported.is_none());
        dec.count(&two_64);
        assert_eq!(dec.unsupported, Some(BIG_INDEX));
        dec.unsupported = None;
        assert_eq!(dec.next_fvar(OUTSIDE_FVARS as usize - 1), OUTSIDE_FVARS - 1);
        assert!(dec.unsupported.is_none());
        dec.next_fvar(OUTSIDE_FVARS as usize);
        assert_eq!(dec.unsupported, Some(BIG_INDEX));
        drop(dec);
        b.give_back();
    }

    /// spec 014 FR15: a store given back after a check is the next check's, whichever thread it
    /// runs on (the stores are as many as the checks running at once).
    #[test]
    fn a_store_goes_from_one_checking_thread_to_the_next() {
        // (A session's own stores: the process's are also those of the tests beside this one.)
        let session = slean_rt::session::Session::new();
        let on_a_thread = || {
            let check = || with_known_in(&KNOWNS.get(), false, None, None, |known| known.id);
            slean_base::sync::scope(|s| s.spawn(|| session.run(check)).join())
                .expect("a thread")
                .expect("a session's check")
        };
        let (first, second) = (on_a_thread(), on_a_thread());
        assert_eq!(first, second, "the second thread made a new store");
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
        let new = known.id;
        adopt_imports(&mut known, Obj::boxed(1));
        assert_eq!(known.id, new, "the new store is kept");
        adopt_imports(&mut known, Obj::boxed(1));
        assert_eq!(known.id, new, "the same imports");
        adopt_imports(&mut known, Obj::boxed(2));
        assert_ne!(known.id, new, "other imports: afresh");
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
        let slot_of = |table: &mut KvTable, kv: &Obj| table.slot(&Metadata::new(kv));
        let held = map(1);
        let one = slot_of(&mut table, &held);
        let mut reused = 0;
        for n in 2..40 {
            // equal to the one held, in an object of its own, freed at once
            let equal = map(1);
            assert_eq!(
                slot_of(&mut table, &equal),
                one,
                "one slot for equal content"
            );
            let was = equal.addr();
            drop(equal);
            let other = map(n);
            reused += usize::from(other.addr() == was);
            let slot = slot_of(&mut table, &other);
            assert_ne!(slot, one, "{{k := {n}}} where a {{k := 1}} was");
            assert!(kvmap_eq(&table.get(slot).unwrap(), &other));
            assert_eq!(slot_of(&mut table, &other), slot);
        }
        assert!(reused > 0, "no address came back: nothing tested");
    }

    /// spec 014 FR84: maps that differ in a syntax's place alone have a slot each and one first one, whichever of a
    /// check's own terms and of the constants that it loads has them, and in whichever order they come. And what's
    /// given back at a slot is what was asked with.
    #[test]
    fn metadata_that_is_alike_has_one_first_one_in_a_check() {
        use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
        use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _, KVMap, KVMapApi as _};
        // (`{k := «kind»[]}` where `at` is; another kind, another map)
        let map = |kind: &str, at: u64| {
            let place = |n: u64| lean_obj::retype(lean_obj::Nat::from_u64(n));
            let info = SourceInfo::synthetic(place(at), place(at + 1), false);
            let node = Syntax::node(info, mk_name(&[kind]), lean_obj::LArray::new());
            let entry = lean_types::Prod::new(mk_name(&["k"]), DataValue::of_syntax(node));
            KVMap::mk(List::from_vec(vec![entry])).into_obj()
        };
        let store = slean_term::Store::new();
        for order in 0..64u64 {
            let (kvt, own) = (SharedKvTable::default(), OwnKvTable::default());
            let mut first_ones: FxHashMap<&str, u64> = FxHashMap::default();
            for i in 0..12u64 {
                let kind = ["a", "b"][(order >> (i % 3) & 1) as usize];
                let mine = order >> ((i + 1) % 6) & 1 == 1;
                let kv = map(kind, (i * 7 + order) % 4);
                let mut b = store.builder();
                let mut dec = Dec::new(&mut b, Memo::default(), true, &kvt);
                dec.own_kvs = Some((&own, mine));
                let (object, like) = dec.marker(&kv);
                assert_eq!(dec.marker(&kv), (object, like), "{order} {i}: asked again");
                drop(dec);
                b.give_back();
                assert_eq!(*first_ones.entry(kind).or_insert(like), like, "{order} {i}");
                let back = match object & LOCAL_KV {
                    0 => locked(&kvt).get(object),
                    _ => own.borrow().get(object & !LOCAL_KV),
                };
                assert_eq!(made_of(&back.expect("it's held")), made_of(&kv));
            }
            let both: FxHashSet<u64> = first_ones.values().copied().collect();
            assert_eq!(both.len(), first_ones.len(), "{order}: two kinds are two");
        }
    }

    /// spec 027 FR20: `meta_kv_obj` resolves loaded-constant metadata markers
    /// (`DataValue::Kept`) from the active Meta store's `KvTable` and rejects
    /// local-only or out-of-range slots.
    #[test]
    fn meta_kv_obj_resolves_loaded_constant_mdata_slots() {
        assert!(meta_kv_obj(0).is_none(), "inactive outside meta checker");
        let kvt: SharedKvTable = Default::default();
        let kv0 = Obj::boxed(11);
        let kv1 = Obj::boxed(29);
        let slot0 = kvt.lock().unwrap().slot(&Metadata::new(&kv0));
        let slot1 = kvt.lock().unwrap().slot(&Metadata::new(&kv1));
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
    /// The active Meta checker store's [`KvTable`], set while [`with_persistent_meta_checker`] runs
    /// on this thread.
    static ACTIVE_META_KVT: std::cell::RefCell<Option<SharedKvTable>> =
        const { std::cell::RefCell::new(None) };
}

slean_base::noted! {
    /// What the Meta checker's calls keep of this thread, noted before an evaluation
    /// (`slean_base::scoped`).
    pub fn note { key_values: copied(ACTIVE_META_KVT) }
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
/// loaded constant's (`DataValue::Kept`) marker
/// ([`with_persistent_meta_checker`]). Returns `None` outside a Meta checker call or for
/// local/unknown slots.
pub fn meta_kv_obj(slot: u64) -> Option<Obj> {
    in_meta_kvt(|t| t.get(slot))
}

/// What the active Meta store has for the field `n` of a projection, whether a question's term or a loaded constant's
/// names it ([`codec::BigFields`]). `None` for one from 2^31 on outside a Meta checker call.
pub fn meta_field(n: &lean_obj::Nat) -> Option<u32> {
    codec::field(n, |n| in_meta_kvt(|t| t.fields.place(n)))
}

/// The field that the active Meta store has as `i`.
pub fn meta_field_number(i: u32) -> Option<lean_obj::Nat> {
    codec::field_number(i, |k| in_meta_kvt(|t| t.fields.number(k)))
}

fn in_meta_kvt<R>(f: impl FnOnce(&mut KvTable) -> Option<R>) -> Option<R> {
    ACTIVE_META_KVT.with(|c| f(&mut locked(c.borrow().as_ref()?)))
}

/// spec 044 FR47: lets go of what the kernel knows of the environments that nobody else has any more, those of sessions that have
/// ended. It keeps the maps of constants of each environment that it knows, so it's asked after everybody else who had one.
pub fn let_go_of_the_ended() {
    crate::records::reads_for_all();
    crate::records::let_go();
}

/// spec 014 FR118: many files of this process begin with `env`, an import that it keeps for good: each constant of its that a check reads is read for all of them. Said by whoever begins them, before they begin.
pub fn reads_once_for_all(env: &LeanEnvironment) {
    let writes_down = slean_rt::containers::asked::on();
    assert!(
        !writes_down,
        "a run that writes down what it asks its imports has to ask them"
    );
    // (each scope has a map of its own)
    ImportTerms::begin(env.base().private());
    ImportTerms::begin(env.base().public());
}

/// spec 044 FR58: drops what this thread's checks keep for its next one: tables that hold nothing but have room.
pub fn release_thread_tables() {
    FINGERPRINTS.with(|f| drop(f.take()));
    SCRATCH_MEMO.with(|m| drop(m.take()));
}
