//! The fast kernel on `addDecl` (spec 014 FR15): slean-kernel, the slean-term kernel that
//! decides definitional equality by evaluation, checks a declaration the elaborator adds.
//!
//! - By default (in a batch elaboration as in a long-lived process: the language server's file
//!   workers, the REPL, `--run`), and with `SLEAN_KERNEL=nbe`: the fast kernel's acceptance
//!   stands. An accepted
//!   declaration is added without checking (an inductive block is still added, and so checked, by
//!   the reference, which generates its constants); a rejected one goes to the reference, whose
//!   verdict stands (its exception and message, or its acceptance, the disagreement logged); one
//!   the fast kernel declines or does not handle (the quotient package) goes to the reference.
//! - `SLEAN_KERNEL=ref`, and by default on a Lean version whose kernel rules differ from the fast
//!   kernel's (v4.37; [`default_mode`]): the reference kernel alone.
//! - `SLEAN_DEBUG=fast-kernel-check`: the reference's result stands, and the fast kernel checks
//!   the same declaration beside it; a different verdict (one accepts, the other rejects) goes to
//!   `SLEAN_LOG`'s `fast-kernel` (standard error when that area is off), as a line
//!   `slean-kernel disagreement: <decl> reference=<…> fast=<…>`. With
//!   `SLEAN_LOG=fast-kernel-all[=<file>]`, every checked declaration gets a line, with both times.
//!
//! The declaration's own terms are decoded from the live objects into its checker's overlay
//! ([`decode_own`], through slean-kernel's `Worker::check_decoded` and
//! `Checker::add_inductive_decoded`), and go with the check; the constants slean-kernel builds
//! terms with ([`BUILTINS`]) into a slean-term store. Every other constant a
//! check needs is decoded when the check first needs it ([`Loader`], slean-kernel's `EnvLoader`,
//! for the evaluation-based checker and for the reference port that checks inductive blocks): its
//! type, value and rules into the checker's overlay, the constants they name left for their own
//! first use. A constant loaded is then decoded into the store for the checks after it:
//! an imported one for good, one of this file's for the checks whose environment holds the same
//! object. Definitions', theorems' and opaque constants' values are left out of what is loaded and
//! kept: the kernel asks for one when a check unfolds the constant ([`Loader`]'s
//! `EnvLoader::value`), decoded into the checker's overlay for that check.
//!
//! The stores are shared by the threads that check ([`KNOWNS`]): a check takes one and gives it
//! back after, so that there are as many as checks run at once, not one per thread that ever
//! checked.

use crate::declaration::{
    ConstantInfo as LConstantInfo, ConstantInfoKind, DeclKind, DefinitionSafety as LSafety,
    HintsKind, constructor_name, constructor_type, decl_kind, decl_val, hints_height, hints_kind,
    ind_decl_lparams, ind_decl_nparams, ind_decl_types, ind_type_cnstrs, ind_type_name,
    ind_type_type, rule_cnstr, rule_nfields, rule_rhs,
};
use crate::environment::Environment;
use crate::exception::{KernelError, R};
use crate::expr::*;
use crate::level::{LevelKind, level_kind, level_lhs, level_rhs, param_id, succ_of};
use crate::name::{name_is_anonymous, name_is_string, name_numeral, name_prefix, name_string};
use crate::nat::Nat;
use crate::obj::ObjExt as _;
use crate::obj::{Obj, list_iter, string_to_str};

/// A Lean object the stores' threads share: multi-threaded or persistent (lean-obj's `Shared`).
type SharedObj = lean_obj::Shared<Obj>;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_term::decl::{self as td, ConstantInfo, ExportDecl};
use slean_term::{
    BinderInfo as TBinderInfo, ExprId, ExprView, FVarId, KVMap, LevelId, LevelView, MDataId,
    NameId, NameView, Store, TermsMut,
};
use slean_term::{Frozen, Terms};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

/// Which kernel checks `addDecl`'s declarations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The reference kernel alone.
    Off,
    /// The reference decides; the fast kernel checks beside it and disagreements are logged.
    Shadow,
    /// The fast kernel decides.
    Nbe,
}

/// The mode the environment asks for, once read ([`mode_from`]); `None`: the default.
static ASKED: OnceLock<Option<Mode>> = OnceLock::new();

/// The mode: what `SLEAN_KERNEL` and `SLEAN_DEBUG=fast-kernel-check` ask for, else
/// [`default_mode`].
pub fn mode() -> Mode {
    let asked = *ASKED.get_or_init(|| {
        mode_from(
            std::env::var("SLEAN_KERNEL").ok().as_deref(),
            slean_config::debug("fast-kernel-check"),
        )
    });
    asked.unwrap_or_else(default_mode)
}

/// spec 014 FR15: `SLEAN_KERNEL=ref`, the reference alone; `SLEAN_KERNEL=nbe`, the fast kernel
/// whatever the other says; `SLEAN_DEBUG=fast-kernel-check`, the reference deciding with the fast
/// kernel beside it; otherwise nothing asked.
fn mode_from(kernel: Option<&str>, shadow: bool) -> Option<Mode> {
    match kernel {
        Some("ref") => Some(Mode::Off),
        Some("nbe") => Some(Mode::Nbe),
        _ if shadow => Some(Mode::Shadow),
        _ => None,
    }
}

/// spec 014 FR15: unasked, the fast kernel decides, in a batch elaboration (`lean` on one file,
/// spec 010 FR17) as in a long-lived process (the language server's file workers, `--run`, the
/// REPL, the daemon, Lake). A long-lived process kept the reference until Dec 14: the fast
/// kernel's decoding cache then kept, per thread, every constant it decoded and every declaration
/// it checked to the end of the process, and doubled its peak (perf-sat, Dec 13: lean-bench
/// tactic-tree 384 -> 913 MiB, repl-multi-client 1,465 -> 2,916 MiB, a file worker's growth over
/// an edit session +133 -> +270 MiB). A declaration's own terms now go with its check, loaded
/// constants come without their values, the stores are pooled across threads and bounded
/// ([`with_known`]): on main d816b8692 (perf-sat, Dec 14, 88 cores / 176 threads of a shared
/// machine at load 9-14, both kernels alternating, best of 3, reference -> fast kernel)
/// tactic-tree peaked at 460 -> 450 MiB, repl-multi-client 1,395 -> 1,535 MiB,
/// lsp-proof-edit 558 -> 557 MiB and lsp-soak 524 -> 561 MiB, the soak's file worker settling
/// +96 -> +80 MiB over its 25 edits, for 12-14% less CPU (the same wall time: those runs wait
/// on the server's round trips).
///
///
/// spec 036 FR3: on a Lean version whose kernel rules differ from the evaluation-based kernel's,
/// slean-kernel's reference port decides, following that version's rules
/// ([`evaluation_kernel_decides`]).
fn default_mode() -> Mode {
    Mode::Nbe
}

/// Whether the evaluation-based kernel's definitional-equality rules are those of Lean
/// 4.`minor`'s kernel: it decides as the kernels up to v4.36 do (it passed the GRH and oracle runs
/// on v4.35, kernel-perf). v4.37 eta-expands partially applied structure constructors, checks
/// proof irrelevance before `whnf_core`, leaves a proof major premise as it is and eta-expands one
/// only for a recursor eliminating into all universes: there the evaluation-based kernel rejected
/// `tests/elab/12520_1.lean`'s examples, which v4.37 accepts.
fn fast_kernel_rules_match(minor: usize) -> bool {
    minor < 37
}

/// The evaluation-based kernel decides (spec 036 FR3): the Lean version slean targets has its
/// rules; otherwise slean-kernel's reference port, which follows that version's
/// ([`slean_kernel::Checker::v4_37`]).
fn evaluation_kernel_decides() -> bool {
    fast_kernel_rules_match(slean_version::TARGET.minor())
}

/// The fast kernel's verdict on a declaration.
#[derive(Clone, Debug)]
pub enum Verdict {
    Accept,
    Reject(String),
    /// A resource limit or a value left out: no verdict.
    Decline(String),
    /// A declaration the bridge does not hand to the fast kernel.
    Unsupported(&'static str),
}

impl Verdict {
    fn label(&self) -> String {
        match self {
            Verdict::Accept => "accept".into(),
            Verdict::Reject(m) => format!("reject ({})", one_line(m)),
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

/// Whether a reference error is a verdict (a rejection) rather than a resource limit.
fn is_rejection(e: &KernelError) -> bool {
    !matches!(
        e,
        KernelError::DeterministicTimeout
            | KernelError::ExcessiveMemory
            | KernelError::DeepRecursion
            | KernelError::Interrupted
    )
}

/// A disagreement's line (and, with `SLEAN_LOG=fast-kernel-all`, every declaration's): to
/// `SLEAN_LOG`'s `fast-kernel` area, on standard error when it is off (a disagreement is never
/// silent).
fn log_line(line: &str) {
    match slean_config::log("fast-kernel") {
        Some(t) => t.write(&format!("{line}\n")),
        None => eprintln!("{line}"),
    }
}

/// Where `SLEAN_LOG=fast-kernel-all[=<file>]` sends a line for every declaration checked beside
/// the reference.
fn log_all() -> Option<&'static slean_config::LogTarget> {
    static A: OnceLock<Option<slean_config::LogTarget>> = OnceLock::new();
    A.get_or_init(|| slean_config::log("fast-kernel-all"))
        .as_ref()
}

/// spec 014 FR15: with `SLEAN_LOG=fast-kernel-all[=<file>]`, a line for each time the reference kernel
/// works with the fast kernel deciding: `slean-kernel reference: <what> <why>`, `what` a declaration
/// (the fast kernel rejected it, declined or does not check it) or an entry point only the reference
/// serves (`Kernel.whnf`, `mkCasesOn`, an unchecked addition), the census of what the fast kernel still
/// leaves to the reference (Step 2A).
pub(crate) fn census(line: impl FnOnce() -> (String, String)) {
    if let Some(t) = log_all() {
        let (what, why) = line();
        t.write(&format!("slean-kernel reference: {what} {why}\n"));
    }
}

/// The census line's reason for an unchecked addition: `unchecked (<kind>)`.
pub(crate) fn unchecked_label(d: &Obj) -> String {
    let kind = match decl_kind(d) {
        DeclKind::Axiom => "axiom",
        DeclKind::Definition => "definition",
        DeclKind::Theorem => "theorem",
        DeclKind::Opaque => "opaque",
        DeclKind::MutualDefinition => "mutual",
        DeclKind::Quot => "quot",
        DeclKind::Inductive => "inductive",
    };
    format!("unchecked ({kind})")
}

/// The name of a declaration's first constant, for messages.
pub(crate) fn decl_label(d: &Obj) -> String {
    let n = match decl_kind(d) {
        DeclKind::Quot => return "Quot".into(),
        DeclKind::MutualDefinition => match list_iter(d.field(0)).next() {
            Some(v) => crate::declaration::Val(v).get_name().clone(),
            None => return "(empty mutual block)".into(),
        },
        DeclKind::Inductive => match list_iter(ind_decl_types(d)).next() {
            Some(t) => ind_type_name(t).clone(),
            None => return "(empty inductive block)".into(),
        },
        _ => decl_val(d).get_name().clone(),
    };
    crate::name::name_to_string(&n)
}

/// [`check`], a panic of the fast kernel (a bug in it) logged and taken as no verdict, so that it
/// never takes the elaborator down.
fn check_caught(env: &Environment, d: &Obj, after: Option<&Environment>) -> Verdict {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        check_against(env, d, after)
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

/// `env.add(d, check)` with the fast kernel as the mode says: `speculated` is the addition a valid
/// speculative check stands in for (spec 013 FR9; with the fast kernel deciding, the speculation is
/// slean-kernel's), `reference` the reference kernel's checked addition.
pub(crate) fn add_checked(
    env: &Environment,
    d: &Obj,
    speculated: impl FnOnce() -> Option<Environment>,
    reference: impl FnOnce() -> R<Environment>,
) -> R<Environment> {
    match mode() {
        Mode::Off => speculated().map_or_else(reference, Ok),
        Mode::Shadow => {
            let t = Instant::now();
            let r = speculated().map_or_else(reference, Ok);
            let t_ref = t.elapsed();
            let t = Instant::now();
            let v = check_caught(env, d, r.as_ref().ok());
            let t_fast = t.elapsed();
            let ref_label = match &r {
                Ok(_) => "accept".to_string(),
                Err(e) if is_rejection(e) => "reject".to_string(),
                Err(_) => "resource".to_string(),
            };
            let disagree = matches!(
                (&r, &v),
                (Ok(_), Verdict::Reject(_)) | (Err(_), Verdict::Accept)
            ) && !matches!(&r, Err(e) if !is_rejection(e));
            // spec 014 FR31: slean's report of a rejection, held against the reference's exception.
            if let Err(e) = &r
                && is_rejection(e)
                && !matches!(v, Verdict::Accept)
            {
                compare_rejection(env, d, e);
            }
            if disagree {
                log_line(&format!(
                    "slean-kernel disagreement: {} reference={ref_label} fast={}",
                    decl_label(d),
                    v.label()
                ));
            } else if let Some(t) = log_all() {
                t.write(&format!(
                    "slean-kernel: {} reference={ref_label} fast={} ref_ms={:.3} fast_ms={:.3} decode_ms={:.3} setup_ms={:.3} check_ms={:.3} thaw_ms={:.3} dec_ms={:.3} freeze_ms={:.3} loaded={} values={} held={} store={} kept={}\n",
                    decl_label(d),
                    v.label(),
                    t_ref.as_secs_f64() * 1e3,
                    t_fast.as_secs_f64() * 1e3,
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
            }
            r
        }
        Mode::Nbe => {
            // Under `diagnostics`, slean-kernel's reference port checks the declaration, counting its
            // unfoldings as Lean's kernel counts them (spec 014 FR15); an inductive block and the
            // quotient package are the reference's.
            if env.get_diag().is_enabled() {
                let kind = decl_kind(d);
                let why = if matches!(kind, DeclKind::Inductive | DeclKind::Quot) {
                    "diagnostics".to_string()
                } else {
                    match port_check(env, d, kind, None, PortUse::Decide { unfolds: true }) {
                        Ok(Port::Accepts(counts)) => {
                            let mut diag = env.get_diag();
                            for (n, k) in &counts {
                                for _ in 0..*k {
                                    diag.record_unfold(n);
                                }
                            }
                            return env.add(d, false).map(|e| e.set_diag(&diag));
                        }
                        Ok(Port::Rejects(ex)) => return Err(ex),
                        Err(why) => match lean_rejection(env, d) {
                            Some(ex) => return Err(ex),
                            None => format!("diagnostics ({why})"),
                        },
                    }
                };
                census(|| (decl_label(d), why));
                return reference();
            }
            // A cancelled check stops as Lean's kernel stops one (spec 014 FR15).
            if crate::interrupt::cancel_requested() {
                return Err(Box::new(crate::exception::KernelError::Interrupted));
            }
            // slean-kernel's own speculative check, valid for this environment.
            if let Some(e) = speculated() {
                return Ok(e);
            }
            // A rejection is the reference's to decide: its exception and message when it rejects
            // the declaration too, its acceptance (the disagreement logged) when it does not.
            let rejected = |m: String, reference: &dyn Fn() -> R<Environment>| match reference() {
                Err(e) => Err(e),
                Ok(e) => {
                    log_line(&format!(
                        "slean-kernel disagreement: {} reference=accept fast={}",
                        decl_label(d),
                        Verdict::Reject(m).label()
                    ));
                    Ok(e)
                }
            };
            DEPTH_LIMIT.with(|c| c.set(crate::interrupt::rec_depth_budget()));
            let r = if matches!(decl_kind(d), DeclKind::Inductive | DeclKind::Quot) {
                match nbe_inductive_caught(env, d) {
                    IndOutcome::Added(e) => Ok(Ok(e)),
                    IndOutcome::Rejected(m) => Err(Some(m)),
                    IndOutcome::Stopped(ex) => Ok(Err(ex)),
                    IndOutcome::Unknown => {
                        census(|| (decl_label(d), "inductive (no answer)".into()));
                        Err(None)
                    }
                }
            } else if !evaluation_kernel_decides() {
                // spec 036 FR3: slean-kernel's reference port, with the target version's rules.
                DEPTH_LIMIT.with(|c| c.set(None));
                let usage = PortUse::Decide { unfolds: false };
                match port_check(env, d, decl_kind(d), None, usage) {
                    Ok(Port::Accepts(_)) => Ok(env.add(d, false)),
                    Ok(Port::Rejects(ex)) => Ok(Err(ex)),
                    Err(why) => match why.strip_prefix("decoding: reject (") {
                        // The declaration's own checks, made by decoding: its rejection.
                        Some(m) => Err(Some(m.trim_end_matches(')').to_string())),
                        None => {
                            census(|| (decl_label(d), format!("the port: {why}")));
                            Err(None)
                        }
                    },
                }
            } else {
                match check_caught(env, d, None) {
                    Verdict::Accept => Ok(env.add(d, false)),
                    Verdict::Reject(m) => Err(Some(m)),
                    // A mutual block whose own checks fail (the ones the fast kernel's order cannot make,
                    // [`mutual_unsupported`]): Lean's kernel rejects it.
                    Verdict::Unsupported(why) if MUTUAL_REJECTED.contains(&why) => {
                        Err(Some(why.to_string()))
                    }
                    // Near Lean's kernel's recursion limit: slean-kernel's reference port, which counts
                    // its recursion depth (and heartbeats) as Lean's kernel does (spec 014 FR31).
                    Verdict::Unsupported(TOO_DEEP) => {
                        // The port's loads need no margin under the limit either.
                        DEPTH_LIMIT.with(|c| c.set(None));
                        let usage = PortUse::Decide { unfolds: false };
                        match port_check(env, d, decl_kind(d), None, usage) {
                            Ok(Port::Accepts(_)) => Ok(env.add(d, false)),
                            Ok(Port::Rejects(ex)) => Ok(Err(ex)),
                            Err(why) => {
                                census(|| (decl_label(d), format!("{TOO_DEEP}: {why}")));
                                Err(None)
                            }
                        }
                    }
                    v => {
                        census(|| (decl_label(d), v.label()));
                        Err(None)
                    }
                }
            };
            DEPTH_LIMIT.with(|c| c.set(None));
            let reference = std::cell::RefCell::new(Some(reference));
            let run = || match reference.borrow_mut().take() {
                Some(f) => f(),
                None => Err(crate::exception::exception(
                    "the reference kernel ran twice",
                )),
            };
            match r {
                Ok(r) => r,
                // spec 014 FR31: Lean's exception, as the reference raises it.
                Err(Some(m)) => match lean_rejection(env, d) {
                    Some(ex) => Err(ex),
                    None => {
                        census(|| (decl_label(d), Verdict::Reject(m.clone()).label()));
                        rejected(m, &run)
                    }
                },
                Err(None) => run(),
            }
        }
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
fn nat_u32(o: &Obj) -> Option<u32> {
    let k = Nat::view(o);
    if k.is_small() {
        u32::try_from(k.get_small_value()).ok()
    } else {
        None
    }
}

/// The metadata objects of the store's and the loaded constants' terms (spec 014 FR15, FR29,
/// FR31): each object (by address) gets a slot, and its terms a marker map `[(anonymous, slot)]`
/// the kernel reads through like any other, which [`Enc`] gives back as the object. A check's own
/// terms, decoded for a term they give back, have markers of their own ([`LOCAL_KV`]).
#[derive(Default)]
struct KvTable {
    objs: Vec<SharedObj>,
    slots: FxHashMap<usize, u64>,
}

impl KvTable {
    /// The slot of the metadata object `kv`, kept alive (and marked multi-threaded: the store is
    /// shared by the threads that check).
    fn slot(&mut self, kv: &Obj) -> u64 {
        let objs = &mut self.objs;
        *self.slots.entry(kv.addr()).or_insert_with(|| {
            objs.push(lean_obj::Shared::new(kv.clone()));
            (objs.len() - 1) as u64
        })
    }
}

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
}

impl Memo {
    /// Keeps `o` alive while the tables key it by address; a persistent object (an imported
    /// module's, reference count 0) is never freed and needs no reference.
    fn retain(&mut self, o: &Obj) {
        if o.rc() != 0 {
            self.keep.push(lean_obj::Shared::new(o.clone()));
        }
    }
}

struct Dec<'s, B: TermsMut> {
    b: &'s mut B,
    m: Memo,
    /// Decode theorems' values too (otherwise left out).
    theorems: bool,
    /// The deepest expression decoded (its nesting).
    max_depth: usize,
    /// Decoding the declaration's own terms: their memo entries are dropped after it, so the
    /// objects need not be kept.
    scratch: bool,
    /// Definitions' values too: a constant loaded or kept for later checks leaves them out, for
    /// the kernel to ask when it unfolds one ([`Loader`], slean-kernel's `EnvLoader::value`).
    values: bool,
    /// Why the decoded terms are not the fast kernel's to check, if they are not (spec 014
    /// FR15): something the store's terms cannot hold as Lean's objects do, which the reference
    /// reads as it is, so the check is the reference's. A natural number literal holding a
    /// negative number (an `Int` cast to `Nat` by `unsafeCast`: lake's
    /// tests/challenge-olean-issue), which the reference computes with as the runtime does; a
    /// name's number past 2^64, a variable's or projection's index or a count past 2^32, which
    /// would be read as another (two names, or two indices, made one).
    unsupported: Option<&'static str>,
    /// Constants named by the decoded terms and not yet looked up.
    pending: Vec<Obj>,
    /// Constants already queued or looked up.
    queued: FxHashSet<NameId>,
    /// The objects the decoded terms came from, by term: a query (`Kernel.whnf` and its kin) gives
    /// them back for the terms it returns ([`kernel_query`]).
    by_id: Option<FxHashMap<ExprId, Obj>>,
    /// Decoding a query's terms ([`kernel_query`]): a free variable is one of its context's (in
    /// `m.fvars`, the checker's own variables).
    query: bool,
    /// The free variables of a query's terms its context does not declare, by the checker's id
    /// ([`OUTSIDE_FVARS`] on).
    outside: Vec<(u32, Obj)>,
    /// Metadata kept as Lean's objects, for terms the fast kernel gives back ([`Enc`]): each
    /// metadata object (by address) as a marker the kernel reads through, `[(anonymous, n)]` for the
    /// n-th; otherwise every metadata node holds one empty map, as its contents never matter to
    /// the kernel.
    mdatas: Option<(Vec<Obj>, FxHashMap<usize, u64>)>,
    /// The store's and the loaded constants' metadata objects ([`KvTable`]): their terms' metadata
    /// gets markers there, for the terms the fast kernel gives back.
    kvt: Option<&'s std::cell::RefCell<KvTable>>,
    /// [`ANONYMOUS_STAND_IN`]'s id, once asked for ([`Dec::stand_in`]).
    stand_in: Option<NameId>,
}

impl<'s, B: TermsMut> Dec<'s, B> {
    fn new(b: &'s mut B, m: Memo, theorems: bool) -> Self {
        Dec {
            b,
            m,
            theorems,
            max_depth: 0,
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
            stand_in: None,
        }
    }

    /// A variable's or projection's index, or a block's parameter count (a natural number
    /// object): past 2^32, not one the store's terms hold ([`Dec::unsupported`]).
    fn index(&mut self, o: &Obj) -> u32 {
        nat_u32(o).unwrap_or_else(|| {
            self.unsupported.get_or_insert(BIG_INDEX);
            0
        })
    }

    /// A projection's index; from 2^32 - 1 on, [`BIG_PROJ`], which no structure reaches (Lean
    /// v4.36's kernel takes 32-bit indices and refuses the others as invalid projections, as it
    /// refuses one past a structure's fields; [`Enc`] gives such a projection back only as the
    /// term it was decoded from).
    fn proj_index(&mut self, o: &Obj) -> u32 {
        nat_u32(o).filter(|&i| i < BIG_PROJ).unwrap_or(BIG_PROJ)
    }

    /// A count of a constant's record (parameters, indices, fields, ...): past 2^32, not one
    /// the store's records hold ([`Dec::unsupported`]).
    fn count(&mut self, v: usize) -> u32 {
        u32::try_from(v).unwrap_or_else(|_| {
            self.unsupported.get_or_insert(BIG_INDEX);
            0
        })
    }

    fn name(&mut self, n: &Obj) -> NameId {
        if name_is_anonymous(n) {
            return NameId::ANONYMOUS;
        }
        if let Some(&id) = self.m.names.get(&n.addr()) {
            return id;
        }
        // The chain of prefixes, outermost last.
        let mut chain: Vec<&Obj> = vec![n];
        let mut p = name_prefix(n);
        while !name_is_anonymous(p) && !self.m.names.contains_key(&p.addr()) {
            chain.push(p);
            p = name_prefix(p);
        }
        let mut id = if name_is_anonymous(p) {
            NameId::ANONYMOUS
        } else {
            self.m.names[&p.addr()]
        };
        for c in chain.into_iter().rev() {
            id = if name_is_string(c) {
                let s = string_to_str(name_string(c));
                let sid = self.b.intern_str(s);
                self.b.intern_name(NameView::Str(id, sid))
            } else {
                let k = Nat::view(name_numeral(c));
                let v = if k.is_small() {
                    k.get_small_value() as u64
                } else {
                    // A numeral past a machine word in a name: past 2^64 it is not one the
                    // store's names hold (two such would be one).
                    k.to_string().parse::<u64>().unwrap_or_else(|_| {
                        self.unsupported.get_or_insert(BIG_NAME_NUMBER);
                        u64::MAX
                    })
                };
                self.b.intern_name(NameView::Num(id, v))
            };
            self.m.names.insert(c.addr(), id);
            self.m.retain(c);
        }
        id
    }

    /// The id of the constant name `n`: the anonymous name's is [`ANONYMOUS_STAND_IN`]'s (spec 014
    /// FR20).
    fn const_name(&mut self, n: &Obj) -> NameId {
        if name_is_anonymous(n) {
            return self.stand_in();
        }
        let id = self.name(n);
        if id == self.stand_in() {
            self.unsupported.get_or_insert(STAND_IN_NAME);
        }
        id
    }

    fn const_names(&mut self, l: &Obj) -> Vec<NameId> {
        list_iter(l).map(|n| self.const_name(n)).collect()
    }

    /// [`ANONYMOUS_STAND_IN`]'s id.
    fn stand_in(&mut self) -> NameId {
        if let Some(id) = self.stand_in {
            return id;
        }
        let id = self.b.mk_name_str(NameId::ANONYMOUS, ANONYMOUS_STAND_IN);
        self.stand_in = Some(id);
        id
    }

    fn names(&mut self, l: &Obj) -> Vec<NameId> {
        list_iter(l).map(|n| self.name(n)).collect()
    }

    fn level(&mut self, l: &Obj) -> LevelId {
        if let Some(&id) = self.m.levels.get(&l.addr()) {
            return id;
        }
        let v = match level_kind(l) {
            LevelKind::Zero => LevelView::Zero,
            LevelKind::Succ => LevelView::Succ(self.level(succ_of(l))),
            LevelKind::Max => {
                let (a, b) = (self.level(level_lhs(l)), self.level(level_rhs(l)));
                LevelView::Max(a, b)
            }
            LevelKind::IMax => {
                let (a, b) = (self.level(level_lhs(l)), self.level(level_rhs(l)));
                LevelView::IMax(a, b)
            }
            LevelKind::Param => LevelView::Param(self.name(param_id(l))),
            LevelKind::MVar => LevelView::MVar(self.name(crate::level::level_id(l))),
        };
        let id = self.b.intern_level(v);
        self.m.levels.insert(l.addr(), id);
        self.m.retain(l);
        id
    }

    /// Children first, with an explicit stack; a node's children's ids are the last ones on the
    /// `done` stack when it is built. A node with one reference (Lean's `is_likely_unshared`) has
    /// one parent, so a walk reaches it once: it is neither looked up nor entered in the memo.
    fn expr(&mut self, root: &Obj) -> ExprId {
        if let Some(&id) = self.m.exprs.get(&root.addr()) {
            return id;
        }
        let mut stack: Vec<(&Obj, bool)> = vec![(root, false)];
        let mut done: Vec<ExprId> = Vec::new();
        while let Some((e, expanded)) = stack.pop() {
            if !expanded {
                self.max_depth = self.max_depth.max(stack.len() + 1);
                if !e.is_likely_unshared()
                    && let Some(&id) = self.m.exprs.get(&e.addr())
                {
                    done.push(id);
                    continue;
                }
                stack.push((e, true));
                let kids: [Option<&Obj>; 3] = match expr_kind(e) {
                    ExprKind::App => [Some(app_fn(e)), Some(app_arg(e)), None],
                    ExprKind::Lambda | ExprKind::Pi => {
                        [Some(binding_domain(e)), Some(binding_body(e)), None]
                    }
                    ExprKind::Let => [Some(let_type(e)), Some(let_value(e)), Some(let_body(e))],
                    ExprKind::MData => [Some(mdata_expr(e)), None, None],
                    ExprKind::Proj => [Some(proj_expr(e)), None, None],
                    _ => [None, None, None],
                };
                for k in kids.into_iter().flatten().rev() {
                    stack.push((k, false));
                }
                continue;
            }
            let kind = expr_kind(e);
            let n = match kind {
                ExprKind::App | ExprKind::Lambda | ExprKind::Pi => 2,
                ExprKind::Let => 3,
                ExprKind::MData | ExprKind::Proj => 1,
                _ => 0,
            };
            let base = done.len() - n;
            let mut k = [ExprId::NONE; 3];
            k[..n].copy_from_slice(&done[base..]);
            done.truncate(base);
            let v = match kind {
                ExprKind::BVar => ExprView::BVar(self.index(bvar_idx(e))),
                ExprKind::FVar => {
                    let n = self.name(fvar_name(e));
                    if self.query && !self.m.fvars.contains_key(&n) {
                        // A variable the query's context does not declare: one the checker knows
                        // nothing of, as Lean's kernel takes it (reduced around, reported when its
                        // type is needed).
                        let id = OUTSIDE_FVARS + self.m.fvars.len() as u32;
                        self.outside.push((id, e.clone()));
                        self.m.fvars.insert(n, id);
                    }
                    let next = self.m.fvars.len() as u32;
                    ExprView::FVar(FVarId(*self.m.fvars.entry(n).or_insert(next)))
                }
                ExprKind::MVar => {
                    if self.query {
                        self.unsupported.get_or_insert(QUERY_MVAR);
                    }
                    ExprView::MVar(self.name(mvar_name(e)))
                }
                ExprKind::Sort => ExprView::Sort(self.level(sort_level(e))),
                ExprKind::Const => {
                    let n = self.const_name(const_name(e));
                    if self.queued.insert(n) {
                        self.pending.push(const_name(e).clone());
                    }
                    let ls: Vec<LevelId> =
                        list_iter(const_levels(e)).map(|l| self.level(l)).collect();
                    ExprView::Const(n, self.b.intern_levels(&ls))
                }
                ExprKind::App => ExprView::App(k[0], k[1]),
                ExprKind::Lambda | ExprKind::Pi => {
                    let n = self.name(binding_name(e));
                    let bi = match binding_info(e) {
                        BinderInfo::Default => TBinderInfo::Default,
                        BinderInfo::Implicit => TBinderInfo::Implicit,
                        BinderInfo::StrictImplicit => TBinderInfo::StrictImplicit,
                        BinderInfo::InstImplicit => TBinderInfo::InstImplicit,
                    };
                    if kind == ExprKind::Lambda {
                        ExprView::Lam(n, k[0], k[1], bi)
                    } else {
                        ExprView::Pi(n, k[0], k[1], bi)
                    }
                }
                ExprKind::Let => {
                    let n = self.name(let_name(e));
                    ExprView::Let(n, k[0], k[1], k[2], let_nondep(e))
                }
                ExprKind::Lit => {
                    let l = lit_value(e);
                    if literal_is_nat(l) {
                        let k = Nat::view(lit_value_nat(l));
                        match k.limbs() {
                            None => ExprView::NatSmall(k.get_small_value() as u64),
                            Some(_) if k.is_negative() => {
                                self.unsupported.get_or_insert(NEGATIVE_LITERAL);
                                ExprView::NatSmall(0)
                            }
                            // Below 2^64 (a big number object from 2^63 on): the store's
                            // literals below 2^64 are small ones, as the kernel's arithmetic
                            // makes them, so that equal literals are one term.
                            Some(&[v]) => ExprView::NatSmall(v),
                            Some(limbs) => {
                                ExprView::NatBig(self.b.intern_big_nat(big_of_limbs(limbs)))
                            }
                        }
                    } else {
                        ExprView::Str(self.b.intern_str(string_to_str(lit_value_string(l))))
                    }
                }
                ExprKind::MData => {
                    if let Some((objs, slots)) = &mut self.mdatas {
                        let kv = mdata_data(e);
                        let slot = *slots.entry(kv.addr()).or_insert_with(|| {
                            objs.push(kv.clone());
                            (objs.len() - 1) as u64
                        });
                        let m = self.b.intern_mdata(kv_marker(LOCAL_KV | slot));
                        ExprView::MData(m, k[0])
                    } else if let Some(t) = self.kvt {
                        let slot = t.borrow_mut().slot(mdata_data(e));
                        let m = self.b.intern_mdata(kv_marker(slot));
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
                ExprKind::Proj => {
                    let s = self.const_name(proj_sname(e));
                    if self.queued.insert(s) {
                        self.pending.push(proj_sname(e).clone());
                    }
                    ExprView::Proj(s, self.proj_index(proj_idx(e)), k[0])
                }
            };
            let id = self.b.intern_expr(v);
            if !e.is_likely_unshared() {
                self.m.exprs.insert(e.addr(), id);
                if !self.scratch {
                    self.m.retain(e);
                }
            }
            if let Some(t) = &mut self.by_id {
                t.entry(id).or_insert_with(|| e.clone());
            }
            done.push(id);
        }
        done.pop().expect("the root's id")
    }

    fn queue_name(&mut self, n: &Obj) {
        let id = self.const_name(n);
        if self.queued.insert(id) {
            self.pending.push(n.clone());
        }
    }

    fn cval(&mut self, v: crate::declaration::Val<'_>) -> td::ConstantVal {
        td::ConstantVal {
            name: self.const_name(v.get_name()),
            level_params: self.names(v.get_lparams()),
            ty: self.expr(v.get_type()),
        }
    }

    fn safety(s: LSafety) -> td::DefinitionSafety {
        match s {
            LSafety::Unsafe => td::DefinitionSafety::Unsafe,
            LSafety::Safe => td::DefinitionSafety::Safe,
            LSafety::Partial => td::DefinitionSafety::Partial,
        }
    }

    fn hints(h: &Obj) -> td::ReducibilityHints {
        match hints_kind(h) {
            HintsKind::Opaque => td::ReducibilityHints::Opaque,
            HintsKind::Abbreviation => td::ReducibilityHints::Abbrev,
            HintsKind::Regular => td::ReducibilityHints::Regular(hints_height(h)),
        }
    }

    /// A definition value (`DefinitionVal`).
    fn defn(&mut self, o: &Obj, with_value: bool) -> td::DefinitionVal {
        let v = crate::declaration::Val(o);
        td::DefinitionVal {
            cval: self.cval(v),
            value: if with_value && self.values {
                self.expr(v.get_value())
            } else {
                ExprId::NONE
            },
            hints: Self::hints(v.get_hints()),
            safety: Self::safety(v.get_safety()),
            all: self.const_names(o.field(3)),
        }
    }

    /// A constant of the environment (its value left out for a theorem or opaque constant;
    /// the constants its inductive block holds queued).
    fn constant(&mut self, ci: &LConstantInfo) -> ConstantInfo {
        let o = ci.0.field(0);
        let v = crate::declaration::Val(o);
        match ci.kind() {
            ConstantInfoKind::Axiom => ConstantInfo::Axiom(td::AxiomVal {
                cval: self.cval(v),
                is_unsafe: v.axiom_is_unsafe(),
            }),
            ConstantInfoKind::Definition => ConstantInfo::Defn(self.defn(o, true)),
            ConstantInfoKind::Theorem => ConstantInfo::Thm(td::TheoremVal {
                cval: self.cval(v),
                value: if self.theorems && self.values {
                    self.expr(v.get_value())
                } else {
                    ExprId::NONE
                },
                all: self.const_names(o.field(2)),
            }),
            ConstantInfoKind::Opaque => ConstantInfo::Opaque(td::OpaqueVal {
                cval: self.cval(v),
                value: ExprId::NONE,
                is_unsafe: v.opaque_is_unsafe(),
                all: self.const_names(o.field(2)),
            }),
            ConstantInfoKind::Quot => {
                let cval = self.cval(v);
                let s = crate::name::name_to_string(v.get_name());
                let kind = match s.as_str() {
                    "Quot.mk" => td::QuotKind::Ctor,
                    "Quot.lift" => td::QuotKind::Lift,
                    "Quot.ind" => td::QuotKind::Ind,
                    _ => td::QuotKind::Type,
                };
                ConstantInfo::Quot(td::QuotVal { cval, kind })
            }
            ConstantInfoKind::Inductive => {
                for n in list_iter(v.ind_all()) {
                    self.queue_name(n);
                }
                for n in list_iter(v.ind_cnstrs()) {
                    self.queue_name(n);
                }
                ConstantInfo::Induct(td::InductiveVal {
                    cval: self.cval(v),
                    num_params: self.count(v.ind_nparams()),
                    num_indices: self.count(v.ind_nindices()),
                    all: self.const_names(v.ind_all()),
                    ctors: self.const_names(v.ind_cnstrs()),
                    num_nested: self.count(v.ind_nnested()),
                    is_rec: v.inductive_is_rec(),
                    is_unsafe: v.inductive_is_unsafe(),
                    is_reflexive: v.inductive_is_reflexive(),
                })
            }
            ConstantInfoKind::Constructor => {
                self.queue_name(v.ctor_induct());
                ConstantInfo::Ctor(td::ConstructorVal {
                    cval: self.cval(v),
                    induct: self.const_name(v.ctor_induct()),
                    cidx: self.count(v.ctor_cidx()),
                    num_params: self.count(v.ctor_nparams()),
                    num_fields: self.count(v.ctor_nfields()),
                    is_unsafe: v.constructor_is_unsafe(),
                })
            }
            ConstantInfoKind::Recursor => {
                for n in list_iter(v.rec_all()) {
                    self.queue_name(n);
                }
                let rules = list_iter(v.rec_rules())
                    .map(|r| {
                        self.queue_name(rule_cnstr(r));
                        td::RecursorRule {
                            ctor: self.const_name(rule_cnstr(r)),
                            nfields: self.count(rule_nfields(r)),
                            rhs: self.expr(rule_rhs(r)),
                        }
                    })
                    .collect();
                ConstantInfo::Rec(td::RecursorVal {
                    cval: self.cval(v),
                    all: self.const_names(v.rec_all()),
                    num_params: self.count(v.rec_nparams()),
                    num_indices: self.count(v.rec_nindices()),
                    num_motives: self.count(v.rec_nmotives()),
                    num_minors: self.count(v.rec_nminors()),
                    rules,
                    k: v.rec_is_k(),
                    is_unsafe: v.recursor_is_unsafe(),
                })
            }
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
    fn bring(&mut self, env: &Environment, known: &mut Known, skip: &FxHashSet<NameId>, n: &Obj) {
        let id = self.const_name(n);
        if skip.contains(&id) {
            return;
        }
        match env.find(n) {
            Some(ci) => {
                if known.objs.get(&id).is_some_and(|o| o.get().ptr_eq(&ci.0)) {
                    return;
                }
                let c = self.constant(&ci);
                if known.env.get(id).is_some() {
                    known.env.replace(c);
                } else {
                    known.env.add(c, 0);
                }
                if ci.0.rc() != 0 {
                    known.locals.push(id);
                }
                known.objs.insert(id, lean_obj::Shared::new(ci.0.clone()));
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
    objs: &'e FxHashMap<NameId, SharedObj>,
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
    kvt: &'e std::cell::RefCell<KvTable>,
    /// Where a constant the kernel environment lacks is looked up next (a Meta context's
    /// environment, whose constants the kernel has not received yet: [`with_meta_checker`]).
    fallback: Option<&'e dyn Fn(&Obj) -> Option<Obj>>,
}

impl Loader<'_> {
    /// `n`'s constant: the kernel environment's, else the fallback's.
    fn find(&self, n: &Obj) -> Option<crate::declaration::ConstantInfo> {
        self.env.find(n).or_else(|| {
            self.fallback
                .and_then(|f| f(n))
                .map(crate::declaration::ConstantInfo)
        })
    }
}

impl<'e> Loader<'e> {
    fn new(
        env: &'e Environment,
        theorems: bool,
        skip: &'e FxHashSet<NameId>,
        held: &'e FxHashMap<NameId, (SharedObj, ConstantInfo)>,
        serials: &'e FxHashMap<NameId, u64>,
        objs: &'e FxHashMap<NameId, SharedObj>,
        names: &'e std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
        kvt: &'e std::cell::RefCell<KvTable>,
    ) -> Loader<'e> {
        Loader {
            kvt,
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
        }
    }
}

/// Lean's name for `n`, made from its components in `t`: the store's names (whose ids stay what
/// they are for the life of the store) kept in `cache`, the overlay's made again each
/// time (the checker may start a new session between two loads, which drops its overlay's ids).
fn lean_name<T: Terms>(
    n: NameId,
    t: &T,
    cache: &std::cell::RefCell<FxHashMap<NameId, SharedObj>>,
) -> Obj {
    let held = n.0 & slean_term::LOCAL_BIT == 0;
    if held && let Some(o) = cache.borrow().get(&n) {
        return o.get().clone();
    }
    let o = match t.name(n).view() {
        NameView::Anonymous => Obj::nil(),
        // The fast kernel's name for the anonymous constant (spec 014 FR20).
        NameView::Str(NameId::ANONYMOUS, s) if t.str(s) == ANONYMOUS_STAND_IN => Obj::nil(),
        NameView::Str(p, s) => crate::name::name_mk_str(&lean_name(p, t, cache), t.str(s)),
        NameView::Num(p, k) => {
            crate::name::name_mk_num_obj(&lean_name(p, t, cache), &Nat::from_u64(k))
        }
    };
    if held {
        cache
            .borrow_mut()
            .insert(n, lean_obj::Shared::new(o.clone()));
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
        let Some(ci) = self.find(&n) else {
            return Ok(None);
        };
        // One of this file's constants decoded by an earlier check, from the object the
        // environment holds now (another branch's constant of the same name is another object).
        let local_const = ci.0.rc() != 0;
        if local_const
            && let Some((o, c)) = self.held.get(&name)
            && o.get().ptr_eq(&ci.0)
        {
            if let Some(&s) = self.serials.get(&name) {
                self.vouched.borrow_mut().insert(name, s);
            }
            return Ok(Some(c.clone()));
        }
        // A memo of this load's own: the overlay's ids may not outlive the session.
        let mut dec = Dec::new(local, Memo::default(), self.theorems);
        dec.scratch = true;
        dec.values = false;
        dec.kvt = Some(self.kvt);
        let c = dec.constant(&ci);
        if let Some(limit) = DEPTH_LIMIT.with(|c| c.get())
            && dec.max_depth > limit / 2
        {
            return Err("a term nested near the reference's depth limit".into());
        }
        if let Some(why) = dec.unsupported {
            return Err(why.into());
        }
        if local_const {
            self.fresh.borrow_mut().push((n, ci.0.clone()));
        } else {
            // An imported constant is the same for the life of the process.
            self.vouched.borrow_mut().insert(name, 0);
            self.imported.borrow_mut().push(n);
        }
        Ok(Some(c))
    }

    /// spec 014 FR23: 0 for an imported constant (fixed for the process); for one of this file's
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
            .filter(|o| o.get().rc() == 0)
            .map(|_| 0)
    }

    /// The value of the definition, theorem or opaque constant `name` the kernel unfolds, which
    /// its record left out (`Dec::values`): decoded from Lean's environment into the overlay.
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String> {
        let n = lean_name(name, &*local, self.names);
        let Some(ci) = self.find(&n) else {
            return Err("a value of a constant the environment no longer has".into());
        };
        if !matches!(
            ci.kind(),
            ConstantInfoKind::Definition | ConstantInfoKind::Theorem | ConstantInfoKind::Opaque
        ) {
            return Err("a value of a constant without one".into());
        }
        let mut dec = Dec::new(local, Memo::default(), self.theorems);
        dec.scratch = true;
        dec.kvt = Some(self.kvt);
        let e = dec.expr(crate::declaration::Val(ci.0.field(0)).get_value());
        if let Some(limit) = DEPTH_LIMIT.with(|c| c.get())
            && dec.max_depth > limit / 2
        {
            return Err("a term nested near the reference's depth limit".into());
        }
        if let Some(why) = dec.unsupported {
            return Err(why.into());
        }
        self.values.set(self.values.get() + 1);
        self.asked.borrow_mut().push((n, ci.0.clone()));
        Ok(e)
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

/// The constants decoded so far, in a slean-term store that grows from one declaration to the
/// next (the imports a file's declarations name are decoded once), with the slean-kernel
/// environment over them: every constant at order 0, the declaration checked after them.
struct Known {
    /// Frozen between checks; thawed to decode more.
    store: Option<Frozen>,
    /// Theorems are decoded with their values.
    theorems: bool,
    memo: Memo,
    env: slean_kernel::Env,
    /// The object each constant was decoded from (kept alive), by name.
    objs: FxHashMap<NameId, SharedObj>,
    /// The last worker's large allocations, for the next ([`slean_kernel::nbe::Buffers`]).
    buffers: Option<slean_kernel::nbe::Buffers>,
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
    /// A serial for each of them, new each time one is held (spec 014 FR23: a constant's value
    /// the fast kernel kept stays good while the constant keeps its serial), and the last given.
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
    kvt: std::cell::RefCell<KvTable>,
}

/// [`slean_env::free_regions::REGIONS_FREED`] now.
fn regions_epoch() -> u64 {
    slean_env::free_regions::REGIONS_FREED.load(std::sync::atomic::Ordering::SeqCst)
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
            std::mem::forget(self.kvt.take());
        }
    }
}

thread_local! {
    /// Decoding leaves a declaration's own checks to the port ([`decode_with`], for
    /// [`lean_rejection`]).
    static LAX_DECODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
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
    /// With the fast kernel deciding, the recursion depth the reference allows the current check: a
    /// declaration nested deeper goes to the reference, which reports `deepRecursion`.
    static DEPTH_LIMIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// Why the current check's own terms are not the fast kernel's to check, if they are not
    /// ([`Dec::unsupported`]).
    static UNSUPPORTED: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

/// spec 014 FR15: the stores of the constants decoded so far, shared by the threads that check: a
/// check takes one (a new one when every store is in use) and gives it back after, so that there are
/// as many as checks have run at once, not one per thread that ever checked (up to 8 elaboration
/// and 8 speculation threads, each with its own copy of what the file's checks load). The Lean
/// objects a store holds are multi-threaded or persistent ([`SharedObj`]).
static KNOWNS: Mutex<Vec<Known>> = Mutex::new(Vec::new());

/// Runs `f` with a store from [`KNOWNS`] (a new one when none is free), given back after it,
/// unless it grew past [`Known::too_big`].
fn with_known<T>(f: impl FnOnce(&mut Known) -> T) -> T {
    let free = KNOWNS.lock().unwrap_or_else(|e| e.into_inner()).pop();
    let mut known = free.unwrap_or_else(|| Known::new(false));
    let r = f(&mut known);
    if known.too_big() {
        if let Some(t) = log_all() {
            t.write(&format!(
                "slean-kernel: a store dropped: exprs={} kept={}\n",
                known.store.as_ref().map_or(0, |s| s.expr_capacity()),
                known.memo.keep.len()
            ));
        }
    } else {
        KNOWNS.lock().unwrap_or_else(|e| e.into_inner()).push(known);
    }
    r
}

/// The most expressions a pooled store holds, and the most objects of this file its memo keeps
/// alive, before it is dropped for a new one: a long-lived process (the language server's file
/// workers, the REPL) elaborates version after version of its files, whose constants the checks
/// load and keep, and would otherwise keep every version's to the end. A batch elaboration's
/// stores stay far below (lean-bench generated-data-heavy: 0.57 M expressions over all its
/// stores; Mathlib's `RingTheory.LaurentSeries`: 0.12 M).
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
        Known {
            store: Some(Store::new().freeze()),
            theorems,
            memo: Memo::default(),
            kvt: Default::default(),
            env: slean_kernel::Env::new(),
            objs: FxHashMap::default(),
            buffers: None,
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

/// The fast kernel's verdict on adding `d` to `env`.
pub fn check(env: &Environment, d: &Obj) -> Verdict {
    check_against(env, d, None)
}

/// [`check`], with `after`, the environment the reference kernel made from `d`: an inductive
/// declaration's constants slean-kernel generates must be the reference's, exactly (binder names
/// and infos included); a difference is logged as `slean-kernel inductive mismatch`.
pub fn check_against(env: &Environment, d: &Obj, after: Option<&Environment>) -> Verdict {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot && env.is_quot_initialized() {
        return Verdict::Accept;
    }
    let v = with_known(|known| check_with(known, env, d, kind, after));
    match v {
        // A check without the values of theorems can miss an unfolding Lean's kernel does: a
        // rejection is checked again with every value (once, from scratch; rejections are rare).
        Verdict::Reject(_) => check_with(&mut Known::new(true), env, d, kind, after),
        v => v,
    }
}

fn check_with(
    known: &mut Known,
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    after: Option<&Environment>,
) -> Verdict {
    let t0 = Instant::now();
    let (decoded, expected) = prepare(known, env, d, kind, after);
    let t_decode = t0.elapsed();
    let setup = std::cell::Cell::new(std::time::Duration::ZERO);
    let skip = match decoded {
        Ok(x) => x,
        Err(v) => return v,
    };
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
    ));
    let buffers = known.buffers.take().unwrap_or_else(|| {
        // spec 014 FR23: a closed constant's value one check computed, for the checks after it.
        let mut b = slean_kernel::nbe::Buffers::small();
        b.keep_closed_values();
        b
    });
    let quot = kind == DeclKind::Quot;
    // The deepest of the declaration's own terms, as the checker decodes them.
    let depth = std::cell::Cell::new(0usize);
    UNSUPPORTED.with(|c| c.set(None));
    // On this thread: Lean's threads have 1 GB stacks, and a thread per declaration cost more than
    // most checks (its start, its runtime heap, its scheduling on a loaded machine). A check that
    // needs more stack than is left declines.
    let room = crate::interrupt::stack_available().saturating_sub(slean_kernel::tc::STACK_MARGIN);
    let run = || -> (slean_kernel::R<()>, Option<slean_kernel::nbe::Buffers>, Option<String>) {
                    if room < slean_kernel::tc::STACK_MARGIN {
                        return (
                            slean_kernel::tc::decline("no stack room for the check"),
                            Some(buffers),
                            None,
                        );
                    }
                    if kind == DeclKind::Inductive || quot {
                        let mut tc = slean_kernel::Checker::with_loader(frozen, env_ref, &loading);
                        tc.set_stack_room(room);
                        lean_limits(&mut tc);
                        let r = if quot {
                            tc.add_quot()
                        } else {
                            tc.add_inductive_decoded(|local| {
                                decode_own_into(d, kind, theorems, local, &depth)
                                    .1
                                    .expect("an inductive block")
                            })
                        };
                        // Past the limit, the reference stops at once (the count is past it).
                        let _ = lean_limits_back(&tc);
                        // A block with a type of the anonymous name: its generated constants are
                        // named after the fast kernel's name for it (FR20), the reference's after
                        // the anonymous name, the same once given back; not compared.
                        let anonymous = !quot
                            && list_iter(ind_decl_types(d))
                                .any(|t| name_is_anonymous(ind_type_name(t)));
                        let mismatch = match (&r, &expected) {
                            (Ok(generated), Some(expected)) if !anonymous => generated_mismatch(
                                &tc.st,
                                generated,
                                expected,
                            ),
                            _ => None,
                        };
                        return (r.map(|_| ()), Some(buffers), mismatch);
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
                    let r = w.check_decoded(|local| {
                        let (own, _) = decode_own_into(d, kind, theorems, local, &depth);
                        let mut decls = vec![own[0].clone()];
                        decls.extend(own);
                        decls
                    });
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
    known.keep_loaded(imported, fresh, asked);
    let r = match r {
        Ok((r, buffers, mismatch)) => {
            // What one large check grew the buffers to is not kept for every check after it.
            known.buffers = buffers.map(|mut b| {
                b.trim();
                b
            });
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
    // A term nested near the reference's recursion limit: the check is the reference's, which
    // reports `deepRecursion` where the fast kernel would not.
    if too_deep_for_the_reference(depth.get()) {
        return Verdict::Unsupported(TOO_DEEP);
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
    d: &Obj,
    kind: DeclKind,
    store: &Store,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let mut b = store.builder();
    let kvt = std::cell::RefCell::new(known.kvt.take());
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    dec.values = false;
    dec.kvt = Some(&kvt);
    let r = decode_with(env, d, kind, &mut dec, known);
    known.memo = std::mem::take(&mut dec.m);
    drop(dec);
    known.kvt = kvt;
    // The builder reserved blocks of ids (up to 1,024 expressions): what this check did not use
    // goes back, so that the frozen store keeps no zeroed slots for it.
    b.give_back();
    r
}

/// The names of the constants `d` declares: an inductive block's types, their recursors and
/// constructors; the quotient package's four.
fn own_names(d: &Obj, kind: DeclKind) -> Vec<Obj> {
    match kind {
        DeclKind::Axiom | DeclKind::Definition | DeclKind::Theorem | DeclKind::Opaque => {
            vec![decl_val(d).get_name().clone()]
        }
        DeclKind::MutualDefinition => list_iter(d.field(0))
            .map(|o| crate::declaration::Val(o).get_name().clone())
            .collect(),
        DeclKind::Inductive => {
            let mut names = Vec::new();
            for t in list_iter(ind_decl_types(d)) {
                names.push(ind_type_name(t).clone());
                names.push(crate::name::name_mk_str(ind_type_name(t), "rec"));
                for c in list_iter(ind_type_cnstrs(t)) {
                    names.push(constructor_name(c).clone());
                }
            }
            names
        }
        DeclKind::Quot => QUOT_NAMES.iter().map(|p| crate::name::mk_name(p)).collect(),
    }
}

/// Decodes `d`'s own constants, or its inductive block, with `dec` (spec 014 FR15: into the
/// checker's overlay, with a memo of their own, the terms gone with the check: keeping every
/// declaration's terms for the rest of the file only grew the process). Nothing for the quotient
/// package, whose constants slean-kernel builds.
#[allow(clippy::type_complexity)]
fn decode_own<B: TermsMut>(
    d: &Obj,
    kind: DeclKind,
    dec: &mut Dec<'_, B>,
) -> (Vec<ExportDecl>, Option<slean_kernel::inductive::IndDecl>) {
    let mut own: Vec<ExportDecl> = Vec::new();
    let mut ind: Option<slean_kernel::inductive::IndDecl> = None;
    match kind {
        DeclKind::Axiom => {
            let v = decl_val(d);
            own.push(ExportDecl::Constant(ConstantInfo::Axiom(td::AxiomVal {
                cval: dec.cval(v),
                is_unsafe: v.axiom_is_unsafe(),
            })));
        }
        DeclKind::Definition => {
            let mut v = dec.defn(d.field(0), true);
            // `add_definition` checks a partial definition as a safe one, alone (`check_definition`:
            // the safe mode, itself not visible); slean-kernel's partial mode is `add_mutual`'s.
            if v.safety == td::DefinitionSafety::Partial {
                v.safety = td::DefinitionSafety::Safe;
            }
            own.push(ExportDecl::Constant(ConstantInfo::Defn(v)));
        }
        DeclKind::Theorem => {
            let o = d.field(0);
            let v = crate::declaration::Val(o);
            let cval = dec.cval(v);
            own.push(ExportDecl::Constant(ConstantInfo::Thm(td::TheoremVal {
                cval,
                value: dec.expr(v.get_value()),
                all: dec.const_names(o.field(2)),
            })));
        }
        DeclKind::Opaque => {
            let o = d.field(0);
            let v = crate::declaration::Val(o);
            let cval = dec.cval(v);
            own.push(ExportDecl::Constant(ConstantInfo::Opaque(td::OpaqueVal {
                cval,
                value: dec.expr(v.get_value()),
                is_unsafe: v.opaque_is_unsafe(),
                all: dec.const_names(o.field(2)),
            })));
        }
        DeclKind::MutualDefinition => {
            for o in list_iter(d.field(0)) {
                own.push(ExportDecl::Constant(ConstantInfo::Defn(dec.defn(o, true))));
            }
        }
        DeclKind::Inductive => {
            let lparams = dec.names(ind_decl_lparams(d));
            let nparams = dec.index(ind_decl_nparams(d));
            let mut types = Vec::new();
            for t in list_iter(ind_decl_types(d)) {
                let mut ctors = Vec::new();
                for c in list_iter(ind_type_cnstrs(t)) {
                    ctors.push(slean_kernel::inductive::IndCtor {
                        name: dec.const_name(constructor_name(c)),
                        ty: dec.expr(constructor_type(c)),
                    });
                }
                types.push(slean_kernel::inductive::IndType {
                    name: dec.const_name(ind_type_name(t)),
                    ty: dec.expr(ind_type_type(t)),
                    ctors,
                    // Lean v4.36's declarations have no flags (spec 014 FR27).
                    flags: None,
                });
            }
            ind = Some(slean_kernel::inductive::IndDecl {
                lparams,
                nparams,
                types,
                is_unsafe: crate::declaration::decl_is_unsafe(d),
            });
        }
        DeclKind::Quot => {}
    }
    (own, ind)
}

/// [`decode_own`] into a checker's overlay, the deepest term's nesting kept in `depth`.
#[allow(clippy::type_complexity)]
fn decode_own_into(
    d: &Obj,
    kind: DeclKind,
    theorems: bool,
    local: &mut slean_term::Local<'_>,
    depth: &std::cell::Cell<usize>,
) -> (Vec<ExportDecl>, Option<slean_kernel::inductive::IndDecl>) {
    let mut dec = Dec::new(local, Memo::default(), theorems);
    dec.scratch = true;
    let r = decode_own(d, kind, &mut dec);
    depth.set(depth.get().max(dec.max_depth));
    if let Some(why) = dec.unsupported {
        UNSUPPORTED.with(|c| c.set(Some(why)));
    }
    r
}

/// Why a check whose terms hold a natural number literal with a negative number is the
/// reference's ([`Dec::unsupported`]).
const NEGATIVE_LITERAL: &str = "a natural number literal holding a negative number";
/// The checker's ids of the free variables a query's terms hold and its context does not declare
/// ([`Dec::outside`]): past any variable the checker makes.
const OUTSIDE_FVARS: u32 = 1 << 30;
/// Why a query whose terms hold a metavariable is the reference's (which reports it, or reduces
/// around it).
const QUERY_MVAR: &str = "a metavariable in a query";
/// Why a check whose terms hold a name with a number past 2^64 is the reference's
/// ([`Dec::unsupported`]).
const BIG_NAME_NUMBER: &str = "a name with a number past 2^64";
/// The projection index of every index from 2^32 - 1 on ([`Dec::proj_index`]).
const BIG_PROJ: u32 = u32::MAX;
/// Why a check whose terms hold an index or a count past 2^32 is the reference's
/// ([`Dec::unsupported`]).
const BIG_INDEX: &str = "an index or a count past 2^32";
/// The name the fast kernel gives the constant of the anonymous name (spec 014 FR20): Lean's kernel
/// declares and resolves one (a declaration the parser recovered without its name), while the fast
/// kernel's placeholder for an unused variable is the constant of the anonymous name, which never
/// resolves. [`Enc`] gives the anonymous name back for it.
const ANONYMOUS_STAND_IN: &str = "\u{0}anonymous";
/// Why a check whose terms hold a name of Lean's that is [`ANONYMOUS_STAND_IN`] is the reference's
/// ([`Dec::unsupported`]).
const STAND_IN_NAME: &str = "the name the fast kernel gives the anonymous constant";

/// Why a mutual block (`Declaration.mutualDefnDecl`) is the reference kernel's, if it is. slean-kernel
/// checks a block's members one after another, the others visible while it checks a value (its
/// `check_decl`, spec 014 FR20), where `add_mutual` checks every member's type before any member is
/// visible, then every value with all of them: the verdicts agree unless a member's type names a
/// member (visible to the fast kernel when a member before it named it). The block's own checks
/// (a safe block, members of another safety or other universe parameters) are left to the
/// reference, with its messages. An empty block is [`decode_with`]'s.
/// The reasons [`mutual_unsupported`] and [`decode_with`] give for a mutual block, each one Lean's
/// kernel rejects.
const MUTUAL_REJECTED: [&str; 4] = [
    "an empty mutual block",
    "a safe mutual block",
    "a mutual block of mixed safety or universe parameters",
    "a mutual block whose types name its members",
];

fn mutual_unsupported(d: &Obj) -> Option<&'static str> {
    use crate::declaration::{DefinitionSafety, Val};
    let members: Vec<Val<'_>> = list_iter(d.field(0)).map(Val).collect();
    let first = members.first()?;
    let safety = first.get_safety();
    if safety == DefinitionSafety::Safe {
        return Some("a safe mutual block");
    }
    let lparams = first.get_lparams();
    if members.iter().any(|v| {
        v.get_safety() != safety || !crate::environment::names_eq(v.get_lparams(), lparams)
    }) {
        return Some("a mutual block of mixed safety or universe parameters");
    }
    let names: Vec<&Obj> = members.iter().map(|v| v.get_name()).collect();
    if members.iter().any(|v| names_any(v.get_type(), &names)) {
        return Some("a mutual block whose types name its members");
    }
    None
}

/// Whether `e` holds a constant named one of `names` (each node visited once).
fn names_any(e: &Obj, names: &[&Obj]) -> bool {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e.addr()) {
            continue;
        }
        match expr_kind(e) {
            ExprKind::Const => {
                let n = const_name(e);
                if names.iter().any(|m| crate::name::name_eq(m, n)) {
                    return true;
                }
            }
            ExprKind::App => stack.extend([app_fn(e), app_arg(e)]),
            ExprKind::Lambda | ExprKind::Pi => stack.extend([binding_domain(e), binding_body(e)]),
            ExprKind::Let => stack.extend([let_type(e), let_value(e), let_body(e)]),
            ExprKind::MData => stack.push(mdata_expr(e)),
            ExprKind::Proj => stack.push(proj_expr(e)),
            _ => {}
        }
    }
    false
}

/// Why the fast kernel leaves a declaration to slean-kernel's reference port ([`too_deep_for_the_reference`]).
const TOO_DEEP: &str = "a term nested near the reference's depth limit";

/// Whether a term nested `depth` deep is near Lean's kernel's recursion limit, which reports
/// `deepRecursion` where the fast kernel would not: such a check is slean-kernel's reference
/// port's, which counts its recursion depth as Lean's kernel does.
fn too_deep_for_the_reference(depth: usize) -> bool {
    DEPTH_LIMIT
        .with(|c| c.get())
        .is_some_and(|limit| depth > limit / 2)
}

fn decode_with<B: TermsMut>(
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    dec: &mut Dec<'_, B>,
    known: &mut Known,
) -> Result<FxHashSet<NameId>, Verdict> {
    let own_names = own_names(d, kind);
    if kind == DeclKind::MutualDefinition && own_names.is_empty() {
        return Err(Verdict::Unsupported("an empty mutual block"));
    }
    // For Lean's report of a rejection ([`lean_rejection`]), the declaration's own checks are
    // left to the port, which makes them in Lean's order.
    let lax = LAX_DECODE.with(|c| c.get());
    // spec 014 FR15: a mutual block is checked as `add_mutual` checks it when the fast kernel's
    // order cannot tell (see [`mutual_unsupported`]); the others are the reference's, with its
    // messages.
    if !lax
        && kind == DeclKind::MutualDefinition
        && let Some(why) = mutual_unsupported(d)
    {
        return Err(Verdict::Unsupported(why));
    }
    // A name the environment already has: Lean's kernel rejects the declaration.
    for n in own_names.iter().filter(|_| !lax) {
        if env.find(n).is_some() {
            return Err(Verdict::Reject(format!(
                "already declared '{}'",
                crate::name::name_to_string(n)
            )));
        }
    }
    let skip: FxHashSet<NameId> = own_names.iter().map(|n| dec.const_name(n)).collect();
    // A block that declares a name twice: Lean's kernel rejects it (`add_mutual`'s duplicate
    // check), with its own message.
    if !lax && skip.len() < own_names.len() {
        return Err(Verdict::Reject(
            "a duplicate declaration name in the block".into(),
        ));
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
    // ([`Loader`], inductive blocks' through slean-kernel's reference port): only the constants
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
                let n = crate::name::mk_name(path);
                dec.queue_name(&n);
                dec.name(&n)
            })
            .collect()
    };
    for n in std::mem::take(&mut known.persist) {
        dec.queue_name(n.get());
    }
    dec.bring_queued(env, known, &skip);
    // This file's constants the last checks loaded go to the store, for the checks after this one
    // to load from it while their environment holds the same objects.
    for (n, o) in std::mem::take(&mut known.locals_next) {
        let id = dec.name(n.get());
        if skip.contains(&id) {
            continue;
        }
        let c = dec.constant(&LConstantInfo(o.get().clone()));
        known.locals_held.insert(id, (o, c));
        known.next_serial += 1;
        known.serials.insert(id, known.next_serial);
    }
    // The values the last checks' kernel asked for go to the store with their constants' records,
    // for the checks after this one to unfold them without decoding them again: a value the
    // kernel needed once it tends to need again, and most it never needs.
    for (n, o) in std::mem::take(&mut known.values_next) {
        let id = dec.name(n.get());
        if skip.contains(&id) {
            continue;
        }
        let imported = known.objs.get(&id).is_some_and(|h| h.get().ptr_eq(o.get()));
        let local = known
            .locals_held
            .get(&id)
            .is_some_and(|(h, _)| h.get().ptr_eq(o.get()));
        if !imported && !local {
            continue;
        }
        let value = dec.expr(crate::declaration::Val(o.get().field(0)).get_value());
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

/// The constants the reference kernel generated for the inductive declaration `d`, found in
/// `after` (the environment it made): the types, their constructors, their recursors and the
/// auxiliary recursors of nested occurrences (`rec_1`, …). `None` when one is missing.
fn decode_generated(
    after: &Environment,
    d: &Obj,
    store: &Store,
    known: &mut Known,
) -> Option<Vec<ConstantInfo>> {
    let mut b = store.builder();
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    let mut names: Vec<Obj> = Vec::new();
    let quot = decl_kind(d) == DeclKind::Quot;
    if quot {
        names.extend(QUOT_NAMES.iter().map(|p| crate::name::mk_name(p)));
    }
    let types: Vec<Obj> = if quot {
        Vec::new()
    } else {
        list_iter(ind_decl_types(d)).cloned().collect()
    };
    for t in &types {
        names.push(ind_type_name(t).clone());
        for c in list_iter(ind_type_cnstrs(t)) {
            names.push(constructor_name(c).clone());
        }
        names.push(crate::name::name_mk_str(ind_type_name(t), "rec"));
        for i in 1.. {
            let n = crate::name::name_mk_str(ind_type_name(t), &format!("rec_{i}"));
            if after.find(&n).is_none() {
                break;
            }
            names.push(n);
        }
    }
    let mut out = Vec::with_capacity(names.len());
    let mut complete = true;
    for n in &names {
        match after.find(n) {
            Some(ci) => out.push(dec.constant(&ci)),
            None => complete = false,
        }
    }
    known.memo = std::mem::take(&mut dec.m);
    b.give_back();
    complete.then_some(out)
}

/// The first difference between the constants slean-kernel generated and the reference's, by
/// name: a missing or extra constant, or the part of one that differs.
fn generated_mismatch<T: Terms>(
    t: &T,
    generated: &[ConstantInfo],
    expected: &[ConstantInfo],
) -> Option<String> {
    let by_name: FxHashMap<NameId, &ConstantInfo> =
        expected.iter().map(|c| (c.name(), c)).collect();
    for g in generated {
        let Some(e) = by_name.get(&g.name()) else {
            return Some(format!(
                "{}: not generated by the reference",
                t.name_to_string(g.name())
            ));
        };
        if g == *e {
            continue;
        }
        let part = if std::mem::discriminant(g) != std::mem::discriminant(*e) {
            "kind".to_string()
        } else if g.cval().level_params != e.cval().level_params {
            "universe parameters".to_string()
        } else if g.cval().ty != e.cval().ty {
            format!(
                "type {}",
                expr_diff(t, g.cval().ty, e.cval().ty).unwrap_or_default()
            )
        } else {
            match (g, *e) {
                (ConstantInfo::Rec(g), ConstantInfo::Rec(e)) if g.rules != e.rules => {
                    let d = g.rules.iter().zip(&e.rules).find(|(a, b)| a != b);
                    match d {
                        Some((a, b)) if a.rhs != b.rhs => format!(
                            "rule {} {}",
                            t.name_to_string(a.ctor),
                            expr_diff(t, a.rhs, b.rhs).unwrap_or_default()
                        ),
                        _ => "rules".to_string(),
                    }
                }
                _ => "fields".to_string(),
            }
        };
        return Some(format!("{}: {part} differs", t.name_to_string(g.name())));
    }
    if generated.len() != expected.len() {
        let mine: FxHashSet<NameId> = generated.iter().map(|c| c.name()).collect();
        if let Some(e) = expected.iter().find(|e| !mine.contains(&e.name())) {
            return Some(format!(
                "{}: not generated by slean-kernel",
                t.name_to_string(e.name())
            ));
        }
    }
    None
}

/// Where two terms first differ: the binders on the way down, then the two differing nodes.
fn expr_diff<T: Terms>(t: &T, a: ExprId, b: ExprId) -> Option<String> {
    use slean_term::ExprView as V;
    let mut stack = vec![(a, b, String::new())];
    while let Some((a, b, path)) = stack.pop() {
        if a == b {
            continue;
        }
        let at = |p: &str| -> String {
            let p = p.trim_start();
            let skip = p.len().saturating_sub(160);
            let skip = (skip..p.len())
                .find(|&i| p.is_char_boundary(i))
                .unwrap_or(0);
            p[skip..].to_string()
        };
        match (t.expr_view(a), t.expr_view(b)) {
            (V::App(f1, x1), V::App(f2, x2)) => {
                stack.push((x1, x2, format!("{path} @arg")));
                stack.push((f1, f2, path));
            }
            (V::Lam(n1, t1, b1, i1), V::Lam(n2, t2, b2, i2))
            | (V::Pi(n1, t1, b1, i1), V::Pi(n2, t2, b2, i2)) => {
                let (s1, s2) = (t.name_to_string(n1), t.name_to_string(n2));
                if n1 != n2 {
                    return Some(format!("at [{}]: binder name {s1} vs {s2}", at(&path)));
                }
                if i1 != i2 {
                    return Some(format!("at [{}]: binder {s1}: {i1:?} vs {i2:?}", at(&path)));
                }
                stack.push((b1, b2, format!("{path} {s1}")));
                stack.push((t1, t2, format!("{path} ({s1} :)")));
            }
            (V::Let(n1, t1, v1, b1, d1), V::Let(n2, t2, v2, b2, d2)) if n1 == n2 && d1 == d2 => {
                let s = t.name_to_string(n1);
                stack.push((b1, b2, format!("{path} let {s}")));
                stack.push((v1, v2, format!("{path} (let {s} :=)")));
                stack.push((t1, t2, format!("{path} (let {s} :)")));
            }
            (V::Proj(s1, i1, e1), V::Proj(s2, i2, e2)) if s1 == s2 && i1 == i2 => {
                stack.push((e1, e2, format!("{path} .{i1}")));
            }
            (x, y) => {
                let show = |v: &V| match *v {
                    V::Const(c, _) => t.name_to_string(c),
                    V::Lam(n, ..) => format!("fun {}", t.name_to_string(n)),
                    V::Pi(n, ..) => format!("pi {}", t.name_to_string(n)),
                    V::Let(n, ..) => format!("let {}", t.name_to_string(n)),
                    ref v => format!("{v:?}"),
                };
                return Some(format!("at [{}]: {} vs {}", at(&path), show(&x), show(&y)));
            }
        }
    }
    None
}

/// Lean objects for slean-term terms: the constants slean-kernel generates for an inductive
/// declaration, added to the environment by the fast kernel (spec 014 FR15). `None` for a
/// term Lean's generated constants never hold (free variables, metavariables, metadata, numerals
/// past 2^64).
struct Enc<'t, T: Terms> {
    t: &'t T,
    names: FxHashMap<NameId, Obj>,
    levels: FxHashMap<LevelId, Obj>,
    exprs: FxHashMap<ExprId, Obj>,
    /// The objects of the free variables a query's answer may hold, by the checker's variable
    /// ([`kernel_query`]).
    fvars: FxHashMap<u32, Obj>,
    /// The metadata objects of the decoded terms, by the markers [`Dec::mdatas`] gave them.
    mdatas: Vec<Obj>,
    /// The store's and the loaded constants' metadata objects ([`KvTable`]).
    kvt: Option<&'t std::cell::RefCell<KvTable>>,
}

impl<'t, T: Terms> Enc<'t, T> {
    fn new(t: &'t T) -> Self {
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

    fn name(&mut self, n: NameId) -> Obj {
        if let Some(o) = self.names.get(&n) {
            return o.clone();
        }
        let o = match self.t.name_view(n) {
            NameView::Anonymous => Obj::nil(),
            // The fast kernel's name for the anonymous constant (spec 014 FR20).
            NameView::Str(NameId::ANONYMOUS, s) if self.t.str(s) == ANONYMOUS_STAND_IN => {
                Obj::nil()
            }
            NameView::Str(p, s) => {
                let p = self.name(p);
                crate::name::name_mk_str(&p, self.t.str(s))
            }
            NameView::Num(p, k) => {
                let p = self.name(p);
                match u32::try_from(k) {
                    Ok(k) => crate::name::name_mk_num(&p, k),
                    Err(_) => crate::name::name_mk_num_obj(&p, &Nat::from_u64(k)),
                }
            }
        };
        self.names.insert(n, o.clone());
        o
    }

    fn names(&mut self, ns: &[NameId]) -> Obj {
        let v: Vec<Obj> = ns.iter().map(|&n| self.name(n)).collect();
        crate::obj::list_of(&v)
    }

    fn level(&mut self, l: LevelId) -> Option<Obj> {
        if let Some(o) = self.levels.get(&l) {
            return Some(o.clone());
        }
        let o = match self.t.level_view(l) {
            LevelView::Zero => crate::level::mk_level_zero().clone(),
            LevelView::Succ(a) => crate::level::mk_succ(&self.level(a)?),
            LevelView::Max(a, b) => {
                let (a, b) = (self.level(a)?, self.level(b)?);
                crate::level::mk_max_core(&a, &b)
            }
            LevelView::IMax(a, b) => {
                let (a, b) = (self.level(a)?, self.level(b)?);
                crate::level::mk_imax_core(&a, &b)
            }
            LevelView::Param(n) => crate::level::mk_univ_param(&self.name(n)),
            LevelView::MVar(_) => return None,
        };
        self.levels.insert(l, o.clone());
        Some(o)
    }

    fn levels(&mut self, ls: slean_term::LevelsId) -> Option<Obj> {
        let ids = self.t.levels(ls).to_vec();
        let mut v = Vec::with_capacity(ids.len());
        for l in ids {
            v.push(self.level(l)?);
        }
        Some(crate::obj::list_of(&v))
    }

    fn binder(bi: TBinderInfo) -> BinderInfo {
        match bi {
            TBinderInfo::Default => BinderInfo::Default,
            TBinderInfo::Implicit => BinderInfo::Implicit,
            TBinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            TBinderInfo::InstImplicit => BinderInfo::InstImplicit,
        }
    }

    /// Children first, with an explicit stack (generated types nest as deep as their inputs).
    fn expr(&mut self, root: ExprId) -> Option<Obj> {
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
            let get = |m: &FxHashMap<ExprId, Obj>, x: ExprId| m.get(&x).cloned();
            let o = match v {
                ExprView::BVar(i) => mk_bvar(&Nat::from_u64(u64::from(i))),
                ExprView::Sort(l) => mk_sort(&self.level(l)?),
                ExprView::Const(c, ls) => {
                    let n = self.name(c);
                    mk_const(&n, &self.levels(ls)?)
                }
                ExprView::App(f, a) => mk_app(&get(&self.exprs, f)?, &get(&self.exprs, a)?),
                ExprView::Lam(n, t, b, bi) => {
                    let n = self.name(n);
                    mk_lambda(
                        &n,
                        &get(&self.exprs, t)?,
                        &get(&self.exprs, b)?,
                        Self::binder(bi),
                    )
                }
                ExprView::Pi(n, t, b, bi) => {
                    let n = self.name(n);
                    mk_pi(
                        &n,
                        &get(&self.exprs, t)?,
                        &get(&self.exprs, b)?,
                        Self::binder(bi),
                    )
                }
                ExprView::Let(n, t, val, b, nondep) => {
                    let n = self.name(n);
                    mk_let(
                        &n,
                        &get(&self.exprs, t)?,
                        &get(&self.exprs, val)?,
                        &get(&self.exprs, b)?,
                        nondep,
                    )
                }
                ExprView::NatSmall(k) => mk_lit(&mk_literal_nat(Nat::from_u64(k))),
                ExprView::NatBig(n) => {
                    let digits = self.t.nat(n).to_u64_digits();
                    let v = lean_obj::Value::into_obj(lean_obj::Nat::from_limbs(&digits));
                    mk_lit(&mk_literal_nat(v))
                }
                ExprView::Str(s) => {
                    mk_lit(&Obj::mk_cnstr(1, &[&crate::obj::mk_string(self.t.str(s))]))
                }
                ExprView::Proj(s, i, x) => {
                    if i == BIG_PROJ {
                        return None;
                    }
                    let s = self.name(s);
                    mk_proj(&s, &Nat::from_u64(u64::from(i)), &get(&self.exprs, x)?)
                }
                ExprView::FVar(FVarId(i)) => self.fvars.get(&i)?.clone(),
                ExprView::MData(m, x) => match self.t.mdata(m).0.as_slice() {
                    [(n, slean_term::DataValue::Nat(slean_term::NatValue::Small(k)))]
                        if *n == NameId::ANONYMOUS =>
                    {
                        let kv = if k & LOCAL_KV != 0 {
                            self.mdatas.get((k & !LOCAL_KV) as usize)?.clone()
                        } else {
                            self.kvt?.borrow().objs.get(*k as usize)?.get().clone()
                        };
                        mk_mdata(&kv, &get(&self.exprs, x)?)
                    }
                    _ => return None,
                },
                _ => return None,
            };
            self.exprs.insert(e, o);
        }
        self.exprs.get(&root).cloned()
    }

    /// A generated constant as Lean's `ConstantInfo`.
    fn constant(&mut self, c: &ConstantInfo) -> Option<crate::declaration::ConstantInfo> {
        let cv = c.cval();
        let n = self.name(cv.name);
        let lps = self.names(&cv.level_params);
        let ty = self.expr(cv.ty)?;
        let u = |x: u32| x as usize;
        Some(match c {
            ConstantInfo::Induct(v) => {
                let all = self.names(&v.all);
                let ctors = self.names(&v.ctors);
                crate::declaration::ConstantInfo::of_inductive_val(
                    &crate::declaration::mk_inductive_val(
                        &n,
                        &lps,
                        &ty,
                        u(v.num_params),
                        u(v.num_indices),
                        &all,
                        &ctors,
                        u(v.num_nested),
                        v.is_rec,
                        v.is_unsafe,
                        v.is_reflexive,
                    ),
                )
            }
            ConstantInfo::Ctor(v) => {
                let induct = self.name(v.induct);
                crate::declaration::ConstantInfo::of_constructor_val(
                    &crate::declaration::mk_constructor_val(
                        &n,
                        &lps,
                        &ty,
                        &induct,
                        u(v.cidx),
                        u(v.num_params),
                        u(v.num_fields),
                        v.is_unsafe,
                    ),
                )
            }
            ConstantInfo::Quot(v) => {
                crate::declaration::ConstantInfo::of_quot_val(&crate::declaration::mk_quot_val(
                    &n,
                    &lps,
                    &ty,
                    match v.kind {
                        td::QuotKind::Type => crate::declaration::QuotKind::Type,
                        td::QuotKind::Ctor => crate::declaration::QuotKind::Mk,
                        td::QuotKind::Lift => crate::declaration::QuotKind::Lift,
                        td::QuotKind::Ind => crate::declaration::QuotKind::Ind,
                    },
                ))
            }
            ConstantInfo::Rec(v) => {
                let all = self.names(&v.all);
                let mut rules = Vec::with_capacity(v.rules.len());
                for r in &v.rules {
                    let ctor = self.name(r.ctor);
                    let rhs = self.expr(r.rhs)?;
                    rules.push(crate::declaration::mk_recursor_rule(
                        &ctor,
                        u(r.nfields),
                        &rhs,
                    ));
                }
                let rules = crate::obj::list_of(&rules);
                crate::declaration::ConstantInfo::of_recursor_val(
                    &crate::declaration::mk_recursor_val(
                        &n,
                        &lps,
                        &ty,
                        &all,
                        u(v.num_params),
                        u(v.num_indices),
                        u(v.num_motives),
                        u(v.num_minors),
                        &rules,
                        v.k,
                        v.is_unsafe,
                    ),
                )
            }
            _ => return None,
        })
    }
}

/// Step 3 P2 (spec 014 FR18): runs `f` with a reference checker under `ctx` over the fast kernel's
/// store for `env`: its frozen base of decoded constants (for `env`'s imports, [`reset_for`]), a
/// fresh overlay, and a loader that decodes `env`'s other constants when the checker needs them,
/// asking `fallback` for a constant `env` lacks (one Meta's environment has that the kernel has
/// not received yet).
/// Nothing `f` decodes outlives it: the store is left as it was (nothing thawed, nothing kept for
/// the next check), and goes back to the pool. Used by slean-meta's shadow of its `whnf`.
pub fn with_meta_checker<C: slean_kernel::ctx::ReduceCtx, R>(
    env: &Environment,
    fallback: &dyn Fn(&Obj) -> Option<Obj>,
    ctx: C,
    f: impl FnOnce(&mut slean_kernel::Checker<'_, C>) -> R,
) -> R {
    with_known(|known| {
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
        );
        loader.fallback = Some(fallback);
        let loading = slean_kernel::Loading::new(loader);
        let mut chk = slean_kernel::Checker::with_ctx(frozen, &known.env, ctx);
        chk.set_loader(&loading);
        let room =
            crate::interrupt::stack_available().saturating_sub(slean_kernel::tc::STACK_MARGIN);
        chk.set_stack_room(room);
        f(&mut chk)
    })
}

/// Decodes `d` into `known` (its store thawed for the purpose and frozen again), with, given
/// `after`, the constants the reference generated for an inductive block.
#[allow(clippy::type_complexity)]
fn prepare(
    known: &mut Known,
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    after: Option<&Environment>,
) -> (
    Result<FxHashSet<NameId>, Verdict>,
    Option<Vec<ConstantInfo>>,
) {
    let t0 = Instant::now();
    let store = thaw_for(known, env);
    let t_thaw = t0.elapsed();
    let decoded = decode(env, d, kind, &store, known);
    let t_decode = t0.elapsed();
    // The reference's own constants for an inductive block, to hold slean-kernel's against.
    let expected = match (&decoded, after) {
        (Ok(_), Some(after)) if matches!(kind, DeclKind::Inductive | DeclKind::Quot) => {
            let e = decode_generated(after, d, &store, known);
            if e.is_none() {
                log_line(&format!(
                    "slean-kernel inductive mismatch: {}: a constant is missing from the reference's environment",
                    decl_label(d)
                ));
            }
            e
        }
        _ => None,
    };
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
    (decoded, expected)
}

/// `known`'s store, thawed for a check in `env`: started afresh when regions were freed since or `env`
/// is of other imports, this file's constants the last check decoded dropped.
fn thaw_for(known: &mut Known, env: &Environment) -> Store {
    reset_for(known, env);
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
    let imports = env.imports_identity();
    if !known
        .imports
        .as_ref()
        .is_some_and(|i| i.get().ptr_eq(&imports))
    {
        *known = Known::new(known.theorems);
        known.imports = Some(lean_obj::Shared::new(imports));
    }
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

/// What slean-kernel makes of an inductive declaration when it decides.
enum IndOutcome {
    /// Checked, and its generated constants added to the environment.
    Added(Environment),
    /// Rejected, with slean-kernel's message.
    Rejected(String),
    /// Stopped at one of Lean's kernel's limits, with its exception (a deterministic timeout,
    /// `deepRecursion`).
    Stopped(Box<crate::exception::KernelError>),
    /// Left to the reference kernel.
    Unknown,
}

/// With the fast kernel deciding, checks the inductive declaration `d` (or the quotient package) with
/// slean-kernel and adds the constants it generates (spec 014 FR15), on this thread: Lean objects
/// are made here.
fn nbe_inductive(env: &Environment, d: &Obj) -> IndOutcome {
    let kind = decl_kind(d);
    if kind == DeclKind::Quot && env.is_quot_initialized() {
        return IndOutcome::Added(env.clone());
    }
    with_known(|known| {
        let (decoded, _) = prepare(known, env, d, kind, None);
        let skip = match decoded {
            Ok(skip) if matches!(kind, DeclKind::Inductive | DeclKind::Quot) => skip,
            Ok(_) => return IndOutcome::Unknown,
            Err(Verdict::Reject(m)) => return IndOutcome::Rejected(m),
            Err(_) => return IndOutcome::Unknown,
        };
        let Some(frozen) = known.store.as_ref() else {
            return IndOutcome::Unknown;
        };
        // spec 014 FR15: the constants the block names, loaded when the check first needs one;
        // the block's own terms decoded into the checker's overlay, gone with the check.
        let theorems = known.theorems;
        let depth = std::cell::Cell::new(0usize);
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
        ));
        let outcome = {
            let mut tc = slean_kernel::Checker::with_loader(frozen, &known.env, &loading);
            // This thread's own stack: a check that needs more declines.
            tc.set_stack_room(crate::interrupt::stack_available().saturating_sub(1 << 20));
            lean_limits(&mut tc);
            // The block's metadata, for the generated constants that hold it (a constructor's type
            // with a `match`, its recursor's minor premise).
            let mut kvs: Vec<Obj> = Vec::new();
            let r = if kind == DeclKind::Quot {
                tc.add_quot()
            } else {
                tc.add_inductive_decoded(|local| {
                    let mut dec = Dec::new(local, Memo::default(), theorems);
                    dec.scratch = true;
                    dec.mdatas = Some((Vec::new(), FxHashMap::default()));
                    let (_, ind) = decode_own(d, kind, &mut dec);
                    depth.set(depth.get().max(dec.max_depth));
                    if let Some(why) = dec.unsupported {
                        UNSUPPORTED.with(|c| c.set(Some(why)));
                    }
                    kvs = dec.mdatas.take().map(|(v, _)| v).unwrap_or_default();
                    ind.expect("an inductive block")
                })
            };
            // Past one of Lean's kernel's limits, its exception (spec 014 FR31); the port counts its
            // recursion depth as Lean's kernel does.
            let stopped = lean_limits_back(&tc);
            let r = if let Some(why) = UNSUPPORTED.with(|c| c.get()) {
                slean_kernel::tc::decline(why)
            } else {
                r
            };
            match r {
                _ if stopped.is_some() => IndOutcome::Stopped(stopped.expect("stopped")),
                Ok(generated) => {
                    let mut enc = Enc::new(&tc.st);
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
                        IndOutcome::Unknown
                    } else {
                        if kind == DeclKind::Quot {
                            out.mark_quot_initialized_pub();
                        }
                        IndOutcome::Added(out)
                    }
                }
                Err(e) if e.failure == slean_kernel::Failure::Reject => {
                    IndOutcome::Rejected(e.msg.clone())
                }
                Err(_) => IndOutcome::Unknown,
            }
        };
        // What the check loaded goes to the store before the next, as for any other check.
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        known.keep_loaded(imported, fresh, asked);
        outcome
    })
}

/// [`nbe_inductive`], with a panic logged and taken as no verdict.
fn nbe_inductive_caught(env: &Environment, d: &Obj) -> IndOutcome {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| nbe_inductive(env, d))) {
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
            IndOutcome::Unknown
        }
    }
}

/// `add(d, false)`, the addition without checking (`addDeclWithoutChecking`, and the elaborator's
/// additions of what it already checked): a declaration is only added to the environment, except an
/// inductive block and the quotient package, which Lean's kernel checks and generates the constants
/// of either way (`add_inductive`, `add_quot`). With the fast kernel deciding, those are slean-kernel's,
/// as on `addDecl` (spec 014 FR15): one it rejects or declines goes to the reference kernel, whose
/// verdict stands.
pub(crate) fn add_unchecked(env: &Environment, d: &Obj) -> R<Environment> {
    if matches!(decl_kind(d), DeclKind::Inductive | DeclKind::Quot) {
        // The reference counts unfoldings for `diagnostics`, as on `addDecl`.
        if mode() == Mode::Nbe && !env.get_diag().is_enabled() {
            match nbe_inductive_caught(env, d) {
                IndOutcome::Added(e) => return Ok(e),
                IndOutcome::Stopped(ex) => return Err(ex),
                IndOutcome::Rejected(m) => {
                    // spec 014 FR31: Lean's exception, as the reference raises it.
                    if let Some(ex) = lean_rejection(env, d) {
                        return Err(ex);
                    }
                    census(|| (decl_label(d), Verdict::Reject(m).label()));
                }
                IndOutcome::Unknown => {
                    census(|| (decl_label(d), "inductive (no answer)".into()));
                }
            }
        } else {
            census(|| (decl_label(d), unchecked_label(d)));
        }
    }
    env.add(d, false)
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
/// context `lctx`, over the kernel environment `env`) answered by slean-kernel's reference port as
/// the reference kernel's `type_checker` answers them: a term (Lean's objects, the original ones for
/// the parts that came from `args` or `lctx`) or a `Bool`. `None` when the query is the
/// reference's: with `SLEAN_KERNEL=ref`, a metavariable in the terms it reads, a free variable
/// `lctx` does not declare, an error (the reference's exception and message stand), a
/// decline, or an answer slean-term's terms cannot give back.
pub(crate) fn kernel_query(
    env: &Environment,
    lctx: &Obj,
    q: Query,
    args: &[&Obj],
) -> Result<Result<Obj, Box<crate::exception::KernelError>>, String> {
    if mode() == Mode::Off {
        return Err("the reference kernel alone".into());
    }
    if args.iter().any(|a| crate::expr::has_mvar(a)) {
        return Err(QUERY_MVAR.into());
    }
    let decls = query_decls(lctx, args).ok_or("a context index past 2^64")?;
    with_known(|known| {
        let store = thaw_for(known, env);
        let based = decode_query(env, &store, known);
        known.store = Some(store.freeze());
        based.map_err(|v| format!("decoding: {}", v.label()))?;
        let frozen = known.store.as_ref().ok_or("no store")?;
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
        ));
        let theorems = known.theorems;
        let env_ref = &known.env;
        let kvt = &known.kvt;
        let room =
            crate::interrupt::stack_available().saturating_sub(slean_kernel::tc::STACK_MARGIN);
        let run = || -> Result<Result<Obj, Box<crate::exception::KernelError>>, String> {
            if room < slean_kernel::tc::STACK_MARGIN {
                return Err("no stack".into());
            }
            let mut tc = slean_kernel::Checker::with_loader(frozen, env_ref, &loading);
            tc.set_stack_room(room);
            lean_limits(&mut tc);
            tc.begin_declaration(None, td::DefinitionSafety::Safe);
            // The reference's terms: its order of reduction where the fast kernel's differs.
            tc.v4_36_rec_order = true;
            let mut memo = Memo::default();
            let mut by_id: FxHashMap<ExprId, Obj> = FxHashMap::default();
            let mut fvars: FxHashMap<u32, Obj> = FxHashMap::default();
            let mut mdatas = Some((Vec::new(), FxHashMap::default()));
            let mut outside: Vec<(u32, Obj)> = Vec::new();
            // The context's declarations as the checker's own variables, in the context's order.
            for d in &decls {
                let (fv, name, ty, value) = {
                    let mut dec = Dec::new(&mut tc.st, std::mem::take(&mut memo), theorems);
                    dec.scratch = true;
                    dec.query = true;
                    dec.by_id = Some(std::mem::take(&mut by_id));
                    dec.mdatas = mdatas.take();
                    let ty = dec.expr(d.get_type());
                    let value = d.get_value().map(|v| dec.expr(&v));
                    let name = dec.name(d.get_user_name());
                    let fv = dec.name(d.get_name());
                    if let Some(why) = dec.unsupported {
                        return Err(why.into());
                    }
                    outside.append(&mut dec.outside);
                    by_id = dec.by_id.take().unwrap_or_default();
                    mdatas = dec.mdatas.take();
                    memo = std::mem::take(&mut dec.m);
                    (fv, name, ty, value)
                };
                let i = tc.lctx.len() as u32;
                match value {
                    Some(v) => tc.mk_let_decl(name, ty, v),
                    None => tc.mk_local_decl(name, ty, tbinder(d.get_info())),
                };
                memo.fvars.insert(fv, i);
                fvars.insert(i, d.mk_ref());
            }
            let ids: Vec<ExprId> = {
                let mut dec = Dec::new(&mut tc.st, memo, theorems);
                dec.scratch = true;
                dec.query = true;
                dec.by_id = Some(std::mem::take(&mut by_id));
                dec.mdatas = mdatas.take();
                let ids = args.iter().map(|a| dec.expr(a)).collect();
                if let Some(why) = dec.unsupported {
                    return Err(why.into());
                }
                outside.append(&mut dec.outside);
                by_id = dec.by_id.take().unwrap_or_default();
                mdatas = dec.mdatas.take();
                ids
            };
            fvars.extend(outside);
            let kvs = mdatas.map(|(v, _)| v).unwrap_or_default();
            let answer = match q {
                Query::Whnf => tc.whnf(ids[0]).map(Ok),
                Query::Check => tc.check_ignore_undefined_universes(ids[0]).map(Ok),
                Query::IsDefEq => tc.is_def_eq(ids[0], ids[1]).map(Err),
            };
            if let Some(timeout) = lean_limits_back(&tc) {
                return Ok(Err(timeout));
            }
            match answer {
                Ok(Ok(e)) => {
                    let mut enc = Enc::new(&tc.st);
                    enc.exprs = by_id;
                    enc.fvars = fvars;
                    enc.mdatas = kvs;
                    enc.kvt = Some(kvt);
                    enc.expr(e)
                        .map(Ok)
                        .ok_or_else(|| "a term not given back".into())
                }
                Ok(Err(b)) => Ok(Ok(Obj::boxed(usize::from(b)))),
                // spec 014 FR31: Lean's exception, in the query's local context with the binders
                // opened after it.
                Err(e) if e.failure == slean_kernel::Failure::Reject => {
                    let rej = e
                        .detail
                        .as_deref()
                        .ok_or("a rejection the port does not report")?;
                    let base = Some((lctx, fvars));
                    encode_rejection(env, None, &tc.st, &e.msg, rej, (by_id, kvs, kvt), base)
                        .map(Err)
                        .ok_or_else(|| "a term not given back".into())
                }
                Err(e) => Err(format!("declined: {}", e.msg)),
            }
        };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
        // The imported constants the query loaded go to the store before the next check.
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        known.keep_loaded(imported, fresh, asked);
        r.unwrap_or_else(|_| Err("a panic".into()))
    })
}

/// slean-term's binder information for Lean's.
fn tbinder(bi: BinderInfo) -> TBinderInfo {
    match bi {
        BinderInfo::Default => TBinderInfo::Default,
        BinderInfo::Implicit => TBinderInfo::Implicit,
        BinderInfo::StrictImplicit => TBinderInfo::StrictImplicit,
        BinderInfo::InstImplicit => TBinderInfo::InstImplicit,
    }
}

/// The declarations of `lctx` that `args` name, with those their types and values name, in the
/// context's order; `None` when one is not `lctx`'s (the reference reports it).
fn query_decls(lctx: &Obj, args: &[&Obj]) -> Option<Vec<crate::local_ctx::LocalDecl>> {
    let l = crate::local_ctx::LocalCtx::from_obj(lctx.clone());
    let mut found: Vec<(u64, crate::local_ctx::LocalDecl)> = Vec::new();
    let mut names: Vec<Obj> = Vec::new();
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo: Vec<Obj> = args.iter().map(|a| (*a).clone()).collect();
    while let Some(root) = todo.pop() {
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            if !crate::expr::has_fvar(&e) || !seen.insert(e.addr()) {
                continue;
            }
            match expr_kind(&e) {
                ExprKind::FVar => {
                    let n = fvar_name(&e);
                    if names.iter().any(|m| crate::name::name_eq(m, n)) {
                        continue;
                    }
                    names.push(n.clone());
                    // A variable the context does not declare is the checker's unknown one.
                    let Some(d) = l.find_local_decl(n) else {
                        continue;
                    };
                    let k = Nat::view(d.0.field(0));
                    if !k.is_small() {
                        return None;
                    }
                    todo.push(d.get_type().clone());
                    if let Some(v) = d.get_value() {
                        todo.push(v);
                    }
                    found.push((k.get_small_value() as u64, d));
                }
                ExprKind::App => stack.extend([app_fn(&e).clone(), app_arg(&e).clone()]),
                ExprKind::Lambda | ExprKind::Pi => {
                    stack.extend([binding_domain(&e).clone(), binding_body(&e).clone()])
                }
                ExprKind::Let => stack.extend([
                    let_type(&e).clone(),
                    let_value(&e).clone(),
                    let_body(&e).clone(),
                ]),
                ExprKind::MData => stack.push(mdata_expr(&e).clone()),
                ExprKind::Proj => stack.push(proj_expr(&e).clone()),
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
    let kvt = std::cell::RefCell::new(known.kvt.take());
    let mut dec = Dec::new(&mut b, std::mem::take(&mut known.memo), known.theorems);
    dec.values = false;
    dec.kvt = Some(&kvt);
    let r = bring_base(env, &mut dec, known, FxHashSet::default());
    known.memo = std::mem::take(&mut dec.m);
    drop(dec);
    known.kvt = kvt;
    b.give_back();
    r
}

/// spec 014 FR29: with `SLEAN_DEBUG=fast-kernel-check`, a query slean-kernel answered and the
/// reference's answer `reference` (an `Except`), a different answer reported as a disagreement.
pub(crate) fn compare_query(
    q: Query,
    fast: Option<Result<Obj, Box<crate::exception::KernelError>>>,
    reference: &Obj,
) {
    let fast = match fast {
        None => return,
        Some(Ok(v)) => v,
        Some(Err(ex)) => {
            if let Some(m) = exception_obj_mismatch(&ex.into_except(), reference) {
                log_line(&format!(
                    "slean-kernel exception mismatch: {} {m}",
                    q.label()
                ));
            }
            return;
        }
    };
    let fast = &fast;
    let same = reference.obj_tag() == 1 && {
        let r = reference.field(0);
        match q {
            Query::IsDefEq => r.unbox() == fast.unbox(),
            Query::Whnf | Query::Check => crate::instantiate::is_equal(r, fast),
        }
    };
    if !same {
        log_line(&format!(
            "slean-kernel disagreement: {} reference={} fast=answer",
            q.label(),
            if reference.obj_tag() == 1 {
                "another answer"
            } else {
                "exception"
            }
        ));
    }
}

/// spec 014 FR31: Lean's kernel exception for a declaration the fast kernel rejects, as the
/// reference kernel raises it: the check run again by slean-kernel's reference port alone (in
/// the order of Lean's checks), its rejection's kind, terms and local context given back as
/// Lean's objects. `None` when that check does not reject with a report of Lean's (a rejection of
/// slean's own, a decline, an acceptance: the reference then decides) or a term cannot be given
/// back.
fn lean_rejection(env: &Environment, d: &Obj) -> Option<Box<crate::exception::KernelError>> {
    lean_rejection_or_why(env, d).ok()
}

/// [`lean_rejection`], or why there is none.
fn lean_rejection_or_why(
    env: &Environment,
    d: &Obj,
) -> Result<Box<crate::exception::KernelError>, String> {
    use crate::exception::{KernelError as K, other};
    let kind = decl_kind(d);
    match kind {
        // `add_quot` declares the package's constants in order, each name checked first.
        DeclKind::Quot => {
            for p in QUOT_NAMES {
                let n = crate::name::mk_name(p);
                if env.find(&n).is_some() {
                    return Ok(K::already_declared(env, &n));
                }
            }
            return Err("the quotient package".into());
        }
        // A name the environment has: `check_name`, the first check of a declaration's.
        DeclKind::Axiom | DeclKind::Definition | DeclKind::Theorem | DeclKind::Opaque => {
            let n = decl_val(d).get_name();
            if env.find(n).is_some() {
                return Ok(K::already_declared(env, n));
            }
        }
        // `add_mutual`'s own checks, in its order: the block's safety, then each member's safety,
        // universe parameters and name, and its header (`check_constant_val`), before any value.
        // A partial block's headers are checked as safe ones (Lean checks them in the partial
        // mode, which differs only in allowing partial constants in them).
        DeclKind::MutualDefinition => {
            use crate::declaration::{DefinitionSafety, Val};
            let members: Vec<Val<'_>> = list_iter(d.field(0)).map(Val).collect();
            let Some(first) = members.first() else {
                return Ok(other(env, "invalid empty mutual definition"));
            };
            let safety = first.get_safety();
            if safety == DefinitionSafety::Safe {
                return Ok(other(
                    env,
                    "invalid mutual definition, declaration is not tagged as unsafe/partial",
                ));
            }
            let mut found: Vec<&Obj> = Vec::new();
            for (j, v) in members.iter().enumerate() {
                if v.get_safety() != safety {
                    return Ok(other(
                        env,
                        "invalid mutual definition, declarations must have the same safety annotation",
                    ));
                }
                if !crate::environment::names_eq(v.get_lparams(), first.get_lparams()) {
                    return Ok(other(
                        env,
                        "invalid mutual definition, declarations must have the same universe level parameters",
                    ));
                }
                if found.iter().any(|n| crate::name::name_eq(n, v.get_name())) {
                    return Ok(other(
                        env,
                        &format!(
                            "invalid mutual definition, duplicate declaration name '{}'",
                            crate::name::name_to_string(v.get_name())
                        ),
                    ));
                }
                found.push(v.get_name());
                if env.find(v.get_name()).is_some() {
                    return Ok(K::already_declared(env, v.get_name()));
                }
                match port_reject(env, d, kind, Some((j, safety == DefinitionSafety::Unsafe))) {
                    Err(why) if why == PORT_ACCEPTS => {}
                    r => return r,
                }
            }
        }
        DeclKind::Inductive => {}
    }
    port_reject(env, d, kind, None)
}

/// Lean's kernel's rules for slean-kernel's reference port, those of the Lean version slean targets
/// (spec 036 FR2: v4.37's where they differ), and its limits (spec 014 FR31): its heartbeats, counted
/// from where this thread's are, to the scope's limit, past which the port stops with a
/// deterministic timeout, and its recursion depth, to the scope's limit, past which it stops with
/// `deepRecursion` ([`lean_limits_back`]).
fn lean_limits(tc: &mut slean_kernel::Checker<'_>) {
    tc.v4_37 = crate::V4_37;
    tc.ticks = crate::interrupt::ticks() as u64;
    tc.max_ticks = crate::interrupt::heartbeat_budget().unwrap_or(0) as u64;
    tc.max_lean_depth =
        crate::interrupt::rec_depth_budget().map_or(0, |d| u32::try_from(d).unwrap_or(u32::MAX));
}

/// The port's heartbeats back to this thread's count, as Lean's kernel leaves it after the check;
/// with Lean's exception if the port stopped at a limit (a deterministic timeout, `deepRecursion`).
fn lean_limits_back(tc: &slean_kernel::Checker<'_>) -> Option<Box<crate::exception::KernelError>> {
    use crate::exception::KernelError as K;
    crate::interrupt::set_ticks(tc.ticks as usize);
    if tc.timed_out {
        Some(Box::new(K::DeterministicTimeout))
    } else if tc.deep {
        Some(Box::new(K::DeepRecursion))
    } else {
        None
    }
}

/// Why [`port_reject`] has no report: the port accepts the declaration.
const PORT_ACCEPTS: &str = "the reference port accepts";

/// [`lean_rejection`]'s check by slean-kernel's reference port: of `d` (its own checks the
/// port's), or with `header` (`(j, unsafe)`) of member `j`'s header alone, as an axiom of that
/// safety.
fn port_reject(
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    header: Option<(usize, bool)>,
) -> Result<Box<crate::exception::KernelError>, String> {
    match port_check(env, d, kind, header, PortUse::Report)? {
        Port::Rejects(ex) => Ok(ex),
        Port::Accepts(_) => Err(PORT_ACCEPTS.into()),
    }
}

/// What [`port_check`] is for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PortUse {
    /// Lean's report of a rejection: the declaration's own checks left to the port, made in
    /// Lean's order ([`LAX_DECODE`]).
    Report,
    /// The verdict: the declaration's own checks made by decoding, as the fast kernel's are; with
    /// `unfolds`, its unfoldings counted as Lean's kernel counts them under `diagnostics`.
    Decide { unfolds: bool },
}

/// What slean-kernel's reference port made of a declaration ([`port_check`]).
enum Port {
    /// Accepted, with the unfoldings Lean's kernel counts under `diagnostics` (by constant),
    /// when asked for.
    Accepts(Vec<(Obj, u64)>),
    /// Rejected, with Lean's exception.
    Rejects(Box<crate::exception::KernelError>),
}

/// slean-kernel's reference port's check of `d`, for `usage` (with unfoldings counted, its
/// reductions in v4.36's order, as the counts are).
fn port_check(
    env: &Environment,
    d: &Obj,
    kind: DeclKind,
    header: Option<(usize, bool)>,
    usage: PortUse,
) -> Result<Port, String> {
    let unfolds = matches!(usage, PortUse::Decide { unfolds: true });
    with_known(|known| {
        LAX_DECODE.with(|c| c.set(usage == PortUse::Report));
        let (decoded, _) = prepare(known, env, d, kind, None);
        LAX_DECODE.with(|c| c.set(false));
        let skip = decoded.map_err(|v| format!("decoding: {}", v.label()))?;
        let frozen = known.store.as_ref().ok_or("no store")?;
        let theorems = known.theorems;
        let loading = slean_kernel::Loading::new(Loader::new(
            env,
            theorems,
            &skip,
            &known.locals_held,
            &known.serials,
            &known.objs,
            &known.names,
            &known.kvt,
        ));
        let env_ref = &known.env;
        let kvt = &known.kvt;
        let room =
            crate::interrupt::stack_available().saturating_sub(slean_kernel::tc::STACK_MARGIN);
        let run = || -> Result<Port, String> {
            if room < slean_kernel::tc::STACK_MARGIN {
                return Err("no stack room".into());
            }
            let mut tc = slean_kernel::Checker::with_loader(frozen, env_ref, &loading);
            tc.set_stack_room(room);
            lean_limits(&mut tc);
            if unfolds {
                tc.unfolds = Some(FxHashMap::default());
                tc.v4_36_rec_order = true;
            }
            // The declaration's terms, their objects and metadata kept for the report.
            let mut by_id: FxHashMap<ExprId, Obj> = FxHashMap::default();
            let mut kvs: Vec<Obj> = Vec::new();
            let mut unsupported = None;
            let mut decode = |local: &mut slean_term::Local<'_>| {
                let mut dec = Dec::new(local, Memo::default(), theorems);
                dec.scratch = true;
                dec.by_id = Some(FxHashMap::default());
                dec.mdatas = Some((Vec::new(), FxHashMap::default()));
                let r = match header {
                    // A mutual block member's header, as an axiom (`check_constant_val`).
                    Some((j, is_unsafe)) => {
                        let v = crate::declaration::Val(
                            list_iter(d.field(0)).nth(j).expect("a member"),
                        );
                        let cval = dec.cval(v);
                        let ax = ConstantInfo::Axiom(td::AxiomVal { cval, is_unsafe });
                        (vec![ExportDecl::Constant(ax)], None)
                    }
                    None => decode_own(d, kind, &mut dec),
                };
                unsupported = dec.unsupported;
                by_id = dec.by_id.take().unwrap_or_default();
                kvs = dec.mdatas.take().map(|(v, _)| v).unwrap_or_default();
                r
            };
            let r = if kind == DeclKind::Inductive && header.is_none() {
                tc.add_inductive_decoded(|local| decode(local).1.expect("an inductive block"))
                    .map(|_| ())
            } else {
                tc.check_own_decoded(|local| {
                    let (own, _) = decode(local);
                    let mut decls = vec![own[0].clone()];
                    decls.extend(own);
                    decls
                })
            };
            if let Some(why) = unsupported {
                return Err(format!("unsupported ({why})"));
            }
            if let Some(timeout) = lean_limits_back(&tc) {
                return Ok(Port::Rejects(timeout));
            }
            let e = match r {
                Ok(()) => {
                    let mut counts: Vec<(NameId, u64)> =
                        tc.unfolds.take().unwrap_or_default().into_iter().collect();
                    counts.sort_unstable();
                    let mut enc = Enc::new(&tc.st);
                    let counts = counts.into_iter().map(|(n, k)| (enc.name(n), k)).collect();
                    return Ok(Port::Accepts(counts));
                }
                Err(e) => e,
            };
            if e.failure != slean_kernel::Failure::Reject {
                return Err(format!(
                    "the reference port declines ({})",
                    one_line(&e.msg)
                ));
            }
            let Some(rej) = e.detail.as_deref() else {
                return Err(format!("no report of Lean's ({})", one_line(&e.msg)));
            };
            encode_rejection(env, Some(d), &tc.st, &e.msg, rej, (by_id, kvs, kvt), None)
                .map(Port::Rejects)
                .ok_or_else(|| "a term not given back".into())
        };
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run))
            .unwrap_or_else(|_| Err("a panic".into()));
        let imported = std::mem::take(&mut *loading.loader().imported.borrow_mut());
        let fresh = std::mem::take(&mut *loading.loader().fresh.borrow_mut());
        let asked = std::mem::take(&mut *loading.loader().asked.borrow_mut());
        drop(loading);
        known.keep_loaded(imported, fresh, asked);
        r
    })
}

/// Lean's exception for slean-kernel's rejection `rej` of `d` (its terms in `t`, the objects they
/// were decoded from in `by_id`, its metadata in `kvs`): the local context's variables named as the
/// reference names its own (`_kernel_fresh.<n>`), the environment with `d` for a rejection of a
/// value checked with its declaration visible.
#[allow(clippy::too_many_arguments)]
fn encode_rejection<T: Terms>(
    env: &Environment,
    d: Option<&Obj>,
    t: &T,
    msg: &str,
    rej: &slean_kernel::tc::Rejection,
    (by_id, kvs, kvt): (
        FxHashMap<ExprId, Obj>,
        Vec<Obj>,
        &std::cell::RefCell<KvTable>,
    ),
    base: Option<(&Obj, FxHashMap<u32, Obj>)>,
) -> Option<Box<crate::exception::KernelError>> {
    use crate::exception::KernelError as K;
    use slean_kernel::tc::Detail as D;
    let mut enc = Enc::new(t);
    enc.exprs = by_id;
    enc.mdatas = kvs;
    enc.kvt = Some(kvt);
    let mut ex_env = if rej.in_value {
        env.add(d?, false).ok()?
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
    let mut ngen = crate::name::NameGenerator::new(&crate::name::mk_name(&["_kernel_fresh"]));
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
        enc.fvars.insert(i, mk_fvar(&n));
    }
    Some(match rej.detail {
        D::UnknownConstant(n) => K::unknown_constant(&ex_env, &enc.name(n)),
        D::AlreadyDeclared(n) => K::already_declared(&ex_env, &enc.name(n)),
        D::DeclTypeMismatch(g) => K::definition_type_mismatch(&ex_env, d?, &enc.expr(g)?),
        D::DeclHasMVars(n, e) => K::declaration_has_metavars(&ex_env, &enc.name(n), &enc.expr(e)?),
        D::DeclHasFVars(n, e) => K::declaration_has_free_vars(&ex_env, &enc.name(n), &enc.expr(e)?),
        D::FunExpected(e) => K::function_expected(&ex_env, &lctx, &enc.expr(e)?),
        D::TypeExpected(e) => K::type_expected(&ex_env, &lctx, &enc.expr(e)?),
        D::LetTypeMismatch(n, g, x) => {
            let (n, g, x) = (enc.name(n), enc.expr(g)?, enc.expr(x)?);
            K::def_type_mismatch(&ex_env, &lctx, &n, &g, &x)
        }
        D::ExprTypeMismatch(e, x) => {
            let (e, x) = (enc.expr(e)?, enc.expr(x)?);
            K::expr_type_mismatch(&ex_env, &lctx, &e, &x)
        }
        D::AppTypeMismatch(e, f, a) => {
            let (e, f, a) = (enc.expr(e)?, enc.expr(f)?, enc.expr(a)?);
            K::app_type_mismatch(&ex_env, &lctx, &e, &f, &a)
        }
        D::InvalidProj(e) => K::invalid_proj(&ex_env, &lctx, &enc.expr(e)?),
        D::ThmTypeIsNotProp(n, ty) => {
            K::theorem_type_is_not_prop(&ex_env, &enc.name(n), &enc.expr(ty)?)
        }
        D::Other => crate::exception::other(&ex_env, msg),
    })
}

/// spec 014 FR31: how slean's exception `ours` differs from the reference kernel's `theirs`, if it
/// does: another kind, message, name or term. The terms are compared with each free variable
/// read as its place in its exception's local context, with its name and type there.
fn exception_mismatch(
    ours: &crate::exception::KernelError,
    theirs: &crate::exception::KernelError,
) -> Option<String> {
    use crate::exception::KernelError as K;
    let name = |a: &Obj, b: &Obj| crate::name::name_eq(a, b);
    let term = |la: Option<&Obj>, a: &Obj, lb: Option<&Obj>, b: &Obj| {
        let (a, b) = (canonical_fvars(la, a), canonical_fvars(lb, b));
        a.is_some() && b.is_some() && crate::instantiate::is_equal(&a.unwrap(), &b.unwrap())
    };
    let ok = match (ours, theirs) {
        (K::UnknownConstant { name: a, .. }, K::UnknownConstant { name: b, .. })
        | (K::AlreadyDeclared { name: a, .. }, K::AlreadyDeclared { name: b, .. }) => name(a, b),
        (K::DeclTypeMismatch { given_type: a, .. }, K::DeclTypeMismatch { given_type: b, .. }) => {
            term(None, a, None, b)
        }
        (
            K::DeclHasMVars {
                name: n, expr: a, ..
            },
            K::DeclHasMVars {
                name: m, expr: b, ..
            },
        )
        | (
            K::DeclHasFVars {
                name: n, expr: a, ..
            },
            K::DeclHasFVars {
                name: m, expr: b, ..
            },
        ) => name(n, m) && crate::instantiate::is_equal(a, b),
        (
            K::FunExpected {
                lctx: la, expr: a, ..
            },
            K::FunExpected {
                lctx: lb, expr: b, ..
            },
        )
        | (
            K::TypeExpected {
                lctx: la, expr: a, ..
            },
            K::TypeExpected {
                lctx: lb, expr: b, ..
            },
        )
        | (
            K::InvalidProj {
                lctx: la, proj: a, ..
            },
            K::InvalidProj {
                lctx: lb, proj: b, ..
            },
        ) => term(Some(la), a, Some(lb), b),
        (
            K::LetTypeMismatch {
                lctx: la,
                name: n,
                given_type: ga,
                expected_type: xa,
                ..
            },
            K::LetTypeMismatch {
                lctx: lb,
                name: m,
                given_type: gb,
                expected_type: xb,
                ..
            },
        ) => name(n, m) && term(Some(la), ga, Some(lb), gb) && term(Some(la), xa, Some(lb), xb),
        (
            K::ExprTypeMismatch {
                lctx: la,
                expr: ea,
                expected_type: xa,
                ..
            },
            K::ExprTypeMismatch {
                lctx: lb,
                expr: eb,
                expected_type: xb,
                ..
            },
        ) => term(Some(la), ea, Some(lb), eb) && term(Some(la), xa, Some(lb), xb),
        (
            K::AppTypeMismatch {
                lctx: la,
                app: ea,
                fun_type: fa,
                arg_type: aa,
                ..
            },
            K::AppTypeMismatch {
                lctx: lb,
                app: eb,
                fun_type: fb,
                arg_type: ab,
                ..
            },
        ) => {
            term(Some(la), ea, Some(lb), eb)
                && term(Some(la), fa, Some(lb), fb)
                && term(Some(la), aa, Some(lb), ab)
        }
        (
            K::ThmTypeIsNotProp { name: n, ty: a, .. },
            K::ThmTypeIsNotProp { name: m, ty: b, .. },
        ) => name(n, m) && term(None, a, None, b),
        (K::Other(a), K::Other(b)) => a == b,
        _ => false,
    };
    (!ok).then(|| {
        format!(
            "ours={} reference={}",
            exception_kind(ours),
            exception_kind(theirs)
        )
    })
}

/// spec 014 FR31: how the `Except.error` object `ours` differs from the reference's answer
/// `theirs`, if it does: not an exception, another kind, message, name or term (the terms
/// compared as [`exception_mismatch`] compares them).
fn exception_obj_mismatch(ours: &Obj, theirs: &Obj) -> Option<String> {
    if theirs.obj_tag() != 0 {
        return Some("reference=answer".into());
    }
    let (a, b) = (ours.field(0), theirs.field(0));
    if a.is_scalar() || b.is_scalar() {
        return (!(a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox()))
            .then(|| "another resource exception".into());
    }
    let tag = a.obj_tag();
    if tag != b.obj_tag() {
        return Some(format!("ours=#{tag} reference=#{}", b.obj_tag()));
    }
    let name = |i: usize| crate::name::name_eq(a.field(i), b.field(i));
    let term = |l: Option<usize>, i: usize| {
        let (la, lb) = (l.map(|l| a.field(l)), l.map(|l| b.field(l)));
        match (
            canonical_fvars(la, a.field(i)),
            canonical_fvars(lb, b.field(i)),
        ) {
            (Some(x), Some(y)) => crate::instantiate::is_equal(&x, &y),
            _ => false,
        }
    };
    let ok = match tag {
        0 | 1 => name(1),
        2 => term(None, 2),
        3 | 4 => name(1) && crate::instantiate::is_equal(a.field(2), b.field(2)),
        5 | 6 | 10 => term(Some(1), 2),
        7 => name(2) && term(Some(1), 3) && term(Some(1), 4),
        8 => term(Some(1), 2) && term(Some(1), 3),
        9 => term(Some(1), 2) && term(Some(1), 3) && term(Some(1), 4),
        11 => name(1) && term(None, 2),
        12 => crate::obj::string_to_str(a.field(0)) == crate::obj::string_to_str(b.field(0)),
        _ => false,
    };
    (!ok).then(|| format!("exception #{tag} differs"))
}

/// The constructor of a kernel exception, for messages.
fn exception_kind(e: &crate::exception::KernelError) -> String {
    use crate::exception::KernelError as K;
    match e {
        K::UnknownConstant { .. } => "unknownConstant".into(),
        K::AlreadyDeclared { .. } => "alreadyDeclared".into(),
        K::DeclTypeMismatch { .. } => "declTypeMismatch".into(),
        K::DeclHasMVars { .. } => "declHasMVars".into(),
        K::DeclHasFVars { .. } => "declHasFVars".into(),
        K::FunExpected { .. } => "funExpected".into(),
        K::TypeExpected { .. } => "typeExpected".into(),
        K::LetTypeMismatch { .. } => "letTypeMismatch".into(),
        K::ExprTypeMismatch { .. } => "exprTypeMismatch".into(),
        K::AppTypeMismatch { .. } => "appTypeMismatch".into(),
        K::InvalidProj { .. } => "invalidProj".into(),
        K::ThmTypeIsNotProp { .. } => "thmTypeIsNotProp".into(),
        K::Other(m) => format!("other ({})", one_line(m)),
        K::DeterministicTimeout => "deterministicTimeout".into(),
        K::ExcessiveMemory => "excessiveMemory".into(),
        K::DeepRecursion => "deepRecursion".into(),
        K::Interrupted => "interrupted".into(),
    }
}

/// `e` with each free variable of `lctx` read as its place there and its name and type: a constant
/// `_lctx.<index>.<user name>` applied to its type, read the same way; `None` for a variable `lctx`
/// does not declare.
fn canonical_fvars(lctx: Option<&Obj>, e: &Obj) -> Option<Obj> {
    if !crate::expr::has_fvar(e) {
        return Some(e.clone());
    }
    let l = crate::local_ctx::LocalCtx::from_obj(lctx?.clone());
    let mut missing = false;
    let r = crate::instantiate::replace_offset(e, &mut |x, _| {
        if !crate::expr::has_fvar(x) {
            return Some(x.clone());
        }
        if expr_kind(x) != ExprKind::FVar {
            return None;
        }
        let Some(dcl) = l.find_local_decl(fvar_name(x)) else {
            missing = true;
            return Some(x.clone());
        };
        let k = Nat::view(dcl.0.field(0));
        let idx = if k.is_small() {
            k.get_small_value() as u32
        } else {
            u32::MAX
        };
        let n = crate::name::name_mk_num(&crate::name::mk_name(&["_lctx"]), idx);
        let n = crate::name::name_mk_str(&n, &crate::name::name_to_string(dcl.get_user_name()));
        let ty = canonical_fvars(lctx, dcl.get_type()).unwrap_or_else(|| dcl.get_type().clone());
        Some(mk_app(&mk_const(&n, &Obj::nil()), &ty))
    });
    (!missing).then_some(r)
}

/// spec 014 FR31: with `SLEAN_DEBUG=fast-kernel-check`, slean's report of a rejection held against
/// the reference's exception `theirs`, a difference logged.
fn compare_rejection(env: &Environment, d: &Obj, theirs: &crate::exception::KernelError) {
    match lean_rejection_or_why(env, d) {
        Ok(ours) => {
            if let Some(m) = exception_mismatch(&ours, theirs) {
                log_line(&format!(
                    "slean-kernel exception mismatch: {} {m}",
                    decl_label(d)
                ));
            }
        }
        Err(why) => log_line(&format!(
            "slean-kernel exception missing: {} reference={} why={why}",
            decl_label(d),
            exception_kind(theirs)
        )),
    }
}

/// With the fast kernel deciding, slean-kernel's speculative check of `d` against a speculative
/// environment (spec 013 FR9, spec 014 FR15), with the recursion budget of the speculation's
/// scope: whether it accepts.
pub(crate) fn speculate_check(env: &Environment, d: &Obj) -> bool {
    // spec 036 FR3: where its rules are not the target version's, the evaluation-based kernel
    // decides nothing, speculatively either (v4.37 leaves a proof major premise unreduced: an
    // acceptance under v4.36's rules would stand).
    if decl_kind(d) == DeclKind::Inductive || !evaluation_kernel_decides() {
        return false;
    }
    DEPTH_LIMIT.with(|c| c.set(crate::interrupt::rec_depth_budget()));
    let v = check_caught(env, d, None);
    DEPTH_LIMIT.with(|c| c.set(None));
    matches!(v, Verdict::Accept)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR15: unasked, the fast kernel decides, in a batch elaboration as in a long-lived
    /// process; `SLEAN_KERNEL=ref` or `nbe` decides either way, and without `SLEAN_KERNEL=nbe`,
    /// `SLEAN_DEBUG=fast-kernel-check` runs the reference with the fast kernel beside it.
    #[test]
    fn the_fast_kernel_is_the_default() {
        assert_eq!(mode_from(None, false), None);
        assert_eq!(mode_from(Some(""), false), None);
        assert_eq!(default_mode(), Mode::Nbe);
        assert_eq!(mode_from(Some("nbe"), false), Some(Mode::Nbe));
        assert_eq!(mode_from(Some("ref"), false), Some(Mode::Off));
        assert_eq!(mode_from(Some("ref"), true), Some(Mode::Off));
        assert_eq!(mode_from(None, true), Some(Mode::Shadow));
        assert_eq!(mode_from(Some("nbe"), true), Some(Mode::Nbe));
        assert!(
            slean_config::env::DEBUG_FLAGS
                .iter()
                .any(|f| f.name == "fast-kernel-check")
        );
    }

    /// spec 036 FR3 with spec 014 FR15: on a Lean version whose kernel rules differ from the
    /// evaluation-based kernel's (v4.37), slean-kernel's reference port decides, following that
    /// version's rules (v4.37's tests/elab/12520_1.lean); up to v4.36 the evaluation-based kernel.
    #[test]
    fn the_port_decides_where_the_kernel_rules_differ() {
        for minor in 33..=36 {
            assert!(fast_kernel_rules_match(minor), "4.{minor}");
        }
        assert!(!fast_kernel_rules_match(37));
        assert_eq!(default_mode(), Mode::Nbe);
        assert_eq!(
            evaluation_kernel_decides(),
            slean_version::TARGET.minor() < 37
        );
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
        std::thread::spawn(move || with_known(|k| k.locals.push(marker)))
            .join()
            .expect("the first thread");
        let found = std::thread::spawn(move || {
            with_known(|k| {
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
}
