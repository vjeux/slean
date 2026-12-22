//! Opt-in trace event recording for native `SynthInstance`, `isDefEq`, and `isLevelDefEq`
//! (spec 023 FR36, FR79). Zero cost when tracing is disabled: callers guard every push behind a
//! single predicted `false` check (`ArenaCtx::defeq_tracing` / `SynthHost::tracing`).

use crate::level::LevelTraceEvent;
use crate::synth::{SynthTraceEvent, SynthTraceOutcome};
use crate::{ArenaCtx, Checker, Transparency};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, NameId, Terms as _};
use std::borrow::Cow;

macro_rules! classes {
    ($($class:ident = $name:literal;)*) => {
        /// A trace class of the unifier's.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Class {
            $(#[doc = concat!("`", $name, "`")] $class,)*
        }
        impl Class {
            /// The classes' names, in the order of `Class as usize`.
            pub const NAMES: &[&str] = &[$($name),*];
        }
    };
}

classes! {
    IsDefEq = "Meta.isDefEq";
    OnFailure = "Meta.isDefEq.onFailure";
    Cache = "Meta.isDefEq.cache";
    Stuck = "Meta.isDefEq.stuck";
    StuckMVar = "Meta.isDefEq.stuckMVar";
    Transparency = "Meta.isDefEq.transparency";
    Hint = "Meta.isDefEq.hint";
    EtaStruct = "Meta.isDefEq.eta.struct";
    ReduceBinOp = "Meta.isDefEq.whnf.reduceBinOp";
    Delta = "Meta.isDefEq.delta";
    UnfoldLeft = "Meta.isDefEq.delta.unfoldLeft";
    UnfoldRight = "Meta.isDefEq.delta.unfoldRight";
    UnfoldLeftRight = "Meta.isDefEq.delta.unfoldLeftRight";
    FoApprox = "Meta.isDefEq.foApprox";
    ConstApprox = "Meta.isDefEq.constApprox";
    Assign = "Meta.isDefEq.assign";
    BeforeMkLambda = "Meta.isDefEq.assign.beforeMkLambda";
    TypeError = "Meta.isDefEq.assign.typeError";
    CheckTypes = "Meta.isDefEq.assign.checkTypes";
    OutOfScopeFVar = "Meta.isDefEq.assign.outOfScopeFVar";
    OccursCheck = "Meta.isDefEq.assign.occursCheck";
    ReadOnlyMVar = "Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx";
    Check = "Meta.check";
    LevelPostponed = "Meta.isLevelDefEq.postponed";
    Level = "Meta.isLevelDefEq";
    LevelStep = "Meta.isLevelDefEq.step";
    LevelStuck = "Meta.isLevelDefEq.stuck";
    Whnf = "Meta.whnf";
}

/// A piece of a trace message.
#[derive(Clone, Debug)]
pub enum Part {
    /// Text.
    Text(Cow<'static, str>),
    /// A term.
    Term(ExprId),
    /// `indentExpr e`: a term on lines of its own.
    Indented(ExprId),
    /// An array of terms.
    Terms(Vec<ExprId>),
    /// A declaration.
    Name(NameId),
    /// The transparency, printed under `trace.Meta.isDefEq.printTransparency`.
    Transparency(Transparency),
}

impl From<&'static str> for Part {
    fn from(s: &'static str) -> Self {
        Part::Text(s.into())
    }
}
impl From<String> for Part {
    fn from(s: String) -> Self {
        Part::Text(s.into())
    }
}
impl From<ExprId> for Part {
    fn from(e: ExprId) -> Self {
        Part::Term(e)
    }
}
impl From<&[ExprId]> for Part {
    fn from(es: &[ExprId]) -> Self {
        Part::Terms(es.to_vec())
    }
}
impl From<NameId> for Part {
    fn from(n: NameId) -> Self {
        Part::Name(n)
    }
}
impl From<Transparency> for Part {
    fn from(t: Transparency) -> Self {
        Part::Transparency(t)
    }
}

/// A trace message.
pub type Message = Vec<Part>;

/// A message of its pieces, each anything [`Part`] is made from.
macro_rules! msg {
    ($($part:expr),* $(,)?) => { vec![$(crate::trace::Part::from($part)),*] };
}
pub(crate) use msg;

/// What the unifier printed, recorded when `trace.Meta.isDefEq*` or `trace.Meta.check` is enabled
/// (spec 023 FR79).
#[derive(Clone, Debug)]
pub enum DefEqTraceEvent {
    /// `trace[class] msg`.
    Message {
        /// The trace class.
        class: Class,
        /// The message.
        msg: Message,
    },
    /// ``withTraceNodeBefore class (fun _ => return msg)``, or ``withTraceNode class``, whose
    /// message the node's end brings.
    Open {
        /// The trace class.
        class: Class,
        /// The message, made before the body.
        msg: Option<Message>,
    },
    /// The end of the innermost node ([`Self::Open`], [`Self::Check`]) still open.
    Close {
        /// The body's answer, or that it threw.
        outcome: SynthTraceOutcome,
        /// The message made after the body.
        msg: Option<Message>,
    },
    /// `Meta.check e transparency`'s ``withTraceNode `Meta.check``.
    Check {
        /// The checked term.
        e: ExprId,
        /// The transparency it is checked at.
        transparency: Transparency,
    },
    /// Local binders opened by `isDefEqBinding` (so inner traces print their user names).
    BindingEnter {
        /// `(local_fvar_id, binder_name, domain_type)`.
        binders: Vec<(u32, NameId, ExprId)>,
    },
    /// Matching exit of [`DefEqTraceEvent::BindingEnter`].
    BindingExit,
}

/// `msg` with its terms' assigned metavariables instantiated: as it prints now.
fn as_of_now<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut msg: Message) -> Message {
    for p in &mut msg {
        match p {
            Part::Term(e) | Part::Indented(e) => *e = crate::inst(chk, *e),
            Part::Terms(es) => es.iter_mut().for_each(|e| *e = crate::inst(chk, *e)),
            Part::Text(_) | Part::Name(_) | Part::Transparency(_) => {}
        }
    }
    msg
}

/// `trace[class] msg`.
pub(crate) fn message<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce() -> Message,
) {
    if C::defeq_tracing(chk) {
        let msg = as_of_now(chk, msg());
        C::defeq_trace_push(chk, DefEqTraceEvent::Message { class, msg });
    }
}

/// `trace[Meta.whnf] e`, a step of `whnfCore` ([`crate::ctx::ReduceCtx::trace_whnf_step`]).
pub fn whnf_step<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) {
    let msg = as_of_now(chk, msg![e]);
    let class = Class::Whnf;
    C::defeq_trace_push(chk, DefEqTraceEvent::Message { class, msg });
}

/// ``withTraceNode `Meta.whnf (fun _ => return m!"Non-easy whnf: {e}")``, where `whnf` begins
/// (`None`) and where it ends: its term, and whether it answered
/// ([`crate::ctx::ReduceCtx::trace_whnf_node`]).
pub fn whnf_node<C: ArenaCtx>(chk: &mut Checker<'_, C>, end: Option<(ExprId, bool)>) {
    let class = Class::Whnf;
    let ev = match end {
        None => DefEqTraceEvent::Open { class, msg: None },
        Some((e, ok)) => DefEqTraceEvent::Close {
            outcome: if ok {
                SynthTraceOutcome::Ok
            } else {
                SynthTraceOutcome::Stuck
            },
            msg: Some(as_of_now(chk, msg!["Non-easy whnf: ", e])),
        },
    };
    C::defeq_trace_push(chk, ev);
}

/// Runs `k` with the variables `xs` declared to what it records, which prints them by their binders'
/// names.
pub fn with_binders<C: ArenaCtx, T>(
    chk: &mut Checker<'_, C>,
    xs: &[ExprId],
    k: impl FnOnce(&mut Checker<'_, C>) -> T,
) -> T {
    if xs.is_empty() || !(C::defeq_tracing(chk) || chk.whnf_traced) {
        return k(chk);
    }
    let binders = xs
        .iter()
        .filter_map(|&x| {
            let ExprView::FVar(fv) = chk.st.expr_view(x) else {
                return None;
            };
            let d = chk.local_decl(x)?;
            Some((fv.0, d.name, crate::inst(chk, d.ty)))
        })
        .collect();
    C::defeq_trace_push(chk, DefEqTraceEvent::BindingEnter { binders });
    let r = k(chk);
    C::defeq_trace_push(chk, DefEqTraceEvent::BindingExit);
    r
}

/// How a traced body ended.
fn outcome(r: &R<bool>) -> SynthTraceOutcome {
    match r {
        Ok(true) => SynthTraceOutcome::Ok,
        Ok(false) => SynthTraceOutcome::Fail,
        Err(_) => SynthTraceOutcome::Stuck,
    }
}

/// ``withTraceNodeBefore class (fun _ => return msg) k``.
pub(crate) fn node<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce(&mut Checker<'_, C>) -> Message,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    if !C::defeq_tracing(chk) {
        return k(chk);
    }
    let msg = msg(chk);
    let msg = Some(as_of_now(chk, msg));
    C::defeq_trace_push(chk, DefEqTraceEvent::Open { class, msg });
    let r = k(chk);
    let outcome = outcome(&r);
    C::defeq_trace_push(chk, DefEqTraceEvent::Close { outcome, msg: None });
    r
}

/// ``withTraceNode class (fun _ => return msg) k``: the message is made after `k`.
pub(crate) fn node_after<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    class: Class,
    msg: impl FnOnce() -> Message,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    if !C::defeq_tracing(chk) {
        return k(chk);
    }
    C::defeq_trace_push(chk, DefEqTraceEvent::Open { class, msg: None });
    let r = k(chk);
    let outcome = outcome(&r);
    let msg = Some(as_of_now(chk, msg()));
    C::defeq_trace_push(chk, DefEqTraceEvent::Close { outcome, msg });
    r
}

/// `Meta.check e transparency`'s node around `k`.
pub(crate) fn check_node<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    transparency: Transparency,
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    if !C::defeq_tracing(chk) {
        return k(chk);
    }
    C::defeq_trace_push(chk, DefEqTraceEvent::Check { e, transparency });
    let r = k(chk);
    let outcome = outcome(&r);
    C::defeq_trace_push(chk, DefEqTraceEvent::Close { outcome, msg: None });
    r
}

/// Unified chronological trace event stream for native `SynthInstance` + `isDefEq` + `isLevelDefEq`
/// so nested unifier and universe traces interleave in exact Lean order inside `tryResolve` /
/// `apply` / `isDefEq`.
#[derive(Clone, Debug)]
pub enum ArenaTraceEvent {
    /// Type class resolution event (`trace.Meta.synthInstance*`).
    Synth(SynthTraceEvent),
    /// Expression unification event (`trace.Meta.isDefEq*`).
    DefEq(DefEqTraceEvent),
    /// Universe level unification event (`trace.Meta.isLevelDefEq*`).
    Level(LevelTraceEvent),
}
