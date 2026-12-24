//! Opt-in trace event recording for native `SynthInstance`, `isDefEq`, and `isLevelDefEq`
//! (spec 023 FR36, FR79). Zero cost when tracing is disabled: callers guard every push behind a
//! single predicted `false` check (`ArenaCtx::traces` / `SynthHost::tracing`).

use crate::app_builder::Of;
use crate::level::LevelTraceEvent;
use crate::synth::{SynthTraceEvent, SynthTraceOutcome};
use crate::{ArenaCtx, Checker, R, Stop, Transparency};
use slean_term::{ExprId, NameId};

/// The trace classes of `isDefEq`'s lines and nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// `Meta.isDefEq`
    IsDefEq,
    /// `Meta.isDefEq.cache`
    Cache,
    /// `Meta.isDefEq.eta.struct`
    EtaStruct,
    /// `Meta.isDefEq.onFailure`
    OnFailure,
    /// `Meta.isDefEq.hint`
    Hint,
    /// `Meta.isDefEq.stuck`
    Stuck,
    /// `Meta.isDefEq.stuckMVar`
    StuckMVar,
    /// `Meta.isDefEq.transparency`
    Transparency,
    /// `Meta.isDefEq.delta`
    Delta,
    /// `Meta.isDefEq.delta.unfoldLeft`
    UnfoldLeft,
    /// `Meta.isDefEq.delta.unfoldRight`
    UnfoldRight,
    /// `Meta.isDefEq.delta.unfoldLeftRight`
    UnfoldLeftRight,
    /// `Meta.isDefEq.foApprox`
    FoApprox,
    /// `Meta.isDefEq.constApprox`
    ConstApprox,
    /// `Meta.isDefEq.assign`
    Assign,
    /// `Meta.isDefEq.assign.checkTypes`
    CheckTypes,
    /// `Meta.isDefEq.assign.beforeMkLambda`
    BeforeMkLambda,
    /// `Meta.isDefEq.assign.typeError`
    TypeError,
    /// `Meta.isDefEq.assign.occursCheck`
    OccursCheck,
    /// `Meta.isDefEq.assign.outOfScopeFVar`
    OutOfScopeFVar,
    /// `Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx`
    ReadOnlyMVar,
    /// `diagnostics`
    Diagnostics,
    /// `Meta.check`
    Check,
}

impl Class {
    /// All of them.
    pub const ALL: [Class; 23] = [
        Class::IsDefEq,
        Class::Cache,
        Class::EtaStruct,
        Class::OnFailure,
        Class::Hint,
        Class::Stuck,
        Class::StuckMVar,
        Class::Transparency,
        Class::Delta,
        Class::UnfoldLeft,
        Class::UnfoldRight,
        Class::UnfoldLeftRight,
        Class::FoApprox,
        Class::ConstApprox,
        Class::Assign,
        Class::CheckTypes,
        Class::BeforeMkLambda,
        Class::TypeError,
        Class::OccursCheck,
        Class::OutOfScopeFVar,
        Class::ReadOnlyMVar,
        Class::Diagnostics,
        Class::Check,
    ];

    /// Its place in a set of them.
    pub const fn bit(self) -> u32 {
        1 << self as u32
    }
}

/// A piece of what a line or a node says.
#[derive(Clone, Debug)]
pub enum Piece {
    /// The text between two others.
    Text(&'static str),
    /// A term.
    Term(ExprId),
    /// An array of terms.
    Terms(Vec<ExprId>),
    /// A term on a line of its own (`indentExpr`).
    Indented(ExprId),
    /// A name.
    Name(NameId),
    /// A number.
    Number(usize),
}

/// One trace event recorded inside `slean-meta-arena::defeq` / `assign` when `trace.Meta.isDefEq*`
/// is enabled (spec 023 FR79).
#[derive(Clone, Debug)]
pub enum DefEqTraceEvent {
    /// `trace[class] "…"`
    Line(Class, Vec<Piece>),
    /// `withTraceNodeBefore class "…"`: what comes until its [`DefEqTraceEvent::End`] is in it.
    NodeBefore(Class, Vec<Piece>),
    /// `withTraceNode class`: a node whose end says what it says.
    Node(Class),
    /// `isExprDefEqAuxImpl`'s node, `withTraceNodeBefore `Meta.isDefEq` (`"{t} =?= {s}"`).
    Enter {
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
        /// Active transparency (printed when `trace.Meta.isDefEq.printTransparency` is true).
        transparency: Transparency,
    },
    /// The end of the innermost of these nodes, and what a [`DefEqTraceEvent::Node`] says.
    End(SynthTraceOutcome, Vec<Piece>),
    /// A `withTraceNodeBefore` that an exception ended before it had made what the node says. It takes the lines away that the
    /// enclosing node has by then (`getResetTraces`), and only a node that is made gives them back.
    Lost,
    /// The local context of what comes until the matching [`DefEqTraceEvent::BindingExit`]: the question's, and these
    /// variables that the engine opened, each with its name and type.
    BindingEnter {
        /// The variables, all of them.
        binders: Vec<(u32, NameId, ExprId)>,
    },
    /// Matching exit of [`DefEqTraceEvent::BindingEnter`].
    BindingExit,
    /// `withTraceNode `Meta.check` ([`crate::check::check_traced`]).
    CheckEnter,
    /// Matching exit of [`DefEqTraceEvent::CheckEnter`].
    CheckExit {
        /// The term checked, at its metavariables' values now.
        e: ExprId,
        /// Whether it is type correct. If not, Lean's node ends with the message of the exception,
        /// which the host's own `check` finds.
        ok: bool,
    },
}

/// `trace[class] "…"`, where something is traced.
pub fn line<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    pieces: impl FnOnce() -> [Piece; N],
) {
    if C::traces(chk, class) {
        let pieces = shown(chk, pieces());
        C::defeq_trace_push(chk, DefEqTraceEvent::Line(class, pieces));
    }
}

/// `withTraceNodeBefore class "…" k`
pub fn node<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    pieces: impl FnOnce() -> [Piece; N],
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    let traced = C::traces(chk, class);
    if traced {
        let pieces = shown(chk, pieces());
        C::defeq_trace_push(chk, DefEqTraceEvent::NodeBefore(class, pieces));
    }
    let r = k(chk);
    if traced {
        C::defeq_trace_push(chk, DefEqTraceEvent::End(outcome(&r), vec![]));
    }
    r
}

/// `withTraceNode class (fun _ => "…") k`: what the node says is made once `k` is done.
pub fn node_after<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    class: Class,
    pieces: impl FnOnce() -> [Piece; N],
    k: impl FnOnce(&mut Checker<'_, C>) -> R<bool>,
) -> R<bool> {
    let traced = C::traces(chk, class);
    if traced {
        C::defeq_trace_push(chk, DefEqTraceEvent::Node(class));
    }
    let r = k(chk);
    if traced {
        let pieces = shown(chk, pieces());
        C::defeq_trace_push(chk, DefEqTraceEvent::End(outcome(&r), pieces));
    }
    r
}

/// How a node ends whose computation answers `r`.
pub(crate) fn outcome(r: &R<bool>) -> SynthTraceOutcome {
    match r {
        Ok(true) => SynthTraceOutcome::Ok,
        Ok(false) => SynthTraceOutcome::Fail,
        Err(_) => SynthTraceOutcome::Stuck,
    }
}

/// `pieces`, their terms as a message shows them now: with the metavariables' values.
fn shown<C: ArenaCtx, const N: usize>(
    chk: &mut Checker<'_, C>,
    mut pieces: [Piece; N],
) -> Vec<Piece> {
    for piece in &mut pieces {
        match piece {
            Piece::Term(e) | Piece::Indented(e) => *e = crate::inst_shown(chk, *e),
            Piece::Terms(es) => {
                for e in es {
                    *e = crate::inst_shown(chk, *e);
                }
            }
            Piece::Text(_) | Piece::Name(_) | Piece::Number(_) => {}
        }
    }
    pieces.into()
}

/// What `mkAppM` and `mkAppOptM` trace (`withAppBuilderTrace`).
#[derive(Clone, Debug)]
pub enum AppBuilderEvent {
    /// The node `Meta.appBuilder`: what is applied to which arguments, `None` one that's left open.
    Enter(Of, Vec<Option<ExprId>>),
    /// Its end: the application, or what was thrown.
    Exit(Result<ExprId, Box<Stop>>),
}

/// What `substCore` traces (`Meta.Tactic.subst`).
#[derive(Clone, Debug)]
pub enum SubstEvent {
    /// `substituting a (id: …) with b`
    Substituting(ExprId, ExprId),
    /// `reverted variables …`
    Reverted(Vec<ExprId>),
    /// A goal and what it's there after: the variables that the engine opened in its local context, and its type.
    Goal(String, Vec<(u32, NameId, ExprId)>, ExprId),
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
    /// An application's event (`trace.Meta.appBuilder*`).
    AppBuilder(AppBuilderEvent),
    /// An equation's (`trace.Meta.Tactic.subst`).
    Subst(SubstEvent),
}
