//! Opt-in trace event recording for native `SynthInstance`, `isDefEq`, and `isLevelDefEq`
//! (spec 023 FR36, FR79). Zero cost when tracing is disabled: callers guard every push behind a
//! single predicted `false` check (`ArenaCtx::defeq_tracing` / `SynthHost::tracing`).

use crate::Transparency;
use crate::level::LevelTraceEvent;
use crate::synth::{SynthTraceEvent, SynthTraceOutcome};
use slean_term::{ExprId, NameId};

/// Which side(s) of a `Meta.isDefEq.delta` step unfolded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeltaUnfoldKind {
    /// `Meta.isDefEq.delta.unfoldLeft`
    Left,
    /// `Meta.isDefEq.delta.unfoldRight`
    Right,
    /// `Meta.isDefEq.delta.unfoldLeftRight`
    LeftRight,
}

/// One trace event recorded inside `slean-meta-arena::defeq` / `assign` when `trace.Meta.isDefEq*`
/// is enabled (spec 023 FR79).
#[derive(Clone, Debug)]
pub enum DefEqTraceEvent {
    /// `withTraceNodeBefore `Meta.isDefEq` (`"{t} =?= {s}"`).
    Enter {
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
        /// Active transparency (printed when `trace.Meta.isDefEq.printTransparency` is true).
        transparency: Transparency,
    },
    /// Matching exit of [`DefEqTraceEvent::Enter`].
    Exit {
        /// Boolean or stuck outcome.
        outcome: SynthTraceOutcome,
    },
    /// `withTraceNodeBefore `Meta.isDefEq.onFailure` (`"{t} =?= {s}"`).
    OnFailureEnter {
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
    },
    /// Matching exit of [`DefEqTraceEvent::OnFailureEnter`].
    OnFailureExit {
        /// Boolean or stuck outcome.
        outcome: SynthTraceOutcome,
    },
    /// `withTraceNodeBefore `Meta.isDefEq.delta` (`"{t} =?= {s}"`).
    DeltaEnter {
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
    },
    /// Matching exit of [`DefEqTraceEvent::DeltaEnter`].
    DeltaExit {
        /// Boolean or stuck outcome.
        outcome: SynthTraceOutcome,
    },
    /// `trace[Meta.isDefEq.delta.unfold*] "{name}"`.
    DeltaUnfold {
        /// Which side(s) unfolded.
        kind: DeltaUnfoldKind,
        /// Constant name unfolded.
        name: NameId,
    },
    /// `withTraceNodeBefore `Meta.isDefEq.assign` (`"{lhs} := {rhs}"`).
    AssignEnter {
        /// Metavariable application on the left-hand side.
        lhs: ExprId,
        /// Value expression on the right-hand side.
        rhs: ExprId,
    },
    /// Matching exit of [`DefEqTraceEvent::AssignEnter`].
    AssignExit {
        /// Boolean or stuck outcome.
        outcome: SynthTraceOutcome,
    },
    /// `trace[Meta.isDefEq.assign.beforeMkLambda] "{mvar} {args} := {val}"`.
    BeforeMkLambda {
        /// Head metavariable.
        mvar: ExprId,
        /// Pattern free-variable arguments.
        args: Vec<ExprId>,
        /// Checked value before `mkLambdaFVars`.
        val: ExprId,
    },
    /// `trace[Meta.isDefEq.assign.typeError] "{mvar} := {val}"`.
    AssignTypeError {
        /// Head metavariable.
        mvar: ExprId,
        /// Candidate lambda value that failed `isTypeCorrect`.
        val: ExprId,
    },
    /// `withTraceNodeBefore `Meta.isDefEq.assign.checkTypes` (`"({mvar} : {mvar_ty}) := ({val} : {val_ty})"`).
    CheckTypesEnter {
        /// Metavariable being assigned.
        mvar: ExprId,
        /// Metavariable's type.
        mvar_ty: ExprId,
        /// Candidate value.
        val: ExprId,
        /// Candidate value's type.
        val_ty: ExprId,
    },
    /// Matching exit of [`DefEqTraceEvent::CheckTypesEnter`].
    CheckTypesExit {
        /// Boolean or stuck outcome.
        outcome: SynthTraceOutcome,
    },
    /// `trace[Meta.isDefEq.transparency] "raising transparency {from} → implicit"`.
    TransparencyBump {
        /// Transparency before raising to `Implicit`.
        from: Transparency,
    },
    /// `trace[Meta.isDefEq] "{t} [assignable|nonassignable] =?= {s} [assignable|nonassignable]"`.
    MVarPair {
        /// Left-hand expression.
        t: ExprId,
        /// Whether `t`'s head metavariable is assignable.
        t_assign: bool,
        /// Right-hand expression.
        s: ExprId,
        /// Whether `s`'s head metavariable is assignable.
        s_assign: bool,
    },
    /// `trace[Meta.isDefEq.stuck] "{t} =?= {s}"`.
    Stuck {
        /// Left-hand expression.
        t: ExprId,
        /// Right-hand expression.
        s: ExprId,
    },
    /// `trace[Meta.isDefEq.stuckMVar] "found stuck MVar {mvar} : {ty}"`.
    StuckMVar {
        /// Stuck metavariable expression.
        mvar: ExprId,
        /// Its type.
        ty: ExprId,
    },
    /// `trace[Meta.isDefEq.foApprox] "{mvar} {args} := {val}"`.
    FoApprox {
        /// Head metavariable.
        mvar: ExprId,
        /// Spine arguments.
        args: Vec<ExprId>,
        /// Target value.
        val: ExprId,
    },
    /// `trace[Meta.isDefEq.constApprox] "{mvar} {args} := {val}"`.
    ConstApprox {
        /// Head metavariable.
        mvar: ExprId,
        /// Spine arguments.
        args: Vec<ExprId>,
        /// Target value.
        val: ExprId,
    },
    /// `trace[Meta.isDefEq.hint] "{t} =?= {s}"`.
    HintQuery {
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
    },
    /// `withTraceNode `Meta.isDefEq.hint` (`"hint {name} at {t} =?= {s}"`).
    HintCandEnter {
        /// Hint declaration name.
        name: NameId,
        /// Left-hand term.
        t: ExprId,
        /// Right-hand term.
        s: ExprId,
    },
    /// `trace[Meta.isDefEq.hint] "{name} succeeded, applying constraints"`.
    HintSucceeded {
        /// Hint declaration name.
        name: NameId,
    },
    /// Matching exit of [`DefEqTraceEvent::HintCandEnter`].
    HintCandExit {
        /// Whether the hint candidate succeeded.
        ok: bool,
        /// Post-body instantiated left-hand term (for `withTraceNode`'s post-body header).
        t: ExprId,
        /// Post-body instantiated right-hand term.
        s: ExprId,
    },
    /// Local binders opened by `isDefEqBinding` (so inner traces print their user names).
    BindingEnter {
        /// `(local_fvar_id, binder_name, domain_type)`.
        binders: Vec<(u32, NameId, ExprId)>,
    },
    /// Matching exit of [`DefEqTraceEvent::BindingEnter`].
    BindingExit,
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

impl ArenaTraceEvent {
    /// How the event changes the depth of the trace: 1 for one that opens a node, -1 for one that
    /// closes it, else 0.
    pub fn nesting(&self) -> i32 {
        use {DefEqTraceEvent as D, LevelTraceEvent as L, SynthTraceEvent as S};
        match self {
            ArenaTraceEvent::Synth(ev) => match ev {
                S::SubgoalEnter { .. }
                | S::ApplyEnter { .. }
                | S::TryResolveEnter { .. }
                | S::AnswerEnter { .. }
                | S::ResumeEnter { .. }
                | S::NestedEnter { .. } => 1,
                S::SubgoalExit
                | S::ApplyExit { .. }
                | S::TryResolveExit { .. }
                | S::AnswerExit
                | S::ResumeExit
                | S::NestedExit { .. } => -1,
                S::Instances(_)
                | S::SkipMVarAnswer(_)
                | S::AnswerTooBig { .. }
                | S::NewAnswer { .. }
                | S::UnusedArgs { .. }
                | S::ResumeSize { .. }
                | S::NestedResult { .. } => 0,
            },
            ArenaTraceEvent::DefEq(ev) => match ev {
                D::Enter { .. }
                | D::OnFailureEnter { .. }
                | D::DeltaEnter { .. }
                | D::AssignEnter { .. }
                | D::CheckTypesEnter { .. }
                | D::HintCandEnter { .. }
                | D::BindingEnter { .. } => 1,
                D::Exit { .. }
                | D::OnFailureExit { .. }
                | D::DeltaExit { .. }
                | D::AssignExit { .. }
                | D::CheckTypesExit { .. }
                | D::HintCandExit { .. }
                | D::BindingExit => -1,
                D::DeltaUnfold { .. }
                | D::BeforeMkLambda { .. }
                | D::AssignTypeError { .. }
                | D::TransparencyBump { .. }
                | D::MVarPair { .. }
                | D::Stuck { .. }
                | D::StuckMVar { .. }
                | D::FoApprox { .. }
                | D::ConstApprox { .. }
                | D::HintQuery { .. }
                | D::HintSucceeded { .. } => 0,
            },
            ArenaTraceEvent::Level(ev) => match ev {
                L::Enter { .. } => 1,
                L::Exit { .. } => -1,
                L::Step { .. } | L::Stuck { .. } => 0,
            },
        }
    }
}
