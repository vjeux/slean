//! `Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc` (`Lean/Elab/Tactic/Do/Internal/VCGen/FrameProc.lean`):
//! the metadata a frame inference procedure operates on, `FrameSplit` (the frame, the residual
//! precondition and the split VC's proof a procedure produces), `FrameInferenceInfo` (the goal, the
//! frame pinned by a `frames` clause and the spec being applied) and the default procedure framing
//! through the lattice meet.
//!
//! Stays compiled: the structures (their accessors).

use super::handles::meta_s;
use super::wp_app::pred;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do_name;
use lean_obj::{LArray, Value};
use lean_types::Option as LOption;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
    FrameInferenceInfo, FrameInferenceInfoApi, FrameProc, FrameProcApi, FrameProcs, FrameProcsApi,
    FrameSplit, FrameSplitApi,
};
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::sym::apply::ApplyResultView;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use lean_types::{List, ProdApi};

tactic_do_name! {
    MEET = "Lean.Order.meet",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
}

/// `FrameSplit.instantiateMVarsS split`: its frame and split VC proof instantiated (and reshared).
pub fn frame_split_instantiate_mvars_s(
    s: &mut SymM<'_>,
    split: &FrameSplit,
) -> MetaResult<FrameSplit> {
    let frame = crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, split.frame().clone())?;
    let proof =
        crate::sym::instantiate_mvars_s::instantiate_mvars_s(s, split.split_vc_proof().clone())?;
    Ok(split.clone().with_frame(frame).with_split_vc_proof(proof))
}

/// The goal `pre ⊑ wp …`'s type.
fn goal_type(s: &mut SymM<'_>, i: &FrameInferenceInfo) -> MetaResult<Expr> {
    crate::tactic::meta::tactic::util::get_type(meta_s(s), i.goal())
}

/// `FrameInferenceInfo.le i`: the goal's entailment relation `PartialOrder.rel α inst`.
pub fn frame_inference_info_le(s: &mut SymM<'_>, i: &FrameInferenceInfo) -> MetaResult<Expr> {
    let ty = goal_type(s, i)?;
    Ok(super::wp_app::strip_args_n(&ty, 2))
}

/// `FrameInferenceInfo.pre i`: the left-hand side of the goal entailment.
pub fn frame_inference_info_pre(s: &mut SymM<'_>, i: &FrameInferenceInfo) -> MetaResult<Expr> {
    let ty = goal_type(s, i)?;
    Ok(crate::data::vocab::expr::app_arg_bang(
        &crate::data::vocab::expr::app_fn_bang(&ty),
    ))
}

/// `FrameInferenceInfo.mkResidualPre i`: a fresh synthetic opaque residual-precondition
/// metavariable of the assertion type.
pub fn frame_inference_info_mk_residual_pre(
    s: &mut SymM<'_>,
    i: &FrameInferenceInfo,
) -> MetaResult<MVarId> {
    let mv = calls::mk_fresh_expr_synthetic_opaque_mvar(
        meta_s(s),
        pred(i.to_wp_app()),
        lean_types::init::prelude::Name::anonymous(),
    )?;
    Ok(crate::data::vocab::expr::mvar_id_bang(&mv))
}

/// `FrameInferenceInfo.specPre? i`: the spec precondition at the call site, read off an
/// application of `specRule` to `goal` that is rolled back (`withoutModifyingMCtx`): the
/// precondition VC's metavariables abstracted, then reopened fresh in the restored context;
/// `none` when the rule does not apply or leaves no precondition VC.
pub fn frame_inference_info_spec_pre_q(
    s: &mut SymM<'_>,
    i: &FrameInferenceInfo,
) -> MetaResult<Option<Expr>> {
    let saved_mctx = meta_s(s).mctx();
    let saved_cache = meta_s(s).with_state(|st| st.cache().clone());
    let abs = (|| -> MetaResult<Option<lean_types::lean::meta::basic::AbstractMVarsResult>> {
        let r = crate::sym::apply::backward_rule_apply(s, i.goal(), i.spec_rule())?;
        let subgoals = match r.view() {
            ApplyResultView::Goals { mvar_ids } => mvar_ids.clone(),
            _ => return Ok(None),
        };
        // The precondition VC is the only bare `pre ⊑ specPre` entailment among the rule's
        // subgoals; the postcondition VCs are `∀`-quantified.
        let mut spec_pre = None;
        for g in subgoals.iter() {
            let ty = crate::tactic::meta::tactic::util::get_type(meta_s(s), g)?;
            if let Some(args) = match_expr(&ty, PARTIAL_ORDER_REL.get(), 4) {
                spec_pre = Some(args[3].clone());
                break;
            }
        }
        let Some(spec_pre) = spec_pre else {
            return Ok(None);
        };
        let m = meta_s(s);
        let spec_pre = m.instantiate_mvars(spec_pre);
        Ok(Some(crate::meta::abstract_mvars::abstract_mvars(
            m, spec_pre, true,
        )?))
    })();
    meta_s(s)
        .state()
        .update(|st| st.with_cache(saved_cache).with_mctx(saved_mctx));
    let Some(abs) = abs? else {
        return Ok(None);
    };
    let r = crate::meta::abstract_mvars::open_abstract_mvars_result(meta_s(s), &abs)?;
    let spec_pre = r.snd().snd().clone();
    Ok(Some(crate::sym::sym_m::share_common(s, spec_pre)?))
}

/// `i.mkOpApp`: the frame operator, through the procedure's `SymM` action.
fn mk_op_app(s: &mut SymM<'_>, i: &FrameInferenceInfo) -> MetaResult<Expr> {
    let f = <lean_obj::closure::Closure as Value>::from_obj(i.mk_op_app().clone());
    f.call(s, vec![])
        .map(<Expr as Value>::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `FrameInferenceInfo.mkSplitVCS i frame footprint`: the split VC `pre ⊑ (op frame footprint) s⃗`,
/// hash-consed (`frame` and `footprint` must be).
pub fn frame_inference_info_mk_split_vcs(
    s: &mut SymM<'_>,
    i: &FrameInferenceInfo,
    frame: &Expr,
    footprint: &Expr,
) -> MetaResult<Expr> {
    use crate::sym::alpha_share_builder::mk_app_n_s;
    let op = mk_op_app(s, i)?;
    let inner = mk_app_n_s(
        s,
        op,
        &LArray::from_vec(vec![frame.clone(), footprint.clone()]),
    )?;
    let rhs = mk_app_n_s(s, inner, i.to_wp_app().excess_args())?;
    let ty = goal_type(s, i)?;
    let pre = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&ty));
    mk_app_n_s(
        s,
        super::wp_app::strip_args_n(&ty, 2),
        &LArray::from_vec(vec![pre, rhs]),
    )
}

/// `FrameSplit.withDeferredSplitVC i frame`: framing `frame`, the split VC
/// `pre ⊑ (op frame residualPre) s⃗` left as one fresh subgoal for the meet decomposition.
pub fn frame_split_with_deferred_split_vc(
    s: &mut SymM<'_>,
    i: &FrameInferenceInfo,
    frame: &Expr,
) -> MetaResult<FrameSplit> {
    let residual_pre = frame_inference_info_mk_residual_pre(s, i)?;
    let ty = frame_inference_info_mk_split_vcs(s, i, frame, &Expr::mvar(residual_pre.clone()))?;
    let m = calls::mk_fresh_expr_synthetic_opaque_mvar(
        meta_s(s),
        ty,
        lean_types::init::prelude::Name::anonymous(),
    )?;
    let m_id = crate::data::vocab::expr::mvar_id_bang(&m);
    Ok(FrameSplit::mk(
        frame.clone(),
        residual_pre,
        m,
        List::cons(m_id, List::nil()),
    ))
}

/// `defaultFrameInferenceProc i`: the frame a `frames` clause pinned, with the weakest footprint;
/// `none` without one.
pub fn default_frame_inference_proc(
    s: &mut SymM<'_>,
    i: &FrameInferenceInfo,
) -> MetaResult<Option<FrameSplit>> {
    let Some(frame) = i.provided_frame_q().get().cloned() else {
        return Ok(None);
    };
    Ok(Some(frame_split_with_deferred_split_vc(s, i, &frame)?))
}

/// `meetOp info`: the lattice meet operator over the goal's assertion type.
pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        MEET.get().clone(),
        LArray::from_vec(vec![LOption::some(pred(info)), LOption::none()]),
    )
}

/// `FrameProcs.insert s fp`: `fp` registered for its program monad.
pub fn frame_procs_insert(s: FrameProcs, fp: FrameProc) -> FrameProcs {
    use slean_rt::containers::hash_map::HashMapExt;
    let by_prog = s.by_prog().clone().insert(fp.prog().clone(), fp);
    FrameProcs::mk(by_prog)
}

lean_obj::import! {
    /// `meetOp` (ported): `meetFrameProc.mkOpAppM`.
    pap fn meet_op_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_Internal_VCGen_FrameProc_0__Lean_Elab_Tactic_Do_Internal_meetOp___boxed" / 6;
    /// `meetFrameProc`'s `mkResourceTy info := pure info.Pred` (its lambda, ported).
    pap fn meet_frame_proc_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_Internal_VCGen_meetFrameProc___lam__0___boxed" / 6;
    /// `defaultFrameInferenceProc` (ported): `meetFrameProc.proc`.
    pap fn default_frame_inference_proc_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_Internal_VCGen_defaultFrameInferenceProc___boxed" / 8;
}

static MEET_FRAME_PROC_V: lean_obj::LeanLazy<FrameProc> = lean_obj::LeanLazy::new(|| {
    FrameProc::mk(
        MEET.get().clone(),
        MEET.get().clone(),
        meet_op_pap().into_obj(),
        meet_frame_proc_lam_0_pap().into_obj(),
        default_frame_inference_proc_pap().into_obj(),
    )
});

/// `meetFrameProc`: the default frame operator, the lattice meet (a closed term, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.VCGen.meetFrameProc",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc"
)]
pub fn meet_frame_proc() -> FrameProc {
    MEET_FRAME_PROC_V.get().clone()
}

static INST_INHABITED_FRAME_PROCS_V: lean_obj::LeanLazy<FrameProcs> =
    lean_obj::LeanLazy::new(|| {
        // `{}`: the empty map's layout does not depend on its key type.
        let m: lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        > = slean_rt::containers::hash_map::HashMapExt::empty();
        FrameProcs::mk(lean_obj::Value::from_obj(lean_obj::Value::into_obj(m)))
    });

/// `instInhabitedFrameProcs`: `⟨{}⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Do.Internal.instInhabitedFrameProcs",
    module = "Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc"
)]
pub fn inst_inhabited_frame_procs() -> FrameProcs {
    INST_INHABITED_FRAME_PROCS_V.get().clone()
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    /// `meetFrameProc._lam_0`: `mkResourceTy info := pure info.Pred`.
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.meetFrameProc._lam_0",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn meet_frame_proc_lam_0(
        _m: &mut MetaM<'_>,
        info: &lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        Ok(pred(&WPApp::from_obj(info.clone())).into_obj())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcs.insert")]
    pub fn frame_procs_insert(s: FrameProcs, fp: FrameProc) -> FrameProcs {
        crate::tactic_do::util::init();
        super::frame_procs_insert(s, fp)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameSplit.instantiateMVarsS",
        boxed
    )]
    pub fn frame_split_instantiate_mvars_s(
        s: &mut SymM<'_>,
        split: FrameSplit,
    ) -> MetaResult<FrameSplit> {
        super::frame_split_instantiate_mvars_s(s, &split)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo.le",
        boxed,
        red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void),
        red_arg_boxed
    )]
    pub fn frame_inference_info_le(s: &mut SymM<'_>, i: FrameInferenceInfo) -> MetaResult<Expr> {
        super::frame_inference_info_le(s, &i)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo.pre",
        boxed,
        red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void),
        red_arg_boxed
    )]
    pub fn frame_inference_info_pre(s: &mut SymM<'_>, i: FrameInferenceInfo) -> MetaResult<Expr> {
        super::frame_inference_info_pre(s, &i)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo.mkResidualPre",
        boxed,
        red_arg(x0 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void),
        red_arg_boxed
    )]
    pub fn frame_inference_info_mk_residual_pre(
        s: &mut SymM<'_>,
        i: &FrameInferenceInfo,
    ) -> MetaResult<MVarId> {
        super::frame_inference_info_mk_residual_pre(s, i)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo.specPre?",
        boxed
    )]
    pub fn frame_inference_info_spec_pre_q(
        s: &mut SymM<'_>,
        i: FrameInferenceInfo,
    ) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::frame_inference_info_spec_pre_q(s, &i)?,
        ))
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameInferenceInfo.mkSplitVCS",
        boxed
    )]
    pub fn frame_inference_info_mk_split_vcs(
        s: &mut SymM<'_>,
        i: FrameInferenceInfo,
        frame: Expr,
        footprint: Expr,
    ) -> MetaResult<Expr> {
        super::frame_inference_info_mk_split_vcs(s, &i, &frame, &footprint)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.FrameSplit.withDeferredSplitVC",
        boxed
    )]
    pub fn frame_split_with_deferred_split_vc(
        s: &mut SymM<'_>,
        i: FrameInferenceInfo,
        frame: Expr,
    ) -> MetaResult<FrameSplit> {
        super::frame_split_with_deferred_split_vc(s, &i, &frame)
    }

    /// `FrameSplit.withDischargedSplitVC frame residualPre splitVCProof subgoals`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.FrameSplit.withDischargedSplitVC")]
    pub fn frame_split_with_discharged_split_vc(
        frame: Expr,
        residual_pre: MVarId,
        split_vc_proof: Expr,
        subgoals: List<MVarId>,
    ) -> FrameSplit {
        FrameSplit::mk(frame, residual_pre, split_vc_proof, subgoals)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.defaultFrameInferenceProc", boxed)]
    pub fn default_frame_inference_proc(
        s: &mut SymM<'_>,
        i: FrameInferenceInfo,
    ) -> MetaResult<LOption<FrameSplit>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::default_frame_inference_proc(
            s, &i,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc.0.Lean.Elab.Tactic.Do.Internal.meetOp",
        boxed
    )]
    pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
        super::meet_op(m, info)
    }
}
