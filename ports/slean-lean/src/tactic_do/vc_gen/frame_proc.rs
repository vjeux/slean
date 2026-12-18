//! `Lean.Elab.Tactic.VCGen.FrameProc` (`Lean/Elab/Tactic/VCGen/FrameProc.lean`): the frame
//! inference procedure protocol.
//!
//! Stays compiled: the structures, `FrameProcs.insert` (over a `Std.HashMap`), and the
//! procedures and constants built from closures (`FrameDecision.ofFrame`,
//! `defaultFrameInferenceProc`, `meetFrameProc`).

use super::wp_app::pred;
use crate::meta::imports::MetaResult;
use crate::tactic_do_name;
use lean_obj::LArray;
use lean_types::Option as LOption;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::WPApp;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! { MEET = "Lean.Order.meet" }

/// `meetOp info`: the lattice meet operator over the goal's assertion type.
pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        MEET.get().clone(),
        LArray::from_vec(vec![LOption::some(pred(info)), LOption::none()]),
    )
}

/// `FrameProcs.insert s fp`: `fp` registered for its program monad.
pub fn frame_procs_insert(
    s: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs,
    fp: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc,
) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameProcApi, FrameProcsApi,
    };
    use slean_rt::containers::hash_map::HashMapExt;
    let by_prog = s.by_prog().clone().insert(fp.prog().clone(), fp);
    lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs::mk(by_prog)
}

/// `FrameDecision.ofFrame i frame`: commit to `frame`, the whole precondition as the footprint,
/// the split VC discharged through `FrameGoal.splitLatticeOp?`.
pub fn frame_decision_of_frame(
    i: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameInferenceInfo,
    frame: &Expr,
) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameDecision {
    use crate::m;
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameDecision, FrameDecisionApi, FrameGoal, FrameGoalApi, FrameInferenceInfoApi,
        FrameSplit, FrameSplitApi,
    };
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::WPAppApi;
    let excess = i.unframed_app().excess_args().clone();
    let (i, frame) = (i.clone(), frame.clone());
    let k = lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::GrindFamily>(
        1,
        move |g, args| {
            (|| -> MetaResult<FrameSplit> {
                let goal = <FrameGoal as Value>::from_obj(args[0].clone());
                let s = g.inner_mut().inner_mut();
                let frame = crate::sym::sym_m::share_common(s, frame.clone())?;
                let m = super::handles::meta_s(s);
                crate::tactic::calls::assign(m, goal.frame(), frame.clone());
                crate::tactic::calls::assign(m, goal.footprint(), i.pre().clone());
                let mk_op_app =
                    <lean_obj::closure::Closure as Value>::from_obj(i.mk_op_app().clone());
                let op = <Expr as Value>::from_obj(
                    mk_op_app
                        .call(s, vec![])
                        .map_err(lean_types::lean::exception::Exception::from_obj)?,
                );
                let inner = crate::sym::alpha_share_builder::mk_app_n_s(
                    s,
                    op,
                    &LArray::from_vec(vec![frame.clone(), super::wp_app::wp(goal.framed_app())]),
                )?;
                let rhs = crate::sym::alpha_share_builder::mk_app_n_s(
                    s,
                    inner,
                    i.unframed_app().excess_args(),
                )?;
                let ty = crate::sym::alpha_share_builder::mk_app_n_s(
                    s,
                    i.le().clone(),
                    &LArray::from_vec(vec![i.pre().clone(), rhs]),
                )?;
                let mv = crate::tactic::calls::mk_fresh_expr_mvar(
                    super::handles::meta_s(s),
                    ty,
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    lean_types::init::prelude::Name::anonymous(),
                )?;
                let mv_id = crate::data::vocab::expr::mvar_id_bang(&mv);
                let split = <lean_obj::closure::Closure as Value>::from_obj(
                    goal.split_lattice_op_q().clone(),
                );
                let gs =
                    <LOption<lean_types::List<lean_types::lean::expr::MVarId>> as Value>::from_obj(
                        split
                            .call(g, vec![mv_id.clone().into_obj()])
                            .map_err(lean_types::lean::exception::Exception::from_obj)?,
                    );
                let s = g.inner_mut().inner_mut();
                let Some(gs) = gs.get().cloned() else {
                    let ty = crate::tactic::meta::tactic::util::get_type(
                        super::handles::meta_s(s),
                        &mv_id,
                    )?;
                    return crate::tactic::meta::tactic::util::throw_error(
                        super::handles::meta_s(s),
                        m!(
                            "frameproc: no lattice split applies to",
                            crate::data::vocab::message_format::indent_expr_port(ty)
                        ),
                    );
                };
                let mut subgoals = Vec::new();
                for sg in gs.iter() {
                    let m = super::handles::meta_s(s);
                    let ty = crate::tactic::meta::tactic::util::get_type(m, sg)?;
                    if super::wp_app::is_wp_app_q(&crate::data::vocab::expr::app_arg_bang(&ty))
                        .is_some()
                    {
                        crate::tactic::calls::assign(m, sg, goal.spec_proof().clone());
                    } else {
                        subgoals.push(sg.clone());
                    }
                }
                Ok(FrameSplit::mk(mv, lean_types::List::from_vec(subgoals)))
            })()
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    FrameDecision::commit(excess, k.into_obj())
}

/// `defaultFrameInferenceProc i`: commit to the frame a `frames` clause pinned; decline otherwise.
pub fn default_frame_inference_proc(
    i: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameInferenceInfo,
) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameDecision {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameDecision, FrameDecisionApi, FrameInferenceInfoApi,
    };
    match i.provided_frame_q().get() {
        Some(frame) => frame_decision_of_frame(i, frame),
        None => FrameDecision::decline(),
    }
}

tactic_do_name! {
    MEET_HEAD = "Lean.Order.meet",
}

lean_obj::import! {
    /// `meetOp` (ported): `meetFrameProc.mkOpAppM`.
    pap fn meet_op_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_FrameProc_0__Lean_Elab_Tactic_VCGen_meetOp___boxed" / 6;
    /// `meetFrameProc`'s `mkResourceTy info := pure info.Pred` (its lambda, ported).
    pap fn meet_frame_proc_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_meetFrameProc___lam__0___boxed" / 6;
    /// `defaultFrameInferenceProc` (ported): `meetFrameProc.proc`.
    pap fn default_frame_inference_proc_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_defaultFrameInferenceProc___boxed" / 11;
}

static MEET_FRAME_PROC_V: lean_obj::LeanLazy<
    lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc,
> = lean_obj::LeanLazy::new(|| {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameProc, FrameProcApi,
    };
    FrameProc::mk(
        MEET_HEAD.get().clone(),
        MEET_HEAD.get().clone(),
        meet_op_pap().into_obj(),
        meet_frame_proc_lam_0_pap().into_obj(),
        default_frame_inference_proc_pap().into_obj(),
    )
});

/// `meetFrameProc`: the default frame operator, the lattice meet (a closed term, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.meetFrameProc",
    module = "Lean.Elab.Tactic.VCGen.FrameProc"
)]
pub fn meet_frame_proc()
-> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc {
    MEET_FRAME_PROC_V.get().clone()
}

static INST_INHABITED_FRAME_PROCS_V: lean_obj::LeanLazy<
    lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs,
> = lean_obj::LeanLazy::new(|| {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameProcs, FrameProcsApi,
    };
    // `{}`: the empty map's layout does not depend on its key type.
    let m: lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::init::prelude::Name,
        lean_obj::Obj,
    > = slean_rt::containers::hash_map::HashMapExt::empty();
    FrameProcs::mk(lean_obj::Value::from_obj(lean_obj::Value::into_obj(m)))
});

/// `instInhabitedFrameProcs`: `⟨{}⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedFrameProcs",
    module = "Lean.Elab.Tactic.VCGen.FrameProc"
)]
pub fn inst_inhabited_frame_procs()
-> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs {
    INST_INHABITED_FRAME_PROCS_V.get().clone()
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    /// `meetFrameProc._lam_0`: `mkResourceTy info := pure info.Pred`.
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.VCGen.meetFrameProc._lam_0",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn meet_frame_proc_lam_0(
        _m: &mut MetaM<'_>,
        info: &lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        Ok(pred(&WPApp::from_obj(info.clone())).into_obj())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.FrameProcs.insert")]
    pub fn frame_procs_insert(
        s: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs,
        fp: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc,
    ) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs {
        crate::tactic_do::util::init();
        super::frame_procs_insert(s, fp)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.FrameDecision.ofFrame")]
    pub fn frame_decision_of_frame(
        i: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameInferenceInfo,
        frame: Expr,
    ) -> lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameDecision {
        crate::tactic_do::util::init();
        super::frame_decision_of_frame(&i, &frame)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.VCGen.defaultFrameInferenceProc",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn default_frame_inference_proc(
        _g: &mut lean_types::monad::GrindM<'_>,
        i: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameInferenceInfo,
    ) -> MetaResult<lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameDecision>
    {
        crate::tactic_do::util::init();
        Ok(super::default_frame_inference_proc(&i))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.FrameProc.0.Lean.Elab.Tactic.VCGen.meetOp",
        boxed
    )]
    pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
        super::meet_op(m, info)
    }
}
