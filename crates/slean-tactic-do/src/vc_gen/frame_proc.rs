//! `Lean.Elab.Tactic.VCGen.FrameProc` (`Lean/Elab/Tactic/VCGen/FrameProc.lean`): the frame
//! inference procedure protocol.
//!
//! Stays compiled: the structures, `FrameProcs.insert` (over a `Std.HashMap`), and the
//! procedures and constants built from closures (`FrameDecision.ofFrame`,
//! `defaultFrameInferenceProc`, `meetFrameProc`).

use super::wp_app::pred;
use crate::name;
use lean_obj::LArray;
use lean_types::Option as LOption;
use lean_types::lean::elab::tactic::vc_gen::wp_app::WPApp;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::imports::MetaResult;

name! { MEET = "Lean.Order.meet" }

/// `meetOp info`: the lattice meet operator over the goal's assertion type.
pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
    lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        MEET.get().clone(),
        LArray::from_vec(vec![LOption::some(pred(info)), LOption::none()]),
    )
}

/// `FrameProcs.insert s fp`: `fp` registered for its program monad.
pub fn frame_procs_insert(
    s: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs,
    fp: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs {
    use lean_containers::hash_map::HashMapExt;
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{FrameProcApi, FrameProcsApi};
    let by_prog = s.by_prog().clone().insert(fp.prog().clone(), fp);
    lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs::mk(by_prog)
}

/// `FrameDecision.ofFrame i frame`: commit to `frame`, the whole precondition as the footprint,
/// the split VC discharged through `FrameGoal.splitLatticeOp?`.
pub fn frame_decision_of_frame(
    i: &lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameInferenceInfo,
    frame: &Expr,
) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameDecision {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{
        FrameDecision, FrameDecisionApi, FrameGoal, FrameGoalApi, FrameInferenceInfoApi,
        FrameSplit, FrameSplitApi,
    };
    use lean_types::lean::elab::tactic::vc_gen::wp_app::WPAppApi;
    use slean_core::m;
    let excess = i.unframed_app().excess_args().clone();
    let (i, frame) = (i.clone(), frame.clone());
    let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::GrindFamily>(
        1,
        move |g, args| {
            (|| -> MetaResult<FrameSplit> {
                let goal = <FrameGoal as Value>::from_obj(args[0].clone());
                let s = g.inner_mut().inner_mut();
                let frame = slean_sym::sym_m::share_common(s, frame.clone())?;
                let m = super::handles::meta_s(s);
                slean_tactic::calls::assign(m, goal.frame(), frame.clone());
                slean_tactic::calls::assign(m, goal.footprint(), i.pre().clone());
                let mk_op_app =
                    <lean_obj::closure::Closure as Value>::from_obj(i.mk_op_app().clone());
                let op = <Expr as Value>::from_obj(
                    mk_op_app
                        .call(s, vec![])
                        .map_err(lean_types::lean::exception::Exception::from_obj)?,
                );
                let inner = slean_sym::alpha_share_builder::mk_app_n_s(
                    s,
                    op,
                    &LArray::from_vec(vec![frame.clone(), super::wp_app::wp(goal.framed_app())]),
                )?;
                let rhs = slean_sym::alpha_share_builder::mk_app_n_s(
                    s,
                    inner,
                    i.unframed_app().excess_args(),
                )?;
                let ty = slean_sym::alpha_share_builder::mk_app_n_s(
                    s,
                    i.le().clone(),
                    &LArray::from_vec(vec![i.pre().clone(), rhs]),
                )?;
                let mv = slean_tactic::calls::mk_fresh_expr_mvar(
                    super::handles::meta_s(s),
                    ty,
                    lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                    lean_types::init::prelude::Name::anonymous(),
                )?;
                let mv_id = lean_calls::lean::expr::mvar_id_bang(&mv);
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
                    let ty = slean_tactic::meta::tactic::util::get_type(
                        super::handles::meta_s(s),
                        &mv_id,
                    )?;
                    return slean_tactic::meta::tactic::util::throw_error(
                        super::handles::meta_s(s),
                        m!(
                            "frameproc: no lattice split applies to",
                            slean_data::vocab::message_format::indent_expr_port(ty)
                        ),
                    );
                };
                let mut subgoals = Vec::new();
                for sg in gs.iter() {
                    let m = super::handles::meta_s(s);
                    let ty = slean_tactic::meta::tactic::util::get_type(m, sg)?;
                    if super::wp_app::is_wp_app_q(&lean_calls::lean::expr::app_arg_bang(&ty))
                        .is_some()
                    {
                        slean_tactic::calls::assign(m, sg, goal.spec_proof().clone());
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
    i: &lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameInferenceInfo,
) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameDecision {
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{
        FrameDecision, FrameDecisionApi, FrameInferenceInfoApi,
    };
    match i.provided_frame_q().get() {
        Some(frame) => frame_decision_of_frame(i, frame),
        None => FrameDecision::decline(),
    }
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn frame_procs_insert(
        s: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs,
        fp: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
    ) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs {
        crate::util::init();
        super::frame_procs_insert(s, fp)
    }

    pub fn frame_decision_of_frame(
        i: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameInferenceInfo,
        frame: Expr,
    ) -> lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameDecision {
        crate::util::init();
        super::frame_decision_of_frame(&i, &frame)
    }

    pub fn default_frame_inference_proc(
        _g: &mut lean_types::monad::GrindM<'_>,
        i: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameInferenceInfo,
    ) -> MetaResult<lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameDecision> {
        crate::util::init();
        Ok(super::default_frame_inference_proc(&i))
    }

    pub fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
        super::meet_op(m, info)
    }
}
