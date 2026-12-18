//! `Lean.Elab.Tactic.Do.Internal.VCGen.FrameProc` (`Lean/Elab/Tactic/Do/Internal/VCGen/FrameProc.lean`,
//! Lean v4.33.1): the `FrameProc` bundling a frame inference procedure with its frame operator and
//! the operator's lattice split (`LatticeOp`), the registry of procedures (`FrameProcs`) and the
//! default frame operator, the lattice meet.
//!
//! Stays compiled: the structures (their accessors).

use super::wp_app::pred;
use crate::meta::imports::MetaResult;
use crate::tactic_do_name;
use lean_obj::{LArray, Value};
use lean_types::Option as LOption;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
    FrameProc, FrameProcApi, FrameProcs, FrameProcsApi, LatticeOp, LatticeOpApi,
};
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::WPApp;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    MEET = "Lean.Order.meet",
}

/// `FrameProcs.insert s fp`: `fp` registered for its program monad, its operator's split for the
/// operator's head.
pub fn frame_procs_insert(s: FrameProcs, fp: FrameProc) -> FrameProcs {
    use slean_rt::containers::hash_map::HashMapExt;
    let op = fp.op().clone();
    let lattice_ops = s.lattice_ops().clone().insert(op.head().clone(), op);
    let by_prog = s.by_prog().clone().insert(fp.prog().clone(), fp);
    FrameProcs::mk(by_prog, lattice_ops)
}

/// `meetFrameProc.mkOpAppM info := Meta.mkAppOptM ``Lean.Order.meet #[info.Pred, none]`.
fn meet_op(m: &mut MetaM<'_>, info: &WPApp) -> MetaResult<Expr> {
    crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        MEET.get().clone(),
        LArray::from_vec(vec![LOption::some(pred(info)), LOption::none()]),
    )
}

lean_obj::import! {
    /// `meetFrameProc`'s `resourceTy info := pure info.Pred` (its lambda, ported).
    pap fn meet_frame_proc_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_Internal_VCGen_meetFrameProc___lam__0___boxed" / 6;
    /// `meetFrameProc`'s `mkOpAppM` (its lambda, ported), over ``Lean.Order.meet``.
    pap fn meet_frame_proc_lam_1_pap(meet: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_Internal_VCGen_meetFrameProc___lam__1___boxed" / 7;
}

static MEET_FRAME_PROC_V: lean_obj::LeanLazy<FrameProc> = lean_obj::LeanLazy::new(|| {
    FrameProc::mk(
        MEET.get().clone(),
        meet_frame_proc_lam_1_pap(MEET.get().clone().into_obj()).into_obj(),
        meet_frame_proc_lam_0_pap().into_obj(),
        LatticeOp::mk(
            MEET.get().clone(),
            lean_obj::Nat::small(2),
            LArray::new(),
            LOption::none(),
        ),
        LOption::none(),
    )
});

/// `meetFrameProc`: the default frame operator, the lattice meet `pre ⊓ F`, framed only through an
/// explicit `frames` clause (`proc := none`; a closed term, spec 002 FR16).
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
        let empty = || {
            let m: lean_types::lean_std::data::hash_map::basic::HashMap<
                lean_types::init::prelude::Name,
                lean_obj::Obj,
            > = slean_rt::containers::hash_map::HashMapExt::empty();
            m.into_obj()
        };
        FrameProcs::mk(
            lean_obj::Value::from_obj(empty()),
            lean_obj::Value::from_obj(empty()),
        )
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

    /// `meetFrameProc._lam_0`: `resourceTy info := pure info.Pred`.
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

    /// `meetFrameProc._lam_1`: `mkOpAppM info := Meta.mkAppOptM ``Lean.Order.meet #[info.Pred,
    /// none]` (the name captured).
    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.Do.Internal.VCGen.meetFrameProc._lam_1",
        via = "Lean.Meta.MetaM",
        boxed
    )]
    pub fn meet_frame_proc_lam_1(
        m: &mut MetaM<'_>,
        _meet: lean_obj::Obj,
        info: &lean_obj::Obj,
    ) -> MetaResult<Expr> {
        super::meet_op(m, &WPApp::from_obj(info.clone()))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.FrameProcs.insert")]
    pub fn frame_procs_insert(s: FrameProcs, fp: FrameProc) -> FrameProcs {
        crate::tactic_do::util::init();
        super::frame_procs_insert(s, fp)
    }
}
