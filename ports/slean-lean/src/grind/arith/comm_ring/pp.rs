//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's state as trace messages
//! (basis and disequalities per ring) and the step-threshold note.
//!
//! The private `M := StateT CommRing MetaM` is threaded explicitly (`ppBasis?`, `ppDiseqs?` and
//! `ppRing?` are not exported: their glue has no handle for that monad); its instances are
//! [`PpArith`]'s, for the generic `denoteExpr`. Safe code over lean-types handles; entries from
//! export!.

use super::arith_insts::{RingOps, no_instance};
use crate::grind::handles::Res;
use crate::m;
use lean_obj::{LArray, Value};
use lean_types::init::grind::config::{Config, ConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRing, CommRingApi as _, CommSemiring, DiseqCnstr, EqCnstr, Ring, RingApi as _, Semiring,
    State, StateApi,
};
use lean_types::lean::meta::tactic::grind::types::Goal;
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentArrayExt;

crate::name! {
    BASIS = "basis",
    DISEQS = "diseqs",
    RING = "ring",
    LIMIT = "limit",
    TRACE_ELEM = "_",
}

fn trace_data(cls: &Name) -> TraceData {
    TraceData::mk(
        cls.clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        true,
        lean_obj::LString::new(""),
    )
}

/// `toOption cls header msgs`: `none` without messages, else the trace node.
pub fn to_option(
    cls: &Name,
    header: impl FnOnce() -> MessageData,
    msgs: Vec<MessageData>,
) -> Option<MessageData> {
    if msgs.is_empty() {
        None
    } else {
        Some(MessageData::trace(
            trace_data(cls),
            header(),
            LArray::from_vec(msgs),
        ))
    }
}

/// `push msgs msg?`.
pub fn push(mut msgs: Vec<MessageData>, msg: Option<MessageData>) -> Vec<MessageData> {
    if let Some(msg) = msg {
        msgs.push(msg);
    }
    msgs
}

/// `ppBasis?`: the ring's basis.
fn pp_basis_q(a: &mut PpArith<'_, '_>) -> Res<Option<MessageData>> {
    let mut basis = Vec::new();
    let cs: Vec<EqCnstr> = a.ring.basis().iter().cloned().collect();
    for c in cs {
        let e = super::denote_expr::eq_cnstr_denote_expr(a, &c)?;
        basis.push(to_trace_elem(e, TRACE_ELEM.get()));
    }
    Ok(to_option(BASIS.get(), || m!("Basis"), basis))
}

/// `ppDiseqs?`: the ring's disequalities.
fn pp_diseqs_q(a: &mut PpArith<'_, '_>) -> Res<Option<MessageData>> {
    let mut diseqs = Vec::new();
    let ds = PersistentArray::<DiseqCnstr>::cast_ref(a.ring.diseqs()).clone();
    let ds: Vec<DiseqCnstr> = ds.foldl(Vec::new(), |mut acc, d| {
        acc.push(d.clone());
        acc
    });
    for d in ds {
        let e = super::denote_expr::diseq_cnstr_denote_expr(a, &d)?;
        diseqs.push(to_trace_elem(e, TRACE_ELEM.get()));
    }
    Ok(to_option(DISEQS.get(), || m!("Disequalities"), diseqs))
}

/// `ppRing?`: the ring's basis and disequalities under the ring's header.
fn pp_ring_q(a: &mut PpArith<'_, '_>) -> Res<Option<MessageData>> {
    let msgs = Vec::new();
    let b = pp_basis_q(a)?;
    let msgs = push(msgs, b);
    let d = pp_diseqs_q(a)?;
    let msgs = push(msgs, d);
    let ty = a.get_ring()?.r#type().clone();
    let header = move || m!("Ring `", crate::core::rt::message::of_expr(&ty), "`");
    Ok(to_option(RING.get(), header, msgs))
}

/// `liftM (ringExt.getStateCore goal)` at `MetaM`: an IO error becomes an error at the current
/// reference (`liftIOCore`).
fn get_state_core(m: &mut MetaM<'_>, goal: &Goal) -> Res<State> {
    use crate::core::rt::core_m::CoreOps;
    let ext = crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .clone();
    ::lean_obj::retype_result(
        crate::grind::solver_ext::entry_solver_extension_get_state_core(
            ::lean_obj::retype_ref(&ext),
            goal,
        )
        .map_err(|err| {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(
                slean_init::system::init::system::io_error::to_string(err),
            );
            Exception::error(m.inner().ref_(), msg)
        }),
    )
}

/// `pp? goal`: the ring solver state of `goal`, one node per ring with something to show.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.pp?", boxed)]
pub fn pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<lean_types::Option<MessageData>> {
    let mut msgs = Vec::new();
    let s = get_state_core(m, goal)?;
    let rings: Vec<CommRing> = s.rings().iter().cloned().collect();
    for ring in rings {
        let mut a = PpArith { meta: m, ring };
        if let Some(msg) = pp_ring_q(&mut a)? {
            msgs.push(msg);
        }
    }
    Ok(match msgs.len() {
        0 => lean_types::Option::none(),
        1 => lean_types::Option::some(msgs.remove(0)),
        _ => lean_types::Option::some(MessageData::trace(
            trace_data(RING.get()),
            m!("Rings"),
            LArray::from_vec(msgs),
        )),
    })
}

/// `addThresholdMessage goal c msgs`: the note that the ring step limit was reached.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.addThresholdMessage", io, boxed)]
pub fn add_threshold_message(
    goal: &Goal,
    c: Config,
    msgs: LArray<MessageData>,
) -> Result<LArray<MessageData>, lean_types::init::system::io_error::Error> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .clone();
    let s: State = ::lean_obj::retype(
        crate::grind::solver_ext::entry_solver_extension_get_state_core(
            ::lean_obj::retype_ref(&ext),
            goal,
        )?,
    );
    if s.steps() >= c.ring_steps() {
        let msg = m!(
            "maximum number of ring steps has been reached, threshold: `(ringSteps := ",
            crate::core::rt::message::of_text(&c.ring_steps().to_string()),
            ")`"
        );
        Ok(msgs.push(MessageData::trace(
            trace_data(LIMIT.get()),
            msg,
            LArray::new(),
        )))
    } else {
        Ok(msgs)
    }
}

/// The export of `push`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.push"
)]
pub fn entry_push(
    msgs: LArray<MessageData>,
    msg: lean_types::Option<MessageData>,
) -> LArray<MessageData> {
    match msg.get().cloned() {
        Some(m) => msgs.push(m),
        None => msgs,
    }
}

/// `toTraceElem e cls` (`Lean/Message.lean`): `.trace { cls } (toMessageData e) #[]`.
fn to_trace_elem(e: Expr, cls: &Name) -> MessageData {
    MessageData::trace(
        trace_data(cls),
        crate::data::vocab::message_format::of_expr_port(e),
        LArray::new(),
    )
}

/// PP's `M := StateT CommRing MetaM` with its private instances: `MonadCanon` (`canonExpr` the
/// identity, `synthInstance?` Meta's) and `MonadCommRing` (`get`/`modify`, and `MonadRing` from
/// it).
struct PpArith<'b, 'a> {
    meta: &'b mut MetaM<'a>,
    ring: CommRing,
}

impl<'b, 'a> RingOps<'a> for PpArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        self.meta
    }
    fn goal(&mut self) -> Option<&mut GoalM<'a>> {
        None
    }
    fn canon_expr(&mut self, e: Expr) -> Res<Expr> {
        Ok(e)
    }
    fn synth_instance_q(&mut self, ty: Expr) -> Res<Option<Expr>> {
        let r = crate::meta::synth_instance::exports::synth_instance_q(
            self.meta,
            ty,
            lean_types::Option::none(),
        )?;
        Ok(r.get().cloned())
    }
    fn get_ring(&mut self) -> Res<Ring> {
        Ok(self.ring.to_ring().clone())
    }
    fn modify_ring(&mut self, f: impl FnOnce(Ring) -> Ring) -> Res<()> {
        self.modify_comm_ring(|s| {
            let r = f(s.to_ring().clone());
            s.with_to_ring(r)
        })
    }
    fn get_comm_ring(&mut self) -> Res<CommRing> {
        Ok(self.ring.clone())
    }
    fn modify_comm_ring(&mut self, f: impl FnOnce(CommRing) -> CommRing) -> Res<()> {
        self.ring = f(self.ring.clone());
        Ok(())
    }
    fn get_semiring(&mut self) -> Res<Semiring> {
        no_instance(self.meta, "MonadSemiring PP.M")
    }
    fn modify_semiring(&mut self, _: impl FnOnce(Semiring) -> Semiring) -> Res<()> {
        no_instance(self.meta, "MonadSemiring PP.M")
    }
    fn get_comm_semiring(&mut self) -> Res<CommSemiring> {
        no_instance(self.meta, "MonadCommSemiring PP.M")
    }
    fn modify_comm_semiring(&mut self, _: impl FnOnce(CommSemiring) -> CommSemiring) -> Res<()> {
        no_instance(self.meta, "MonadCommSemiring PP.M")
    }
    fn set_term_id(&mut self, _: Expr) -> Res<()> {
        no_instance(self.meta, "MonadSetTermId PP.M")
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio(x_1: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadEIO";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        fn f_l_instmonadstateofstatetofmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadStateOfStateTOfMonad___redArg";
        fn f_l_instmonadstateofmonadstateof_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadStateOfMonadStateOf___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
        pap fn p_l_modify_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_modify" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.PP")] pub c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_1();
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_2();
        let x_8 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_3();
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_25 = x_18.ctor().expect("a constructor object").field(4).clone();
        let x_29 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_4();
        let x_30 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_5();
        let x_31 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_22.clone()));
        let x_32 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_22.clone()));
        let x_33 = ctor(0, [x_31.clone(), x_32.clone()], 0).finish();
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_25.clone()));
        let x_35 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_24.clone()));
        let x_36 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_23.clone()));
        let x_38 = ctor(0, [x_33.clone(), x_29.clone(), x_36.clone(), x_35.clone(), x_34.clone()], 0).finish();
        let x_40 = ctor(0, [x_38.clone(), x_30.clone()], 0).finish();
        let x_41 = f_l_instmonadstateofstatetofmonad_redarg(x_40.clone());
        let x_42 = f_l_instmonadstateofmonadstateof_redarg(x_41.clone());
        let x_43 = obj(p_l_statet_get_3(boxed(0), boxed(0), x_40.clone()));
        let x_44 = obj(p_l_modify_3(boxed(0), boxed(0), x_42.clone()));
        ctor(0, [x_43.clone(), x_44.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_1 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_1" = {
        let x_1 = f_l_instmonadeio(boxed(0));
        f_l_statereft_x27_instmonad_redarg(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_2 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_2" = {
        obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_3 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_3" = {
        obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_4 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_4" = {
        obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_5 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_5" = {
        obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0())
    } }
}
