//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's state as trace messages
//! (basis and disequalities per ring) and whether its step threshold was reached.
//!
//! The private `M := StateT RingInfo MetaM` is threaded explicitly (`ppBasis?`, `ppDiseqs?` and
//! `ppRing?` are not exported: their glue has no handle for that monad); its `Sym.Arith` instances
//! are [`PpArith`]'s, for the generic `denoteExpr`. Safe code over lean-types handles; entries
//! from export!.

use super::types::{
    CompatCommRingState as CommRingState, CompatCommRingStateApi as CommRingStateApi,
};
use crate::grind::handles::Res;
use crate::m;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::meta::sym::arith::types::CommRing as SymCommRing;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    DiseqCnstr, EqCnstr, State, StateApi,
};
use lean_types::lean::meta::tactic::grind::types::Goal;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::PersistentArrayExt;

crate::name! {
    BASIS = "basis",
    DISEQS = "diseqs",
    RING = "ring",
    TRACE_ELEM = "_",
}

/// `{ ring, state : RingInfo }` (PP's private structure).
fn ring_info(ring: SymCommRing, state: CommRingState) -> Obj {
    Obj::new_ctor(0, [ring.into_obj(), state.into_obj()], 0).finish()
}

fn ring_info_ring(s: &Obj) -> SymCommRing {
    SymCommRing::from_obj(s.ctor().expect("a RingInfo").field(0).clone())
}

fn ring_info_state(s: &Obj) -> CommRingState {
    CommRingState::from_obj(s.ctor().expect("a RingInfo").field(1).clone())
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
pub fn pp_basis_q(m: &mut MetaM<'_>, mut s: Obj) -> Res<(Option<MessageData>, Obj)> {
    let mut basis = Vec::new();
    let cs: Vec<EqCnstr> = ring_info_state(&s).basis().iter().cloned().collect();
    for c in cs {
        let mut a = PpArith { meta: m, info: s };
        let e = super::denote_expr::eq_cnstr_denote_expr(&mut a, &c)?;
        s = a.info;
        basis.push(to_trace_elem(e, TRACE_ELEM.get()));
    }
    Ok((to_option(BASIS.get(), || m!("Basis"), basis), s))
}

/// `ppDiseqs?`: the ring's disequalities.
pub fn pp_diseqs_q(m: &mut MetaM<'_>, mut s: Obj) -> Res<(Option<MessageData>, Obj)> {
    let mut diseqs = Vec::new();
    let ds = PersistentArray::<DiseqCnstr>::from_obj(ring_info_state(&s).diseqs().clone());
    let ds: Vec<DiseqCnstr> = ds.foldl(Vec::new(), |mut acc, d| {
        acc.push(d.clone());
        acc
    });
    for d in ds {
        let mut a = PpArith { meta: m, info: s };
        let e = super::denote_expr::diseq_cnstr_denote_expr(&mut a, &d)?;
        s = a.info;
        diseqs.push(to_trace_elem(e, TRACE_ELEM.get()));
    }
    Ok((to_option(DISEQS.get(), || m!("Disequalities"), diseqs), s))
}

/// `ppRing?`: the ring's basis and disequalities under the ring's header.
pub fn pp_ring_q(m: &mut MetaM<'_>, s: Obj) -> Res<(Option<MessageData>, Obj)> {
    use lean_types::lean::meta::sym::arith::types::{CommRingApi, RingApi};
    let msgs = Vec::new();
    let (b, s) = pp_basis_q(m, s)?;
    let msgs = push(msgs, b);
    let (d, s) = pp_diseqs_q(m, s)?;
    let msgs = push(msgs, d);
    let ty = ring_info_ring(&s).to_ring().r#type().clone();
    let header = move || m!("Ring `", crate::core::rt::message::of_expr(&ty), "`");
    Ok((to_option(RING.get(), header, msgs), s))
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

/// `pp? goal rings`: the ring solver state of `goal`, one node per ring with something to show.
pub fn pp_q(
    m: &mut MetaM<'_>,
    goal: &Goal,
    rings: &LArray<SymCommRing>,
) -> Res<lean_types::Option<MessageData>> {
    let mut msgs = Vec::new();
    let s = get_state_core(m, goal)?;
    for i in 0..s.rings().len() {
        let ring = match rings.get(i).cloned() {
            Some(r) => Some(r),
            None => None,
        };
        let Some(ring) = ring else {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "`grind` internal error, ring solver state without a `Sym.Arith` record (ring id ",
                    crate::core::rt::message::of_text(&i.to_string()),
                    ")"
                ),
            );
        };
        let state = crate::grind::arith::comm_ring::types::state_get_ring(&s, &Nat::small(i));
        let (msg, _) = pp_ring_q(m, ring_info(ring, state))?;
        if let Some(msg) = msg {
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

<<<<<<< branch
/// `ringStepsReached goal c` (Lean v4.37.0): the ring solver used up its `ringSteps` in `goal`
/// (`getThresholdsReached` reports it).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.ringStepsReached", io, boxed)]
pub fn ring_steps_reached(
    goal: &Goal,
    c: &Config,
) -> Result<bool, lean_types::init::system::io_error::Error> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
        .get()
        .clone();
    let s: State = ::lean_obj::retype(
        crate::grind::solver_ext::entry_solver_extension_get_state_core(
            ::lean_obj::retype_ref(&ext),
            goal,
        )?,
    );
    Ok(s.steps() >= c.ring_steps())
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

||||||| base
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

=======
>>>>>>> main
/// `toTraceElem e cls` (`Lean/Message.lean`): `.trace { cls } (toMessageData e) #[]`.
fn to_trace_elem(e: lean_types::lean::expr::Expr, cls: &Name) -> MessageData {
    MessageData::trace(
        trace_data(cls),
        crate::data::vocab::message_format::of_expr_port(e),
        LArray::new(),
    )
}

/// PP's `M := StateT RingInfo MetaM` with its private instances: `MonadCanon` (`canonExpr` the
/// identity, `synthInstance?` Meta's), `MonadCommRing` (the info's ring, and `MonadRing` from it),
/// `MonadGetVar` (the info's state's variables).
struct PpArith<'b, 'a> {
    meta: &'b mut MetaM<'a>,
    info: Obj,
}

impl<'b, 'a> crate::sym::arith::monad::ArithM<'a> for PpArith<'b, 'a> {
    fn meta(&mut self) -> &mut MetaM<'a> {
        self.meta
    }
    fn canon_expr(&mut self, e: lean_types::lean::expr::Expr) -> Res<lean_types::lean::expr::Expr> {
        Ok(e)
    }
    fn synth_instance_q(
        &mut self,
        ty: lean_types::lean::expr::Expr,
    ) -> Res<Option<lean_types::lean::expr::Expr>> {
        let r = crate::meta::synth_instance::exports::synth_instance_q(
            self.meta,
            ty,
            lean_types::Option::none(),
        )?;
        Ok(r.get().cloned())
    }
    fn get_ring(&mut self) -> Res<lean_types::lean::meta::sym::arith::types::Ring> {
        use lean_types::lean::meta::sym::arith::types::CommRingApi as _;
        Ok(ring_info_ring(&self.info).to_ring().clone())
    }
    fn modify_ring(
        &mut self,
        f: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::Ring,
        ) -> lean_types::lean::meta::sym::arith::types::Ring,
    ) -> Res<()> {
        use lean_types::lean::meta::sym::arith::types::CommRingApi as _;
        self.modify_comm_ring(|s| {
            let r = f(s.to_ring().clone());
            s.with_to_ring(r)
        })
    }
    fn get_comm_ring(&mut self) -> Res<SymCommRing> {
        Ok(ring_info_ring(&self.info))
    }
    fn modify_comm_ring(&mut self, f: impl FnOnce(SymCommRing) -> SymCommRing) -> Res<()> {
        let ring = f(ring_info_ring(&self.info));
        self.info = ring_info(ring, ring_info_state(&self.info));
        Ok(())
    }
    fn get_semiring(&mut self) -> Res<lean_types::lean::meta::sym::arith::types::Semiring> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadSemiring PP.M")
    }
    fn modify_semiring(
        &mut self,
        _: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::Semiring,
        ) -> lean_types::lean::meta::sym::arith::types::Semiring,
    ) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadSemiring PP.M")
    }
    fn get_comm_semiring(
        &mut self,
    ) -> Res<lean_types::lean::meta::sym::arith::types::CommSemiring> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadCommSemiring PP.M")
    }
    fn modify_comm_semiring(
        &mut self,
        _: impl FnOnce(
            lean_types::lean::meta::sym::arith::types::CommSemiring,
        ) -> lean_types::lean::meta::sym::arith::types::CommSemiring,
    ) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadCommSemiring PP.M")
    }
    fn get_var(&mut self, x: &Nat) -> Res<lean_types::lean::expr::Expr> {
        let st = ring_info_state(&self.info);
        let vars = <PersistentArray<lean_types::lean::expr::Expr> as lean_obj::Value>::cast_ref(
            crate::grind::arith::comm_ring::types::comm_ring_state_vars(&st),
        );
        Ok(match x.to_small().and_then(|i| vars.get(i)) {
            Some(v) => v.clone(),
            None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                ::lean_obj::retype_ref(crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get()),
                lean_obj::LString::new(
                    "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
                ),
            )),
        })
    }
    fn mk_var(&mut self, _: &lean_types::lean::expr::Expr) -> Res<Nat> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadMkVar PP.M")
    }
    fn report_issue_if_verbose(&mut self, _: MessageData) -> Res<()> {
        crate::sym::arith::monad::no_instance(self.meta, "MonadLiftT SymM PP.M")
    }
}

// ---- The private instances of `M := StateT RingInfo MetaM` (src/Lean/Meta/Tactic/Grind/Arith/
// CommRing/PP.lean), as the compiled closed terms build them: `get`-based methods are
// `StateT.bind get k` over `MetaM`'s `Monad`, the rest paps of the lambdas ported below.

fn unit() -> Obj {
    Obj::boxed(0)
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("a structure").field(i).clone()
}

/// `instMonadCommRingM`'s `fun s σ => pure (s.ring, σ)` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn comm_ring_get(_m: &mut MetaM<'_>, s: Obj, sigma: Obj) -> Res<Obj> {
    Ok(pair(field(&s, 0), sigma))
}

/// `instMonadCommRingM`'s `modifyCommRing f` (`_lam_1`): `((), { s with ring := f s.ring })`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._lam_1",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn comm_ring_modify(_m: &mut MetaM<'_>, f: Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let ring = lean_obj::closure::Closure::from_obj(f).apply(vec![field(&s, 0)]);
    Ok(pair(unit(), pair(ring, field(&s, 1))))
}

/// `instMonadCommRingStateM`'s `fun s σ => pure (s.state, σ)` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingStateM._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn comm_ring_state_get(_m: &mut MetaM<'_>, s: Obj, sigma: Obj) -> Res<Obj> {
    Ok(pair(field(&s, 1), sigma))
}

/// `instMonadCommRingStateM`'s `modifyCommRingState f` (`_lam_1`): `((), { s with state := f
/// s.state })`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingStateM._lam_1",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn comm_ring_state_modify(_m: &mut MetaM<'_>, f: Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let state = lean_obj::closure::Closure::from_obj(f).apply(vec![field(&s, 1)]);
    Ok(pair(unit(), pair(field(&s, 0), state)))
}

/// `instMonadGetVarM`'s `getVar x` (`_lam_0`): `(s.state.vars[x]!, s)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadGetVarM._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn comm_ring_get_var(_m: &mut MetaM<'_>, _inh: &Obj, x: &Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let vars = field(&field(&field(&s, 1), 0), 0);
    let v = crate::grind::ac::denote_expr::vars_get_bang(&vars, &Nat::from_obj(x.clone()));
    Ok(pair(lean_obj::Value::into_obj(v), s))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio_redarg() -> lean_obj::Obj = "l_instMonadEIO___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_PP_0__Lean_Meta_Grind_Arith_CommRing_instMonadCommRingM___lam__0___boxed" / 7;
        pap fn p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_PP_0__Lean_Meta_Grind_Arith_CommRing_instMonadCommRingM___lam__1___boxed" / 7;
        pap fn p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringstatem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_PP_0__Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateM___lam__0___boxed" / 7;
        pap fn p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringstatem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_PP_0__Lean_Meta_Grind_Arith_CommRing_instMonadCommRingStateM___lam__1___boxed" / 7;
        pap fn p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadgetvarm_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Arith_CommRing_PP_0__Lean_Meta_Grind_Arith_CommRing_instMonadGetVarM___lam__0___boxed" / 8;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_statet_bind_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::global! {
        pub static G_L_LEAN_INSTINHABITEDEXPR: lean_obj::Obj = "l_Lean_instInhabitedExpr";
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
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_lam_0_boxed_0());
        let x_28 = obj(p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_lam_1_boxed_0());
        let x_29 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_6();
        let x_30 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_7();
        let x_31 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_32 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_33 = ctor(0, [x_31.clone(), x_32.clone()], 0).finish();
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_35 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_36 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_43 = ctor(0, [x_33.clone(), x_29.clone(), x_36.clone(), x_35.clone(), x_34.clone()], 0).finish();
        let x_37 = x_43.clone();
        let x_42 = ctor(0, [x_37.clone(), x_30.clone()], 0).finish();
        let x_38 = x_42.clone();
        let x_39 = obj(p_l_statet_get_3(boxed(0), boxed(0), x_38.clone()));
        let x_40 = obj(p_l_statet_bind_7(boxed(0), boxed(0), x_38.clone(), boxed(0), boxed(0), x_39.clone(), x_27.clone()));
        ctor(0, [x_40.clone(), x_28.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_1 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_1" = {
        let x_1 = f_l_instmonadeio_redarg();
        f_l_statereft_x27_instmonad_redarg(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_2 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_2" = {
        obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_3 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_3" = {
        obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_6 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_6" = {
        obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_7 "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingM._closed_7" = {
        obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingStateM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.PP")] pub c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringstatem "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadCommRingStateM" = {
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
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringstatem_lam_0_boxed_0());
        let x_28 = obj(p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringstatem_lam_1_boxed_0());
        let x_29 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_6();
        let x_30 = c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadcommringm_closed_7();
        let x_31 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_32 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_33 = ctor(0, [x_31.clone(), x_32.clone()], 0).finish();
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_35 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_36 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_43 = ctor(0, [x_33.clone(), x_29.clone(), x_36.clone(), x_35.clone(), x_34.clone()], 0).finish();
        let x_37 = x_43.clone();
        let x_42 = ctor(0, [x_37.clone(), x_30.clone()], 0).finish();
        let x_38 = x_42.clone();
        let x_39 = obj(p_l_statet_get_3(boxed(0), boxed(0), x_38.clone()));
        let x_40 = obj(p_l_statet_bind_7(boxed(0), boxed(0), x_38.clone(), boxed(0), boxed(0), x_39.clone(), x_27.clone()));
        ctor(0, [x_40.clone(), x_28.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadGetVarM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.PP")] pub c_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadgetvarm "_private.Lean.Meta.Tactic.Grind.Arith.CommRing.PP.0.Lean.Meta.Grind.Arith.CommRing.instMonadGetVarM" = {
        let v2163_x_1 = G_L_LEAN_INSTINHABITEDEXPR.get().clone();
        obj(p_l_private_lean_meta_tactic_grind_arith_commring_pp_0_lean_meta_grind_arith_commring_instmonadgetvarm_lam_0_boxed_1(v2163_x_1.clone()))
    } }
}
