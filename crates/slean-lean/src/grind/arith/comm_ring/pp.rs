//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring solver's state as trace messages
//! (basis and disequalities per ring) and the step-threshold note.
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
use lean_containers::PersistentArrayExt;
use lean_obj::{LArray, Nat, Obj};
use lean_types::init::grind::config::{Config, ConfigApi};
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

crate::name! {
    BASIS = "basis",
    DISEQS = "diseqs",
    RING = "ring",
    LIMIT = "limit",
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
            None => slean_version::if_else_ge_4_36!({
                None
            } else {
                crate::grind::main_result::get_last_rings_v435().get(i).cloned()
            }),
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

/// `addThresholdMessage goal c msgs`: the note that the ring step limit was reached.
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
pub fn comm_ring_get(_m: &mut MetaM<'_>, s: Obj, sigma: Obj) -> Res<Obj> {
    Ok(pair(field(&s, 0), sigma))
}

/// `instMonadCommRingM`'s `modifyCommRing f` (`_lam_1`): `((), { s with ring := f s.ring })`.
pub fn comm_ring_modify(_m: &mut MetaM<'_>, f: Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let ring = lean_obj::closure::Closure::from_obj(f).apply(vec![field(&s, 0)]);
    Ok(pair(unit(), pair(ring, field(&s, 1))))
}

/// `instMonadCommRingStateM`'s `fun s σ => pure (s.state, σ)` (`_lam_0`).
pub fn comm_ring_state_get(_m: &mut MetaM<'_>, s: Obj, sigma: Obj) -> Res<Obj> {
    Ok(pair(field(&s, 1), sigma))
}

/// `instMonadCommRingStateM`'s `modifyCommRingState f` (`_lam_1`): `((), { s with state := f
/// s.state })`.
pub fn comm_ring_state_modify(_m: &mut MetaM<'_>, f: Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let state = lean_obj::closure::Closure::from_obj(f).apply(vec![field(&s, 1)]);
    Ok(pair(unit(), pair(field(&s, 0), state)))
}

/// `instMonadGetVarM`'s `getVar x` (`_lam_0`): `(s.state.vars[x]!, s)`.
pub fn comm_ring_get_var(_m: &mut MetaM<'_>, _inh: &Obj, x: &Obj, s: Obj) -> Res<Obj> {
    use lean_obj::Value as _;
    let vars = field(&field(&field(&s, 1), 0), 0);
    let v = crate::grind::ac::denote_expr::vars_get_bang(&vars, &Nat::from_obj(x.clone()));
    Ok(pair(lean_obj::Value::into_obj(v), s))
}
