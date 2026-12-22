//! Generic `MetaM` functions at the instances Lean's specialization cache hands to compiled code
//! downstream (spec 016's downstream targets: Mathlib's objects call these specializations by
//! symbol), hand-ported from their generic declarations' sources (spec 006 DEC-7): each runs the
//! Rust port of the generic function in `MetaM`. Those whose specialization dropped the context it
//! does not read (`_redArg`) take the references they keep and return the `EIO` result.

use crate::meta::basic::MetaOps as _;
use crate::meta::imports::MetaResult;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;

/// `throwError msg` in `MetaM` (Lean/Exception.lean): the message given its full context, at the
/// current reference.
pub fn throw_error(m: &mut MetaM<'_>, msg: Obj) -> MetaResult<Obj> {
    crate::meta::synth_instance::throw_error(m, MessageData::from_obj(msg))
}

/// `forallTelescopeReducing type k whnfType cleanupAnnotations` in `MetaM` (Lean/Meta/Basic.lean):
/// `k` (a `MetaM` closure) on the telescope's free variables and body.
pub fn forall_telescope_reducing(
    m: &mut MetaM<'_>,
    ty: Obj,
    k: Obj,
    whnf_type: u8,
    cleanup: u8,
) -> MetaResult<Obj> {
    m.forall_telescope_reducing(
        Expr::from_obj(ty),
        cleanup != 0,
        whnf_type != 0,
        |m, xs, body| {
            Closure::cast_ref(&k)
                .call(
                    m,
                    vec![LArray::from_vec(xs.to_vec()).into_obj(), body.into_obj()],
                )
                .map_err(Exception::from_obj)
        },
    )
}

/// `withNewMCtxDepth k allowLevelAssignments` in `MetaM` (Lean/Meta/Basic.lean): `k` (a `MetaM`
/// action) one metavariable depth deeper.
pub fn with_new_mctx_depth(
    m: &mut MetaM<'_>,
    k: Obj,
    allow_level_assignments: u8,
) -> MetaResult<Obj> {
    m.with_new_mctx_depth(allow_level_assignments != 0, |m| {
        Closure::cast_ref(&k)
            .call(m, Vec::new())
            .map_err(Exception::from_obj)
    })
}
<<<<<<< branch

/// `addTraceNode oldTraces data ref msg` in `MetaM` (private in Lean/Util/Trace.lean): the traces
/// since `oldTraces` become the children of a `trace` node of `msg`, given the message context,
/// and the node, at `ref`, follows `oldTraces`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.addTraceNode._at_._private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback._at_.Lean.Meta.Simp.discharge?'.spec_4.spec_4._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn add_trace_node(m: &mut MetaM<'_>, old: Obj, data: Obj, r: Obj, msg: Obj) -> MetaResult<Obj> {
    crate::core::rt::trace::add_trace_node(
        m,
        lean_types::lean::data::persistent_array::PersistentArray::from_obj(old),
        lean_types::lean::message::TraceData::from_obj(data),
        Syntax::from_obj(r),
        MessageData::from_obj(msg),
    )?;
    Ok(Obj::boxed(0))
}

/// `instantiateMVars e` at `MetaM`'s metavariable context, as specializations that kept only the
/// `Meta.State` reference take it (Lean/MetavarContext.lean: `e` itself without metavariables,
/// else `instantiateMVarsCore` and the context it leaves).
#[lean_obj::lean_export(
    "Lean.instantiateMVars._at_.Lean.Meta.Simp.dischargeEqnThmHypothesis?.spec_1._redArg",
    world,
    boxed
)]
pub fn instantiate_mvars_by_state_ref(e: Obj, state: &Obj) -> Obj {
    #[allow(unused_imports)]
    use crate::core::rt::views::*;
    use lean_types::lean::meta::basic::State;
    let e = Expr::from_obj(e);
    if !e.has_mvar() {
        return eio_ok(e.into_obj());
    }
    let r = LeanRef::<State>::new(state.clone()).expect("the Meta.State reference");
    let s = r.get();
    let p = crate::meta::imports::instantiate_mvars_core(s.mctx().clone(), e);
    r.set(s.with_mctx(p.snd().clone()));
    eio_ok(p.fst().clone().into_obj())
}

/// `mvarId.assign val` at `MetaM`'s metavariable context, as specializations that kept only the
/// `Meta.State` reference take it (Lean/MetavarContext.lean: the assignment added to
/// `eAssignment`).
#[lean_obj::lean_export(
    "Lean.MVarId.assign._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalAlt.spec_1._redArg",
    world,
    boxed
)]
pub fn mvar_id_assign_by_state_ref(mvar_id: Obj, val: Obj, state: &Obj) -> Obj {
    use lean_types::lean::meta::basic::{State, StateApi as _};
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let r = LeanRef::<State>::new(state.clone()).expect("the Meta.State reference");
    r.modify(|s| {
        let mctx = s.mctx().clone();
        let a = mctx.e_assignment().clone().insert(
            lean_types::lean::expr::MVarId::from_obj(mvar_id),
            Expr::from_obj(val),
        );
        s.with_mctx(mctx.with_e_assignment(a))
    });
    eio_ok(Obj::boxed(0))
}

/// `getResetTraces` as specializations that kept only the `Core.State` reference take it
/// (private in Lean/Util/Trace.lean): the traces so far, the state's emptied.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.getResetTraces._at_.Lean.Meta.Simp.discharge?'.spec_2._redArg",
    world,
    boxed
)]
pub fn get_reset_traces_by_state_ref(state: &Obj) -> Obj {
    use lean_types::lean::core_m::{State, StateApi as _};
    use lean_types::lean::util::trace::TraceStateApi as _;
    let r = LeanRef::<State>::new(state.clone()).expect("the Core.State reference");
    let s = r.get();
    let ts = s.trace_state().clone();
    let old = ts.traces().clone();
    r.set(s.with_trace_state(ts.with_traces(crate::core::rt::imports::persistent_array_empty())));
    eio_ok(old.into_obj())
}

/// `MonadExcept.ofExcept x` in an `EIO Exception` monad (Init/Prelude.lean: `pure a` for
/// `.ok a`, `throw e` for `.error e`; `Except.error` is constructor 0).
#[lean_obj::lean_export(
    "MonadExcept.ofExcept._at_._private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback._at_.Lean.Meta.Simp.discharge?'.spec_4.spec_5._redArg",
    world,
    boxed
)]
pub fn monad_except_of_except(x: Obj) -> Obj {
    let c = x.ctor().expect("an Except");
    let v = c.field(0).clone();
    if c.tag() == 0 {
        eio_error(v)
    } else {
        eio_ok(v)
    }
}
||||||| base

/// `addTraceNode oldTraces data ref msg` in `MetaM` (private in Lean/Util/Trace.lean): the traces
/// since `oldTraces` become the children of a `trace` node of `msg`, given the message context,
/// and the node, at `ref`, follows `oldTraces`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.addTraceNode._at_._private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback._at_.Lean.Meta.Simp.discharge?'.spec_4.spec_4._redArg",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn add_trace_node(m: &mut MetaM<'_>, old: Obj, data: Obj, r: Obj, msg: Obj) -> MetaResult<Obj> {
    crate::core::rt::trace::add_trace_node(
        m,
        lean_types::lean::data::persistent_array::PersistentArray::from_obj(old),
        lean_types::lean::message::TraceData::from_obj(data),
        Syntax::from_obj(r),
        MessageData::from_obj(msg),
    )?;
    Ok(Obj::boxed(0))
}

/// `instantiateMVars e` at `MetaM`'s metavariable context, as specializations that kept only the
/// `Meta.State` reference take it (Lean/MetavarContext.lean: `e` itself without metavariables,
/// else `instantiateMVarsCore` and the context it leaves).
#[lean_obj::lean_export(
    "Lean.instantiateMVars._at_.Lean.Meta.Simp.dischargeEqnThmHypothesis?.spec_1._redArg",
    world,
    boxed
)]
pub fn instantiate_mvars_by_state_ref(e: Obj, state: &Obj) -> Obj {
    #[allow(unused_imports)]
    use crate::core::rt::views::*;
    use lean_types::lean::meta::basic::{State, StateApi as _};
    let e = Expr::from_obj(e);
    if !e.has_mvar() {
        return eio_ok(e.into_obj());
    }
    let r = LeanRef::<State>::new(state.clone()).expect("the Meta.State reference");
    let s = r.get();
    let p = crate::meta::imports::instantiate_mvars_core(s.mctx().clone(), e);
    r.set(s.with_mctx(p.snd().clone()));
    eio_ok(p.fst().clone().into_obj())
}

/// `mvarId.assign val` at `MetaM`'s metavariable context, as specializations that kept only the
/// `Meta.State` reference take it (Lean/MetavarContext.lean: the assignment added to
/// `eAssignment`).
#[lean_obj::lean_export(
    "Lean.MVarId.assign._at_._private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.evalAlt.spec_1._redArg",
    world,
    boxed
)]
pub fn mvar_id_assign_by_state_ref(mvar_id: Obj, val: Obj, state: &Obj) -> Obj {
    use lean_types::lean::meta::basic::{State, StateApi as _};
    use lean_types::lean::metavar_context::MetavarContextApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let r = LeanRef::<State>::new(state.clone()).expect("the Meta.State reference");
    r.modify(|s| {
        let mctx = s.mctx().clone();
        let a = mctx.e_assignment().clone().insert(
            lean_types::lean::expr::MVarId::from_obj(mvar_id),
            Expr::from_obj(val),
        );
        s.with_mctx(mctx.with_e_assignment(a))
    });
    eio_ok(Obj::boxed(0))
}

/// `getResetTraces` as specializations that kept only the `Core.State` reference take it
/// (private in Lean/Util/Trace.lean): the traces so far, the state's emptied.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.getResetTraces._at_.Lean.Meta.Simp.discharge?'.spec_2._redArg",
    world,
    boxed
)]
pub fn get_reset_traces_by_state_ref(state: &Obj) -> Obj {
    use lean_types::lean::core_m::{State, StateApi as _};
    use lean_types::lean::util::trace::TraceStateApi as _;
    let r = LeanRef::<State>::new(state.clone()).expect("the Core.State reference");
    let s = r.get();
    let ts = s.trace_state().clone();
    let old = ts.traces().clone();
    r.set(s.with_trace_state(ts.with_traces(crate::core::rt::imports::persistent_array_empty())));
    eio_ok(old.into_obj())
}

/// `MonadExcept.ofExcept x` in an `EIO Exception` monad (Init/Prelude.lean: `pure a` for
/// `.ok a`, `throw e` for `.error e`; `Except.error` is constructor 0).
#[lean_obj::lean_export(
    "MonadExcept.ofExcept._at_._private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback._at_.Lean.Meta.Simp.discharge?'.spec_4.spec_5._redArg",
    world,
    boxed
)]
pub fn monad_except_of_except(x: Obj) -> Obj {
    let c = x.ctor().expect("an Except");
    let v = c.field(0).clone();
    if c.tag() == 0 {
        eio_error(v)
    } else {
        eio_ok(v)
    }
}
=======
>>>>>>> main
