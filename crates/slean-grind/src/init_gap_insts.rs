//! Initializer-computed instances of grind's modules, ported by hand so that each module's
//! initializer has nothing computed left (spec 002 FR46 init-gaps; compiler-ir, from kernel-perf's
//! link-check slice): `Arith.Linear.LinearM`'s `instMonadRingStateLinearM`
//! (src/Lean/Meta/Tactic/Grind/Arith/Linear/LinearM.lean), `AC.PP`'s `instMonadGetStructM`
//! (AC/PP.lean), `Types`' `instInhabitedMethods` (Types.lean), `EMatchDiagnostics`' boxed
//! constant (EMatchDiagnostics.lean) and `Arith.Types`' `instInhabitedState` (Arith/Types.lean).

use lean_obj::closure::Closure;
use lean_obj::{LeanLazy, Obj, Value as _};

lean_obj::import! {
    fn state_ref_t_inst_monad(m: Obj) -> Obj = "l_StateRefT_x27_instMonad___redArg"(m);
    fn reader_t_inst_monad(m: Obj) -> Obj = "l_ReaderT_instMonad___redArg"(m);
    pap fn reader_t_bind(rho: Obj, m: Obj, inst: Obj, a: Obj, b: Obj, x: Obj, f: Obj) -> Closure = "l_ReaderT_bind___boxed" / 8;
    pap fn with_ring_m(a: Obj, x: Obj) -> Closure = "l_Lean_Meta_Grind_Arith_Linear_withRingM___boxed" / 14;
    pap fn get_comm_ring_state() -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed" / 12;
    pap fn modify_comm_ring_state(f: Obj) -> Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed" / 13;
    pap fn get_ring_state_k() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadRingStateLinearM___lam__0___boxed" / 13;
    pap fn set_ring_state(f: Obj) -> Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadRingStateLinearM___lam__1" / 2;
    pap fn modify_ring_state() -> Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadRingStateLinearM___lam__2___boxed" / 13;
}

/// `instMonadRingStateLinearM`: `{ getRingState := withRingM (getCommRingState >>= _lam_0),
/// modifyRingState := _lam_2 }`, the bind at `RingM`'s `Monad` (the compiled code's tower of
/// `StateRefT'`/`ReaderT` instances over `MetaM`'s), built once.
pub fn inst_monad_ring_state_linear_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let e = || Obj::boxed(0);
        let meta = lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone()
            .into_obj();
        let ring = state_ref_t_inst_monad(reader_t_inst_monad(reader_t_inst_monad(
            state_ref_t_inst_monad(reader_t_inst_monad(state_ref_t_inst_monad(meta))),
        )));
        let bind = reader_t_bind(
            e(),
            e(),
            ring,
            e(),
            e(),
            get_comm_ring_state().into_obj(),
            get_ring_state_k().into_obj(),
        );
        let get = with_ring_m(e(), bind.into_obj());
        lean_obj::Shared::new(
            Obj::new_ctor(0, [get.into_obj(), modify_ring_state().into_obj()], 0).finish(),
        )
        .into_inner()
    });
    V.get().clone()
}

/// `getRingState`'s continuation (`instMonadRingStateLinearM._lam_0`): `pure s.toRingState`.
pub fn inst_monad_ring_state_linear_m_lam_0(
    _m: &mut lean_types::monad::RingM<'_>,
    s: &Obj,
) -> crate::handles::Res<Obj> {
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRingState, CommRingStateApi as _,
    };
    Ok(CommRingState::cast_ref(s)
        .to_ring_state()
        .clone()
        .into_obj())
}

/// `fun s => { s with toRingState := f s.toRingState }` (`instMonadRingStateLinearM._lam_1`).
pub fn inst_monad_ring_state_linear_m_lam_1(f: Obj, s: Obj) -> Obj {
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
        CommRingState, CommRingStateApi as _,
    };
    let s = CommRingState::from_obj(s);
    let rs = lean_obj::Value::from_obj(
        Closure::from_obj(f).apply1(s.to_ring_state().clone().into_obj()),
    );
    s.with_to_ring_state(rs).into_obj()
}

/// `modifyRingState f := withRingM do modifyRingState f` (`instMonadRingStateLinearM._lam_2`):
/// `RingM`'s `modifyCommRingState` with `_lam_1 f`, in `withRingM`.
pub fn inst_monad_ring_state_linear_m_lam_2(
    m: &mut lean_types::monad::LinearM<'_>,
    f: Obj,
) -> crate::handles::Res<Obj> {
    crate::arith::linear::linear_m::entry_with_ring_m(
        m,
        modify_comm_ring_state(set_ring_state(f).into_obj()).into_obj(),
    )
}

/// `instInhabitedMethods.default`'s `propagateUp`/`propagateDown` (`_lam_0`):
/// `fun _ => pure ()` (src/Lean/Meta/Tactic/Grind/Types.lean, `Methods`' derived `Inhabited`),
/// the closure the generated `instInhabitedMethods` globals hold.
pub fn inst_inhabited_methods_default_lam_0(
    _m: &mut lean_types::monad::GoalM<'_>,
    _e: &Obj,
) -> crate::handles::Res<Obj> {
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn state_t_get(sigma: Obj, m: Obj, inst: Obj) -> Closure = "l_StateT_get" / 4;
}

/// `Grind.AC.PP`'s `private instance : MonadGetStruct M where getStruct := get` (`M := StateT
/// Struct MetaM`; a one-field class, so the instance is `StateT.get` at `MetaM`'s `Monad`, which
/// the compiled initializer rebuilds inline): `instMonadGetStructM`, built once.
pub fn ac_pp_inst_monad_get_struct_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let meta = lean_calls::lean::meta::basic::INST_MONAD_META_M
            .get()
            .clone()
            .into_obj();
        lean_obj::Shared::new(state_t_get(Obj::boxed(0), Obj::boxed(0), meta).into_obj())
            .into_inner()
    });
    V.get().clone()
}

/// `EMatchDiagnostics`' boxed `0 : USize` of the specialized `get!`'s `panic` (`…spec_4.
/// _boxed_const_1`).
pub fn ematch_diagnostics_get_bang_panic_boxed_const_1() -> Obj {
    use lean_types::BoxedApi as _;
    lean_types::Boxed::<usize>::new(0).into_obj()
}

lean_obj::import! {
    pap fn methods_default_propagate() -> Closure = "l_Lean_Meta_Grind_instInhabitedMethods_default___lam__0___boxed" / 12;
    pap fn eval_tactic_skip() -> Closure = "l_Lean_Meta_Grind_EvalTactic_skip___boxed" / 12;
}

/// `Grind.Types`' `instInhabitedMethods.default` (`Methods`' derived `Inhabited`):
/// `{ propagateUp := fun _ => pure (), propagateDown := fun _ => pure (), evalTactic :=
/// EvalTactic.skip }`, built once.
pub fn inst_inhabited_methods_default() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let p = methods_default_propagate().into_obj();
        lean_obj::Shared::new(
            Obj::new_ctor(0, [p.clone(), p, eval_tactic_skip().into_obj()], 0).finish(),
        )
        .into_inner()
    });
    V.get().clone()
}

/// `Grind.Types`' `instInhabitedMethods`: `⟨instInhabitedMethods.default⟩` (a one-field class).
pub fn inst_inhabited_methods() -> Obj {
    inst_inhabited_methods_default()
}

/// `Arith.Types`' `instInhabitedState.default` (`structure State deriving Inhabited`): `{}`, the
/// field-less `State.mk` (a scalar).
pub fn arith_inst_inhabited_state_default() -> Obj {
    Obj::boxed(0)
}

/// `Arith.Types`' `instInhabitedState`: `⟨instInhabitedState.default⟩` (a one-field class).
pub fn arith_inst_inhabited_state() -> Obj {
    arith_inst_inhabited_state_default()
}
