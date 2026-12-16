//! The solver monads' class instances (`src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`, `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SemiringM.lean`, `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommSemiringM.lean`): each `instance : MonadX M where getX := M.getX; modifyX :=
//! M.modifyX` is a two-field dictionary of closures over the (ported) functions, built once from
//! `import!` paps (spec 002 FR16; PORTING.md's instance objects).

use lean_obj::{LeanLazy, Obj, Value};

mod paps {
    lean_obj::import! {
        pub pap fn ring_get_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed" / 12;
        pub pap fn ring_modify_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed" / 13;
        pub pap fn semiring_get_comm_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getCommSemiring___boxed" / 12;
        pub pap fn semiring_modify_comm_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifyCommSemiring___boxed" / 13;
        pub pap fn semiring_get_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getCommRing___boxed" / 12;
        pub pap fn semiring_modify_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifyCommRing___boxed" / 13;
        pub pap fn nc_ring_get_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing___boxed" / 12;
        pub pap fn nc_ring_modify_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___boxed" / 13;
        pub pap fn nc_semiring_get_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___boxed" / 12;
        pub pap fn nc_semiring_modify_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___boxed" / 13;
    }
    // The states split from their structures in v4.36 (spec 036 FR4: v4.35 has no such functions).
    slean_version::if_ge_4_36! {
        lean_obj::import! {
            pub pap fn ring_get_comm_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed" / 12;
            pub pap fn ring_modify_comm_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed" / 13;
            pub pap fn semiring_get_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getSemiringState___boxed" / 12;
            pub pap fn semiring_modify_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___boxed" / 13;
            pub pap fn nc_ring_get_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___boxed" / 12;
            pub pap fn nc_ring_modify_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___boxed" / 13;
            pub pap fn nc_semiring_get_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___boxed" / 12;
            pub pap fn nc_semiring_modify_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___boxed" / 13;
        }
    }
}

/// A two-field class dictionary `{ get, modify }`.
fn dict2(get: lean_obj::closure::Closure, modify: lean_obj::closure::Closure) -> Obj {
    Obj::new_ctor(0, [get.into_obj(), modify.into_obj()], 0).finish()
}

macro_rules! instances {
    ($( $(#[$doc:meta])* $name:ident = ($get:ident, $modify:ident); )*) => {
        $(
            $(#[$doc])*
            pub fn $name() -> Obj {
                static V: LeanLazy<Obj> = LeanLazy::new(|| dict2(paps::$get(), paps::$modify()));
                V.get().clone()
            }
        )*
    };
}

instances! {
    /// `instMonadCommRingRingM`: `⟨RingM.getCommRing, RingM.modifyCommRing⟩`.
    inst_monad_comm_ring_ring_m = (ring_get_comm_ring, ring_modify_comm_ring);
    /// `instMonadCommSemiringSemiringM`.
    inst_monad_comm_semiring_semiring_m = (semiring_get_comm_semiring, semiring_modify_comm_semiring);
    /// `instMonadCommRingSemiringM`.
    inst_monad_comm_ring_semiring_m = (semiring_get_comm_ring, semiring_modify_comm_ring);
    /// `instMonadRingNonCommRingM`.
    inst_monad_ring_non_comm_ring_m = (nc_ring_get_ring, nc_ring_modify_ring);
    /// `instMonadSemiringNonCommSemiringM`.
    inst_monad_semiring_non_comm_semiring_m = (nc_semiring_get_semiring, nc_semiring_modify_semiring);
}
// The state instances (v4.36: spec 036 FR4).
slean_version::if_ge_4_36! {
    instances! {
        /// `instMonadCommRingStateRingM`: `⟨RingM.getCommRingState, RingM.modifyCommRingState⟩`.
        inst_monad_comm_ring_state_ring_m = (ring_get_comm_ring_state, ring_modify_comm_ring_state);
        /// `instMonadSemiringStateSemiringM`.
        inst_monad_semiring_state_semiring_m = (semiring_get_semiring_state, semiring_modify_semiring_state);
        /// `instMonadRingStateNonCommRingM`.
        inst_monad_ring_state_non_comm_ring_m = (nc_ring_get_ring_state, nc_ring_modify_ring_state);
        /// `instMonadSemiringStateNonCommSemiringM`.
        inst_monad_semiring_state_non_comm_semiring_m = (nc_semiring_get_semiring_state, nc_semiring_modify_semiring_state);
    }
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadGetStruct M where getStruct := M.getStruct` (a one-field class: the closure)
// for AC's ACM, linarith's LinearM and OfNatModuleM.
// ---------------------------------------------------------------------------------------------

mod get_struct_paps {
    lean_obj::import! {
        pub pap fn acm_get_struct() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_ACM_getStruct___boxed" / 12;
        pub pap fn linear_m_get_struct() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct___boxed" / 12;
        pub pap fn of_nat_module_m_get_struct() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct___boxed" / 12;
    }
}

/// `AC.instMonadGetStructACM` (`AC/Util.lean`): `⟨ACM.getStruct⟩`, built once.
pub fn inst_monad_get_struct_acm() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| get_struct_paps::acm_get_struct().into_obj());
    V.get().clone()
}

/// `Linear.instMonadGetStructLinearM` (`Linear/LinearM.lean`): `⟨LinearM.getStruct⟩`, built once.
pub fn inst_monad_get_struct_linear_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| get_struct_paps::linear_m_get_struct().into_obj());
    V.get().clone()
}

/// `Linear.instMonadGetStructOfNatModuleM` (`Linear/OfNatModule.lean`): `⟨OfNatModuleM.getStruct⟩`,
/// built once.
pub fn inst_monad_get_struct_of_nat_module_m() -> Obj {
    static V: LeanLazy<Obj> =
        LeanLazy::new(|| get_struct_paps::of_nat_module_m_get_struct().into_obj());
    V.get().clone()
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadCanon M where canonExpr e := do shareCommon (← canon e); synthInstance? e :=
// Grind.synthInstance? e` for the solver monads: the two lambdas ported, the dictionary over
// their paps.
// ---------------------------------------------------------------------------------------------

use lean_types::monad::GoalM;

/// `canonExpr e`: `shareCommon (← canon e)`.
fn canon_expr(g: &mut GoalM<'_>, e: Obj) -> crate::handles::Res<Obj> {
    let e = slean_sym::canon::sym_canon(
        crate::handles::sym(g),
        lean_types::lean::expr::Expr::from_obj(e),
    )?;
    Ok(slean_sym::sym_m::share_common(crate::handles::sym(g), e)?.into_obj())
}

/// `synthInstance? e`: `Sym.synthInstance? e`.
fn synth_instance_q(g: &mut GoalM<'_>, e: Obj) -> crate::handles::Res<Obj> {
    Ok(slean_sym::synth_instance::synth_instance_q(
        crate::handles::sym(g),
        lean_types::lean::expr::Expr::from_obj(e),
    )?
    .into_obj())
}

macro_rules! canon_instances {
    ($( $(#[$doc:meta])* $monad:ty => $lam0:ident, $lam1:ident, $inst:ident, $sym0:literal, $sym1:literal; )*) => {
        $(
            /// `canonExpr`'s lambda.
            pub fn $lam0(m: &mut $monad, e: Obj) -> crate::handles::Res<Obj> {
                canon_expr(m.inner_mut(), e)
            }
            /// `synthInstance?`'s lambda.
            pub fn $lam1(m: &mut $monad, e: Obj) -> crate::handles::Res<Obj> {
                synth_instance_q(m.inner_mut(), e)
            }
            $(#[$doc])*
            pub fn $inst() -> Obj {
                lean_obj::import! {
                    pap fn canon_lam() -> lean_obj::closure::Closure = $sym0 / 13;
                    pap fn synth_lam() -> lean_obj::closure::Closure = $sym1 / 13;
                }
                static V: LeanLazy<Obj> = LeanLazy::new(|| dict2(canon_lam(), synth_lam()));
                V.get().clone()
            }
        )*
    };
}

canon_instances! {
    /// `instMonadCanonRingM`, built once.
    lean_types::monad::RingM<'_> => entry_canon_ring_lam0, entry_canon_ring_lam1, inst_monad_canon_ring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed";
    /// `instMonadCanonSemiringM`, built once.
    lean_types::monad::SemiringM<'_> => entry_canon_semiring_lam0, entry_canon_semiring_lam1, inst_monad_canon_semiring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonSemiringM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonSemiringM___lam__1___boxed";
    /// `instMonadCanonNonCommRingM`, built once.
    lean_types::monad::NonCommRingM<'_> => entry_canon_nc_ring_lam0, entry_canon_nc_ring_lam1, inst_monad_canon_non_comm_ring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommRingM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommRingM___lam__1___boxed";
    /// `instMonadCanonNonCommSemiringM`, built once.
    lean_types::monad::NonCommSemiringM<'_> => entry_canon_nc_semiring_lam0, entry_canon_nc_semiring_lam1, inst_monad_canon_non_comm_semiring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1___boxed";
    /// `Linear.instMonadCanonLinearM`, built once.
    lean_types::monad::LinearM<'_> => entry_canon_linear_lam0, entry_canon_linear_lam1, inst_monad_canon_linear_m,
        "l_Lean_Meta_Grind_Arith_Linear_instMonadCanonLinearM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_Linear_instMonadCanonLinearM___lam__1___boxed";
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadSetTermId M where setTermId e := setTermMId e` (a one-field class: the
// closure over its lambda).
// ---------------------------------------------------------------------------------------------

macro_rules! set_term_id_instances {
    ($( $(#[$doc:meta])* $monad:ty => $lam:ident, $inst:ident, $f:path, $sym:literal; )*) => {
        $(
            /// `setTermId`'s lambda.
            pub fn $lam(m: &mut $monad, e: Obj) -> crate::handles::Res<Obj> {
                $f(m, lean_types::lean::expr::Expr::from_obj(e))?;
                Ok(Obj::boxed(0))
            }
            $(#[$doc])*
            pub fn $inst() -> Obj {
                lean_obj::import! {
                    pap fn lam() -> lean_obj::closure::Closure = $sym / 13;
                }
                static V: LeanLazy<Obj> = LeanLazy::new(|| lam().into_obj());
                V.get().clone()
            }
        )*
    };
}

set_term_id_instances! {
    /// `instMonadSetTermIdRingM`, built once.
    lean_types::monad::RingM<'_> => entry_set_term_id_ring_lam, inst_monad_set_term_id_ring_m,
        crate::arith::comm_ring::ring_m::set_term_ring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed";
    /// `instMonadSetTermIdSemiringM`, built once.
    lean_types::monad::SemiringM<'_> => entry_set_term_id_semiring_lam, inst_monad_set_term_id_semiring_m,
        crate::arith::comm_ring::semiring_m::set_term_semiring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdSemiringM___lam__0___boxed";
    /// `instMonadSetTermIdNonCommRingM`, built once.
    lean_types::monad::NonCommRingM<'_> => entry_set_term_id_nc_ring_lam, inst_monad_set_term_id_non_comm_ring_m,
        crate::arith::comm_ring::non_comm::set_term_non_comm_ring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommRingM___lam__0___boxed";
    /// `instMonadSetTermIdNonCommSemiringM`, built once.
    lean_types::monad::NonCommSemiringM<'_> => entry_set_term_id_nc_semiring_lam, inst_monad_set_term_id_non_comm_semiring_m,
        crate::arith::comm_ring::non_comm::set_term_non_comm_semiring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0___boxed";
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadRing LinearM where getRing := LinearM.getRing; modifyRing f := withRingM do
// Sym.Arith.modifyRing f` (`Linear/LinearM.lean`).
// ---------------------------------------------------------------------------------------------

/// `instMonadRingLinearM`'s `modifyRing` lambda: `fun f => withRingM do Sym.Arith.modifyRing f`,
/// where `Sym.Arith.modifyRing f` in `RingM` is `modifyCommRing fun s => { s with toRing := f
/// s.toRing }` (`Sym/Arith/MonadRing.lean`'s instance from `MonadCommRing`).
pub fn entry_monad_ring_linear_modify_lam(
    m: &mut lean_types::monad::LinearM<'_>,
    f: Obj,
) -> crate::handles::Res<Obj> {
    use lean_types::lean::meta::sym::arith::types::{CommRingApi, Ring};
    crate::arith::linear::linear_m::with_ring_m(m, |r| {
        crate::arith::comm_ring::ring_m::modify_comm_ring(r, |cr| {
            let ring = Ring::from_obj(
                lean_obj::closure::Closure::cast_ref(&f).apply1(cr.to_ring().clone().into_obj()),
            );
            cr.with_to_ring(ring)
        });
        Ok(())
    })?;
    Ok(Obj::boxed(0))
}

mod monad_ring_linear_paps {
    lean_obj::import! {
        pub pap fn get_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_LinearM_getRing___boxed" / 12;
        pub pap fn modify_lam() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadRingLinearM___lam__1___boxed" / 13;
    }
}

/// `Linear.instMonadRingLinearM`, built once.
pub fn inst_monad_ring_linear_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        dict2(
            monad_ring_linear_paps::get_ring(),
            monad_ring_linear_paps::modify_lam(),
        )
    });
    V.get().clone()
}

/// `instMonadRingStateLinearM`'s `fun s => pure s.toRingState` (`_lam_0`, at `RingM`).
pub fn entry_ring_state_linear_get_k(
    _m: &mut lean_types::monad::RingM<'_>,
    s: &Obj,
) -> crate::handles::Res<Obj> {
    Ok(s.ctor().expect("CommRingState").field(0).clone())
}

/// `instMonadRingStateLinearM`'s `modifyRingState f` (`_lam_2`): `withRingM` over
/// `modifyCommRingState fun s => { s with toRingState := f s.toRingState }`.
pub fn entry_ring_state_linear_modify(
    m: &mut lean_types::monad::LinearM<'_>,
    f: Obj,
) -> crate::handles::Res<Obj> {
    use crate::arith::comm_ring::types::{
        CompatRingState as RingState, comm_ring_state_to_ring, comm_ring_state_with_to_ring,
    };
    crate::arith::linear::linear_m::with_ring_m(m, |r| {
        crate::arith::comm_ring::types::modify_comm_ring_state(r, |s| {
            let rs = RingState::from_obj(
                lean_obj::closure::Closure::cast_ref(&f)
                    .apply1(comm_ring_state_to_ring(&s).clone().into_obj()),
            );
            comm_ring_state_with_to_ring(s, rs)
        });
        Ok(())
    })?;
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadGetVar M where getVar x := return (← getRingState).vars[x]!` for RingM and
// NonCommRingM: the lambda takes `Inhabited Expr` (for `[x]!`), fixed in the closure.
// ---------------------------------------------------------------------------------------------

/// `vars[x]!`: the element, or `panic!`'s default (`getElem!`'s out-of-bounds message).
fn vars_get_bang(
    inst: &Obj,
    vars: &lean_types::lean::data::persistent_array::PersistentArray<lean_types::lean::expr::Expr>,
    x: &Obj,
) -> Obj {
    use lean_containers::PersistentArrayExt;
    match lean_obj::Nat::cast_ref(x)
        .to_small()
        .and_then(|i| vars.get(i))
    {
        Some(v) => v.clone().into_obj(),
        None => slean_init::core_data::init::prelude::panic(
            lean_types::init::prelude::Inhabited::<Obj>::cast_ref(inst),
            lean_obj::LString::new("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
        ),
    }
}

/// `instMonadGetVarRingM`'s lambda (`RingM`'s `getRingState` is `MonadCommRingState`'s
/// `toRingState`).
pub fn entry_get_var_ring_lam(
    m: &mut lean_types::monad::RingM<'_>,
    inst: &Obj,
    x: &Obj,
) -> crate::handles::Res<Obj> {
    let s = crate::arith::comm_ring::ring_m::get_comm_ring_state(m)?;
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(crate::arith::comm_ring::types::comm_ring_state_vars(&s));
    Ok(vars_get_bang(inst, vars, x))
}

/// `instMonadGetVarNonCommRingM`'s lambda.
pub fn entry_get_var_nc_ring_lam(
    m: &mut lean_types::monad::NonCommRingM<'_>,
    inst: &Obj,
    x: &Obj,
) -> crate::handles::Res<Obj> {
    use crate::arith::comm_ring::types::CompatRingStateApi as _;
    let s = crate::arith::comm_ring::non_comm::nc_get_ring_state(m)?;
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(s.vars());
    Ok(vars_get_bang(inst, vars, x))
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
mod get_var_paps {
    lean_obj::import! {
        pub pap fn ring_lam(inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarRingM___lam__0___boxed" / 14;
        pub pap fn nc_ring_lam(inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadGetVarNonCommRingM___lam__0___boxed" / 14;
    }
}
}

fn inst_inhabited_expr() -> Obj {
    slean_data::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .clone()
        .into_obj()
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadGetVarRingM` (a one-field class: the closure), built once.
pub fn inst_monad_get_var_ring_m() -> Obj {
    static V: LeanLazy<Obj> =
        LeanLazy::new(|| get_var_paps::ring_lam(inst_inhabited_expr()).into_obj());
    V.get().clone()
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadGetVarNonCommRingM`, built once.
pub fn inst_monad_get_var_non_comm_ring_m() -> Obj {
    static V: LeanLazy<Obj> =
        LeanLazy::new(|| get_var_paps::nc_ring_lam(inst_inhabited_expr()).into_obj());
    V.get().clone()
}
}

/// `Linear.instMonadGetVarLinearM`'s lambda: `getVar x := return (← getRingState).vars[x]!`, where
/// `LinearM`'s `getRingState` is `withRingM getRingState`. Its first parameter (the compiled
/// instance's `getRingState` closure) is not needed here.
pub fn entry_get_var_linear_lam(
    m: &mut lean_types::monad::LinearM<'_>,
    _get_ring_state: Obj,
    inst: &Obj,
    x: &Obj,
) -> crate::handles::Res<Obj> {
    let s = crate::arith::linear::linear_m::with_ring_m(m, |r| {
        crate::arith::comm_ring::ring_m::get_comm_ring_state(r)
    })?;
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(crate::arith::comm_ring::types::comm_ring_state_vars(&s));
    Ok(vars_get_bang(inst, vars, x))
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
mod get_var_linear_paps {
    lean_obj::import! {
        pub pap fn lam(get_ring_state: lean_obj::Obj, inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_instMonadGetVarLinearM___lam__1___boxed" / 15;
    }
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `Linear.instMonadGetVarLinearM`, built once (the lambda's unused closure parameter fixed to a
/// unit placeholder).
pub fn inst_monad_get_var_linear_m() -> Obj {
    static V: LeanLazy<Obj> =
        LeanLazy::new(|| get_var_linear_paps::lam(Obj::boxed(0), inst_inhabited_expr()).into_obj());
    V.get().clone()
}
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadMkVar RingM where mkVar e := do unless (← alreadyInternalized e) do throwError
// …; mkVarCore e` (`RingM.lean`). The compiled lambda takes five instance dictionaries the port
// does not need (it calls `RingM`'s operations directly), fixed in the closure.
// ---------------------------------------------------------------------------------------------

/// `mkVarCore e` at `RingM`: `e`'s variable, created (and the term marked) on first use.
pub fn ring_mk_var_core(
    m: &mut lean_types::monad::RingM<'_>,
    e: lean_types::lean::expr::Expr,
) -> crate::handles::Res<lean_obj::Nat> {
    use crate::arith::comm_ring::types::{
        CompatRingStateApi as _, comm_ring_state_to_ring, comm_ring_state_with_to_ring,
    };
    use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::expr::Expr;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    let s = crate::arith::comm_ring::ring_m::get_comm_ring_state(m)?;
    let rs = comm_ring_state_to_ring(&s);
    let key = ExprPtr::mk(e.clone());
    if let Some(var) =
        PersistentHashMap::<ExprPtr, lean_obj::Nat>::cast_ref(rs.var_map()).find(&key)
    {
        return Ok(var.clone());
    }
    let var = lean_obj::Nat::from_u64(PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(
        rs.vars(),
    )) as u64);
    let (e2, var2) = (e.clone(), var.clone());
    crate::arith::comm_ring::types::modify_comm_ring_state(m, move |s| {
        let rs = comm_ring_state_to_ring(&s).clone();
        let vars = PersistentArray::<Expr>::cast_ref(rs.vars())
            .clone()
            .push(e2.clone());
        let map = PersistentHashMap::<ExprPtr, lean_obj::Nat>::cast_ref(rs.var_map())
            .clone()
            .insert(ExprPtr::mk(e2), var2);
        comm_ring_state_with_to_ring(
            s,
            rs.with_vars(vars.into_obj()).with_var_map(map.into_obj()),
        )
    });
    crate::arith::comm_ring::ring_m::set_term_ring_id(m, e.clone())?;
    crate::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(var)
}

/// `instMonadMkVarRingM`'s lambda: `mkVar e`.
pub fn entry_mk_var_ring_lam(
    m: &mut lean_types::monad::RingM<'_>,
    _monad: Obj,
    _monad_error: Obj,
    _f: Obj,
    _monad_ring_state: Obj,
    _set_term_id: Obj,
    e: Obj,
) -> crate::handles::Res<Obj> {
    let e = lean_types::lean::expr::Expr::from_obj(e);
    if !crate::goal_types::already_internalized(m.inner_mut(), &e)? {
        let msg = slean_core::m!(
            "`grind` internal error, ring term has not been internalized",
            slean_core::rt::message::indent_expr(&e)
        );
        return crate::handles::throw_error(m.inner_mut(), msg);
    }
    Ok(ring_mk_var_core(m, e)?.into_obj())
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
mod mk_var_paps {
    lean_obj::import! {
        pub pap fn ring_lam(a: lean_obj::Obj, b: lean_obj::Obj, c: lean_obj::Obj, d: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarRingM___lam__0___boxed" / 18;
    }
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadMkVarRingM` (a one-field class: the closure), built once; the lambda's five
/// dictionary parameters are unit placeholders.
pub fn inst_monad_mk_var_ring_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let u = || Obj::boxed(0);
        mk_var_paps::ring_lam(u(), u(), u(), u(), u()).into_obj()
    });
    V.get().clone()
}
}

/// `mkVarCore`/`mkSVarCore`'s lookup over a state's `vars`/`varMap`: `Ok` with `e`'s known
/// variable, or `Err` with the next one.
fn var_core_step(
    vars: &Obj,
    var_map: &Obj,
    e: &lean_types::lean::expr::Expr,
) -> Result<lean_obj::Nat, lean_obj::Nat> {
    use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    if let Some(var) =
        PersistentHashMap::<ExprPtr, lean_obj::Nat>::cast_ref(var_map).find(&ExprPtr::mk(e.clone()))
    {
        return Ok(var.clone());
    }
    Err(lean_obj::Nat::from_u64(
        PersistentArrayExt::size(PersistentArray::<lean_types::lean::expr::Expr>::cast_ref(
            vars,
        )) as u64,
    ))
}

/// `vars.push e`, `varMap.insert { expr := e } var` (as objects).
fn var_core_insert(
    vars: &Obj,
    var_map: &Obj,
    e: lean_types::lean::expr::Expr,
    var: lean_obj::Nat,
) -> (Obj, Obj) {
    use lean_containers::{PersistentArrayExt, PersistentHashMapExt};
    use lean_types::lean::data::persistent_array::PersistentArray;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    let v = PersistentArray::<lean_types::lean::expr::Expr>::cast_ref(vars)
        .clone()
        .push(e.clone());
    let mm = PersistentHashMap::<ExprPtr, lean_obj::Nat>::cast_ref(var_map)
        .clone()
        .insert(ExprPtr::mk(e), var);
    (v.into_obj(), mm.into_obj())
}

fn throw_not_internalized(
    g: &mut lean_types::monad::GoalM<'_>,
    what: &str,
    e: &lean_types::lean::expr::Expr,
) -> crate::handles::Res<Obj> {
    let msg = slean_core::m!(
        format!("`grind` internal error, {what} term has not been internalized").as_str(),
        slean_core::rt::message::indent_expr(e)
    );
    crate::handles::throw_error(g, msg)
}

/// `instMonadMkVarSemiringM`'s lambda: `mkVar e` (`mkSVarCore` at `SemiringM`).
pub fn entry_mk_var_semiring_lam(
    m: &mut lean_types::monad::SemiringM<'_>,
    _a: Obj,
    _b: Obj,
    _c: Obj,
    _d: Obj,
    _f: Obj,
    e: Obj,
) -> crate::handles::Res<Obj> {
    use crate::arith::comm_ring::types::{
        comm_semiring_state_var_map, comm_semiring_state_vars,
        comm_semiring_state_with_vars_and_map,
    };
    let e = lean_types::lean::expr::Expr::from_obj(e);
    if !crate::goal_types::already_internalized(m.inner_mut(), &e)? {
        return throw_not_internalized(m.inner_mut(), "semiring", &e);
    }
    let s = crate::arith::comm_ring::semiring_m::get_semiring_state(m)?;
    let var = match var_core_step(
        comm_semiring_state_vars(&s),
        comm_semiring_state_var_map(&s),
        &e,
    ) {
        Ok(var) => return Ok(var.into_obj()),
        Err(var) => var,
    };
    let (e2, var2) = (e.clone(), var.clone());
    crate::arith::comm_ring::types::modify_semiring_state(m, move |s| {
        let (v, mm) = var_core_insert(
            comm_semiring_state_vars(&s),
            comm_semiring_state_var_map(&s),
            e2,
            var2,
        );
        comm_semiring_state_with_vars_and_map(s, v, mm)
    });
    crate::arith::comm_ring::semiring_m::set_term_semiring_id(m, e.clone())?;
    crate::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(var.into_obj())
}

/// `instMonadMkVarNonCommRingM`'s lambda: `mkVar e` (`mkVarCore` at `NonCommRingM`).
pub fn entry_mk_var_nc_ring_lam(
    m: &mut lean_types::monad::NonCommRingM<'_>,
    _a: Obj,
    _b: Obj,
    _c: Obj,
    _d: Obj,
    _f: Obj,
    e: Obj,
) -> crate::handles::Res<Obj> {
    use crate::arith::comm_ring::types::CompatRingStateApi as _;
    let e = lean_types::lean::expr::Expr::from_obj(e);
    if !crate::goal_types::already_internalized(m.inner_mut(), &e)? {
        return throw_not_internalized(m.inner_mut(), "ring", &e);
    }
    let s = crate::arith::comm_ring::non_comm::nc_get_ring_state(m)?;
    let var = match var_core_step(s.vars(), s.var_map(), &e) {
        Ok(var) => return Ok(var.into_obj()),
        Err(var) => var,
    };
    let (e2, var2) = (e.clone(), var.clone());
    crate::arith::comm_ring::types::modify_nc_ring_state(m, move |s| {
        let (v, mm) = var_core_insert(s.vars(), s.var_map(), e2, var2);
        s.with_vars(v).with_var_map(mm)
    });
    crate::arith::comm_ring::non_comm::set_term_non_comm_ring_id(m, e.clone())?;
    crate::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(var.into_obj())
}

/// `instMonadMkVarNonCommSemiringM`'s lambda: `mkVar e` (`mkSVarCore` at `NonCommSemiringM`).
pub fn entry_mk_var_nc_semiring_lam(
    m: &mut lean_types::monad::NonCommSemiringM<'_>,
    _a: Obj,
    _b: Obj,
    _c: Obj,
    _d: Obj,
    _f: Obj,
    e: Obj,
) -> crate::handles::Res<Obj> {
    use crate::arith::comm_ring::types::CompatSemiringStateApi as _;
    let e = lean_types::lean::expr::Expr::from_obj(e);
    if !crate::goal_types::already_internalized(m.inner_mut(), &e)? {
        return throw_not_internalized(m.inner_mut(), "semiring", &e);
    }
    let s = crate::arith::comm_ring::non_comm::nc_get_semiring_state(m)?;
    let var = match var_core_step(s.vars(), s.var_map(), &e) {
        Ok(var) => return Ok(var.into_obj()),
        Err(var) => var,
    };
    let (e2, var2) = (e.clone(), var.clone());
    crate::arith::comm_ring::types::modify_nc_semiring_state(m, move |s| {
        let (v, mm) = var_core_insert(s.vars(), s.var_map(), e2, var2);
        s.with_vars(v).with_var_map(mm)
    });
    crate::arith::comm_ring::non_comm::set_term_non_comm_semiring_id(m, e.clone())?;
    crate::solver_ext::entry_mark_term(
        m.inner_mut(),
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(
            crate::lean_globals::lean::meta::tactic::grind::arith::comm_ring::types::RING_EXT
                .get()
                .clone(),
        )),
        e,
    )?;
    Ok(var.into_obj())
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
mod mk_var_paps2 {
    lean_obj::import! {
        pub pap fn semiring_lam(a: lean_obj::Obj, b: lean_obj::Obj, c: lean_obj::Obj, d: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarSemiringM___lam__0___boxed" / 18;
        pub pap fn nc_ring_lam(a: lean_obj::Obj, b: lean_obj::Obj, c: lean_obj::Obj, d: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommRingM___lam__0___boxed" / 18;
        pub pap fn nc_semiring_lam(a: lean_obj::Obj, b: lean_obj::Obj, c: lean_obj::Obj, d: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___boxed" / 18;
    }
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadMkVarSemiringM`, built once (dictionary parameters as unit placeholders).
pub fn inst_monad_mk_var_semiring_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let u = || Obj::boxed(0);
        mk_var_paps2::semiring_lam(u(), u(), u(), u(), u()).into_obj()
    });
    V.get().clone()
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadMkVarNonCommRingM`, built once.
pub fn inst_monad_mk_var_non_comm_ring_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let u = || Obj::boxed(0);
        mk_var_paps2::nc_ring_lam(u(), u(), u(), u(), u()).into_obj()
    });
    V.get().clone()
}
}

// v4.36's instance (spec 036 FR4: v4.35 has not its compiled lambda).
slean_version::if_ge_4_36! {
/// `instMonadMkVarNonCommSemiringM`, built once.
pub fn inst_monad_mk_var_non_comm_semiring_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        let u = || Obj::boxed(0);
        mk_var_paps2::nc_semiring_lam(u(), u(), u(), u(), u()).into_obj()
    });
    V.get().clone()
}
}
