//! The solver monads' class instances (`src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SemiringM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommRingM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/CommRing/NonCommSemiringM.lean`,
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/LinearM.lean`, Lean v4.35.0): each `instance :
//! MonadX M where getX := M.getX; modifyX := M.modifyX` is a two-field dictionary of closures over
//! the (ported) functions, built once from `import!` paps (spec 002 FR16).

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
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCommRingRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.RingM")] inst_monad_comm_ring_ring_m = (ring_get_comm_ring, ring_modify_comm_ring);
    /// `instMonadCommSemiringSemiringM`.
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCommSemiringSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM")] inst_monad_comm_semiring_semiring_m = (semiring_get_comm_semiring, semiring_modify_comm_semiring);
    /// `instMonadCommRingSemiringM`.
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCommRingSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM")] inst_monad_comm_ring_semiring_m = (semiring_get_comm_ring, semiring_modify_comm_ring);
    /// `instMonadRingNonCommRingM`.
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadRingNonCommRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommRingM")] inst_monad_ring_non_comm_ring_m = (nc_ring_get_ring, nc_ring_modify_ring);
    /// `instMonadSemiringNonCommSemiringM`.
    #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSemiringNonCommSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommSemiringM")] inst_monad_semiring_non_comm_semiring_m = (nc_semiring_get_semiring, nc_semiring_modify_semiring);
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
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instMonadGetStructACM",
    module = "Lean.Meta.Tactic.Grind.AC.Util"
)]
pub fn inst_monad_get_struct_acm() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| get_struct_paps::acm_get_struct().into_obj());
    V.get().clone()
}

/// `Linear.instMonadGetStructLinearM` (`Linear/LinearM.lean`): `⟨LinearM.getStruct⟩`, built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instMonadGetStructLinearM",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.LinearM"
)]
pub fn inst_monad_get_struct_linear_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| get_struct_paps::linear_m_get_struct().into_obj());
    V.get().clone()
}

/// `Linear.instMonadGetStructOfNatModuleM` (`Linear/OfNatModule.lean`): `⟨OfNatModuleM.getStruct⟩`,
/// built once.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instMonadGetStructOfNatModuleM",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule"
)]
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
fn canon_expr(g: &mut GoalM<'_>, e: Obj) -> crate::grind::handles::Res<Obj> {
    let e = crate::sym::canon::sym_canon(
        crate::grind::handles::sym(g),
        lean_types::lean::expr::Expr::from_obj(e),
    )?;
    Ok(crate::sym::sym_m::share_common(crate::grind::handles::sym(g), e)?.into_obj())
}

/// `synthInstance? e`: `Sym.synthInstance? e`.
fn synth_instance_q(g: &mut GoalM<'_>, e: Obj) -> crate::grind::handles::Res<Obj> {
    Ok(crate::sym::synth_instance::synth_instance_q(
        crate::grind::handles::sym(g),
        lean_types::lean::expr::Expr::from_obj(e),
    )?
    .into_obj())
}

macro_rules! canon_instances {
    ($( $(#[$doc:meta])* $monad:ty => $(#[$lam0_lean:meta])* $lam0:ident, $(#[$lam1_lean:meta])* $lam1:ident, $(#[$inst_lean:meta])* $inst:ident, $sym0:literal, $sym1:literal; )*) => {
        $(
            /// `canonExpr`'s lambda.
            $(#[$lam0_lean])* pub fn $lam0(m: &mut $monad, e: Obj) -> crate::grind::handles::Res<Obj> {
                canon_expr(m.inner_mut(), e)
            }
            /// `synthInstance?`'s lambda.
            $(#[$lam1_lean])* pub fn $lam1(m: &mut $monad, e: Obj) -> crate::grind::handles::Res<Obj> {
                synth_instance_q(m.inner_mut(), e)
            }
            $(#[$doc])*
            $(#[$inst_lean])* pub fn $inst() -> Obj {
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
    lean_types::monad::RingM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonRingM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.RingM", boxed)] entry_canon_ring_lam0, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonRingM._lam_1", via = "Lean.Meta.Grind.Arith.CommRing.RingM", boxed)] entry_canon_ring_lam1, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.RingM")] inst_monad_canon_ring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonRingM___lam__1___boxed";
    /// `instMonadCanonSemiringM`, built once.
    lean_types::monad::SemiringM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonSemiringM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.SemiringM", boxed)] entry_canon_semiring_lam0, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonSemiringM._lam_1", via = "Lean.Meta.Grind.Arith.CommRing.SemiringM", boxed)] entry_canon_semiring_lam1, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM")] inst_monad_canon_semiring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonSemiringM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonSemiringM___lam__1___boxed";
    /// `instMonadCanonNonCommRingM`, built once.
    lean_types::monad::NonCommRingM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommRingM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.NonCommRingM", boxed)] entry_canon_nc_ring_lam0, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommRingM._lam_1", via = "Lean.Meta.Grind.Arith.CommRing.NonCommRingM", boxed)] entry_canon_nc_ring_lam1, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommRingM")] inst_monad_canon_non_comm_ring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommRingM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommRingM___lam__1___boxed";
    /// `instMonadCanonNonCommSemiringM`, built once.
    lean_types::monad::NonCommSemiringM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommSemiringM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM", boxed)] entry_canon_nc_semiring_lam0, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommSemiringM._lam_1", via = "Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM", boxed)] entry_canon_nc_semiring_lam1, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadCanonNonCommSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommSemiringM")] inst_monad_canon_non_comm_semiring_m,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1___boxed";
    /// `Linear.instMonadCanonLinearM`, built once.
    lean_types::monad::LinearM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.instMonadCanonLinearM._lam_0", via = "Lean.Meta.Grind.Arith.Linear.LinearM", boxed)] entry_canon_linear_lam0, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.instMonadCanonLinearM._lam_1", via = "Lean.Meta.Grind.Arith.Linear.LinearM", boxed)] entry_canon_linear_lam1, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.instMonadCanonLinearM", module = "Lean.Meta.Tactic.Grind.Arith.Linear.LinearM")] inst_monad_canon_linear_m,
        "l_Lean_Meta_Grind_Arith_Linear_instMonadCanonLinearM___lam__0___boxed",
        "l_Lean_Meta_Grind_Arith_Linear_instMonadCanonLinearM___lam__1___boxed";
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadSetTermId M where setTermId e := setTermMId e` (a one-field class: the
// closure over its lambda).
// ---------------------------------------------------------------------------------------------

macro_rules! set_term_id_instances {
    ($( $(#[$doc:meta])* $monad:ty => $(#[$lam_lean:meta])* $lam:ident, $(#[$inst_lean:meta])* $inst:ident, $f:path, $sym:literal; )*) => {
        $(
            /// `setTermId`'s lambda.
            $(#[$lam_lean])* pub fn $lam(m: &mut $monad, e: Obj) -> crate::grind::handles::Res<Obj> {
                $f(m, lean_types::lean::expr::Expr::from_obj(e))?;
                Ok(Obj::boxed(0))
            }
            $(#[$doc])*
            $(#[$inst_lean])* pub fn $inst() -> Obj {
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
    lean_types::monad::RingM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdRingM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.RingM", boxed)] entry_set_term_id_ring_lam, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.RingM")] inst_monad_set_term_id_ring_m,
        crate::grind::arith::comm_ring::ring_m::set_term_ring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdRingM___lam__0___boxed";
    /// `instMonadSetTermIdSemiringM`, built once.
    lean_types::monad::SemiringM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdSemiringM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.SemiringM", boxed)] entry_set_term_id_semiring_lam, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM")] inst_monad_set_term_id_semiring_m,
        crate::grind::arith::comm_ring::semiring_m::set_term_semiring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdSemiringM___lam__0___boxed";
    /// `instMonadSetTermIdNonCommRingM`, built once.
    lean_types::monad::NonCommRingM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdNonCommRingM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.NonCommRingM", boxed)] entry_set_term_id_nc_ring_lam, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdNonCommRingM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommRingM")] inst_monad_set_term_id_non_comm_ring_m,
        crate::grind::arith::comm_ring::non_comm::set_term_non_comm_ring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommRingM___lam__0___boxed";
    /// `instMonadSetTermIdNonCommSemiringM`, built once.
    lean_types::monad::NonCommSemiringM<'_> => #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdNonCommSemiringM._lam_0", via = "Lean.Meta.Grind.Arith.CommRing.NonCommSemiringM", boxed)] entry_set_term_id_nc_semiring_lam, #[lean_obj::lean_export("Lean.Meta.Grind.Arith.CommRing.instMonadSetTermIdNonCommSemiringM", module = "Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommSemiringM")] inst_monad_set_term_id_non_comm_semiring_m,
        crate::grind::arith::comm_ring::non_comm::set_term_non_comm_semiring_id,
        "l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0___boxed";
}

// ---------------------------------------------------------------------------------------------
// `instance : MonadRing LinearM where getRing := LinearM.getRing; modifyRing f := do let some
// ringId := (← getStruct).ringId? | throwNotCommRing; RingM.run ringId do modifyRing f`
// (`Linear/LinearM.lean`).
// ---------------------------------------------------------------------------------------------

/// `instMonadRingLinearM`'s `modifyRing` lambda (`_lam_1`): the structure's ring id, then
/// `RingM.run ringId do modifyRing f`, where `modifyRing f` in `RingM` is `modifyCommRing fun s =>
/// { s with toRing := f s.toRing }` (`CommRing/MonadRing.lean`'s instance from `MonadCommRing`);
/// `throwNotCommRing` without a ring id.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instMonadRingLinearM._lam_1",
    via = "Lean.Meta.Grind.Arith.Linear.LinearM",
    boxed
)]
pub fn entry_monad_ring_linear_modify_lam(
    m: &mut lean_types::monad::LinearM<'_>,
    f: Obj,
) -> crate::grind::handles::Res<Obj> {
    use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{CommRingApi, Ring};
    crate::grind::arith::linear::linear_m::with_ring_m(m, |r| {
        crate::grind::arith::comm_ring::ring_m::modify_comm_ring(r, |cr| {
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
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instMonadRingLinearM",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.LinearM"
)]
pub fn inst_monad_ring_linear_m() -> Obj {
    static V: LeanLazy<Obj> = LeanLazy::new(|| {
        dict2(
            monad_ring_linear_paps::get_ring(),
            monad_ring_linear_paps::modify_lam(),
        )
    });
    V.get().clone()
}
