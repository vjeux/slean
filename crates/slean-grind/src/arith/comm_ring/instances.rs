//! The solver monads' class instances (`RingM.lean`, `SemiringM.lean`, `NonCommRingM.lean`,
//! `NonCommSemiringM.lean`): each `instance : MonadX M where getX := M.getX; modifyX :=
//! M.modifyX` is a two-field dictionary of closures over the (ported) functions, built once from
//! `import!` paps (spec 002 FR16; PORTING.md's instance objects).

use lean_obj::{LeanLazy, Obj, Value};

mod paps {
    lean_obj::import! {
        pub pap fn ring_get_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing___boxed" / 12;
        pub pap fn ring_modify_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRing___boxed" / 13;
        pub pap fn ring_get_comm_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRingState___boxed" / 12;
        pub pap fn ring_modify_comm_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_RingM_modifyCommRingState___boxed" / 13;
        pub pap fn semiring_get_comm_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getCommSemiring___boxed" / 12;
        pub pap fn semiring_modify_comm_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifyCommSemiring___boxed" / 13;
        pub pap fn semiring_get_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getCommRing___boxed" / 12;
        pub pap fn semiring_modify_comm_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifyCommRing___boxed" / 13;
        pub pap fn semiring_get_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_getSemiringState___boxed" / 12;
        pub pap fn semiring_modify_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_SemiringM_modifySemiringState___boxed" / 13;
        pub pap fn nc_ring_get_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRing___boxed" / 12;
        pub pap fn nc_ring_modify_ring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRing___boxed" / 13;
        pub pap fn nc_ring_get_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_getRingState___boxed" / 12;
        pub pap fn nc_ring_modify_ring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommRingM_modifyRingState___boxed" / 13;
        pub pap fn nc_semiring_get_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___boxed" / 12;
        pub pap fn nc_semiring_modify_semiring() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___boxed" / 13;
        pub pap fn nc_semiring_get_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___boxed" / 12;
        pub pap fn nc_semiring_modify_semiring_state() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___boxed" / 13;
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
    /// `instMonadCommRingStateRingM`: `⟨RingM.getCommRingState, RingM.modifyCommRingState⟩`.
    inst_monad_comm_ring_state_ring_m = (ring_get_comm_ring_state, ring_modify_comm_ring_state);
    /// `instMonadCommSemiringSemiringM`.
    inst_monad_comm_semiring_semiring_m = (semiring_get_comm_semiring, semiring_modify_comm_semiring);
    /// `instMonadCommRingSemiringM`.
    inst_monad_comm_ring_semiring_m = (semiring_get_comm_ring, semiring_modify_comm_ring);
    /// `instMonadSemiringStateSemiringM`.
    inst_monad_semiring_state_semiring_m = (semiring_get_semiring_state, semiring_modify_semiring_state);
    /// `instMonadRingNonCommRingM`.
    inst_monad_ring_non_comm_ring_m = (nc_ring_get_ring, nc_ring_modify_ring);
    /// `instMonadRingStateNonCommRingM`.
    inst_monad_ring_state_non_comm_ring_m = (nc_ring_get_ring_state, nc_ring_modify_ring_state);
    /// `instMonadSemiringNonCommSemiringM`.
    inst_monad_semiring_non_comm_semiring_m = (nc_semiring_get_semiring, nc_semiring_modify_semiring);
    /// `instMonadSemiringStateNonCommSemiringM`.
    inst_monad_semiring_state_non_comm_semiring_m = (nc_semiring_get_semiring_state, nc_semiring_modify_semiring_state);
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
