//! Lean module `Lean.HeadIndex`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.HeadIndex")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <HeadIndex as HeadIndexApi>::fvar(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub enum HeadIndex {
    Fvar {
        fvar_id: crate::lean::expr::FVarId,
    },
    Mvar {
        mvar_id: crate::lean::expr::MVarId,
    },
    Const {
        const_name: crate::init::prelude::Name,
    },
    Proj {
        struct_name: crate::init::prelude::Name,
        idx: lean_obj::Nat,
    },
    Lit {
        lit_val: crate::lean::expr::Literal,
    },
    Sort,
    Lam,
    ForallE,
}

/// `Hash`/`Eq` of [`HeadIndex`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::HeadIndex {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_HeadIndex_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_instBEqHeadIndex_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HeadIndex;
}
