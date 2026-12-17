//! Lean module `Lean.Meta.Tactic.FunIndCollect`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.FunInd.Call")]
#[derive(LeanBEq, LeanHashable)]
pub struct Call {
    expr: crate::lean::expr::Expr,
    relevant_args: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.FunInd.SeenCalls")]
pub struct SeenCalls {
    calls: lean_obj::LArray<crate::lean::expr::Expr>,
    seen: crate::lean_std::data::hash_set::basic::HashSet<
        crate::Prod<crate::init::prelude::Name, lean_obj::LArray<crate::lean::expr::Expr>>,
    >,
}

/// `Hash`/`Eq` of [`Call`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Call {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Call as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Call as lean_obj::Value>::cast_ref(a),
            <Call as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Call;
    pub struct SeenCalls;
}
