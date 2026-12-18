//! Lean module `Lean.Meta.Tactic.BVDecide.Reflect.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Atom")]
pub struct Atom {
    width: lean_obj::Nat,
    atom_number: lean_obj::Nat,
    synthetic: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Context")]
pub struct Context {
    hypotheses: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>,
    config: crate::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.EprState", trivial)]
pub struct EprState {
    problem: crate::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.FunAtom")]
pub struct FunAtom {
    fun_expr: crate::lean::expr::Expr,
    is_bool_atom: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.FunState")]
pub struct FunState {
    atoms: lean_obj::LArray<FunAtom>,
    masks: lean_obj::LArray<lean_obj::LArray<crate::Boxed<bool>>>,
    patterns: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.LemmaState")]
pub struct LemmaState {
    lemmas: lean_obj::LArray<SatAtBVLogical>,
    bv_expr_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::Option<ReifiedBVExpr>,
    >,
    bv_pred_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::Option<ReifiedBVPred>,
    >,
    bv_logical_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::Option<ReifiedBVLogical>,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr")]
pub struct ReifiedBVExpr {
    width: lean_obj::Nat,
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVExpr,
    original_expr: crate::lean::expr::Expr,
    #[lean("evalsAtAtoms'")]
    evals_at_atoms_prime: lean_obj::Obj,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.ReifiedBVLogical")]
pub struct ReifiedBVLogical {
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    original_expr: crate::lean::expr::Expr,
    #[lean("evalsAtAtoms'")]
    evals_at_atoms_prime: lean_obj::Obj,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.ReifiedBVPred")]
pub struct ReifiedBVPred {
    bv_pred: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
    original_expr: crate::lean::expr::Expr,
    #[lean("evalsAtAtoms'")]
    evals_at_atoms_prime: lean_obj::Obj,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.SatAtBVLogical")]
pub struct SatAtBVLogical {
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVLogicalExpr,
    sat_at_atoms: lean_obj::Obj,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.State")]
pub struct State {
    atoms: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        Atom,
    >,
    atoms_assignment_expr_cache: crate::Option<crate::lean::expr::Expr>,
    atoms_assignment_map_cache: crate::Option<
        crate::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            crate::Prod<lean_obj::Nat, crate::Prod<crate::lean::expr::Expr, crate::Boxed<bool>>>,
        >,
    >,
    evals_at_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::Option<crate::lean::expr::Expr>,
    >,
    theory_state: TheoryState,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.TheoryState")]
pub struct TheoryState {
    fun_state: FunState,
    epr_state: EprState,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Atom;
    pub struct Context;
    pub struct EprState;
    pub struct FunAtom;
    pub struct FunState;
    pub struct LemmaState;
    pub struct ReifiedBVExpr;
    pub struct ReifiedBVLogical;
    pub struct ReifiedBVPred;
    pub struct SatAtBVLogical;
    pub struct State;
    pub struct TheoryState;
}
