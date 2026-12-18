//! Lean module `Lean.Meta.Tactic.BVDecide.Reflect.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Atom")]
pub struct Atom {
    width: lean_obj::Nat,
    atom_number: lean_obj::Nat,
    synthetic: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Context", trivial)]
pub struct Context {
    hypotheses: lean_obj::LArray<Hyp>,
}

/// v4.34.1's `Lean.Meta.Tactic.BVDecide.Normalize.Hyp`, which v4.33.1's Normalize.Basic does not
/// have: kept here, beside `Context.hypotheses`, only for the v4.34.1 Reflect, Prover, Main and
/// Counterexample code until their v4.33.1 ports replace it.
#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.Hyp")]
#[derive(LeanInhabited)]
#[lean(default = <Hyp as HypApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <HypSource as crate::derive::Inhabited>::default_value()))]
pub struct Hyp {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    source: HypSource,
}

/// v4.34.1's `Lean.Meta.Tactic.BVDecide.Normalize.Target` (see [`Hyp`]).
#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.Target")]
#[derive(LeanInhabited)]
#[lean(default = <Target as TargetApi>::mvar_id_target(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value()))]
pub enum Target {
    MvarIdTarget {
        mvar: crate::lean::expr::MVarId,
    },
    GrindTarget {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
}

/// v4.34.1's `Lean.Meta.Tactic.BVDecide.Normalize.HypSource` (see [`Hyp`]).
#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.HypSource")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <HypSource as HypSourceApi>::lctx(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub enum HypSource {
    Lctx {
        fvar: crate::lean::expr::FVarId,
    },
    EnumDomain {
        n: crate::init::prelude::Name,
    },
    StructureProjection {
        e: crate::lean::expr::Expr,
    },
    AndFlattened {
        s: crate::lean::meta::tactic::bv_decide::reflect::basic::HypSource,
    },
    Grind,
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
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
    >,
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
    bv_expr: crate::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<
        crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
    >,
    sat_at_atoms: lean_obj::Obj,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.State")]
pub struct State {
    atoms: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        Atom,
    >,
    atoms_assignment_cache: crate::Option<crate::lean::expr::Expr>,
    evals_at_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::meta::sym::expr_ptr::ExprPtr,
        crate::Option<crate::lean::expr::Expr>,
    >,
}

/// `Hash`/`Eq` of [`Hyp`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::Hyp {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0(a, b)
    }
}

/// `Hash`/`Eq` of [`HypSource`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::HypSource {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<HypSource as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <HypSource as lean_obj::Value>::cast_ref(a),
            <HypSource as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Atom;
    pub struct Context;
    pub struct Hyp;
    pub struct HypSource;
    pub struct Target;
    pub struct LemmaState;
    pub struct ReifiedBVExpr;
    pub struct ReifiedBVLogical;
    pub struct ReifiedBVPred;
    pub struct SatAtBVLogical;
    pub struct State;
}
