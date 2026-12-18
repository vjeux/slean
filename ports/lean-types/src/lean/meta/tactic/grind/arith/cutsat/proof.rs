//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.CachedProof"
)]
pub struct CachedProof {
    depth: lean_obj::Nat,
    proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.CtxKey"
)]
#[derive(LeanBEq, LeanHashable)]
#[lean(skip(BEq), skip(Hashable))]
pub struct CtxKey {
    depth: lean_obj::Nat,
    epoch: lean_obj::Nat,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.CtxVar",
    trivial
)]
pub struct CtxVar {
    fvar: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.EpochDecls"
)]
#[derive(LeanInhabited)]
#[lean(
    inst(Inhabited = "Lean.Meta.Grind.Arith.Cutsat.instInhabitedEpochDecls"),
    no_inst(Inhabited)
)]
#[lean(default = <EpochDecls as EpochDeclsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean::expr::Expr> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, crate::lean::expr::Expr>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::data::int::linear::Poly, crate::lean::expr::Expr> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::data::int::linear::Poly, crate::lean::expr::Expr>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::data::int::linear::Poly, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::data::int::linear::Poly, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::data::int::linear::Poly, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::data::int::linear::Poly, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::data::int::linear::Poly, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::data::int::linear::Poly, lean_obj::Obj>>::nil(); 16])))), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::data::int::linear::Expr, crate::lean::expr::Expr> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::data::int::linear::Expr, crate::lean::expr::Expr>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::data::int::linear::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::data::int::linear::Expr, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::data::int::linear::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::data::int::linear::Expr, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::data::int::linear::Expr, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::data::int::linear::Expr, lean_obj::Obj>>::nil(); 16]))))))]
pub struct EpochDecls {
    var_decls:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean::expr::Expr>,
    poly_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::data::int::linear::Poly,
        crate::lean::expr::Expr,
    >,
    expr_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::data::int::linear::Expr,
        crate::lean::expr::Expr,
    >,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.HoistedFact"
)]
pub struct HoistedFact {
    depth: lean_obj::Nat,
    idx: lean_obj::Nat,
    proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.MulEqProof"
)]
pub enum MulEqProof {
    Const {
        k: lean_obj::Int,
        h: crate::lean::expr::Expr,
    },
    MulVar {
        k: lean_obj::Int,
        a: crate::lean::expr::Expr,
        h: crate::lean::expr::Expr,
    },
    None,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.ProofM.Context"
)]
pub struct Context {
    epoch: lean_obj::Nat,
    depth: lean_obj::Nat,
    under_dec_var: bool,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof.0.Lean.Meta.Grind.Arith.Cutsat.ProofM.State"
)]
pub struct State {
    cache: crate::lean_std::data::hash_map::basic::HashMap<crate::Boxed<u64>, CachedProof>,
    decls: lean_obj::LArray<EpochDecls>,
    ring_poly_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Poly,
        crate::lean::expr::Expr,
    >,
    ring_expr_decls: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::grind::ring::comm_solver::Expr,
        crate::lean::expr::Expr,
    >,
    ctxs: crate::lean_std::data::hash_map::basic::HashMap<CtxKey, CtxVar>,
    ring_ctxs: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, CtxVar>,
    facts: lean_obj::LArray<HoistedFact>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CachedProof;
    pub struct CtxKey;
    pub struct CtxVar;
    pub struct EpochDecls;
    pub struct HoistedFact;
    pub struct MulEqProof;
    pub struct Context;
    pub struct State;
}
