//! Lean module `Lean.Meta.Sym.Arith.Norm`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Sym.Arith.Kind")]
#[derive(LeanInhabited)]
#[lean(default = <Kind as KindApi>::comm_ring(lean_obj::Nat::from_u64(0)))]
pub enum Kind {
    CommRing { id: lean_obj::Nat },
    CommSemiring { id: lean_obj::Nat },
    Ring { id: lean_obj::Nat },
    Semiring { id: lean_obj::Nat },
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.NormM.Context")]
pub struct Context {
    kind: Kind,
    distrib: bool,
    poly_cfg: crate::lean::meta::sym::arith::safe_poly::PolyConfig,
    char_zero: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.Arith.NormM.State")]
pub struct State {
    vars: lean_obj::LArray<crate::lean::expr::Expr>,
    var_map: lean_obj::Obj,
    inv_vars: lean_obj::Obj,
    inv_side_conds: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Sym.Arith.RelKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::meta::sym::arith::norm::RelKind::Eq)]
pub enum RelKind {
    Eq,
    Le,
    Lt,
}

#[lean_obj::lean_enum("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.CoreResult")]
pub enum CoreResult {
    NotApplicable,
    Normal,
    Step {
        #[lean("e'")]
        e_prime: crate::lean::expr::Expr,
        h: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("_private.Lean.Meta.Sym.Arith.Norm.0.Lean.Meta.Sym.Arith.Node")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Meta.Sym.Arith.instInhabitedNode"))]
#[lean(default = <Node as NodeApi>::mk(<crate::lean::meta::sym::simp::simp_m::Result as crate::derive::Inhabited>::default_value(), <crate::init::grind::ring::comm_solver::Expr as crate::derive::Inhabited>::default_value(), <crate::init::grind::ring::comm_solver::Poly as crate::derive::Inhabited>::default_value(), false))]
pub struct Node {
    r: crate::lean::meta::sym::simp::simp_m::Result,
    re: crate::init::grind::ring::comm_solver::Expr,
    p: crate::init::grind::ring::comm_solver::Poly,
    kept: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Kind;
    pub struct Context;
    pub struct State;
    pub struct CoreResult;
    pub struct Node;
}
