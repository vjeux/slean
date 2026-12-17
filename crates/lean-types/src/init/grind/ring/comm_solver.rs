//! Lean module `Init.Grind.Ring.CommSolver`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Grind.CommRing.Expr")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Expr as ExprApi>::num(lean_obj::Int::from_i64(0)))]
pub enum Expr {
    Num { k: lean_obj::Int },
    NatCast { k: lean_obj::Nat },
    IntCast { k: lean_obj::Int },
    Var { i: lean_obj::Nat },
    Neg { a: Expr },
    Add { a: Expr, b: Expr },
    Sub { a: Expr, b: Expr },
    Mul { a: Expr, b: Expr },
    Pow { a: Expr, k: lean_obj::Nat },
}

#[lean_obj::lean_enum("Lean.Grind.CommRing.Mon")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Mon as MonApi>::unit())]
pub enum Mon {
    Unit,
    Mult { p: Power, m: Mon },
}

#[lean_obj::lean_enum("Lean.Grind.CommRing.Poly")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Poly as PolyApi>::num(lean_obj::Int::from_i64(0)))]
pub enum Poly {
    Num { k: lean_obj::Int },
    Add { k: lean_obj::Int, v: Mon, p: Poly },
}

#[lean_obj::lean_struct("Lean.Grind.CommRing.Power")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <Power as PowerApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Power {
    x: lean_obj::Nat,
    k: lean_obj::Nat,
}

/// `Hash`/`Eq` of [`Expr`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Expr {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Expr as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Expr as lean_obj::Value>::cast_ref(a),
            <Expr as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`Mon`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Mon {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Mon as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Mon as lean_obj::Value>::cast_ref(a),
            <Mon as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`Poly`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Poly {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Poly as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Poly as lean_obj::Value>::cast_ref(a),
            <Poly as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`Power`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Power {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Power as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Power as lean_obj::Value>::cast_ref(a),
            <Power as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Expr;
    pub struct Mon;
    pub struct Poly;
    pub struct Power;
}
