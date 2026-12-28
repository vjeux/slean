//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/ToExpr.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `ToExpr` instances for the commutative ring solver's `Power`,
//! `Mon`, `Poly` and `Expr`, their numerals constructor applications on raw literals
//! (`mkIntLitK`, `mkRawNatLit`), which the kernel evaluates without unfolding `OfNat.ofNat` and
//! `Neg.neg` when it checks certificates.
//!
//! Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).
use crate::grind::util::apps;
use lean_obj::{Int, Nat};
use lean_types::List;
use lean_types::init::grind::ring::comm_solver::{Expr as RExpr, ExprView, Mon, Poly, Power};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_base::number::Natural;
use slean_base::ring::{Mon as Monomial, Poly as Polynomial, Term};
use slean_init::tactics::init::grind::ring::comm_solver::{number, powers_of, terms_of};

names! {
    POWER_MK = "Lean.Grind.CommRing.Power.mk";
    MON_UNIT = "Lean.Grind.CommRing.Mon.unit";
    MON_MULT = "Lean.Grind.CommRing.Mon.mult";
    POLY_NUM = "Lean.Grind.CommRing.Poly.num";
    POLY_ADD = "Lean.Grind.CommRing.Poly.add";
    EXPR_NUM = "Lean.Grind.CommRing.Expr.num";
    EXPR_INT_CAST = "Lean.Grind.CommRing.Expr.intCast";
    EXPR_NAT_CAST = "Lean.Grind.CommRing.Expr.natCast";
    EXPR_VAR = "Lean.Grind.CommRing.Expr.var";
    RARRAY_LEAF = "Lean.RArray.leaf";
    RARRAY_BRANCH = "Lean.RArray.branch";
}

/// `RArray.toExpr type id (RArray.ofFn (vars[·]))` (shared by `Sym.Arith.Norm` and `grind` proof builders).
pub fn mk_context(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: &Expr,
    zero: &Expr,
    vars: &[Expr],
) -> Result<Expr, lean_types::lean::exception::Exception> {
    let u = crate::meta::dec_level::get_dec_level(m, &ty)?;
    let leaf = Expr::r#const(RARRAY_LEAF.get().clone(), List::from_vec(vec![u.clone()]));
    let branch = Expr::r#const(RARRAY_BRANCH.get().clone(), List::from_vec(vec![u]));
    fn go(leaf: &Expr, branch: &Expr, ty: &Expr, vars: &[Expr], lb: usize, ub: usize) -> Expr {
        if lb + 1 == ub {
            return Expr::app(Expr::app(leaf.clone(), ty.clone()), vars[lb].clone());
        }
        let mid = (lb + ub) / 2;
        let l = go(leaf, branch, ty, vars, lb, mid);
        let r = go(leaf, branch, ty, vars, mid, ub);
        let m_e = {
            use lean_types::lean::expr::{Literal, LiteralApi as _};
            Expr::lit(Literal::nat_val(Nat::from_u64(mid as u64)))
        };
        Expr::app(
            Expr::app(Expr::app(Expr::app(branch.clone(), ty.clone()), m_e), l),
            r,
        )
    }
    if vars.is_empty() {
        return Ok(Expr::app(Expr::app(leaf, ty.clone()), zero.clone()));
    }
    Ok(go(&leaf, &branch, ty, vars, 0, vars.len()))
}

names! {
    EXPR_ADD = "Lean.Grind.CommRing.Expr.add";
    EXPR_MUL = "Lean.Grind.CommRing.Expr.mul";
    EXPR_SUB = "Lean.Grind.CommRing.Expr.sub";
    EXPR_NEG = "Lean.Grind.CommRing.Expr.neg";
    EXPR_POW = "Lean.Grind.CommRing.Expr.pow";
}

/// `mkConst n` (no universe levels).
fn konst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `toExpr n` for `n : Nat`: `mkNatLit n`.
pub fn nat_to_expr(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

/// `toExpr i` for `i : Int`: the instance's own code (`Lean/ToExpr.lean`), which Lean's callers of this run too.
pub fn int_to_expr(i: &Int) -> Expr {
    crate::data::vocab::to_expr::insts::int_to_expr(i.clone())
}

names! {
    INT_OF_NAT = "Int.ofNat";
    INT_NEG_SUCC = "Int.negSucc";
}

/// `mkIntLitK k`: `Int.ofNat n` or `Int.negSucc n` on a raw literal, which the kernel evaluates
/// without unfolding `OfNat.ofNat` and `Neg.neg` when it checks certificates.
pub fn mk_int_lit_k(k: &Int) -> Expr {
    let raw = crate::data::vocab::expr::mk_raw_nat_lit;
    if *k >= Int::from_i64(0) {
        apps(konst(INT_OF_NAT.get()), [raw(k.to_nat())])
    } else {
        let n = k.neg().to_nat().sub(&Nat::small(1));
        apps(konst(INT_NEG_SUCC.get()), [raw(n)])
    }
}

/// A coefficient: `mkIntLitK k`.
fn coeff_expr(k: &Int) -> Expr {
    mk_int_lit_k(k)
}

/// A variable, exponent or cast numeral: `mkRawNatLit n`.
fn nat_arg_expr(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_raw_nat_lit(n.clone())
}

/// `ofPower p`: `Power.mk x k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.ofPower")]
pub fn of_power(p: Power) -> Expr {
    apps(
        konst(POWER_MK.get()),
        [nat_arg_expr(p.x()), nat_arg_expr(p.k())],
    )
}

/// `toExpr m`
pub fn mon_expr(m: &Monomial) -> Expr {
    let power = |(x, k): &(Natural, Natural)| {
        let args = [x, k].map(|n| nat_arg_expr(&number(n)));
        apps(konst(POWER_MK.get()), args)
    };
    let mult = |m, p| apps(konst(MON_MULT.get()), [power(p), m]);
    m.powers().iter().rev().fold(konst(MON_UNIT.get()), mult)
}

/// `ofMon m`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.ofMon", lends = [0])]
pub fn of_mon(m: &Mon) -> Expr {
    mon_expr(&powers_of(m))
}

/// `toExpr p`
pub fn poly_expr(p: &Polynomial) -> Expr {
    let last = apps(konst(POLY_NUM.get()), [coeff_expr(&number(p.constant()))]);
    let add = |p, (k, m): &Term| {
        let k = coeff_expr(&number(k));
        apps(konst(POLY_ADD.get()), [k, mon_expr(m), p])
    };
    p.terms().iter().rev().fold(last, add)
}

/// `ofPoly p`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.ofPoly", lends = [0])]
pub fn of_poly(p: &Poly) -> Expr {
    poly_expr(&terms_of(p))
}

/// `ofRingExpr e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Arith.ofRingExpr", lends = [0])]
pub fn ring_expr(e: &RExpr) -> Expr {
    let un = |c: &Name, a: Expr| apps(konst(c), [a]);
    let bin = |c: &Name, a: &RExpr, b: &RExpr| apps(konst(c), [ring_expr(a), ring_expr(b)]);
    match e.view() {
        ExprView::Num { k } => un(EXPR_NUM.get(), coeff_expr(k)),
        ExprView::IntCast { k } => un(EXPR_INT_CAST.get(), coeff_expr(k)),
        ExprView::NatCast { k } => un(EXPR_NAT_CAST.get(), nat_arg_expr(k)),
        ExprView::Var { i } => un(EXPR_VAR.get(), nat_arg_expr(i)),
        ExprView::Add { a, b } => bin(EXPR_ADD.get(), a, b),
        ExprView::Mul { a, b } => bin(EXPR_MUL.get(), a, b),
        ExprView::Sub { a, b } => bin(EXPR_SUB.get(), a, b),
        ExprView::Neg { a } => un(EXPR_NEG.get(), ring_expr(a)),
        ExprView::Pow { a, k } => apps(konst(EXPR_POW.get()), [ring_expr(a), nat_arg_expr(k)]),
    }
}

// ---------------------------------------------------------------------------------------------
// The `ToExpr` instances (spec 002 FR16: built here, each `toExpr` an `import!` pap of the
// exported Rust function, `toTypeExpr` the type's constant).

names! {
    POWER = "Lean.Grind.CommRing.Power";
    MON = "Lean.Grind.CommRing.Mon";
    POLY = "Lean.Grind.CommRing.Poly";
    COMM_RING_EXPR = "Lean.Grind.CommRing.Expr";
}

mod inst_paps {
    lean_obj::import! {
        pub pap fn of_power() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_ofPower" / 1;
        pub pap fn of_mon() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_ofMon" / 1;
        pub pap fn of_poly() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Arith_ofPoly" / 1;
        pub pap fn of_ring_expr() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Sym_Arith_ofRingExpr" / 1;
    }
}

/// A `ToExpr` instance: `toExpr` the closure, `toTypeExpr` the type's constant.
fn to_expr_inst(
    to_expr: lean_obj::closure::Closure,
    type_name: &Name,
) -> lean_types::lean::to_expr::ToExpr<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::lean::to_expr::{ToExpr, ToExprApi};
    ToExpr::mk(to_expr.into_obj(), konst(type_name))
}

/// `instance : ToExpr Power`: `ofPower`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instToExprPower",
    module = "Lean.Meta.Sym.Arith.ToExpr"
)]
pub fn inst_to_expr_power() -> lean_types::lean::to_expr::ToExpr<lean_obj::Obj> {
    to_expr_inst(inst_paps::of_power(), POWER.get())
}

/// `instance : ToExpr Mon`: `ofMon`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instToExprMon",
    module = "Lean.Meta.Sym.Arith.ToExpr"
)]
pub fn inst_to_expr_mon() -> lean_types::lean::to_expr::ToExpr<lean_obj::Obj> {
    to_expr_inst(inst_paps::of_mon(), MON.get())
}

/// `instance : ToExpr Poly`: `ofPoly`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instToExprPoly",
    module = "Lean.Meta.Sym.Arith.ToExpr"
)]
pub fn inst_to_expr_poly() -> lean_types::lean::to_expr::ToExpr<lean_obj::Obj> {
    to_expr_inst(inst_paps::of_poly(), POLY.get())
}

/// `instance : ToExpr CommRing.Expr`: `ofRingExpr`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Arith.instToExprExpr",
    module = "Lean.Meta.Sym.Arith.ToExpr"
)]
pub fn inst_to_expr_expr() -> lean_types::lean::to_expr::ToExpr<lean_obj::Obj> {
    to_expr_inst(inst_paps::of_ring_expr(), COMM_RING_EXPR.get())
}
