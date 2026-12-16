//! The closed `Expr` constants of Lean v4.36.0's `src/Lean/Expr.lean` (Copyright Microsoft
//! Corporation, Apache 2.0), built in Rust (spec 002 FR16): `Nat`'s and `Int`'s types, instances
//! and operator heads, the `Bool` reflexivity proofs, and the `Inhabited` defaults.
use lean_obj::LString;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;

fn dotted(n: &str) -> Name {
    n.split('.')
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

fn lvl(n: u32) -> Level {
    match n {
        0 => crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
        _ => crate::lean_globals::lean::level::LEVEL_ONE.get().clone(),
    }
}

/// `mkConst n us`, the levels as numerals.
fn c(n: &str, us: &[u32]) -> Expr {
    crate::data::vocab::expr::mk_const(
        dotted(n),
        List::from_vec(us.iter().map(|u| lvl(*u)).collect()),
    )
}

/// `mkAppN f args`.
fn app(f: Expr, args: &[Expr]) -> Expr {
    args.iter()
        .fold(f, |f, a| crate::data::vocab::expr::mk_app(f, a.clone()))
}

// ----- Nat -----

/// `Nat.mkType`: `mkConst ``Nat`.
pub fn nat_mk_type() -> Expr {
    c("Nat", &[])
}
pub fn nat_mk_inst_add() -> Expr {
    c("instAddNat", &[])
}
pub fn nat_mk_inst_hadd() -> Expr {
    app(c("instHAdd", &[0]), &[nat_mk_type(), nat_mk_inst_add()])
}
pub fn nat_mk_inst_sub() -> Expr {
    c("instSubNat", &[])
}
pub fn nat_mk_inst_hsub() -> Expr {
    app(c("instHSub", &[0]), &[nat_mk_type(), nat_mk_inst_sub()])
}
pub fn nat_mk_inst_mul() -> Expr {
    c("instMulNat", &[])
}
pub fn nat_mk_inst_hmul() -> Expr {
    app(c("instHMul", &[0]), &[nat_mk_type(), nat_mk_inst_mul()])
}
pub fn nat_mk_inst_div() -> Expr {
    c("Nat.instDiv", &[])
}
pub fn nat_mk_inst_hdiv() -> Expr {
    app(c("instHDiv", &[0]), &[nat_mk_type(), nat_mk_inst_div()])
}
pub fn nat_mk_inst_mod() -> Expr {
    c("Nat.instMod", &[])
}
pub fn nat_mk_inst_hmod() -> Expr {
    app(c("instHMod", &[0]), &[nat_mk_type(), nat_mk_inst_mod()])
}
pub fn nat_mk_inst_nat_pow() -> Expr {
    c("instNatPowNat", &[])
}
pub fn nat_mk_inst_pow() -> Expr {
    app(
        c("instPowNat", &[0]),
        &[nat_mk_type(), nat_mk_inst_nat_pow()],
    )
}
pub fn nat_mk_inst_hpow() -> Expr {
    app(
        c("instHPow", &[0, 0]),
        &[nat_mk_type(), nat_mk_type(), nat_mk_inst_pow()],
    )
}
pub fn nat_mk_inst_lt() -> Expr {
    c("instLTNat", &[])
}
pub fn nat_mk_inst_le() -> Expr {
    c("instLENat", &[])
}

/// A binary operator's head at one type: `mkApp4 (mkConst op [0, 0, 0]) t t t inst`.
fn op3(op: &str, a: Expr, b: Expr, r: Expr, inst: Expr) -> Expr {
    app(c(op, &[0, 0, 0]), &[a, b, r, inst])
}

pub fn nat_add_fn() -> Expr {
    let t = nat_mk_type;
    op3("HAdd.hAdd", t(), t(), t(), nat_mk_inst_hadd())
}
pub fn nat_sub_fn() -> Expr {
    let t = nat_mk_type;
    op3("HSub.hSub", t(), t(), t(), nat_mk_inst_hsub())
}
pub fn nat_mul_fn() -> Expr {
    let t = nat_mk_type;
    op3("HMul.hMul", t(), t(), t(), nat_mk_inst_hmul())
}
pub fn nat_pow_fn() -> Expr {
    let t = nat_mk_type;
    op3("HPow.hPow", t(), t(), t(), nat_mk_inst_hpow())
}
pub fn nat_le_pred() -> Expr {
    app(c("LE.le", &[0]), &[nat_mk_type(), nat_mk_inst_le()])
}
pub fn nat_eq_pred() -> Expr {
    app(c("Eq", &[1]), &[nat_mk_type()])
}
/// `propEq`: `mkApp (mkConst ``Eq [1]) (mkSort 0)`.
pub fn prop_eq() -> Expr {
    app(c("Eq", &[1]), &[crate::data::vocab::expr::mk_sort(lvl(0))])
}

// ----- Int -----

pub fn int_mk_type() -> Expr {
    c("Int", &[])
}
pub fn int_mk_inst_neg() -> Expr {
    c("Int.instNegInt", &[])
}
pub fn int_mk_inst_add() -> Expr {
    c("Int.instAdd", &[])
}
pub fn int_mk_inst_hadd() -> Expr {
    app(c("instHAdd", &[0]), &[int_mk_type(), int_mk_inst_add()])
}
pub fn int_mk_inst_sub() -> Expr {
    c("Int.instSub", &[])
}
pub fn int_mk_inst_hsub() -> Expr {
    app(c("instHSub", &[0]), &[int_mk_type(), int_mk_inst_sub()])
}
pub fn int_mk_inst_mul() -> Expr {
    c("Int.instMul", &[])
}
pub fn int_mk_inst_hmul() -> Expr {
    app(c("instHMul", &[0]), &[int_mk_type(), int_mk_inst_mul()])
}
pub fn int_mk_inst_div() -> Expr {
    c("Int.instDiv", &[])
}
pub fn int_mk_inst_hdiv() -> Expr {
    app(c("instHDiv", &[0]), &[int_mk_type(), int_mk_inst_div()])
}
pub fn int_mk_inst_mod() -> Expr {
    c("Int.instMod", &[])
}
pub fn int_mk_inst_hmod() -> Expr {
    app(c("instHMod", &[0]), &[int_mk_type(), int_mk_inst_mod()])
}
pub fn int_mk_inst_pow() -> Expr {
    c("Int.instNatPow", &[])
}
pub fn int_mk_inst_pow_nat() -> Expr {
    app(c("instPowNat", &[0]), &[int_mk_type(), int_mk_inst_pow()])
}
pub fn int_mk_inst_hpow() -> Expr {
    app(
        c("instHPow", &[0, 0]),
        &[int_mk_type(), nat_mk_type(), int_mk_inst_pow_nat()],
    )
}
pub fn int_mk_inst_lt() -> Expr {
    c("Int.instLTInt", &[])
}
pub fn int_mk_inst_le() -> Expr {
    c("Int.instLEInt", &[])
}
pub fn int_mk_inst_nat_cast() -> Expr {
    c("instNatCastInt", &[])
}

pub fn int_neg_fn() -> Expr {
    app(c("Neg.neg", &[0]), &[int_mk_type(), int_mk_inst_neg()])
}
pub fn int_add_fn() -> Expr {
    let t = int_mk_type;
    op3("HAdd.hAdd", t(), t(), t(), int_mk_inst_hadd())
}
pub fn int_sub_fn() -> Expr {
    let t = int_mk_type;
    op3("HSub.hSub", t(), t(), t(), int_mk_inst_hsub())
}
pub fn int_mul_fn() -> Expr {
    let t = int_mk_type;
    op3("HMul.hMul", t(), t(), t(), int_mk_inst_hmul())
}
pub fn int_div_fn() -> Expr {
    let t = int_mk_type;
    op3("HDiv.hDiv", t(), t(), t(), int_mk_inst_hdiv())
}
pub fn int_mod_fn() -> Expr {
    let t = int_mk_type;
    op3("HMod.hMod", t(), t(), t(), int_mk_inst_hmod())
}
pub fn int_pow_nat_fn() -> Expr {
    op3(
        "HPow.hPow",
        int_mk_type(),
        nat_mk_type(),
        int_mk_type(),
        int_mk_inst_hpow(),
    )
}
pub fn int_nat_cast_fn() -> Expr {
    app(
        c("NatCast.natCast", &[0]),
        &[int_mk_type(), int_mk_inst_nat_cast()],
    )
}
pub fn int_le_pred() -> Expr {
    app(c("LE.le", &[0]), &[int_mk_type(), int_mk_inst_le()])
}
pub fn int_lt_pred() -> Expr {
    app(c("LT.lt", &[0]), &[int_mk_type(), int_mk_inst_lt()])
}
pub fn int_eq_pred() -> Expr {
    app(c("Eq", &[1]), &[int_mk_type()])
}

// ----- Bool reflexivity -----

/// `reflBoolTrue`: `mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)`.
pub fn refl_bool_true() -> Expr {
    app(c("Eq.refl", &[1]), &[c("Bool", &[]), c("Bool.true", &[])])
}
pub fn refl_bool_false() -> Expr {
    app(c("Eq.refl", &[1]), &[c("Bool", &[]), c("Bool.false", &[])])
}
/// `eagerReflBoolTrue`: `eagerReduce (Eq Bool true true) reflBoolTrue`.
pub fn eager_refl_bool_true() -> Expr {
    let eq = app(
        c("Eq", &[1]),
        &[c("Bool", &[]), c("Bool.true", &[]), c("Bool.true", &[])],
    );
    app(c("eagerReduce", &[0]), &[eq, refl_bool_true()])
}
pub fn eager_refl_bool_false() -> Expr {
    let eq = app(
        c("Eq", &[1]),
        &[c("Bool", &[]), c("Bool.false", &[]), c("Bool.false", &[])],
    );
    app(c("eagerReduce", &[0]), &[eq, refl_bool_false()])
}

// ----- Inhabited defaults -----

/// `instance : Inhabited Expr`: `.const `_inhabitedExprDummy []`.
pub fn inst_inhabited_expr() -> Expr {
    c("_inhabitedExprDummy", &[])
}
