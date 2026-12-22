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
#[lean_obj::lean_export("Lean.Nat.mkType", module = "Lean.Expr")]
pub fn nat_mk_type() -> Expr {
    c("Nat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstAdd", module = "Lean.Expr")]
pub fn nat_mk_inst_add() -> Expr {
    c("instAddNat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHAdd", module = "Lean.Expr")]
pub fn nat_mk_inst_hadd() -> Expr {
    app(c("instHAdd", &[0]), &[nat_mk_type(), nat_mk_inst_add()])
}
#[lean_obj::lean_export("Lean.Nat.mkInstSub", module = "Lean.Expr")]
pub fn nat_mk_inst_sub() -> Expr {
    c("instSubNat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHSub", module = "Lean.Expr")]
pub fn nat_mk_inst_hsub() -> Expr {
    app(c("instHSub", &[0]), &[nat_mk_type(), nat_mk_inst_sub()])
}
#[lean_obj::lean_export("Lean.Nat.mkInstMul", module = "Lean.Expr")]
pub fn nat_mk_inst_mul() -> Expr {
    c("instMulNat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHMul", module = "Lean.Expr")]
pub fn nat_mk_inst_hmul() -> Expr {
    app(c("instHMul", &[0]), &[nat_mk_type(), nat_mk_inst_mul()])
}
#[lean_obj::lean_export("Lean.Nat.mkInstDiv", module = "Lean.Expr")]
pub fn nat_mk_inst_div() -> Expr {
    c("Nat.instDiv", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHDiv", module = "Lean.Expr")]
pub fn nat_mk_inst_hdiv() -> Expr {
    app(c("instHDiv", &[0]), &[nat_mk_type(), nat_mk_inst_div()])
}
#[lean_obj::lean_export("Lean.Nat.mkInstMod", module = "Lean.Expr")]
pub fn nat_mk_inst_mod() -> Expr {
    c("Nat.instMod", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHMod", module = "Lean.Expr")]
pub fn nat_mk_inst_hmod() -> Expr {
    app(c("instHMod", &[0]), &[nat_mk_type(), nat_mk_inst_mod()])
}
#[lean_obj::lean_export("Lean.Nat.mkInstNatPow", module = "Lean.Expr")]
pub fn nat_mk_inst_nat_pow() -> Expr {
    c("instNatPowNat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstPow", module = "Lean.Expr")]
pub fn nat_mk_inst_pow() -> Expr {
    app(
        c("instPowNat", &[0]),
        &[nat_mk_type(), nat_mk_inst_nat_pow()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstHPow", module = "Lean.Expr")]
pub fn nat_mk_inst_hpow() -> Expr {
    app(
        c("instHPow", &[0, 0]),
        &[nat_mk_type(), nat_mk_type(), nat_mk_inst_pow()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstLT", module = "Lean.Expr")]
pub fn nat_mk_inst_lt() -> Expr {
    c("instLTNat", &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstLE", module = "Lean.Expr")]
pub fn nat_mk_inst_le() -> Expr {
    c("instLENat", &[])
}

/// A binary operator's head at one type: `mkApp4 (mkConst op [0, 0, 0]) t t t inst`.
fn op3(op: &str, a: Expr, b: Expr, r: Expr, inst: Expr) -> Expr {
    app(c(op, &[0, 0, 0]), &[a, b, r, inst])
}

#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natAddFn", module = "Lean.Expr")]
pub fn nat_add_fn() -> Expr {
    let t = nat_mk_type;
    op3("HAdd.hAdd", t(), t(), t(), nat_mk_inst_hadd())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natSubFn", module = "Lean.Expr")]
pub fn nat_sub_fn() -> Expr {
    let t = nat_mk_type;
    op3("HSub.hSub", t(), t(), t(), nat_mk_inst_hsub())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natMulFn", module = "Lean.Expr")]
pub fn nat_mul_fn() -> Expr {
    let t = nat_mk_type;
    op3("HMul.hMul", t(), t(), t(), nat_mk_inst_hmul())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natPowFn", module = "Lean.Expr")]
pub fn nat_pow_fn() -> Expr {
    let t = nat_mk_type;
    op3("HPow.hPow", t(), t(), t(), nat_mk_inst_hpow())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natLEPred", module = "Lean.Expr")]
pub fn nat_le_pred() -> Expr {
    app(c("LE.le", &[0]), &[nat_mk_type(), nat_mk_inst_le()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natEqPred", module = "Lean.Expr")]
pub fn nat_eq_pred() -> Expr {
    app(c("Eq", &[1]), &[nat_mk_type()])
}
/// `propEq`: `mkApp (mkConst ``Eq [1]) (mkSort 0)`.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.propEq", module = "Lean.Expr")]
pub fn prop_eq() -> Expr {
    app(c("Eq", &[1]), &[crate::data::vocab::expr::mk_sort(lvl(0))])
}

// ----- Int -----

#[lean_obj::lean_export("Lean.Int.mkType", module = "Lean.Expr")]
pub fn int_mk_type() -> Expr {
    c("Int", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstNeg", module = "Lean.Expr")]
pub fn int_mk_inst_neg() -> Expr {
    c("Int.instNegInt", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstAdd", module = "Lean.Expr")]
pub fn int_mk_inst_add() -> Expr {
    c("Int.instAdd", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHAdd", module = "Lean.Expr")]
pub fn int_mk_inst_hadd() -> Expr {
    app(c("instHAdd", &[0]), &[int_mk_type(), int_mk_inst_add()])
}
#[lean_obj::lean_export("Lean.Int.mkInstSub", module = "Lean.Expr")]
pub fn int_mk_inst_sub() -> Expr {
    c("Int.instSub", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHSub", module = "Lean.Expr")]
pub fn int_mk_inst_hsub() -> Expr {
    app(c("instHSub", &[0]), &[int_mk_type(), int_mk_inst_sub()])
}
#[lean_obj::lean_export("Lean.Int.mkInstMul", module = "Lean.Expr")]
pub fn int_mk_inst_mul() -> Expr {
    c("Int.instMul", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHMul", module = "Lean.Expr")]
pub fn int_mk_inst_hmul() -> Expr {
    app(c("instHMul", &[0]), &[int_mk_type(), int_mk_inst_mul()])
}
#[lean_obj::lean_export("Lean.Int.mkInstDiv", module = "Lean.Expr")]
pub fn int_mk_inst_div() -> Expr {
    c("Int.instDiv", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHDiv", module = "Lean.Expr")]
pub fn int_mk_inst_hdiv() -> Expr {
    app(c("instHDiv", &[0]), &[int_mk_type(), int_mk_inst_div()])
}
#[lean_obj::lean_export("Lean.Int.mkInstMod", module = "Lean.Expr")]
pub fn int_mk_inst_mod() -> Expr {
    c("Int.instMod", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHMod", module = "Lean.Expr")]
pub fn int_mk_inst_hmod() -> Expr {
    app(c("instHMod", &[0]), &[int_mk_type(), int_mk_inst_mod()])
}
#[lean_obj::lean_export("Lean.Int.mkInstPow", module = "Lean.Expr")]
pub fn int_mk_inst_pow() -> Expr {
    c("Int.instNatPow", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstPowNat", module = "Lean.Expr")]
pub fn int_mk_inst_pow_nat() -> Expr {
    app(c("instPowNat", &[0]), &[int_mk_type(), int_mk_inst_pow()])
}
#[lean_obj::lean_export("Lean.Int.mkInstHPow", module = "Lean.Expr")]
pub fn int_mk_inst_hpow() -> Expr {
    app(
        c("instHPow", &[0, 0]),
        &[int_mk_type(), nat_mk_type(), int_mk_inst_pow_nat()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstLT", module = "Lean.Expr")]
pub fn int_mk_inst_lt() -> Expr {
    c("Int.instLTInt", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstLE", module = "Lean.Expr")]
pub fn int_mk_inst_le() -> Expr {
    c("Int.instLEInt", &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstNatCast", module = "Lean.Expr")]
pub fn int_mk_inst_nat_cast() -> Expr {
    c("instNatCastInt", &[])
}

#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intNegFn", module = "Lean.Expr")]
pub fn int_neg_fn() -> Expr {
    app(c("Neg.neg", &[0]), &[int_mk_type(), int_mk_inst_neg()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intAddFn", module = "Lean.Expr")]
pub fn int_add_fn() -> Expr {
    let t = int_mk_type;
    op3("HAdd.hAdd", t(), t(), t(), int_mk_inst_hadd())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intSubFn", module = "Lean.Expr")]
pub fn int_sub_fn() -> Expr {
    let t = int_mk_type;
    op3("HSub.hSub", t(), t(), t(), int_mk_inst_hsub())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intMulFn", module = "Lean.Expr")]
pub fn int_mul_fn() -> Expr {
    let t = int_mk_type;
    op3("HMul.hMul", t(), t(), t(), int_mk_inst_hmul())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intDivFn", module = "Lean.Expr")]
pub fn int_div_fn() -> Expr {
    let t = int_mk_type;
    op3("HDiv.hDiv", t(), t(), t(), int_mk_inst_hdiv())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intModFn", module = "Lean.Expr")]
pub fn int_mod_fn() -> Expr {
    let t = int_mk_type;
    op3("HMod.hMod", t(), t(), t(), int_mk_inst_hmod())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intPowNatFn", module = "Lean.Expr")]
pub fn int_pow_nat_fn() -> Expr {
    op3(
        "HPow.hPow",
        int_mk_type(),
        nat_mk_type(),
        int_mk_type(),
        int_mk_inst_hpow(),
    )
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intNatCastFn", module = "Lean.Expr")]
pub fn int_nat_cast_fn() -> Expr {
    app(
        c("NatCast.natCast", &[0]),
        &[int_mk_type(), int_mk_inst_nat_cast()],
    )
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intLEPred", module = "Lean.Expr")]
pub fn int_le_pred() -> Expr {
    app(c("LE.le", &[0]), &[int_mk_type(), int_mk_inst_le()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intLTPred", module = "Lean.Expr")]
pub fn int_lt_pred() -> Expr {
    app(c("LT.lt", &[0]), &[int_mk_type(), int_mk_inst_lt()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intEqPred", module = "Lean.Expr")]
pub fn int_eq_pred() -> Expr {
    app(c("Eq", &[1]), &[int_mk_type()])
}

// ----- Bool reflexivity -----

/// `reflBoolTrue`: `mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)`.
#[lean_obj::lean_export("Lean.reflBoolTrue", module = "Lean.Expr")]
pub fn refl_bool_true() -> Expr {
    app(c("Eq.refl", &[1]), &[c("Bool", &[]), c("Bool.true", &[])])
}
#[lean_obj::lean_export("Lean.reflBoolFalse", module = "Lean.Expr")]
pub fn refl_bool_false() -> Expr {
    app(c("Eq.refl", &[1]), &[c("Bool", &[]), c("Bool.false", &[])])
}
/// `eagerReflBoolTrue`: `eagerReduce (Eq Bool true true) reflBoolTrue`.
#[lean_obj::lean_export("Lean.eagerReflBoolTrue", module = "Lean.Expr")]
pub fn eager_refl_bool_true() -> Expr {
    let eq = app(
        c("Eq", &[1]),
        &[c("Bool", &[]), c("Bool.true", &[]), c("Bool.true", &[])],
    );
    app(c("eagerReduce", &[0]), &[eq, refl_bool_true()])
}
#[lean_obj::lean_export("Lean.eagerReflBoolFalse", module = "Lean.Expr")]
pub fn eager_refl_bool_false() -> Expr {
    let eq = app(
        c("Eq", &[1]),
        &[c("Bool", &[]), c("Bool.false", &[]), c("Bool.false", &[])],
    );
    app(c("eagerReduce", &[0]), &[eq, refl_bool_false()])
}

// ----- Inhabited defaults -----

/// `instance : Inhabited Expr`: `.const `_inhabitedExprDummy []`.
#[lean_obj::lean_export("Lean.instInhabitedExpr", module = "Lean.Expr")]
pub fn inst_inhabited_expr() -> Expr {
    c("_inhabitedExprDummy", &[])
}
