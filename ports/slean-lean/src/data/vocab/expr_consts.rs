//! The closed `Expr` constants of Lean v4.36.0's `src/Lean/Expr.lean` (Copyright Microsoft
//! Corporation, Apache 2.0), built in Rust (spec 002 FR16): `Nat`'s and `Int`'s types, instances
//! and operator heads, the `Bool` reflexivity proofs, and the `Inhabited` defaults.
use lean_types::List;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use slean_base::names::NameLit;

fn lvl(n: u32) -> Level {
    match n {
        0 => crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
        _ => crate::lean_globals::lean::level::LEVEL_ONE.get().clone(),
    }
}

/// `mkConst n us`, the levels as numerals.
fn c(n: NameLit, us: &[u32]) -> Expr {
    crate::data::vocab::expr::mk_const(
        crate::data::names::of(n),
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
    c(name!("Nat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstAdd", module = "Lean.Expr")]
pub fn nat_mk_inst_add() -> Expr {
    c(name!("instAddNat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHAdd", module = "Lean.Expr")]
pub fn nat_mk_inst_hadd() -> Expr {
    app(
        c(name!("instHAdd"), &[0]),
        &[nat_mk_type(), nat_mk_inst_add()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstSub", module = "Lean.Expr")]
pub fn nat_mk_inst_sub() -> Expr {
    c(name!("instSubNat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHSub", module = "Lean.Expr")]
pub fn nat_mk_inst_hsub() -> Expr {
    app(
        c(name!("instHSub"), &[0]),
        &[nat_mk_type(), nat_mk_inst_sub()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstMul", module = "Lean.Expr")]
pub fn nat_mk_inst_mul() -> Expr {
    c(name!("instMulNat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHMul", module = "Lean.Expr")]
pub fn nat_mk_inst_hmul() -> Expr {
    app(
        c(name!("instHMul"), &[0]),
        &[nat_mk_type(), nat_mk_inst_mul()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstDiv", module = "Lean.Expr")]
pub fn nat_mk_inst_div() -> Expr {
    c(name!("Nat.instDiv"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHDiv", module = "Lean.Expr")]
pub fn nat_mk_inst_hdiv() -> Expr {
    app(
        c(name!("instHDiv"), &[0]),
        &[nat_mk_type(), nat_mk_inst_div()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstMod", module = "Lean.Expr")]
pub fn nat_mk_inst_mod() -> Expr {
    c(name!("Nat.instMod"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstHMod", module = "Lean.Expr")]
pub fn nat_mk_inst_hmod() -> Expr {
    app(
        c(name!("instHMod"), &[0]),
        &[nat_mk_type(), nat_mk_inst_mod()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstNatPow", module = "Lean.Expr")]
pub fn nat_mk_inst_nat_pow() -> Expr {
    c(name!("instNatPowNat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstPow", module = "Lean.Expr")]
pub fn nat_mk_inst_pow() -> Expr {
    app(
        c(name!("instPowNat"), &[0]),
        &[nat_mk_type(), nat_mk_inst_nat_pow()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstHPow", module = "Lean.Expr")]
pub fn nat_mk_inst_hpow() -> Expr {
    app(
        c(name!("instHPow"), &[0, 0]),
        &[nat_mk_type(), nat_mk_type(), nat_mk_inst_pow()],
    )
}
#[lean_obj::lean_export("Lean.Nat.mkInstLT", module = "Lean.Expr")]
pub fn nat_mk_inst_lt() -> Expr {
    c(name!("instLTNat"), &[])
}
#[lean_obj::lean_export("Lean.Nat.mkInstLE", module = "Lean.Expr")]
pub fn nat_mk_inst_le() -> Expr {
    c(name!("instLENat"), &[])
}

/// A binary operator's head at one type: `mkApp4 (mkConst op [0, 0, 0]) t t t inst`.
fn op3(op: NameLit, a: Expr, b: Expr, r: Expr, inst: Expr) -> Expr {
    app(c(op, &[0, 0, 0]), &[a, b, r, inst])
}

#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natAddFn", module = "Lean.Expr")]
pub fn nat_add_fn() -> Expr {
    let t = nat_mk_type;
    op3(name!("HAdd.hAdd"), t(), t(), t(), nat_mk_inst_hadd())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natSubFn", module = "Lean.Expr")]
pub fn nat_sub_fn() -> Expr {
    let t = nat_mk_type;
    op3(name!("HSub.hSub"), t(), t(), t(), nat_mk_inst_hsub())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natMulFn", module = "Lean.Expr")]
pub fn nat_mul_fn() -> Expr {
    let t = nat_mk_type;
    op3(name!("HMul.hMul"), t(), t(), t(), nat_mk_inst_hmul())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natPowFn", module = "Lean.Expr")]
pub fn nat_pow_fn() -> Expr {
    let t = nat_mk_type;
    op3(name!("HPow.hPow"), t(), t(), t(), nat_mk_inst_hpow())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natLEPred", module = "Lean.Expr")]
pub fn nat_le_pred() -> Expr {
    app(c(name!("LE.le"), &[0]), &[nat_mk_type(), nat_mk_inst_le()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.natEqPred", module = "Lean.Expr")]
pub fn nat_eq_pred() -> Expr {
    app(c(name!("Eq"), &[1]), &[nat_mk_type()])
}
/// `propEq`: `mkApp (mkConst ``Eq [1]) (mkSort 0)`.
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.propEq", module = "Lean.Expr")]
pub fn prop_eq() -> Expr {
    app(
        c(name!("Eq"), &[1]),
        &[crate::data::vocab::expr::mk_sort(lvl(0))],
    )
}

// ----- Int -----

#[lean_obj::lean_export("Lean.Int.mkType", module = "Lean.Expr")]
pub fn int_mk_type() -> Expr {
    c(name!("Int"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstNeg", module = "Lean.Expr")]
pub fn int_mk_inst_neg() -> Expr {
    c(name!("Int.instNegInt"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstAdd", module = "Lean.Expr")]
pub fn int_mk_inst_add() -> Expr {
    c(name!("Int.instAdd"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHAdd", module = "Lean.Expr")]
pub fn int_mk_inst_hadd() -> Expr {
    app(
        c(name!("instHAdd"), &[0]),
        &[int_mk_type(), int_mk_inst_add()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstSub", module = "Lean.Expr")]
pub fn int_mk_inst_sub() -> Expr {
    c(name!("Int.instSub"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHSub", module = "Lean.Expr")]
pub fn int_mk_inst_hsub() -> Expr {
    app(
        c(name!("instHSub"), &[0]),
        &[int_mk_type(), int_mk_inst_sub()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstMul", module = "Lean.Expr")]
pub fn int_mk_inst_mul() -> Expr {
    c(name!("Int.instMul"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHMul", module = "Lean.Expr")]
pub fn int_mk_inst_hmul() -> Expr {
    app(
        c(name!("instHMul"), &[0]),
        &[int_mk_type(), int_mk_inst_mul()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstDiv", module = "Lean.Expr")]
pub fn int_mk_inst_div() -> Expr {
    c(name!("Int.instDiv"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHDiv", module = "Lean.Expr")]
pub fn int_mk_inst_hdiv() -> Expr {
    app(
        c(name!("instHDiv"), &[0]),
        &[int_mk_type(), int_mk_inst_div()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstMod", module = "Lean.Expr")]
pub fn int_mk_inst_mod() -> Expr {
    c(name!("Int.instMod"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstHMod", module = "Lean.Expr")]
pub fn int_mk_inst_hmod() -> Expr {
    app(
        c(name!("instHMod"), &[0]),
        &[int_mk_type(), int_mk_inst_mod()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstPow", module = "Lean.Expr")]
pub fn int_mk_inst_pow() -> Expr {
    c(name!("Int.instNatPow"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstPowNat", module = "Lean.Expr")]
pub fn int_mk_inst_pow_nat() -> Expr {
    app(
        c(name!("instPowNat"), &[0]),
        &[int_mk_type(), int_mk_inst_pow()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstHPow", module = "Lean.Expr")]
pub fn int_mk_inst_hpow() -> Expr {
    app(
        c(name!("instHPow"), &[0, 0]),
        &[int_mk_type(), nat_mk_type(), int_mk_inst_pow_nat()],
    )
}
#[lean_obj::lean_export("Lean.Int.mkInstLT", module = "Lean.Expr")]
pub fn int_mk_inst_lt() -> Expr {
    c(name!("Int.instLTInt"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstLE", module = "Lean.Expr")]
pub fn int_mk_inst_le() -> Expr {
    c(name!("Int.instLEInt"), &[])
}
#[lean_obj::lean_export("Lean.Int.mkInstNatCast", module = "Lean.Expr")]
pub fn int_mk_inst_nat_cast() -> Expr {
    c(name!("instNatCastInt"), &[])
}

#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intNegFn", module = "Lean.Expr")]
pub fn int_neg_fn() -> Expr {
    app(
        c(name!("Neg.neg"), &[0]),
        &[int_mk_type(), int_mk_inst_neg()],
    )
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intAddFn", module = "Lean.Expr")]
pub fn int_add_fn() -> Expr {
    let t = int_mk_type;
    op3(name!("HAdd.hAdd"), t(), t(), t(), int_mk_inst_hadd())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intSubFn", module = "Lean.Expr")]
pub fn int_sub_fn() -> Expr {
    let t = int_mk_type;
    op3(name!("HSub.hSub"), t(), t(), t(), int_mk_inst_hsub())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intMulFn", module = "Lean.Expr")]
pub fn int_mul_fn() -> Expr {
    let t = int_mk_type;
    op3(name!("HMul.hMul"), t(), t(), t(), int_mk_inst_hmul())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intDivFn", module = "Lean.Expr")]
pub fn int_div_fn() -> Expr {
    let t = int_mk_type;
    op3(name!("HDiv.hDiv"), t(), t(), t(), int_mk_inst_hdiv())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intModFn", module = "Lean.Expr")]
pub fn int_mod_fn() -> Expr {
    let t = int_mk_type;
    op3(name!("HMod.hMod"), t(), t(), t(), int_mk_inst_hmod())
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intPowNatFn", module = "Lean.Expr")]
pub fn int_pow_nat_fn() -> Expr {
    op3(
        name!("HPow.hPow"),
        int_mk_type(),
        nat_mk_type(),
        int_mk_type(),
        int_mk_inst_hpow(),
    )
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intNatCastFn", module = "Lean.Expr")]
pub fn int_nat_cast_fn() -> Expr {
    app(
        c(name!("NatCast.natCast"), &[0]),
        &[int_mk_type(), int_mk_inst_nat_cast()],
    )
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intLEPred", module = "Lean.Expr")]
pub fn int_le_pred() -> Expr {
    app(c(name!("LE.le"), &[0]), &[int_mk_type(), int_mk_inst_le()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intLTPred", module = "Lean.Expr")]
pub fn int_lt_pred() -> Expr {
    app(c(name!("LT.lt"), &[0]), &[int_mk_type(), int_mk_inst_lt()])
}
#[lean_obj::lean_export("_private.Lean.Expr.0.Lean.intEqPred", module = "Lean.Expr")]
pub fn int_eq_pred() -> Expr {
    app(c(name!("Eq"), &[1]), &[int_mk_type()])
}

// ----- Bool reflexivity -----

/// `reflBoolTrue`: `mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)`.
#[lean_obj::lean_export("Lean.reflBoolTrue", module = "Lean.Expr")]
pub fn refl_bool_true() -> Expr {
    app(
        c(name!("Eq.refl"), &[1]),
        &[c(name!("Bool"), &[]), c(name!("Bool.true"), &[])],
    )
}
#[lean_obj::lean_export("Lean.reflBoolFalse", module = "Lean.Expr")]
pub fn refl_bool_false() -> Expr {
    app(
        c(name!("Eq.refl"), &[1]),
        &[c(name!("Bool"), &[]), c(name!("Bool.false"), &[])],
    )
}
/// `eagerReflBoolTrue`: `eagerReduce (Eq Bool true true) reflBoolTrue`.
#[lean_obj::lean_export("Lean.eagerReflBoolTrue", module = "Lean.Expr")]
pub fn eager_refl_bool_true() -> Expr {
    let eq = app(
        c(name!("Eq"), &[1]),
        &[
            c(name!("Bool"), &[]),
            c(name!("Bool.true"), &[]),
            c(name!("Bool.true"), &[]),
        ],
    );
    app(c(name!("eagerReduce"), &[0]), &[eq, refl_bool_true()])
}
#[lean_obj::lean_export("Lean.eagerReflBoolFalse", module = "Lean.Expr")]
pub fn eager_refl_bool_false() -> Expr {
    let eq = app(
        c(name!("Eq"), &[1]),
        &[
            c(name!("Bool"), &[]),
            c(name!("Bool.false"), &[]),
            c(name!("Bool.false"), &[]),
        ],
    );
    app(c(name!("eagerReduce"), &[0]), &[eq, refl_bool_false()])
}

// ----- Inhabited defaults -----

/// `instance : Inhabited Expr`: `.const `_inhabitedExprDummy []`.
#[lean_obj::lean_export("Lean.instInhabitedExpr", module = "Lean.Expr")]
pub fn inst_inhabited_expr() -> Expr {
    c(name!("_inhabitedExprDummy"), &[])
}
