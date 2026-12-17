//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/FieldNormNum.lean`: numeral
//! normalization in fields of characteristic zero. `run?` (the field's instances), the instance
//! recognizers, `mkNatCast`/`mkIntCast`, `mkBin`/`mkUnary`, `eval`, `isApplicable`,
//! `evalFieldExpr?` and `normFieldExpr?`.
//!
//! `M := OptionT (ReaderT Context MetaM)` is `Res<Option<_>>` over MetaM with the context passed
//! along; `guard`/`failure` are `Ok(None)`.
//!
//! Safe code over MetaM and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::name;
use lean_obj::{Int, LArray, Nat};
use lean_types::init::data::rat::basic::{Rat, RatApi};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_init::arith::init::data::rat::basic as rat;

name! {
    FIELD = "Lean.Grind.Field",
    FIELD_TO_COMM_RING = "Lean.Grind.Field.toCommRing",
    COMM_RING_TO_RING = "Lean.Grind.CommRing.toRing",
    RING_TO_SEMIRING = "Lean.Grind.Ring.toSemiring",
    IS_CHAR_P = "Lean.Grind.IsCharP",
    INST_HADD = "instHAdd",
    SEMIRING_TO_ADD = "Lean.Grind.Semiring.toAdd",
    INST_HMUL = "instHMul",
    SEMIRING_TO_MUL = "Lean.Grind.Semiring.toMul",
    INST_HSUB = "instHSub",
    RING_TO_SUB = "Lean.Grind.Ring.toSub",
    INST_HDIV = "instHDiv",
    FIELD_TO_DIV = "Lean.Grind.Field.toDiv",
    RING_TO_NEG = "Lean.Grind.Ring.toNeg",
    FIELD_TO_INV = "Lean.Grind.Field.toInv",
    SEMIRING_NPOW = "Lean.Grind.Semiring.npow",
    FIELD_ZPOW = "Lean.Grind.Field.zpow",
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat",
    SEMIRING_NAT_CAST = "Lean.Grind.Semiring.natCast",
    RING_INT_CAST = "Lean.Grind.Ring.intCast",
    NAT_CAST_NAT_CAST = "NatCast.natCast",
    INT_CAST_INT_CAST = "IntCast.intCast",
    HADD_HADD = "HAdd.hAdd",
    HMUL_HMUL = "HMul.hMul",
    HSUB_HSUB = "HSub.hSub",
    HDIV_HDIV = "HDiv.hDiv",
    HPOW_HPOW = "HPow.hPow",
    NEG_NEG = "Neg.neg",
    INV_INV = "Inv.inv",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    NN_ADD_EQ = "Lean.Grind.Field.NormNum.add_eq",
    NN_MUL_EQ = "Lean.Grind.Field.NormNum.mul_eq",
    NN_SUB_EQ = "Lean.Grind.Field.NormNum.sub_eq",
    NN_DIV_EQ = "Lean.Grind.Field.NormNum.div_eq",
    NN_NEG_EQ = "Lean.Grind.Field.NormNum.neg_eq",
    NN_INV_EQ = "Lean.Grind.Field.NormNum.inv_eq",
    NN_OF_NAT_EQ = "Lean.Grind.Field.NormNum.ofNat_eq",
    NN_NAT_CAST_EQ = "Lean.Grind.Field.NormNum.natCast_eq",
    NN_INT_CAST_EQ = "Lean.Grind.Field.NormNum.intCast_eq",
    NN_NPOW_EQ = "Lean.Grind.Field.NormNum.npow_eq",
    NN_ZPOW_EQ = "Lean.Grind.Field.NormNum.zpow_eq",
    NN_EQ_INT = "Lean.Grind.Field.NormNum.eq_int",
    NN_EQ_INV = "Lean.Grind.Field.NormNum.eq_inv",
    NN_EQ_MUL_INV = "Lean.Grind.Field.NormNum.eq_mul_inv",
    RAT = "Rat",
    RAT_INST_DIV = "Rat.instDiv",
}

/// `FieldNormNum.Context`.
struct Ctx {
    u: Level,
    ty: Expr,
    field_inst: Expr,
    is_char0_inst: Expr,
    ring_inst: Expr,
    semiring_inst: Expr,
}

fn konst(n: &Name, u: &Level) -> Expr {
    Expr::r#const(n.clone(), List::from_vec(vec![u.clone()]))
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |acc, a| Expr::app(acc, a.clone()))
}

fn rfl_true() -> Expr {
    crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
        .get()
        .clone()
}

/// `run? type x`: `x` with the field structure of `type` (none when `type` is not a field of
/// characteristic zero).
fn run_q<R>(
    m: &mut MetaM<'_>,
    ty: &Expr,
    x: impl FnOnce(&mut MetaM<'_>, &Ctx) -> Res<Option<R>>,
) -> Res<Option<R>> {
    let Some(u) = crate::meta::dec_level::exports::get_dec_level_q(m, ty.clone())?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let field_ty = Expr::app(konst(FIELD.get(), &u), ty.clone());
    let Some(field_inst) = crate::sym::synth_instance::synth_instance_meta_q(m, field_ty)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let comm_ring_inst = app_n(
        konst(FIELD_TO_COMM_RING.get(), &u),
        &[ty.clone(), field_inst.clone()],
    );
    let ring_inst = app_n(
        konst(COMM_RING_TO_RING.get(), &u),
        &[ty.clone(), comm_ring_inst],
    );
    let semiring_inst = app_n(
        konst(RING_TO_SEMIRING.get(), &u),
        &[ty.clone(), ring_inst.clone()],
    );
    let is_char_p = app_n(
        konst(IS_CHAR_P.get(), &u),
        &[
            ty.clone(),
            semiring_inst.clone(),
            crate::data::vocab::expr::mk_nat_lit(Nat::small(0)),
        ],
    );
    crate::meta::check::exports::check_with_kernel(m, is_char_p.clone())?;
    let Some(is_char0_inst) = crate::sym::synth_instance::synth_instance_meta_q(m, is_char_p)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ctx = Ctx {
        u,
        ty: ty.clone(),
        field_inst,
        is_char0_inst,
        ring_inst,
        semiring_inst,
    };
    x(m, &ctx)
}

fn is_def_eq_i(m: &mut MetaM<'_>, inst: &Expr, expected: Expr) -> Res<bool> {
    crate::meta::meta_basic::exports::is_def_eq_i(m, inst.clone(), expected)
}

/// `isAddInst inst`.
fn is_add_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    let add = app_n(
        konst(SEMIRING_TO_ADD.get(), &c.u),
        &[c.ty.clone(), c.semiring_inst.clone()],
    );
    is_def_eq_i(
        m,
        inst,
        app_n(konst(INST_HADD.get(), &c.u), &[c.ty.clone(), add]),
    )
}

/// `isMulInst inst`.
fn is_mul_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    let mul = app_n(
        konst(SEMIRING_TO_MUL.get(), &c.u),
        &[c.ty.clone(), c.semiring_inst.clone()],
    );
    is_def_eq_i(
        m,
        inst,
        app_n(konst(INST_HMUL.get(), &c.u), &[c.ty.clone(), mul]),
    )
}

/// `isSubInst inst`.
fn is_sub_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    let sub = app_n(
        konst(RING_TO_SUB.get(), &c.u),
        &[c.ty.clone(), c.ring_inst.clone()],
    );
    is_def_eq_i(
        m,
        inst,
        app_n(konst(INST_HSUB.get(), &c.u), &[c.ty.clone(), sub]),
    )
}

/// `isDivInst inst`.
fn is_div_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    let div = app_n(
        konst(FIELD_TO_DIV.get(), &c.u),
        &[c.ty.clone(), c.field_inst.clone()],
    );
    is_def_eq_i(
        m,
        inst,
        app_n(konst(INST_HDIV.get(), &c.u), &[c.ty.clone(), div]),
    )
}

/// `isNegInst inst`.
fn is_neg_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(
        m,
        inst,
        app_n(
            konst(RING_TO_NEG.get(), &c.u),
            &[c.ty.clone(), c.ring_inst.clone()],
        ),
    )
}

/// `isInvInst inst`.
fn is_inv_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(
        m,
        inst,
        app_n(
            konst(FIELD_TO_INV.get(), &c.u),
            &[c.ty.clone(), c.field_inst.clone()],
        ),
    )
}

/// `isNPowInst inst`.
fn is_npow_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(
        m,
        inst,
        app_n(
            konst(SEMIRING_NPOW.get(), &c.u),
            &[c.ty.clone(), c.semiring_inst.clone()],
        ),
    )
}

/// `isZPowInst inst`.
fn is_zpow_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(
        m,
        inst,
        app_n(
            konst(FIELD_ZPOW.get(), &c.u),
            &[c.ty.clone(), c.field_inst.clone()],
        ),
    )
}

/// `isOfNatInst inst n`.
fn is_of_nat_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr, n: &Expr) -> Res<bool> {
    let e = app_n(
        konst(SEMIRING_OF_NAT.get(), &c.u),
        &[c.ty.clone(), c.semiring_inst.clone(), n.clone()],
    );
    is_def_eq_i(m, inst, e)
}

/// `mkNatCastInst`.
fn mk_nat_cast_inst(c: &Ctx) -> Expr {
    app_n(
        konst(SEMIRING_NAT_CAST.get(), &c.u),
        &[c.ty.clone(), c.semiring_inst.clone()],
    )
}

/// `mkIntCastInst`.
fn mk_int_cast_inst(c: &Ctx) -> Expr {
    app_n(
        konst(RING_INT_CAST.get(), &c.u),
        &[c.ty.clone(), c.ring_inst.clone()],
    )
}

/// `isNatCastInst inst` (private).
fn is_nat_cast_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(m, inst, mk_nat_cast_inst(c))
}

/// `isIntCastInst inst` (private).
fn is_int_cast_inst(m: &mut MetaM<'_>, c: &Ctx, inst: &Expr) -> Res<bool> {
    is_def_eq_i(m, inst, mk_int_cast_inst(c))
}

fn is_rethrown(ex: &lean_types::lean::exception::Exception) -> bool {
    crate::env::exception::is_interrupt(ex) || crate::env::core_m::is_runtime(ex.clone())
}

/// `mkNatCast n`: `NatCast.natCast n` through the type's own instance when it has one.
fn mk_nat_cast(m: &mut MetaM<'_>, c: &Ctx, n: &Nat) -> Res<Expr> {
    let n = crate::data::vocab::expr::mk_nat_lit(n.clone());
    let args = LArray::from_vec(vec![
        LOption::some(c.ty.clone()),
        LOption::none(),
        LOption::some(n.clone()),
    ]);
    match crate::meta::app_builder::exports::mk_app_opt_m(m, NAT_CAST_NAT_CAST.get().clone(), args)
    {
        Ok(e) => Ok(e),
        Err(ex) if is_rethrown(&ex) => Err(ex),
        Err(_) => Ok(app_n(
            konst(NAT_CAST_NAT_CAST.get(), &c.u),
            &[c.ty.clone(), mk_nat_cast_inst(c), n],
        )),
    }
}

/// `mkIntCast n`: `IntCast.intCast n` through the type's own instance when it has one.
fn mk_int_cast(m: &mut MetaM<'_>, c: &Ctx, n: &Int) -> Res<Expr> {
    let n = crate::data::vocab::expr3::mk_int_lit(n);
    let args = LArray::from_vec(vec![
        LOption::some(c.ty.clone()),
        LOption::none(),
        LOption::some(n.clone()),
    ]);
    match crate::meta::app_builder::exports::mk_app_opt_m(m, INT_CAST_INT_CAST.get().clone(), args)
    {
        Ok(e) => Ok(e),
        Err(ex) if is_rethrown(&ex) => Err(ex),
        Err(_) => Ok(app_n(
            konst(INT_CAST_INT_CAST.get(), &c.u),
            &[c.ty.clone(), mk_int_cast_inst(c), n],
        )),
    }
}

/// `toExpr (v : Rat)`.
pub(crate) fn rat_to_expr(v: &Rat) -> Expr {
    let mk_int = crate::data::vocab::to_expr::to_expr_entries::rat_mk_int;
    if *v.den() == Nat::small(1) {
        return mk_int(v.num());
    }
    let z = || List::from_vec(vec![Level::zero()]);
    let rat = Expr::r#const(RAT.get().clone(), List::nil());
    let inst = app_n(
        Expr::r#const(INST_HDIV.get().clone(), z()),
        &[
            rat.clone(),
            Expr::r#const(RAT_INST_DIV.get().clone(), List::nil()),
        ],
    );
    let zzz = List::from_vec(vec![Level::zero(), Level::zero(), Level::zero()]);
    app_n(
        Expr::r#const(HDIV_HDIV.get().clone(), zzz),
        &[
            rat.clone(),
            rat.clone(),
            rat,
            inst,
            mk_int(v.num()),
            mk_int(&Int::of_nat(v.den())),
        ],
    )
}

fn nat_e(n: &Nat) -> Expr {
    crate::sym::arith::to_expr::nat_to_expr(n)
}

fn int_e(n: &Int) -> Expr {
    crate::sym::arith::to_expr::int_to_expr(n)
}

fn rat_of_nat(n: &Nat) -> Rat {
    rat::of_int(Int::of_nat(n))
}

/// `mkBin declName a b r₁ r₂ op`.
fn mk_bin(
    c: &Ctx,
    decl_name: &Name,
    a: &Expr,
    b: &Expr,
    r1: (Rat, Expr),
    r2: (Rat, Expr),
    op: impl FnOnce(&Rat, &Rat) -> Rat,
) -> (Rat, Expr) {
    let (v1, h1) = r1;
    let (v2, h2) = r2;
    let v = op(&v1, &v2);
    let h = app_n(
        konst(decl_name, &c.u),
        &[
            c.ty.clone(),
            c.field_inst.clone(),
            c.is_char0_inst.clone(),
            a.clone(),
            b.clone(),
            rat_to_expr(&v1),
            rat_to_expr(&v2),
            rat_to_expr(&v),
        ],
    );
    (v, app_n(h, &[rfl_true(), h1, h2]))
}

/// `mkUnary declName a r op`.
fn mk_unary(
    c: &Ctx,
    decl_name: &Name,
    a: &Expr,
    r: (Rat, Expr),
    op: impl FnOnce(&Rat) -> Rat,
) -> (Rat, Expr) {
    let (v1, h1) = r;
    let v = op(&v1);
    let h = app_n(
        konst(decl_name, &c.u),
        &[
            c.ty.clone(),
            c.field_inst.clone(),
            a.clone(),
            rat_to_expr(&v1),
            rat_to_expr(&v),
            rfl_true(),
            h1,
        ],
    );
    (v, h)
}

/// The head constant and arguments of `e` as `match_expr` sees them (`e.cleanupAnnotations`, then
/// the spine).
fn head_args(e: &Expr) -> Option<(Name, Vec<Expr>)> {
    let (f, args) = crate::meta::expr_match::safe::spine(e);
    match f.view() {
        ExprView::Const { decl_name, .. } => Some((decl_name.clone(), args)),
        _ => None,
    }
}

macro_rules! guard {
    ($e:expr) => {
        if !$e {
            return Ok(None);
        }
    };
}

macro_rules! tri {
    ($e:expr) => {
        match $e? {
            Some(v) => v,
            None => return Ok(None),
        }
    };
}

/// `eval e`: `(v, h)` with `h : e = ofRat v`.
fn eval(m: &mut MetaM<'_>, c: &Ctx, e: &Expr) -> Res<Option<(Rat, Expr)>> {
    // `match_expr e with` in `do`: `instantiateMVarsIfMVarApp e` first.
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    let Some((head, args)) = head_args(&e) else {
        return Ok(None);
    };
    let n = args.len();
    if &head == HADD_HADD.get() && n == 6 {
        guard!(is_add_inst(m, c, &args[3])?);
        let ra = tri!(eval(m, c, &args[4]));
        let rb = tri!(eval(m, c, &args[5]));
        return Ok(Some(mk_bin(
            c,
            NN_ADD_EQ.get(),
            &args[4],
            &args[5],
            ra,
            rb,
            |x, y| rat::add(x.clone(), y.clone()),
        )));
    }
    if &head == HMUL_HMUL.get() && n == 6 {
        guard!(is_mul_inst(m, c, &args[3])?);
        let ra = tri!(eval(m, c, &args[4]));
        let rb = tri!(eval(m, c, &args[5]));
        return Ok(Some(mk_bin(
            c,
            NN_MUL_EQ.get(),
            &args[4],
            &args[5],
            ra,
            rb,
            |x, y| rat::mul(x, y.clone()),
        )));
    }
    if &head == HSUB_HSUB.get() && n == 6 {
        guard!(is_sub_inst(m, c, &args[3])?);
        let ra = tri!(eval(m, c, &args[4]));
        let rb = tri!(eval(m, c, &args[5]));
        return Ok(Some(mk_bin(
            c,
            NN_SUB_EQ.get(),
            &args[4],
            &args[5],
            ra,
            rb,
            |x, y| rat::sub(x.clone(), y.clone()),
        )));
    }
    if &head == HDIV_HDIV.get() && n == 6 {
        guard!(is_div_inst(m, c, &args[3])?);
        let ra = tri!(eval(m, c, &args[4]));
        let rb = tri!(eval(m, c, &args[5]));
        return Ok(Some(mk_bin(
            c,
            NN_DIV_EQ.get(),
            &args[4],
            &args[5],
            ra,
            rb,
            |x, y| rat::div(x, y.clone()),
        )));
    }
    if &head == NEG_NEG.get() && n == 3 {
        guard!(is_neg_inst(m, c, &args[1])?);
        let ra = tri!(eval(m, c, &args[2]));
        return Ok(Some(mk_unary(c, NN_NEG_EQ.get(), &args[2], ra, |x| {
            rat::neg(x.clone())
        })));
    }
    if &head == INV_INV.get() && n == 3 {
        guard!(is_inv_inst(m, c, &args[1])?);
        let ra = tri!(eval(m, c, &args[2]));
        return Ok(Some(mk_unary(c, NN_INV_EQ.get(), &args[2], ra, |x| {
            rat::inv(x.clone())
        })));
    }
    if &head == OF_NAT_OF_NAT.get() && n == 3 {
        guard!(is_of_nat_inst(m, c, &args[2], &args[1])?);
        let v = tri!(
            crate::meta::lit_values::exports::get_nat_value_q(m, &args[1])
                .map(|o| o.get().cloned())
        );
        let h = app_n(
            konst(NN_OF_NAT_EQ.get(), &c.u),
            &[c.ty.clone(), c.field_inst.clone(), nat_e(&v)],
        );
        return Ok(Some((rat_of_nat(&v), h)));
    }
    if &head == NAT_CAST_NAT_CAST.get() && n == 3 {
        guard!(is_nat_cast_inst(m, c, &args[1])?);
        let v = tri!(
            crate::meta::lit_values::exports::get_nat_value_q(m, &args[2])
                .map(|o| o.get().cloned())
        );
        let h = app_n(
            konst(NN_NAT_CAST_EQ.get(), &c.u),
            &[c.ty.clone(), c.field_inst.clone(), nat_e(&v)],
        );
        return Ok(Some((rat_of_nat(&v), h)));
    }
    if &head == INT_CAST_INT_CAST.get() && n == 3 {
        guard!(is_int_cast_inst(m, c, &args[1])?);
        let v = tri!(
            crate::meta::lit_values::exports::get_int_value_q(m, args[2].clone())
                .map(|o| o.get().cloned())
        );
        let h = app_n(
            konst(NN_INT_CAST_EQ.get(), &c.u),
            &[c.ty.clone(), c.field_inst.clone(), int_e(&v)],
        );
        return Ok(Some((rat::of_int(v), h)));
    }
    if &head == HPOW_HPOW.get() && n == 6 {
        let (inst, a, b) = (&args[3], &args[4], &args[5]);
        if is_npow_inst(m, c, inst)? {
            let (v1, h1) = tri!(eval(m, c, a));
            let k = tri!(
                crate::meta::lit_values::exports::get_nat_value_q(m, b).map(|o| o.get().cloned())
            );
            guard!(crate::env::safe_exponentiation::check_exponent(
                m.inner_mut(),
                k.clone(),
                false
            )?);
            let v = rat::pow(v1.clone(), &k);
            let h = app_n(
                konst(NN_NPOW_EQ.get(), &c.u),
                &[
                    c.ty.clone(),
                    c.field_inst.clone(),
                    c.is_char0_inst.clone(),
                    a.clone(),
                    nat_e(&k),
                    rat_to_expr(&v1),
                    rat_to_expr(&v),
                    rfl_true(),
                    h1,
                ],
            );
            return Ok(Some((v, h)));
        } else if is_zpow_inst(m, c, inst)? {
            let (v1, h1) = tri!(eval(m, c, a));
            let k = tri!(
                crate::meta::lit_values::exports::get_int_value_q(m, b.clone())
                    .map(|o| o.get().cloned())
            );
            guard!(crate::env::safe_exponentiation::check_exponent(
                m.inner_mut(),
                k.nat_abs(),
                false
            )?);
            let v = rat::zpow(v1.clone(), &k);
            let h = app_n(
                konst(NN_ZPOW_EQ.get(), &c.u),
                &[
                    c.ty.clone(),
                    c.field_inst.clone(),
                    c.is_char0_inst.clone(),
                    a.clone(),
                    int_e(&k),
                    rat_to_expr(&v1),
                    rat_to_expr(&v),
                    rfl_true(),
                    h1,
                ],
            );
            return Ok(Some((v, h)));
        } else {
            return Ok(None);
        }
    }
    Ok(None)
}

/// `isApplicable e`: whether `e` is built from field operations over numerals.
pub fn is_applicable(e: &Expr) -> bool {
    let Some((head, args)) = head_args(e) else {
        return false;
    };
    let n = args.len();
    let bin = [
        HADD_HADD.get(),
        HMUL_HMUL.get(),
        HSUB_HSUB.get(),
        HDIV_HDIV.get(),
        HPOW_HPOW.get(),
    ];
    if n == 6 && bin.contains(&&head) {
        return is_applicable(&args[4]) && is_applicable(&args[5]);
    }
    if n == 3 && (&head == NEG_NEG.get() || &head == INV_INV.get()) {
        return is_applicable(&args[2]);
    }
    n == 3
        && (&head == OF_NAT_OF_NAT.get()
            || &head == NAT_CAST_NAT_CAST.get()
            || &head == INT_CAST_INT_CAST.get())
}

/// `evalFieldExpr? e type`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.evalFieldExpr?", boxed)]
pub fn eval_field_expr_q(m: &mut MetaM<'_>, e: Expr, ty: Expr) -> Res<LOption<Prod<Rat, Expr>>> {
    if !is_applicable(&e) {
        return Ok(LOption::none());
    }
    let r = run_q(m, &ty, |m, c| eval(m, c, &e))?;
    Ok(LOption::from_option(r.map(|(v, h)| Prod::new(v, h))))
}

/// `normFieldExpr? e type`: `(r, h)` with `r` the normal form of `e`'s value (an integer cast,
/// an inverse of a natural cast, or their product) and `h : e = r`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.normFieldExpr?", boxed)]
pub fn norm_field_expr_q(m: &mut MetaM<'_>, e: Expr, ty: Expr) -> Res<LOption<Prod<Expr, Expr>>> {
    if !is_applicable(&e) {
        return Ok(LOption::none());
    }
    let r = run_q(m, &ty, |m, c| {
        let (v, h) = tri!(eval(m, c, &e));
        let (num, den) = (v.num().clone(), v.den().clone());
        if den == Nat::small(1) {
            let r = mk_int_cast(m, c, &num)?;
            let h = app_n(
                konst(NN_EQ_INT.get(), &c.u),
                &[
                    c.ty.clone(),
                    c.field_inst.clone(),
                    e.clone(),
                    rat_to_expr(&v),
                    int_e(&num),
                    rfl_true(),
                    h,
                ],
            );
            Ok(Some((r, h)))
        } else if num == Int::from_i64(1) {
            let r = mk_nat_cast(m, c, &den)?;
            let r = crate::meta::app_builder::exports::mk_app_m(
                m,
                INV_INV.get().clone(),
                LArray::from_vec(vec![r]),
            )?;
            let h = app_n(
                konst(NN_EQ_INV.get(), &c.u),
                &[
                    c.ty.clone(),
                    c.field_inst.clone(),
                    e.clone(),
                    rat_to_expr(&v),
                    nat_e(&den),
                    rfl_true(),
                    h,
                ],
            );
            Ok(Some((r, h)))
        } else {
            let n = mk_int_cast(m, c, &num)?;
            let d = mk_nat_cast(m, c, &den)?;
            let d = crate::meta::app_builder::exports::mk_app_m(
                m,
                INV_INV.get().clone(),
                LArray::from_vec(vec![d]),
            )?;
            let r = crate::meta::app_builder::exports::mk_mul(m, n, d)?;
            let h = app_n(
                konst(NN_EQ_MUL_INV.get(), &c.u),
                &[
                    c.ty.clone(),
                    c.field_inst.clone(),
                    e.clone(),
                    rat_to_expr(&v),
                    int_e(&num),
                    nat_e(&den),
                    rfl_true(),
                    h,
                ],
            );
            Ok(Some((r, h)))
        }
    })?;
    Ok(LOption::from_option(r.map(|(a, b)| Prod::new(a, b))))
}

/// `isApplicable`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.FieldNormNum.0.Lean.Meta.Grind.Arith.FieldNormNum.isApplicable",
    boxed
)]
pub fn entry_is_applicable(e: Expr) -> bool {
    is_applicable(&e)
}
