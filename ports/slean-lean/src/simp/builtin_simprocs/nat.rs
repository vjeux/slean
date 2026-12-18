//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the `Nat` simprocs that fold arithmetic, bitwise
//! operations, shifts, `log2`, comparisons and `==`/`!=` on numerals (`Nat.reduceAdd`,
//! `Nat.reduceLT`, …), the offset simprocs (`reduceEqDiff`, `reduceLeDiff`, `reduceSubDiff`, …) and
//! their helpers.

use super::util::eval_prop_step;
use super::*;

/// `Nat.fromExpr? e` (`getNatValue?`).
pub(super) fn from_expr(m: &mut SimpM<'_>, e: &Expr) -> R<Option<Nat>> {
    crate::meta::lit_values::get_nat_value_q(m.meta_m(), e)
}

/// `reduceUnary declName arity op e`.
fn reduce_unary(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat) -> Nat,
) -> R<TransformStep> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(dcontinue());
    }
    let Some(n) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(dcontinue());
    };
    Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
        op(&n),
    )))
}

fn bin_args(m: &mut SimpM<'_>, e: &Expr, decl: &Name, arity: usize) -> R<Option<(Nat, Nat)>> {
    if !is_app_of_arity(e, decl, arity) {
        return Ok(None);
    }
    let Some(n) = from_expr(m, &app_fn_arg(e))? else {
        return Ok(None);
    };
    let Some(k) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
        return Ok(None);
    };
    Ok(Some((n, k)))
}

/// `reduceBin declName arity op e`.
fn reduce_bin(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> Nat,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((n, k)) => TransformStep::done(crate::data::vocab::expr::mk_nat_lit(op(&n, &k))),
        None => dcontinue(),
    })
}

/// `reduceBinPred declName arity op e`.
fn reduce_bin_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<Step> {
    match bin_args(m, e, decl, arity)? {
        Some((n, k)) => eval_prop_step(m, e, op(&n, &k)),
        None => Ok(scontinue()),
    }
}

/// `reduceBoolPred declName arity op e`.
fn reduce_bool_pred(
    m: &mut SimpM<'_>,
    e: &Expr,
    decl: &Name,
    arity: usize,
    op: impl Fn(&Nat, &Nat) -> bool,
) -> R<TransformStep> {
    Ok(match bin_args(m, e, decl, arity)? {
        Some((n, k)) => TransformStep::done(to_expr_bool(op(&n, &k))),
        None => dcontinue(),
    })
}

/// `n ^ k` (`Nat.pow`, the runtime's `lean_nat_pow`).
pub(super) fn nat_pow(b: &Nat, n: &Nat) -> Nat {
    slean_rt::nat::pow(b, n)
}

fn limbs_of(n: &Nat) -> Vec<u64> {
    match n.to_u64() {
        Some(v) => vec![v],
        None => n.limbs().map(<[u64]>::to_vec).unwrap_or_default(),
    }
}

/// `n &&& m` (`Nat.land`).
pub(super) fn nat_land(a: &Nat, b: &Nat) -> Nat {
    if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64()) {
        return Nat::from_u64(x & y);
    }
    let (x, y) = (limbs_of(a), limbs_of(b));
    Nat::from_limbs(
        &x.iter()
            .zip(y.iter())
            .map(|(p, q)| p & q)
            .collect::<Vec<_>>(),
    )
}

fn zip_longest(a: &Nat, b: &Nat, f: impl Fn(u64, u64) -> u64) -> Nat {
    let (x, y) = (limbs_of(a), limbs_of(b));
    let n = x.len().max(y.len());
    let r: Vec<u64> = (0..n)
        .map(|i| {
            f(
                x.get(i).copied().unwrap_or(0),
                y.get(i).copied().unwrap_or(0),
            )
        })
        .collect();
    Nat::from_limbs(&r)
}

/// `n ||| m` (`Nat.lor`).
pub(super) fn nat_lor(a: &Nat, b: &Nat) -> Nat {
    if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64()) {
        return Nat::from_u64(x | y);
    }
    zip_longest(a, b, |p, q| p | q)
}

/// `n ^^^ m` (`Nat.xor`).
pub(super) fn nat_xor(a: &Nat, b: &Nat) -> Nat {
    if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64()) {
        return Nat::from_u64(x ^ y);
    }
    zip_longest(a, b, |p, q| p ^ q)
}

/// `n <<< m` (`Nat.shiftLeft`, the runtime's `lean_nat_shiftl`).
pub(super) fn nat_shift_left(a: &Nat, b: &Nat) -> Nat {
    a.shiftl(b)
}

/// `n >>> m` (`Nat.shiftRight`).
pub(super) fn nat_shift_right(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_u64() else {
        return Nat::small(0);
    };
    if let Some(x) = a.to_u64() {
        return Nat::from_u64(if s >= 64 { 0 } else { x >> s });
    }
    let x = limbs_of(a);
    let (w, r) = ((s / 64) as usize, (s % 64) as u32);
    if w >= x.len() {
        return Nat::small(0);
    }
    let src = &x[w..];
    let out: Vec<u64> = (0..src.len())
        .map(|i| {
            let lo = src[i] >> r;
            let hi = if r == 0 {
                0
            } else {
                src.get(i + 1).map_or(0, |h| h << (64 - r))
            };
            lo | hi
        })
        .collect();
    Nat::from_limbs(&out)
}

/// `Nat.powMod b e m`, by its recursion.
pub(super) fn pow_mod(b: &Nat, e: &Nat, m: &Nat) -> Nat {
    if e.is_zero() {
        return Nat::small(1).modulo(m);
    }
    let r = pow_mod(&b.mul(b).modulo(m), &e.div(&Nat::small(2)), m);
    if e.modulo(&Nat::small(2)) == Nat::small(1) {
        r.mul(b).modulo(m)
    } else {
        r
    }
}

crate::static_name! {
    N_LOG2 = "Nat.log2";
    N_POW_MOD = "Nat.powMod";
    N_HAND = "HAnd.hAnd";
    N_HXOR = "HXor.hXor";
    N_HOR = "HOr.hOr";
    N_HSHL = "HShiftLeft.hShiftLeft";
    N_HSHR = "HShiftRight.hShiftRight";
    N_ADD = "Add.add";
    N_NAT_ADD = "Nat.add";
    N_NAT = "Nat";
    N_INST_HADD = "instHAdd";
    N_INST_ADD_NAT = "instAddNat";
    N_INST_SUB_NAT = "instSubNat";
    N_INST_HSUB = "instHSub";
    N_EQ = "Eq";
    N_INST_BEQ_OF_DEC_EQ = "instBEqOfDecidableEq";
    N_INST_DEC_EQ_NAT = "instDecidableEqNat";
    N_LE = "LE.le";
    N_INST_LE_NAT = "instLENat";
    N_INST_LT_NAT = "instLTNat";
    N_OF_DECIDE_EQ_TRUE = "of_decide_eq_true";
    N_EQ_TRUE_OF_DECIDE = "eq_true_of_decide";
    N_EQ_FALSE_OF_DECIDE = "eq_false_of_decide";
    N_DVD = "Dvd.dvd";
    N_NAT_INST_DVD = "Nat.instDvd";
    N_DVD_TRUE = "Nat.dvd_eq_true_of_mod_eq_zero";
    N_DVD_FALSE = "Nat.dvd_eq_false_of_mod_ne_zero";
    N_ADD_EQ_LE = "Nat.Simproc.add_eq_le";
    N_ADD_EQ_GT = "Nat.Simproc.add_eq_gt";
    N_EQ_ADD_LE = "Nat.Simproc.eq_add_le";
    N_EQ_ADD_GT = "Nat.Simproc.eq_add_gt";
    N_ADD_EQ_ADD_LE = "Nat.Simproc.add_eq_add_le";
    N_ADD_EQ_ADD_GE = "Nat.Simproc.add_eq_add_ge";
    N_ADD_EQ_ADD_CANCEL = "Nat.Simproc.add_eq_add_cancel";
    N_BEQ_FALSE_OF_EQ_FALSE = "Nat.Simproc.beqFalseOfEqFalse";
    N_BEQ_EQ_OF_EQ_EQ = "Nat.Simproc.beqEqOfEqEq";
    N_BNE_TRUE_OF_EQ_FALSE = "Nat.Simproc.bneTrueOfEqFalse";
    N_BNE_EQ_OF_EQ_EQ = "Nat.Simproc.bneEqOfEqEq";
    N_ADD_LE_LE = "Nat.Simproc.add_le_le";
    N_ADD_LE_GT = "Nat.Simproc.add_le_gt";
    N_LE_ADD_LE = "Nat.Simproc.le_add_le";
    N_LE_ADD_GE = "Nat.Simproc.le_add_ge";
    N_ADD_LE_ADD_LE = "Nat.Simproc.add_le_add_le";
    N_ADD_LE_ADD_GE = "Nat.Simproc.add_le_add_ge";
    N_ADD_LE_ADD_CANCEL = "Nat.Simproc.add_le_add_cancel";
    N_ADD_SUB_LE = "Nat.Simproc.add_sub_le";
    N_ADD_SUB_CANCEL = "Nat.Simproc.add_sub_cancel";
    N_ADD_SUB_ASSOC = "Nat.add_sub_assoc";
    N_SUB_ADD_EQ_COMM = "Nat.Simproc.sub_add_eq_comm";
    N_ADD_SUB_ADD_LE = "Nat.Simproc.add_sub_add_le";
    N_ADD_SUB_ADD_GE = "Nat.Simproc.add_sub_add_ge";
    N_ADD_SUB_ADD_CANCEL = "Nat.Simproc.add_sub_add_cancel";
}

fn nat_ty() -> Expr {
    mk_const(N_NAT.get())
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn zero_us(k: usize) -> List<Level> {
    (0..k).fold(List::nil(), |l, _| List::cons(Level::zero(), l))
}

/// `Nat.mkInstHAdd`.
fn mk_inst_hadd() -> Expr {
    app_n(
        Expr::r#const(N_INST_HADD.get().clone(), zero_us(1)),
        &[nat_ty(), mk_const(N_INST_ADD_NAT.get())],
    )
}

/// `NatOffset`.
enum NatOffset {
    Const(Nat),
    Offset(Expr, Expr, Nat),
}

/// `NatOffset.asOffset e`.
fn as_offset(m: &mut SimpM<'_>, e: &Expr) -> R<Option<(Expr, Nat)>> {
    if is_app_of_arity(e, N_HADD.get(), 6) {
        let inst = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(e),
        ));
        if !crate::meta::offset::matches_instance(m.meta_m(), &inst, &mk_inst_hadd())? {
            return Ok(None);
        }
        let b = app_fn_arg(e);
        let o = crate::data::vocab::expr::app_arg_bang(e);
        let Some(n) = from_expr(m, &o)? else {
            return Ok(None);
        };
        Ok(Some((b, n)))
    } else if is_app_of_arity(e, N_ADD.get(), 4) {
        let inst = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(
            &crate::data::vocab::expr::app_fn_bang(e),
        ));
        if !crate::meta::offset::matches_instance(
            m.meta_m(),
            &inst,
            &mk_const(N_INST_ADD_NAT.get()),
        )? {
            return Ok(None);
        }
        let b = app_fn_arg(e);
        let Some(n) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(None);
        };
        Ok(Some((b, n)))
    } else if is_app_of_arity(e, N_NAT_ADD.get(), 2) {
        let b = app_fn_arg(e);
        let Some(n) = from_expr(m, &crate::data::vocab::expr::app_arg_bang(e))? else {
            return Ok(None);
        };
        Ok(Some((b, n)))
    } else if is_app_of_arity(e, N_NAT_SUCC.get(), 1) {
        Ok(Some((
            crate::data::vocab::expr::app_arg_bang(e),
            Nat::small(1),
        )))
    } else {
        Ok(None)
    }
}

/// `NatOffset.fromExprAux e inc`.
fn from_expr_aux(m: &mut SimpM<'_>, e: &Expr, inc: Nat) -> R<Option<(Expr, Nat)>> {
    let mut e = crate::data::vocab::expr::consume_mdata(e);
    let mut inc = inc;
    loop {
        match as_offset(m, &e)? {
            Some((b, o)) => {
                inc = inc.add(&o);
                e = crate::data::vocab::expr::consume_mdata(&b);
            }
            None => return Ok(if !inc.is_zero() { Some((e, inc)) } else { None }),
        }
    }
}

/// `NatOffset.fromExpr? e inc`.
fn offset_from_expr(m: &mut SimpM<'_>, e: &Expr, inc: Nat) -> R<Option<NatOffset>> {
    if let Some(n) = from_expr(m, e)? {
        return Ok(Some(NatOffset::Const(n.add(&inc))));
    }
    Ok(from_expr_aux(m, e, inc)?
        .map(|(b, o)| NatOffset::Offset(b, crate::data::vocab::expr::mk_nat_lit(o.clone()), o)))
}

fn mk_add_nat(x: Expr, y: Expr) -> Expr {
    let nat = nat_ty();
    let inst = app_n(
        Expr::r#const(N_INST_HADD.get().clone(), zero_us(1)),
        &[nat.clone(), mk_const(N_INST_ADD_NAT.get())],
    );
    app_n(
        Expr::r#const(N_HADD.get().clone(), zero_us(3)),
        &[nat.clone(), nat.clone(), nat, inst, x, y],
    )
}

fn mk_sub_nat(x: Expr, y: Expr) -> Expr {
    let nat = nat_ty();
    let inst = app_n(
        Expr::r#const(N_INST_HSUB.get().clone(), zero_us(1)),
        &[nat.clone(), mk_const(N_INST_SUB_NAT.get())],
    );
    app_n(
        Expr::r#const(N_HSUB.get().clone(), zero_us(3)),
        &[nat.clone(), nat.clone(), nat, inst, x, y],
    )
}

fn mk_eq_nat(x: Expr, y: Expr) -> Expr {
    let one = List::cons(Level::succ(Level::zero()), List::nil());
    app_n(Expr::r#const(N_EQ.get().clone(), one), &[nat_ty(), x, y])
}

/// `mkBEqNatInstance`, a closed term built once per process (spec 002 FR16).
static MK_BEQ_NAT_INSTANCE: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| {
    app_n(
        Expr::r#const(N_INST_BEQ_OF_DEC_EQ.get().clone(), zero_us(1)),
        &[nat_ty(), mk_const(N_INST_DEC_EQ_NAT.get())],
    )
});

/// `mkBEqNatInstance`: `mkAppN (mkConst ``instBEqOfDecidableEq [0]) #[Nat, instDecidableEqNat]`,
/// the shared closed term (also the module's global, `exports::mk_beq_nat_instance`).
pub fn mk_beq_nat_instance() -> Expr {
    MK_BEQ_NAT_INSTANCE.get().clone()
}

fn mk_beq_nat(x: Expr, y: Expr) -> Expr {
    app_n(
        Expr::r#const(N_BEQ.get().clone(), zero_us(1)),
        &[nat_ty(), mk_beq_nat_instance(), x, y],
    )
}

fn mk_bne_nat(x: Expr, y: Expr) -> Expr {
    app_n(
        Expr::r#const(N_BNE.get().clone(), zero_us(1)),
        &[nat_ty(), mk_beq_nat_instance(), x, y],
    )
}

fn mk_le_nat(x: Expr, y: Expr) -> Expr {
    app_n(
        Expr::r#const(N_LE.get().clone(), zero_us(1)),
        &[nat_ty(), mk_const(N_INST_LE_NAT.get()), x, y],
    )
}

fn mk_ge_nat(x: Expr, y: Expr) -> Expr {
    mk_le_nat(y, x)
}

fn mk_lt_nat(x: Expr, y: Expr) -> Expr {
    app_n(
        Expr::r#const(N_LT.get().clone(), zero_us(1)),
        &[nat_ty(), mk_const(N_INST_LT_NAT.get()), x, y],
    )
}

fn mk_gt_nat(x: Expr, y: Expr) -> Expr {
    mk_lt_nat(y, x)
}

/// `mkOfDecideEqTrue p`.
fn mk_of_decide_eq_true(m: &mut SimpM<'_>, p: Expr) -> R<Expr> {
    let d = crate::meta::app_builder::mk_decide(m.meta_m(), p.clone())?;
    let refl = crate::meta::app_builder::mk_eq_refl(m.meta_m(), mk_const(N_BOOL_TRUE.get()))?;
    Ok(app_n(
        mk_const(N_OF_DECIDE_EQ_TRUE.get()),
        &[p, crate::data::vocab::expr::app_arg_bang(&d), refl],
    ))
}

fn env_contains(m: &mut SimpM<'_>, n: &Name) -> bool {
    crate::env::environment::contains(m.meta_m().env().clone(), n.clone(), false)
}

/// `applySimprocConst expr nm args`.
fn apply_simproc_const(m: &mut SimpM<'_>, expr: Expr, nm: &Name, args: &[Expr]) -> R<Step> {
    if !env_contains(m, nm) {
        return Ok(scontinue());
    }
    let proof = app_n(mk_const(nm), args);
    Ok(Step::visit(mk_result(expr, Some(proof), true)))
}

/// `EqResult`.
enum EqResult {
    Decide(bool),
    False(Expr),
    Eq(Expr, Expr, Expr),
}

/// `applyEqLemma e lemmaName args`.
fn apply_eq_lemma(
    m: &mut SimpM<'_>,
    e: impl FnOnce(Expr) -> EqResult,
    nm: &Name,
    args: &[Expr],
) -> R<Option<EqResult>> {
    if !env_contains(m, nm) {
        return Ok(None);
    }
    Ok(Some(e(app_n(mk_const(nm), args))))
}

fn nat_lit(n: Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n)
}

/// `reduceNatEqExpr x y`.
fn reduce_nat_eq_expr(m: &mut SimpM<'_>, x: &Expr, y: &Expr) -> R<Option<EqResult>> {
    let Some(xno) = offset_from_expr(m, x, Nat::small(0))? else {
        return Ok(None);
    };
    let Some(yno) = offset_from_expr(m, y, Nat::small(0))? else {
        return Ok(None);
    };
    match (xno, yno) {
        (NatOffset::Const(xn), NatOffset::Const(yn)) => Ok(Some(EqResult::Decide(xn == yn))),
        (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
            if xn <= yn {
                let le = mk_of_decide_eq_true(m, mk_le_nat(xo.clone(), y.clone()))?;
                let z = nat_lit(yn.sub(&xn));
                let xb2 = xb.clone();
                apply_eq_lemma(
                    m,
                    move |p| EqResult::Eq(xb2, z, p),
                    N_ADD_EQ_LE.get(),
                    &[xb, xo, y.clone(), le],
                )
            } else {
                let gt = mk_of_decide_eq_true(m, mk_gt_nat(xo.clone(), y.clone()))?;
                apply_eq_lemma(
                    m,
                    EqResult::False,
                    N_ADD_EQ_GT.get(),
                    &[xb, xo, y.clone(), gt],
                )
            }
        }
        (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
            if yn <= xn {
                let le = mk_of_decide_eq_true(m, mk_le_nat(yo.clone(), x.clone()))?;
                let z = nat_lit(xn.sub(&yn));
                let yb2 = yb.clone();
                apply_eq_lemma(
                    m,
                    move |p| EqResult::Eq(yb2, z, p),
                    N_EQ_ADD_LE.get(),
                    &[x.clone(), yb, yo, le],
                )
            } else {
                let gt = mk_of_decide_eq_true(m, mk_gt_nat(yo.clone(), x.clone()))?;
                apply_eq_lemma(
                    m,
                    EqResult::False,
                    N_EQ_ADD_GT.get(),
                    &[x.clone(), yb, yo, gt],
                )
            }
        }
        (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn == yn {
                // `xo` and `yo` are the same literal. Not `add_eq_add_le`: the kernel would check
                // `yb + (yo - xo) =?= yb`, and it may unfold `yb` instead of `+`.
                let (xb2, yb2) = (xb.clone(), yb.clone());
                apply_eq_lemma(
                    m,
                    move |p| EqResult::Eq(xb2, yb2, p),
                    N_ADD_EQ_ADD_CANCEL.get(),
                    &[xb, yb, xo],
                )
            } else if xn < yn {
                let zb = mk_add_nat(yb.clone(), nat_lit(yn.sub(&xn)));
                let le = mk_of_decide_eq_true(m, mk_le_nat(xo.clone(), yo.clone()))?;
                let xb2 = xb.clone();
                apply_eq_lemma(
                    m,
                    move |p| EqResult::Eq(xb2, zb, p),
                    N_ADD_EQ_ADD_LE.get(),
                    &[xb, yb, xo, yo, le],
                )
            } else {
                let zb = mk_add_nat(xb.clone(), nat_lit(xn.sub(&yn)));
                let ge = mk_of_decide_eq_true(m, mk_ge_nat(xo.clone(), yo.clone()))?;
                let yb2 = yb.clone();
                apply_eq_lemma(
                    m,
                    move |p| EqResult::Eq(zb, yb2, p),
                    N_ADD_EQ_ADD_GE.get(),
                    &[xb, yb, xo, yo, ge],
                )
            }
        }
    }
}

/// `reduceLTLE nm arity isLT e`.
fn reduce_lt_le(m: &mut SimpM<'_>, nm: &Name, arity: usize, is_lt: bool, e: &Expr) -> R<Step> {
    if !is_app_of_arity(e, nm, arity) {
        return Ok(scontinue());
    }
    let x = app_fn_arg(e);
    let y = crate::data::vocab::expr::app_arg_bang(e);
    let Some(xno) = offset_from_expr(m, &x, Nat::small(if is_lt { 1 } else { 0 }))? else {
        return Ok(scontinue());
    };
    let Some(yno) = offset_from_expr(m, &y, Nat::small(0))? else {
        return Ok(scontinue());
    };
    match (xno, yno) {
        (NatOffset::Const(xn), NatOffset::Const(yn)) => eval_prop_step(m, e, xn <= yn),
        (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
            if xn <= yn {
                let fin = mk_le_nat(xb.clone(), nat_lit(yn.sub(&xn)));
                let le = mk_of_decide_eq_true(m, mk_le_nat(xo.clone(), y.clone()))?;
                apply_simproc_const(m, fin, N_ADD_LE_LE.get(), &[xb, xo, y, le])
            } else {
                let gt = mk_of_decide_eq_true(m, mk_gt_nat(xo.clone(), y.clone()))?;
                apply_simproc_const(
                    m,
                    mk_const(N_FALSE.get()),
                    N_ADD_LE_GT.get(),
                    &[xb, xo, y, gt],
                )
            }
        }
        (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn <= yn {
                let le = mk_of_decide_eq_true(m, mk_le_nat(x.clone(), yo.clone()))?;
                apply_simproc_const(
                    m,
                    mk_const(N_TRUE.get()),
                    N_LE_ADD_LE.get(),
                    &[x, yb, yo, le],
                )
            } else {
                let fin = mk_le_nat(nat_lit(xn.sub(&yn)), yb.clone());
                let ge = mk_of_decide_eq_true(m, mk_ge_nat(x.clone(), yo.clone()))?;
                apply_simproc_const(m, fin, N_LE_ADD_GE.get(), &[x, yb, yo, ge])
            }
        }
        (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn == yn {
                // See `reduceNatEqExpr`.
                let fin = mk_le_nat(xb.clone(), yb.clone());
                apply_simproc_const(m, fin, N_ADD_LE_ADD_CANCEL.get(), &[xb, yb, xo])
            } else if xn < yn {
                let fin = mk_le_nat(xb.clone(), mk_add_nat(yb.clone(), nat_lit(yn.sub(&xn))));
                let le = mk_of_decide_eq_true(m, mk_le_nat(xo.clone(), yo.clone()))?;
                apply_simproc_const(m, fin, N_ADD_LE_ADD_LE.get(), &[xb, yb, xo, yo, le])
            } else {
                let fin = mk_le_nat(mk_add_nat(xb.clone(), nat_lit(xn.sub(&yn))), yb.clone());
                let ge = mk_of_decide_eq_true(m, mk_ge_nat(xo.clone(), yo.clone()))?;
                apply_simproc_const(m, fin, N_ADD_LE_ADD_GE.get(), &[xb, yb, xo, yo, ge])
            }
        }
    }
}

/// The compiled entries: each simproc as the IR has it (`Expr → SimpM Step` / `SimpM DStep`).
pub mod exports {

    /// `Nat.mkBEqNatInstance` (private), the module's global.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.0.Nat.mkBEqNatInstance",
        module = "Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat"
    )]
    pub fn mk_beq_nat_instance() -> Expr {
        super::mk_beq_nat_instance()
    }
    use super::*;

    /// `Lean.Nat.fromExpr? e`: `getNatValue? e`.
    #[lean_obj::lean_export("Lean.Nat.fromExpr?", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn from_expr_q(m: &mut SimpM<'_>, e: &Expr) -> R<lean_types::Option<Nat>> {
        use lean_types::containers::OptionApi as _;
        Ok(lean_types::Option::from_option(super::from_expr(m, e)?))
    }

    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceSucc",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:52",
        keys = "c:Nat.succ:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSucc", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_succ(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, &e, N_NAT_SUCC.get(), 1, |n| n.add(&Nat::small(1)))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceAdd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:63",
        keys = "c:HAdd.hAdd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceAdd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_add(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HADD.get(), 6, |a, b| a.add(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceMul",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:65",
        keys = "c:HMul.hMul:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceMul", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mul(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMUL.get(), 6, |a, b| a.mul(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceSub",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:67",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSub", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HSUB.get(), 6, |a, b| a.sub(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceDiv",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:69",
        keys = "c:HDiv.hDiv:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceDiv", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_div(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HDIV.get(), 6, |a, b| a.div(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:71",
        keys = "c:HMod.hMod:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_HMOD.get(), 6, |a, b| a.modulo(b))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceGcd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:110",
        keys = "c:Nat.gcd:2 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceGcd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gcd(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, &e, N_GCD.get(), 2, |a, b| a.gcd(b))
    }
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceLT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:113",
        keys = "c:LT.lt:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_lt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_LT.get(), 4, |a, b| a < b)
    }
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceGT",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:115",
        keys = "c:LT.lt:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceGT", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_gt(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_bin_pred(m, &e, N_GT.get(), 4, |a, b| a > b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceBEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:117",
        keys = "c:BEq.beq:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBEq", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BEQ.get(), 4, |a, b| a == b)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceBNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:119",
        keys = "c:bne:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBNe", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bool_pred(m, &e, N_BNE.get(), 4, |a, b| a != b)
    }
    /// `Nat.isValue`: `let_expr OfNat.ofNat _ _ _ ← e | continue; done e`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.isValue",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:123",
        keys = "c:OfNat.ofNat:3 c:Nat:0 * *",
        sets = "seval"
    )]
    #[lean_obj::lean_export("Nat.isValue", monad = MetaSimpM, boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn is_value(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        if let_expr_m(m, &e, N_OF_NAT.get(), 3).is_some() {
            Ok(TransformStep::done(e))
        } else {
            Ok(dcontinue())
        }
    }
    /// `Nat.reducePow`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reducePow",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:74",
        keys = "c:HPow.hPow:6 c:Nat:0 * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reducePow", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        // `let_expr HPow.hPow _ _ _ _ n m := e`: no `instantiateMVarsIfMVarApp`.
        let Some(args) = match_expr(e, N_HPOW.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some(n) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        let warning = {
            use lean_types::init::meta_types::SimpConfigApi as _;
            m.simp_ctx().config().warn_exponents()
        };
        if !crate::env::safe_exponentiation::check_exponent(
            m.meta_m().inner_mut(),
            k.clone(),
            warning,
        )? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            nat_pow(&n, &k),
        )))
    }

    /// `Nat.reduceLog2`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceLog2",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:54",
        keys = "c:Nat.log2:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLog2", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_log2(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_unary(m, e, N_LOG2.get(), 1, |n| {
            slean_init::arith::init::data::nat::log2::log2(n)
        })
    }
    /// `Nat.reducePowMod`.
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reducePowMod",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:83",
        keys = "c:Nat.powMod:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reducePowMod", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_pow_mod(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        let Some(args) = match_expr(e, N_POW_MOD.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(b) = from_expr(m, &args[0])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let Some(md) = from_expr(m, &args[2])? else {
            return Ok(dcontinue());
        };
        if md.is_zero() {
            let warning = {
                use lean_types::init::meta_types::SimpConfigApi as _;
                m.simp_ctx().config().warn_exponents()
            };
            if !crate::env::safe_exponentiation::check_exponent(
                m.meta_m().inner_mut(),
                k.clone(),
                warning,
            )? {
                return Ok(dcontinue());
            }
        }
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            pow_mod(&b, &k, &md),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceAnd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:95",
        keys = "c:HAnd.hAnd:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceAnd", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_and(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HAND.get(), 6, nat_land)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceXor",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:97",
        keys = "c:HXor.hXor:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceXor", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_xor(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HXOR.get(), 6, nat_xor)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceOr",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:99",
        keys = "c:HOr.hOr:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceOr", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_or(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HOR.get(), 6, nat_lor)
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceShiftLeft",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:102",
        keys = "c:HShiftLeft.hShiftLeft:6 * * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceShiftLeft", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_left(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        // `let_expr HShiftLeft.hShiftLeft _ _ _ _ n m := e`.
        let Some(args) = match_expr(e, N_HSHL.get(), 6) else {
            return Ok(dcontinue());
        };
        let Some(n) = from_expr(m, &args[4])? else {
            return Ok(dcontinue());
        };
        let Some(k) = from_expr(m, &args[5])? else {
            return Ok(dcontinue());
        };
        if !check_shift_left(m, &n, &k)? {
            return Ok(dcontinue());
        }
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            nat_shift_left(&n, &k),
        )))
    }
    #[lean_obj::builtin_dsimproc(
        decl = "Nat.reduceShiftRight",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:106",
        keys = "c:HShiftRight.hShiftRight:6 * * c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceShiftRight", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_shift_right(m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        reduce_bin(m, e, N_HSHR.get(), 6, nat_shift_right)
    }
    /// `Nat.reduceEqDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceEqDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:277",
        keys = "c:Eq:3 c:Nat:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceEqDiff", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_eq_diff(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let x = app_fn_arg(&e);
        let y = crate::data::vocab::expr::app_arg_bang(&e);
        match reduce_nat_eq_expr(m, &x, &y)? {
            None => Ok(scontinue()),
            Some(EqResult::Decide(b)) => {
                let d = crate::meta::app_builder::mk_decide(m.meta_m(), e.clone())?;
                let (lemma, bv, res) = if b {
                    (N_EQ_TRUE_OF_DECIDE.get(), N_BOOL_TRUE.get(), N_TRUE.get())
                } else {
                    (
                        N_EQ_FALSE_OF_DECIDE.get(),
                        N_BOOL_FALSE.get(),
                        N_FALSE.get(),
                    )
                };
                let refl = crate::meta::app_builder::mk_eq_refl(m.meta_m(), mk_const(bv))?;
                let p = app_n(
                    mk_const(lemma),
                    &[e.clone(), crate::data::vocab::expr::app_arg_bang(&d), refl],
                );
                Ok(Step::done(mk_result(mk_const(res), Some(p), true)))
            }
            Some(EqResult::False(p)) => Ok(Step::done(mk_result(
                mk_const(N_FALSE.get()),
                Some(p),
                true,
            ))),
            Some(EqResult::Eq(a, b, p)) => {
                Ok(Step::visit(mk_result(mk_eq_nat(a, b), Some(p), true)))
            }
        }
    }
    /// `Nat.reduceBeqDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceBeqDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:299",
        keys = "c:BEq.beq:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBeqDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_beq_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        if !is_app_of_arity(e, N_BEQ.get(), 4) {
            return Ok(scontinue());
        }
        let x = app_fn_arg(e);
        let y = crate::data::vocab::expr::app_arg_bang(e);
        match reduce_nat_eq_expr(m, &x, &y)? {
            None => Ok(scontinue()),
            Some(EqResult::Decide(b)) => Ok(Step::done(mk_result(to_expr_bool(b), None, true))),
            Some(EqResult::False(p)) => {
                let q = app_n(mk_const(N_BEQ_FALSE_OF_EQ_FALSE.get()), &[x, y, p]);
                Ok(Step::done(mk_result(
                    mk_const(N_BOOL_FALSE.get()),
                    Some(q),
                    true,
                )))
            }
            Some(EqResult::Eq(u, v, p)) => {
                let q = app_n(
                    mk_const(N_BEQ_EQ_OF_EQ_EQ.get()),
                    &[x, y, u.clone(), v.clone(), p],
                );
                Ok(Step::visit(mk_result(mk_beq_nat(u, v), Some(q), true)))
            }
        }
    }
    /// `Nat.reduceBneDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceBneDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:317",
        keys = "c:bne:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceBneDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_bne_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        if !is_app_of_arity(e, N_BNE.get(), 4) {
            return Ok(scontinue());
        }
        let x = app_fn_arg(e);
        let y = crate::data::vocab::expr::app_arg_bang(e);
        match reduce_nat_eq_expr(m, &x, &y)? {
            None => Ok(scontinue()),
            Some(EqResult::Decide(b)) => Ok(Step::done(mk_result(to_expr_bool(!b), None, true))),
            Some(EqResult::False(p)) => {
                let q = app_n(mk_const(N_BNE_TRUE_OF_EQ_FALSE.get()), &[x, y, p]);
                Ok(Step::done(mk_result(
                    mk_const(N_BOOL_TRUE.get()),
                    Some(q),
                    true,
                )))
            }
            Some(EqResult::Eq(u, v, p)) => {
                let q = app_n(
                    mk_const(N_BNE_EQ_OF_EQ_EQ.get()),
                    &[x, y, u.clone(), v.clone(), p],
                );
                Ok(Step::visit(mk_result(mk_bne_nat(u, v), Some(q), true)))
            }
        }
    }
    /// `Nat.reduceLeDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceLeDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:374",
        keys = "c:LE.le:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceLeDiff", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_le_diff(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        reduce_lt_le(m, N_LE.get(), 4, false, &e)
    }
    /// `Nat.reduceSubDiff`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceSubDiff",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:377",
        keys = "c:HSub.hSub:6 c:Nat:0 c:Nat:0 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceSubDiff", monad = MetaSimpM, boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_sub_diff(m: &mut SimpM<'_>, e: &Expr) -> R<Step> {
        if !is_app_of_arity(e, N_HSUB.get(), 6) {
            return Ok(scontinue());
        }
        let p = app_fn_arg(e);
        let Some(pno) = offset_from_expr(m, &p, Nat::small(0))? else {
            return Ok(scontinue());
        };
        let q = crate::data::vocab::expr::app_arg_bang(e);
        let Some(qno) = offset_from_expr(m, &q, Nat::small(0))? else {
            return Ok(scontinue());
        };
        match (pno, qno) {
            (NatOffset::Const(pn), NatOffset::Const(qn)) => {
                let fin = nat_lit(pn.sub(&qn));
                let proof = crate::meta::app_builder::mk_eq_refl(m.meta_m(), fin.clone())?;
                Ok(Step::done(mk_result(fin, Some(proof), true)))
            }
            (NatOffset::Offset(pb, po, pn), NatOffset::Const(n)) => {
                if pn == n {
                    // See `reduceNatEqExpr`.
                    apply_simproc_const(m, pb.clone(), N_ADD_SUB_CANCEL.get(), &[pb, po])
                } else if pn < n {
                    let fin = mk_sub_nat(pb.clone(), nat_lit(n.sub(&pn)));
                    let le = mk_of_decide_eq_true(m, mk_le_nat(po.clone(), q.clone()))?;
                    apply_simproc_const(m, fin, N_ADD_SUB_LE.get(), &[pb, po, q, le])
                } else {
                    let fin = mk_add_nat(pb.clone(), nat_lit(pn.sub(&n)));
                    let ge = mk_of_decide_eq_true(m, mk_ge_nat(po.clone(), q.clone()))?;
                    apply_simproc_const(m, fin, N_ADD_SUB_ASSOC.get(), &[po, q, ge, pb])
                }
            }
            (NatOffset::Const(po), NatOffset::Offset(nb, no, nn)) => {
                let fin = mk_sub_nat(nat_lit(po.sub(&nn)), nb.clone());
                apply_simproc_const(m, fin, N_SUB_ADD_EQ_COMM.get(), &[p, nb, no])
            }
            (NatOffset::Offset(pb, po, pn), NatOffset::Offset(nb, no, nn)) => {
                if pn == nn {
                    // See `reduceNatEqExpr`.
                    let fin = mk_sub_nat(pb.clone(), nb.clone());
                    apply_simproc_const(m, fin, N_ADD_SUB_ADD_CANCEL.get(), &[pb, nb, po])
                } else if pn < nn {
                    let fin = mk_sub_nat(pb.clone(), mk_add_nat(nb.clone(), nat_lit(nn.sub(&pn))));
                    let le = mk_of_decide_eq_true(m, mk_le_nat(po.clone(), no.clone()))?;
                    apply_simproc_const(m, fin, N_ADD_SUB_ADD_LE.get(), &[pb, nb, po, no, le])
                } else {
                    let fin = mk_sub_nat(mk_add_nat(pb.clone(), nat_lit(pn.sub(&nn))), nb.clone());
                    let ge = mk_of_decide_eq_true(m, mk_ge_nat(po.clone(), no.clone()))?;
                    apply_simproc_const(m, fin, N_ADD_SUB_ADD_GE.get(), &[pb, nb, po, no, ge])
                }
            }
        }
    }
    /// `Nat.reduceDvd`.
    #[lean_obj::builtin_simproc(
        decl = "Nat.reduceDvd",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:401",
        keys = "c:Dvd.dvd:4 c:Nat:0 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("Nat.reduceDvd", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_dvd(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        let Some(args) = let_expr_m(m, &e, N_DVD.get(), 4) else {
            return Ok(scontinue());
        };
        if !crate::meta::offset::matches_instance(
            m.meta_m(),
            &args[1],
            &mk_const(N_NAT_INST_DVD.get()),
        )? {
            return Ok(scontinue());
        }
        let (a, b) = (args[2].clone(), args[3].clone());
        let Some(va) = from_expr(m, &a)? else {
            return Ok(scontinue());
        };
        let Some(vb) = from_expr(m, &b)? else {
            return Ok(scontinue());
        };
        let refl = crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
            .get()
            .clone();
        if vb.modulo(&va).is_zero() {
            let p = app_n(mk_const(N_DVD_TRUE.get()), &[a, b, refl]);
            Ok(Step::done(mk_result(mk_const(N_TRUE.get()), Some(p), true)))
        } else {
            let p = app_n(mk_const(N_DVD_FALSE.get()), &[a, b, refl]);
            Ok(Step::done(mk_result(
                mk_const(N_FALSE.get()),
                Some(p),
                true,
            )))
        }
    }
}
