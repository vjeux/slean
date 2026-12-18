//! `simp`'s simprocs on the arena (Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Simproc.lean`:
//! `simprocArrayCore`, `simprocCore`, `SimprocEntry.try`, with `DStep.toStep` and
//! `Step.addExtraArgs` of `Types.lean`), over the builtin simprocs the engine implements:
//! `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean`'s `reduceIte` and `reduceDIte` (and
//! `dreduceIte`/`dreduceDIte`, which do nothing outside `dsimp`) and `reduceCtorEq` as far as it
//! finds no two different constructors, and `BuiltinSimprocs/Nat.lean`'s literal folding
//! (`reduceSucc` … `reduceGcd`, `reduceBEq`, `reduceBNe`) and its comparison and offset simprocs
//! as far as they need no `decide` proof. Copyright (c) 2023 Amazon.com, Inc. or its affiliates,
//! Apache 2.0. Any other candidate, and any `decide` proof, is declined (Meta's answer stands).

use super::*;
use num_bigint::BigUint;

/// A simproc of the context's arrays that may run on a term (`getMatchWithExtra` on its
/// discrimination tree): its declaration, its number of extra arguments, and whether the array
/// erased it.
#[derive(Clone, Copy, Debug)]
pub struct SimprocCand {
    /// `SimprocEntry.declName`
    pub name: NameId,
    /// The number of arguments past the pattern's.
    pub extra: u32,
    /// The array's `erased` set holds it.
    pub erased: bool,
}

/// `userPreSimprocs` / `userPostSimprocs` (`simprocArrayCore`): each array's simprocs in turn,
/// a rewrite (`.visit`, `.done`) answering at once, a `.continue` with a result going on with
/// its term. `None` is `.continue none`.
pub(super) fn user_simprocs<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<Option<Step>> {
    let mut found = false;
    let mut cur = e;
    let mut proof: Option<ExprId> = None;
    let mut cache = true;
    for j in 0..C::simproc_array_count(chk) {
        let index_cfg = s.index_cfg;
        let cands = with_cfg(chk, index_cfg, |chk| {
            C::simproc_candidates(chk, j, !post, cur)
        })?;
        match simproc_core(chk, s, post, &cands, cur)? {
            Step::Visit(r) => return Ok(Some(Step::Visit(mk_eq_trans_opt(chk, proof, cache, r)?))),
            Step::Done(r) => return Ok(Some(Step::Done(mk_eq_trans_opt(chk, proof, cache, r)?))),
            Step::Continue(None) => {}
            Step::Continue(Some(r)) => {
                cur = r.expr;
                // `mkEqTrans? proof? r.proof?`
                proof = match (proof, r.proof) {
                    (None, p) | (p, None) => p,
                    (Some(p1), Some(p2)) => Some(mk_eq_trans(chk, p1, p2)?),
                };
                cache = cache && r.cache;
                found = true;
            }
        }
    }
    // `.continue (some { expr := e, proof? })`: the default `cache`, not the one gathered.
    Ok(found.then_some(Step::Continue(Some(Res {
        expr: cur,
        proof,
        cache: true,
    }))))
}

/// `simprocCore post s erased e`: the first candidate (not erased) that does anything answers,
/// recorded as used (`recordSimpTheorem (.decl declName post)`).
fn simproc_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    post: bool,
    cands: &[SimprocCand],
    e: ExprId,
) -> R<Step> {
    for c in cands {
        if c.erased {
            continue;
        }
        let step = simproc_try(chk, s, c, e)?;
        if !matches!(step, Step::Continue(None)) {
            C::simp_record_simproc(chk, c.name, post);
            return Ok(step);
        }
    }
    Ok(Step::Continue(None))
}

/// `SimprocEntry.try numExtraArgs e`: the simproc on `e` without its extra arguments, which its
/// result gets back (`Step.addExtraArgs`).
fn simproc_try<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    c: &SimprocCand,
    e: ExprId,
) -> R<Step> {
    let mut extra = Vec::new();
    let mut f = e;
    for _ in 0..c.extra {
        let ExprView::App(g, a) = chk.st.expr_view(f) else {
            return decline("simp: a simproc's extra arguments");
        };
        extra.push(a);
        f = g;
    }
    extra.reverse();
    let step = run(chk, s, c.name, f)?;
    if extra.is_empty() {
        return Ok(step);
    }
    Ok(match step {
        Step::Visit(r) => Step::Visit(add_extra_args(chk, r, &extra)?),
        Step::Done(r) => Step::Done(add_extra_args(chk, r, &extra)?),
        Step::Continue(None) => Step::Continue(None),
        Step::Continue(Some(r)) => Step::Continue(Some(add_extra_args(chk, r, &extra)?)),
    })
}

/// A `DSimproc`'s `.done eNew` as a step (`DStep.toStep`): no proof.
fn done(e: ExprId) -> Step {
    Step::Done(Res::of(e))
}

/// The simproc `n` on `e`, if the engine implements it.
fn run<C: SimpHost>(chk: &mut Checker<'_, C>, s: &mut Simp, n: NameId, e: ExprId) -> R<Step> {
    let n_str = chk.st.name_to_string(n);
    let r = match n_str.as_str() {
        "reduceIte" => reduce_ite(chk, s, e, false)?,
        "reduceDIte" => reduce_ite(chk, s, e, true)?,
        // `unless (← inDSimp) do return .continue`: `simp` is not `dsimp`.
        "dreduceIte" | "dreduceDIte" => Step::Continue(None),
        "reduceCtorEq" => reduce_ctor_eq(chk, e)?,
        "Nat.reduceSucc" => reduce_unary(chk, e, "Nat.succ", |n| n + 1u32)?,
        "Nat.reduceLog2" => reduce_unary(chk, e, "Nat.log2", |n| {
            BigUint::from(n.bits().saturating_sub(1))
        })?,
        "Nat.reduceAdd" => reduce_bin(chk, e, "HAdd.hAdd", 6, |a, b| Some(a + b))?,
        "Nat.reduceMul" => reduce_bin(chk, e, "HMul.hMul", 6, |a, b| Some(a * b))?,
        "Nat.reduceSub" => reduce_bin(chk, e, "HSub.hSub", 6, |a, b| {
            Some(if a >= b { a - b } else { BigUint::ZERO })
        })?,
        "Nat.reduceDiv" => reduce_bin(chk, e, "HDiv.hDiv", 6, |a, b| {
            Some(if b == BigUint::ZERO {
                BigUint::ZERO
            } else {
                a / b
            })
        })?,
        "Nat.reduceMod" => reduce_bin(chk, e, "HMod.hMod", 6, |a, b| {
            Some(if b == BigUint::ZERO { a } else { a % b })
        })?,
        "Nat.reduceAnd" => reduce_bin(chk, e, "HAnd.hAnd", 6, |a, b| Some(a & b))?,
        "Nat.reduceOr" => reduce_bin(chk, e, "HOr.hOr", 6, |a, b| Some(a | b))?,
        "Nat.reduceXor" => reduce_bin(chk, e, "HXor.hXor", 6, |a, b| Some(a ^ b))?,
        "Nat.reduceGcd" => reduce_bin(chk, e, "Nat.gcd", 2, |a, b| Some(gcd(a, b)))?,
        "Nat.reducePow" => reduce_pow(chk, e)?,
        "Nat.reduceBEq" => reduce_bool_pred(chk, e, "BEq.beq", |a, b| a == b)?,
        "Nat.reduceBNe" => reduce_bool_pred(chk, e, "bne", |a, b| a != b)?,
        "Nat.reduceLT" => reduce_bin_pred(chk, e, "LT.lt")?,
        "Nat.reduceGT" => reduce_bin_pred(chk, e, "GT.gt")?,
        "Nat.reduceEqDiff" => reduce_eq_diff(chk, e, "Eq", 3)?,
        "Nat.reduceBeqDiff" => reduce_eq_diff(chk, e, "BEq.beq", 4)?,
        "Nat.reduceBneDiff" => reduce_eq_diff(chk, e, "bne", 4)?,
        "Nat.reduceLeDiff" => reduce_le_diff(chk, e)?,
        "Nat.reduceSubDiff" => reduce_sub_diff(chk, e)?,
        _ => return crate::decline_with(format!("simp: simproc {n_str}")),
    };
    Ok(r)
}

/// `Result.getProof`: the proof, or `rfl`.
fn get_proof<C: SimpHost>(chk: &mut Checker<'_, C>, r: Res) -> R<ExprId> {
    match r.proof {
        Some(p) => Ok(p),
        None => mk_eq_refl(chk, r.expr),
    }
}

/// `Expr.isTrue` / `isFalse`: the constant after `cleanupAnnotations`.
fn is_const_named<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str) -> bool {
    let e = crate::simp_arith::cleanup_annotations(chk, e);
    let n = name(chk, dotted);
    matches!(chk.st.expr_view(e), ExprView::Const(c, _) if c == n)
}

/// `reduceIte` / `reduceDIte`: the condition simplified to `True` or `False` picks a branch.
fn reduce_ite<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    dep: bool,
) -> R<Step> {
    let head = if dep { "dite" } else { "ite" };
    // `let_expr f@ite α c i tb eb ← e`
    let Some((f, a)) = crate::simp_arith::match_app_head(chk, e, head, 5) else {
        return Ok(Step::Continue(None));
    };
    let ExprView::Const(_, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    let levels = chk.st.levels(ls).to_vec();
    let (alpha, c, i, tb, eb) = (a[0], a[1], a[2], a[3], a[4]);
    let r = simp(chk, s, c)?;
    let truth = if is_const_named(chk, r.expr, "True") {
        true
    } else if is_const_named(chk, r.expr, "False") {
        false
    } else {
        return Ok(Step::Continue(None));
    };
    let pr = get_proof(chk, r)?;
    let thm = match (dep, truth) {
        (false, true) => "ite_eq_left_of_eq_true",
        (false, false) => "ite_eq_right_of_eq_false",
        (true, true) => "dite_eq_left_of_eq_true",
        (true, false) => "dite_eq_right_of_eq_false",
    };
    let k = mk_const(chk, thm, &levels);
    let p = chk.st.mk_apps(k, &[alpha, c, i, tb, eb, pr]);
    let expr = if !dep {
        if truth { tb } else { eb }
    } else {
        // `mkApp tb (of_eq_true c pr) |>.headBeta`
        let of = mk_const(chk, if truth { "of_eq_true" } else { "of_eq_false" }, &[]);
        let h = chk.st.mk_apps(of, &[c, pr]);
        let br = if truth { tb } else { eb };
        let app = chk.st.mk_app(br, h);
        head_beta(chk, app)?
    };
    Ok(Step::Visit(Res {
        expr,
        proof: Some(p),
        cache: true,
    }))
}

/// `Expr.headBeta` (`isHeadBetaTargetFn false`: a `fun`, or one under metadata, which is
/// declined).
fn head_beta<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let (f, args) = spine(chk, e);
    match chk.st.expr_view(f) {
        ExprView::Lam(..) => Ok(beta(chk, f, &args)),
        ExprView::MData(..) => decline("simp: headBeta of a function under metadata"),
        _ => Ok(e),
    }
}

/// `reduceCtorEq` (`withReducibleAndInstances`): an equation between applications of two
/// different constructors is `False` (declined: its `noConfusion` proof), anything else continues.
fn reduce_ctor_eq<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Eq", 3) else {
        return Ok(Step::Continue(None));
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    let (l, r) = (a[1], a[2]);
    // `match (← constructorApp'? lhs), (← constructorApp'? rhs)`: both sides first.
    let (c1, c2) = C::with_config(chk, cfg, |chk| -> R<(Option<NameId>, Option<NameId>)> {
        let c1 = constructor_app_name(chk, l)?;
        let c2 = constructor_app_name(chk, r)?;
        Ok((c1, c2))
    })?;
    match (c1, c2) {
        (Some(c1), Some(c2)) if c1 != c2 => decline("simp: reduceCtorEq of two constructors"),
        _ => Ok(Step::Continue(None)),
    }
}

/// The constructor of `constructorApp'? e`: `isOffset?` (`Nat.succ` for a positive offset),
/// `constructorApp?` (`litToCtor`), else `constructorApp?` of `whnf e` (a failure: none).
fn constructor_app_name<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<NameId>> {
    if let Some((_, k)) = crate::offset::is_offset(chk, e)? {
        return Ok((k != BigUint::ZERO).then(|| name(chk, "Nat.succ")));
    }
    if let Some(c) = constructor_app(chk, e)? {
        return Ok(Some(c));
    }
    // `try … catch _ => return none`: which errors Lean catches here is Meta's answer.
    let Ok(w) = chk.whnf(e) else {
        return decline("simp: constructorApp'?: whnf failed");
    };
    constructor_app(chk, w)
}

/// `constructorApp? e`'s constructor: `litToCtor` (Lean/Meta/LitValues.lean: a `Nat`, `Int` or
/// `Fin` literal is its constructor's application), then a constructor applied to all its
/// parameters and fields.
fn constructor_app<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<NameId>> {
    let e = crate::inst(chk, e);
    // `getNatValue?`
    if let Some(n) = from_expr(chk, e)? {
        let c = if n == BigUint::ZERO {
            "Nat.zero"
        } else {
            "Nat.succ"
        };
        return Ok(Some(name(chk, c)));
    }
    // `getIntValue?`: `OfNat.ofNat` at `Int`, or `Neg.neg` of one.
    if of_nat_value(chk, e, "Int")?.is_some() {
        return Ok(Some(name(chk, "Int.ofNat")));
    }
    if let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Neg.neg", 3)
        && let Some((n, _)) = of_nat_value(chk, a[2], "Int")?
    {
        let c = if n == BigUint::ZERO {
            "Int.ofNat"
        } else {
            "Int.negSucc"
        };
        return Ok(Some(name(chk, c)));
    }
    // `getFinValue?`: `OfNat.ofNat` at `Fin n` with `n` (after `whnfD`) a positive literal.
    if let Some((_, ty)) = of_nat_value(chk, e, "Fin")? {
        let ExprView::App(_, n) = chk.st.expr_view(ty) else {
            return decline("simp: getFinValue? of an unapplied Fin");
        };
        let n = crate::funinfo::default_whnf(chk, n)?;
        if matches!(from_expr(chk, n)?, Some(n) if n != BigUint::ZERO) {
            return Ok(Some(name(chk, "Fin.mk")));
        }
    }
    if matches!(chk.st.expr_view(e), ExprView::Str(_)) {
        return decline("simp: constructorApp? of a string literal");
    }
    let (h, args) = spine(chk, e);
    let ExprView::Const(k, _) = chk.st.expr_view(h) else {
        return Ok(None);
    };
    Ok(match chk.find_or_load_const(k).as_deref() {
        Some(slean_term::decl::ConstantInfo::Ctor(cv))
            if (cv.num_params + cv.num_fields) as usize == args.len() =>
        {
            Some(k)
        }
        _ => None,
    })
}

// ---------------------------------------------------------------------------------------------
// BuiltinSimprocs/Nat.lean

/// `Nat.fromExpr? e` (`getNatValue?`): a raw literal, or `OfNat.ofNat` of one at `Nat`.
fn from_expr<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<BigUint>> {
    let e = consume_mdata(chk, e);
    if let Some(v) = raw_nat(chk, e) {
        return Ok(Some(v));
    }
    Ok(of_nat_value(chk, e, "Nat")?.map(|(n, _)| n))
}

/// `getOfNatValue? e typeDeclName`: `OfNat.ofNat type n _` with `whnfD type` headed by the type
/// and `n` a literal: the value and that type.
fn of_nat_value<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    ty_name: &'static str,
) -> R<Option<(BigUint, ExprId)>> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "OfNat.ofNat", 3) else {
        return Ok(None);
    };
    let ty = crate::funinfo::default_whnf(chk, a[0])?;
    let h = chk.st.app_head(ty);
    let c = name(chk, ty_name);
    if !matches!(chk.st.expr_view(h), ExprView::Const(k, _) if k == c) {
        return Ok(None);
    }
    let n = consume_mdata(chk, a[1]);
    Ok(raw_nat(chk, n).map(|v| (v, ty)))
}

fn consume_mdata<C: SimpHost>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    while let ExprView::MData(_, x) = chk.st.expr_view(e) {
        e = x;
    }
    e
}

fn raw_nat<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> Option<BigUint> {
    match chk.st.expr_view(e) {
        ExprView::NatSmall(v) => Some(BigUint::from(v)),
        ExprView::NatBig(n) => Some(chk.st.nat(n).clone()),
        _ => None,
    }
}

/// `toExpr (n : Nat)`: `mkNatLit n`.
fn nat_lit<C: SimpHost>(chk: &mut Checker<'_, C>, n: &BigUint) -> ExprId {
    crate::offset::mk_nat_lit(chk, n)
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::ZERO {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// `reduceUnary declName 1 op`
fn reduce_unary<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(BigUint) -> BigUint,
) -> R<Step> {
    if !is_app_of_arity(chk, e, head, 1) {
        return Ok(Step::Continue(None));
    }
    let ExprView::App(_, a) = chk.st.expr_view(e) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = from_expr(chk, a)? else {
        return Ok(Step::Continue(None));
    };
    let v = op(n);
    Ok(done(nat_lit(chk, &v)))
}

/// The two last arguments of an application `e` of `head` with `arity` arguments
/// (`e.isAppOfArity head arity`, no annotation dropped).
fn last_two<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    arity: usize,
) -> Option<(ExprId, ExprId)> {
    if !is_app_of_arity(chk, e, head, arity) {
        return None;
    }
    let ExprView::App(f, y) = chk.st.expr_view(e) else {
        return None;
    };
    let ExprView::App(_, x) = chk.st.expr_view(f) else {
        return None;
    };
    Some((x, y))
}

/// `reduceBin declName arity op`
fn reduce_bin<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    arity: usize,
    op: impl Fn(BigUint, BigUint) -> Option<BigUint>,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, arity) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = from_expr(chk, y)? else {
        return Ok(Step::Continue(None));
    };
    match op(n, m) {
        Some(v) => Ok(done(nat_lit(chk, &v))),
        None => Ok(Step::Continue(None)),
    }
}

/// `Nat.reducePow`: `checkExponent` past `exponentiation.threshold` warns (declined).
fn reduce_pow<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "HPow.hPow", 6) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = from_expr(chk, a[4])? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = from_expr(chk, a[5])? else {
        return Ok(Step::Continue(None));
    };
    let threshold = C::exponent_threshold(chk);
    let Some(m) = u64::try_from(&m).ok().filter(|&m| m <= threshold) else {
        return decline("simp: Nat.reducePow past exponentiation.threshold (Meta warns)");
    };
    let v = n.pow(m as u32);
    Ok(done(nat_lit(chk, &v)))
}

/// `reduceBoolPred declName 4 op`: `.done (toExpr (op n m))`.
fn reduce_bool_pred<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(&BigUint, &BigUint) -> bool,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, 4) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = from_expr(chk, y)? else {
        return Ok(Step::Continue(None));
    };
    let b = mk_const(
        chk,
        if op(&n, &m) {
            "Bool.true"
        } else {
            "Bool.false"
        },
        &[],
    );
    Ok(done(b))
}

/// `reduceBinPred declName 4 op`: two literals decide (`evalPropStep`'s `decide` proof:
/// declined).
fn reduce_bin_pred<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, 4) else {
        return Ok(Step::Continue(None));
    };
    if from_expr(chk, x)?.is_none() || from_expr(chk, y)?.is_none() {
        return Ok(Step::Continue(None));
    }
    decline("simp: a Nat comparison simproc's decide proof")
}

/// `NatOffset.fromExpr? e inc`: a literal (`const`), or a base with a positive offset; `None`
/// when neither.
enum NatOffset {
    Const(BigUint),
    Offset,
}

/// `NatOffset.asOffset e` (`e.isAppOfArity`, no annotation dropped): `b + n` with a literal `n`
/// (the instance checked with `matchesInstance`), `Nat.add b n`, `Nat.succ b`.
fn as_offset<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<(ExprId, BigUint)>> {
    let args = |chk: &Checker<'_, C>, e: ExprId, n: usize| -> Vec<ExprId> {
        let (_, a) = spine(chk, e);
        debug_assert_eq!(a.len(), n);
        a
    };
    if is_app_of_arity(chk, e, "HAdd.hAdd", 6) {
        let a = args(chk, e, 6);
        let inst = crate::offset::mk_inst_hadd(chk);
        if !crate::offset::matches_instance(chk, a[3], inst)? {
            return Ok(None);
        }
        let Some(n) = from_expr(chk, a[5])? else {
            return Ok(None);
        };
        return Ok(Some((a[4], n)));
    }
    if is_app_of_arity(chk, e, "Add.add", 4) {
        let a = args(chk, e, 4);
        let inst = crate::offset::mk_inst_add(chk);
        if !crate::offset::matches_instance(chk, a[1], inst)? {
            return Ok(None);
        }
        let Some(n) = from_expr(chk, a[3])? else {
            return Ok(None);
        };
        return Ok(Some((a[2], n)));
    }
    if is_app_of_arity(chk, e, "Nat.add", 2) {
        let a = args(chk, e, 2);
        let Some(n) = from_expr(chk, a[1])? else {
            return Ok(None);
        };
        return Ok(Some((a[0], n)));
    }
    if is_app_of_arity(chk, e, "Nat.succ", 1) {
        let a = args(chk, e, 1);
        return Ok(Some((a[0], BigUint::from(1u32))));
    }
    Ok(None)
}

/// `NatOffset.fromExpr? e inc`
fn nat_offset<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, inc: u32) -> R<Option<NatOffset>> {
    if let Some(n) = from_expr(chk, e)? {
        return Ok(Some(NatOffset::Const(n + inc)));
    }
    // `fromExprAux e inc`
    let mut e = e;
    let mut total = BigUint::from(inc);
    loop {
        e = consume_mdata(chk, e);
        match as_offset(chk, e)? {
            Some((b, o)) => {
                total += o;
                e = b;
            }
            None => break,
        }
    }
    Ok((total != BigUint::ZERO).then_some(NatOffset::Offset))
}

/// `reduceEqDiff` / `reduceBeqDiff` / `reduceBneDiff` (`reduceNatEqExpr`): two literals or
/// offsets give a `decide` proof or one by `Nat.Simproc` lemmas through `decide` (declined);
/// anything else continues.
fn reduce_eq_diff<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    arity: usize,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, arity) else {
        return Ok(Step::Continue(None));
    };
    if nat_offset(chk, x, 0)?.is_none() {
        return Ok(Step::Continue(None));
    }
    if nat_offset(chk, y, 0)?.is_none() {
        return Ok(Step::Continue(None));
    }
    decline("simp: a Nat equation simproc's decide proof")
}

/// `reduceLeDiff` (`reduceLTLE LE.le 4 false`)
fn reduce_le_diff<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, "LE.le", 4) else {
        return Ok(Step::Continue(None));
    };
    if nat_offset(chk, x, 0)?.is_none() {
        return Ok(Step::Continue(None));
    }
    if nat_offset(chk, y, 0)?.is_none() {
        return Ok(Step::Continue(None));
    }
    decline("simp: a Nat inequality simproc's decide proof")
}

/// `reduceSubDiff`: two literals are `rfl`; a literal minus an offset is `sub_add_eq_comm`;
/// other offsets need a `decide` proof (declined).
fn reduce_sub_diff<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((p, q)) = last_two(chk, e, "HSub.hSub", 6) else {
        return Ok(Step::Continue(None));
    };
    let Some(pno) = nat_offset(chk, p, 0)? else {
        return Ok(Step::Continue(None));
    };
    let Some(qno) = nat_offset(chk, q, 0)? else {
        return Ok(Step::Continue(None));
    };
    match (pno, qno) {
        (NatOffset::Const(pn), NatOffset::Const(qn)) => {
            let v = if pn >= qn { pn - qn } else { BigUint::ZERO };
            let fin = nat_lit(chk, &v);
            let proof = mk_eq_refl(chk, fin)?;
            Ok(Step::Done(Res {
                expr: fin,
                proof: Some(proof),
                cache: true,
            }))
        }
        _ => decline("simp: Nat.reduceSubDiff on an offset"),
    }
}
