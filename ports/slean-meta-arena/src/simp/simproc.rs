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
use crate::simp_arith::{
    consume_mdata, from_expr, gcd, int_ediv_emod, int_from_expr, int_to_expr, of_nat_value,
};
use num_bigint::{BigInt, BigUint};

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
    /// A `DSimproc` (`proc` is `.inr`), which `dsimp` runs too; a `Simproc` runs only in `simp`.
    pub dsimproc: bool,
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

/// `userPreDSimprocs`/`userPostDSimprocs` (`dsimprocArrayCore`) at `e` in `dsimp`: each array's
/// `dsimprocCore` in turn, `.visit`/`.done` answering at once, `.continue` with a term going on
/// with it.
pub(super) fn user_dsimprocs<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    post: bool,
) -> R<super::DStep> {
    use super::DStep;
    let mut found = false;
    let mut cur = e;
    for j in 0..C::simproc_array_count(chk) {
        let index_cfg = s.index_cfg;
        let cands = with_cfg(chk, index_cfg, |chk| {
            C::simproc_candidates(chk, j, !post, cur)
        })?;
        match dsimproc_core(chk, s, post, &cands, cur)? {
            DStep::Continue(None) => {}
            DStep::Continue(Some(e2)) => {
                cur = e2;
                found = true;
            }
            step => return Ok(step),
        }
    }
    Ok(DStep::Continue(found.then_some(cur)))
}

/// `dsimprocCore post s erased e` (v4.33/v4.34 semantics, spec 036 FR5): each candidate runs in
/// turn on the current expression; `.visit` / `.done` ends it, while `.continue (some e')` updates
/// `e` and continues running the remaining candidates on `e'`.
fn dsimproc_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    post: bool,
    cands: &[SimprocCand],
    mut e: ExprId,
) -> R<super::DStep> {
    use super::DStep;
    let mut found = false;
    for c in cands {
        if c.erased || !c.dsimproc {
            continue;
        }
        let mut f = e;
        let mut extra = Vec::with_capacity(c.extra as usize);
        for _ in 0..c.extra {
            let ExprView::App(g, a) = chk.st.expr_view(f) else {
                return decline("simp: a dsimproc's extra arguments");
            };
            extra.push(a);
            f = g;
        }
        extra.reverse();
        let of = |chk: &mut Checker<'_, C>, r: Res| -> R<ExprId> {
            if r.proof.is_some() {
                return decline("simp: a dsimproc with a proof");
            }
            Ok(chk.st.mk_apps(r.expr, &extra))
        };
        match run(chk, s, c.name, f, true)? {
            Step::Continue(None) => continue,
            Step::Continue(Some(r)) => {
                C::simp_record_simproc(chk, c.name, post);
                e = of(chk, r)?;
                found = true;
            }
            Step::Visit(r) => {
                C::simp_record_simproc(chk, c.name, post);
                return Ok(DStep::Visit(of(chk, r)?));
            }
            Step::Done(r) => {
                C::simp_record_simproc(chk, c.name, post);
                return Ok(DStep::Done(of(chk, r)?));
            }
        }
    }
    Ok(DStep::Continue(found.then_some(e)))
}

/// `simprocCore post s erased e` (v4.33/v4.34 semantics, spec 036 FR5): each candidate runs in turn
/// on the current expression; `.visit` / `.done` ends it (chaining prior proofs), while
/// `.continue (some r)` updates `e` and continues running the remaining candidates on `r.expr`.
fn simproc_core<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    post: bool,
    cands: &[SimprocCand],
    mut e: ExprId,
) -> R<Step> {
    let mut proof: Option<ExprId> = None;
    let mut cache = true;
    let mut found = false;
    for c in cands {
        if c.erased {
            continue;
        }
        match simproc_try(chk, s, c, e)? {
            Step::Continue(None) => continue,
            Step::Continue(Some(r)) => {
                C::simp_record_simproc(chk, c.name, post);
                e = r.expr;
                proof = match (proof, r.proof) {
                    (None, p) | (p, None) => p,
                    (Some(p1), Some(p2)) => Some(mk_eq_trans(chk, p1, p2)?),
                };
                cache = cache && r.cache;
                found = true;
            }
            Step::Visit(r) => {
                C::simp_record_simproc(chk, c.name, post);
                return Ok(Step::Visit(mk_eq_trans_opt(chk, proof, cache, r)?));
            }
            Step::Done(r) => {
                C::simp_record_simproc(chk, c.name, post);
                return Ok(Step::Done(mk_eq_trans_opt(chk, proof, cache, r)?));
            }
        }
    }
    Ok(Step::Continue(found.then_some(Res {
        expr: e,
        proof,
        cache: true,
    })))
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
    let step = run(chk, s, c.name, f, false)?;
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

/// The simprocs [`run`] implements.
const IMPLEMENTED: &[&str] = &[
    "ExistsAndEq.existsAndEq",
    "cancelIso",
    "Lean.Meta.Grind.Arith.normFieldInv",
    "dreduceIte",
    "dreduceDIte",
    "reduceIte",
    "reduceDIte",
    "reduceCtorEq",
    "Nat.reduceSucc",
    "Nat.reduceLog2",
    "Nat.reduceAdd",
    "Nat.reduceMul",
    "Nat.reduceSub",
    "Nat.reduceDiv",
    "Nat.reduceMod",
    "Nat.reduceAnd",
    "Nat.reduceOr",
    "Nat.reduceXor",
    "Nat.reduceGcd",
    "Nat.reducePow",
    "Nat.reduceBEq",
    "Nat.reduceBNe",
    "Nat.reduceLT",
    "Nat.reduceGT",
    "Nat.reduceEqDiff",
    "Nat.reduceBeqDiff",
    "Nat.reduceBneDiff",
    "Nat.reduceLeDiff",
    "Nat.reduceSubDiff",
    "Nat.isValue",
    "Int.isPosValue",
    "Int.reduceNeg",
    "Int.reduceAdd",
    "Int.reduceMul",
    "Int.reduceSub",
    "Int.reduceDiv",
    "Int.reduceMod",
    "Int.reducePow",
    "Int.reduceLT",
    "Int.reduceLE",
    "Int.reduceGT",
    "Int.reduceGE",
    "Int.reduceEq",
    "Int.reduceNe",
    "Int.reduceBEq",
    "Int.reduceBNe",
    "Lean.Meta.Grind.unfoldReducibleSimproc",
    "Lean.Meta.Grind.pushNot",
    "Lean.Meta.Grind.simpEq",
    "Lean.Meta.Grind.simpOr",
    "Lean.Meta.Grind.simpDIte",
    "Lean.Meta.Grind.reduceCtorEqCheap",
    "Lean.Meta.Grind.Arith.normNatAddInst",
    "Lean.Meta.Grind.Arith.normNatMulInst",
    "Lean.Meta.Grind.Arith.normNatSubInst",
    "Lean.Meta.Grind.Arith.normNatDivInst",
    "Lean.Meta.Grind.Arith.normNatModInst",
    "Lean.Meta.Grind.Arith.normNatPowInst",
    "Lean.Meta.Grind.Arith.normIntNegInst",
    "Lean.Meta.Grind.Arith.normIntAddInst",
    "Lean.Meta.Grind.Arith.normIntMulInst",
    "Lean.Meta.Grind.Arith.normIntSubInst",
    "Lean.Meta.Grind.Arith.normIntDivInst",
    "Lean.Meta.Grind.Arith.normIntModInst",
    "Lean.Meta.Grind.Arith.normIntPowInst",
    "Lean.Meta.Grind.Arith.normNatCastInst",
    "Lean.Meta.Grind.Arith.normNatOfNatInst",
    "Lean.Meta.Grind.Arith.normIntOfNatInst",
    "Lean.Meta.Grind.simpForall",
    "Lean.Meta.Grind.simpExists",
    "Lean.Meta.Grind.Arith.normNatCastNum",
    "Lean.Meta.Grind.Arith.normIntCastNum",
    "Lean.Meta.Grind.Arith.expandPow01",
    "Lean.Meta.Grind.Arith.expandDiv",
    "Fin.reduceFinMk",
    "Fin.isValue",
    "Fin.reduceSucc",
    "Fin.reduceRev",
    "Fin.reduceLast",
    "Fin.reduceAdd",
    "Fin.reduceMul",
    "Fin.reduceSub",
    "Fin.reduceDiv",
    "Fin.reduceMod",
    "Fin.reduceAnd",
    "Fin.reduceOr",
    "Fin.reduceXor",
    "Fin.reducePow",
    "Fin.reduceLT",
    "Fin.reduceLE",
    "Fin.reduceGT",
    "Fin.reduceGE",
    "Fin.reduceEq",
    "Fin.reduceNe",
    "Fin.reduceBEq",
    "Fin.reduceBNe",
    "Fin.reduceOfNat",
    "Fin.reduceCastSucc",
    "Fin.reduceCastAdd",
    "Fin.reduceAddNat",
    "Fin.reduceNatAdd",
    "Fin.reduceCastLT",
    "Fin.reduceCastLE",
    "Fin.reduceSubNat",
    "Fin.reducePred",
    "Nat.reduceDvd",
    "Int.reduceDvd",
    "Int.reduceNegSucc",
    "Int.reduceOfNat",
    "Int.reduceNatCast",
    "Int.reduceNatCast'",
    "Int.reduceAbs",
    "Int.reduceToNat",
    "List.reduceReplicate",
];

/// Mathlib's `existsAndEq` (Mathlib/Tactic/Simproc/ExistsAndEq.lean) where it continues:
/// `withAbstractMVars` on a term without metavariables, `existsAndEqCore`'s
/// `lambdaBoundedTelescope p 1` (a variable `a` for the predicate's binder), and no equation
/// `findEqPath` finds for `a`. Where it finds one (the rewrite's proof runs `substCore`), and on a
/// term with metavariables (`abstractMVars`) or a `let` predicate, Lean's simproc runs, in the
/// context `ctx`.
fn exists_and_eq<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e0: ExprId,
    ctx: super::CallCtx,
) -> R<Step> {
    const N: &str = "ExistsAndEq.existsAndEq";
    let e = crate::inst(chk, e0);
    if chk.st.expr(e).has_mvar() {
        return lean_or_decline(
            chk,
            N,
            e0,
            ctx,
            "simp: existsAndEq on a term with metavariables",
        );
    }
    // `let_expr f@Exists α p := e`
    let e = crate::simp_arith::cleanup_annotations(chk, e);
    let Some(args) = crate::simp_arith::match_app_pure(chk, e, "Exists", 2) else {
        return Ok(Step::Continue(None));
    };
    let p = args[1];
    let (n, d, b, bi) = match chk.st.expr_view(p) {
        ExprView::Lam(n, d, b, bi) => (n, d, b, bi),
        ExprView::Let(..) => return lean_or_decline(chk, N, e0, ctx, "simp: existsAndEq on a let"),
        _ => return Ok(Step::Continue(None)),
    };
    let open = chk.ctx.mctx().open_locals.len();
    let found = (|| -> R<bool> {
        let a = super::open_binder(chk, n, d, bi)?;
        let body = chk.instantiate_body(b, a);
        Ok(find_eq_path(chk, a, body))
    })();
    chk.ctx.mctx_mut().open_locals.truncate(open);
    if found? {
        return lean_or_decline(chk, N, e0, ctx, "simp: existsAndEq rewrites");
    }
    Ok(Step::Continue(None))
}

/// Mathlib's `cancelIso` (Mathlib/Tactic/CategoryTheory/CancelIso.lean) on `f ≫ g` (`g`'s own
/// `h ≫ k` taken apart): `tryCancelPair`'s first test, `withNewMCtxDepth (isDefEq z x)` on the
/// objects, failing continues; where they match, Lean's simproc runs (its `push inv` normal
/// forms, `Push.pushCore`).
fn cancel_iso<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, ctx: super::CallCtx) -> R<Step> {
    // `let_expr CategoryStruct.comp C instCat x y t f g := e`
    let Some(a) =
        crate::simp_arith::match_app_pure(chk, e, "CategoryTheory.CategoryStruct.comp", 7)
    else {
        return Ok(Step::Continue(None));
    };
    let (x, t, g) = (a[2], a[4], a[6]);
    // `match_expr g with | CategoryStruct.comp _ _ _ z _ g h => …`
    let z = match crate::simp_arith::match_app_pure(chk, g, "CategoryTheory.CategoryStruct.comp", 7)
    {
        Some(b) => b[3],
        None => t,
    };
    if !crate::with_new_mctx_depth(chk, |chk| crate::defeq::is_def_eq(chk, z, x))? {
        return Ok(Step::Continue(None));
    }
    lean_or_decline(chk, "cancelIso", e, ctx, "simp: cancelIso's push inv")
}

/// The simproc `n` run by Lean in the context `ctx` where the engine's port stops short of Lean's
/// work ([`SimpHost::simp_foreign_simproc`]), declining `why` where it cannot be.
fn lean_or_decline<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    n: &'static str,
    e: ExprId,
    ctx: super::CallCtx,
    why: &'static str,
) -> R<Step> {
    let n = name(chk, n);
    match C::simp_foreign_simproc(chk, n, e, ctx)? {
        Some(step) => Ok(step),
        None => decline(why),
    }
}

/// Lean's `Grind.Arith.normFieldInv` (Lean/Meta/Tactic/Grind/Arith/Simproc.lean) on `a⁻¹`: a type
/// `isNotFieldQuick` names, an `a` already normalized (a `NatCast.natCast` or `OfNat.ofNat`), or
/// a term `normFieldExpr?`'s `isApplicable` refuses (not numerals under `+ * - / ^ - ⁻¹`)
/// continues; otherwise Lean's simproc runs (the field normalization, `run?`: `Grind.Field`,
/// characteristic zero).
fn norm_field_inv<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    ctx: super::CallCtx,
) -> R<Step> {
    // `let_expr Inv.inv α _ a ← e`
    let Some(args) = crate::simp_arith::match_app_meta(chk, e, "Inv.inv", 3) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, a) = (args[0], args[2]);
    // `isNotFieldQuick α`: the head constant in `notField` (as Lean lists it: no `UInt64`).
    const NOT_FIELD: &[&str] = &[
        "Nat", "Int", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16", "Int32",
    ];
    if let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(alpha)) {
        let s = chk.st.name_to_string(c);
        if NOT_FIELD.contains(&s.as_str()) {
            return Ok(Step::Continue(None));
        }
    }
    // `match_expr a with | NatCast.natCast _ _ _ | OfNat.ofNat _ _ _ => return .continue`
    if crate::simp_arith::match_app_pure(chk, a, "NatCast.natCast", 3).is_some()
        || crate::simp_arith::match_app_pure(chk, a, "OfNat.ofNat", 3).is_some()
    {
        return Ok(Step::Continue(None));
    }
    if !field_norm_num_applicable(chk, e) {
        return Ok(Step::Continue(None));
    }
    lean_or_decline(
        chk,
        "Lean.Meta.Grind.Arith.normFieldInv",
        e,
        ctx,
        "simp: normFieldInv's field normalization",
    )
}

/// `FieldNormNum.isApplicable e` (Lean/Meta/Tactic/Grind/Arith/FieldNormNum.lean): numerals and
/// casts (`OfNat.ofNat`, `NatCast.natCast`, `IntCast.intCast`) under `+`, `*`, `-`, `/`, `^`,
/// negation and inverse (`match_expr`: annotations cleaned up).
fn field_norm_num_applicable<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let m = crate::simp_arith::match_app_pure;
    for op in [
        "HAdd.hAdd",
        "HMul.hMul",
        "HSub.hSub",
        "HDiv.hDiv",
        "HPow.hPow",
    ] {
        if let Some(a) = m(chk, e, op, 6) {
            return field_norm_num_applicable(chk, a[4]) && field_norm_num_applicable(chk, a[5]);
        }
    }
    for op in ["Neg.neg", "Inv.inv"] {
        if let Some(a) = m(chk, e, op, 3) {
            return field_norm_num_applicable(chk, a[2]);
        }
    }
    ["OfNat.ofNat", "NatCast.natCast", "IntCast.intCast"]
        .into_iter()
        .any(|leaf| m(chk, e, leaf, 3).is_some())
}

/// `findEqPath a P` found a path: an equation `a = a'` or `a' = a` with `a'` free of `a`
/// (`eqDetermines`), through `∧`s and `∃`s (into the body of one whose type is free of `a`, else
/// into its type), each node seen through `match_expr`'s `cleanupAnnotations`.
fn find_eq_path<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, p: ExprId) -> bool {
    let p = crate::simp_arith::cleanup_annotations(chk, p);
    let determines = |chk: &Checker<'_, C>, x: ExprId, y: ExprId| {
        x == a && !super::contextual::contains_fvar(chk, y, a)
    };
    if let Some(args) = crate::simp_arith::match_app_pure(chk, p, "Eq", 3) {
        return determines(chk, args[1], args[2]) || determines(chk, args[2], args[1]);
    }
    if let Some(args) = crate::simp_arith::match_app_pure(chk, p, "And", 2) {
        return find_eq_path(chk, a, args[0]) || find_eq_path(chk, a, args[1]);
    }
    if let Some(args) = crate::simp_arith::match_app_pure(chk, p, "Exists", 2) {
        if !super::contextual::contains_fvar(chk, args[0], a) {
            return match chk.st.expr_view(args[1]) {
                ExprView::Lam(_, _, body, _) => find_eq_path(chk, a, body),
                _ => false,
            };
        }
        return find_eq_path(chk, a, args[0]);
    }
    false
}

/// The simproc `n` on `e`, if the engine implements it ([`IMPLEMENTED`]).
fn run<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    n: NameId,
    e: ExprId,
    in_dsimp: bool,
) -> R<Step> {
    let n_str = chk.st.name_to_string(n);
    let r = match n_str.as_str() {
        "dreduceIte" if in_dsimp => dreduce_ite(chk, s, e, false)?,
        "dreduceDIte" if in_dsimp => dreduce_ite(chk, s, e, true)?,
        "reduceIte" => reduce_ite(chk, s, e, false)?,
        "reduceDIte" => reduce_ite(chk, s, e, true)?,
        "ExistsAndEq.existsAndEq" => exists_and_eq(chk, e, s.call_ctx(false))?,
        "cancelIso" => cancel_iso(chk, e, s.call_ctx(false))?,
        "Lean.Meta.Grind.Arith.normFieldInv" => norm_field_inv(chk, e, s.call_ctx(false))?,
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
        "Nat.reduceBEq" => reduce_bool_pred(chk, e, "BEq.beq", from_expr, |a, b| a == b)?,
        "Nat.reduceBNe" => reduce_bool_pred(chk, e, "bne", from_expr, |a, b| a != b)?,
        "Nat.reduceLT" => reduce_bin_pred(chk, e, "LT.lt", 4, from_expr, |a, b| a < b)?,
        "Nat.reduceGT" => reduce_bin_pred(chk, e, "GT.gt", 4, from_expr, |a, b| a > b)?,
        "Nat.reduceEqDiff" => reduce_eq_diff(chk, e, "Eq", 3)?,
        "Nat.reduceBeqDiff" => reduce_eq_diff(chk, e, "BEq.beq", 4)?,
        "Nat.reduceBneDiff" => reduce_eq_diff(chk, e, "bne", 4)?,
        "Nat.reduceLeDiff" => reduce_le_diff(chk, e)?,
        "Nat.reduceSubDiff" => reduce_sub_diff(chk, e)?,
        // `isValue`/`isPosValue` (`seval`): a literal is done.
        "Nat.isValue" | "Int.isPosValue" => is_value(chk, e),
        "Int.reduceNeg" => int_reduce_neg(chk, e)?,
        "Int.reduceAdd" => int_reduce_bin(chk, e, "HAdd.hAdd", |a, b| a + b)?,
        "Int.reduceMul" => int_reduce_bin(chk, e, "HMul.hMul", |a, b| a * b)?,
        "Int.reduceSub" => int_reduce_bin(chk, e, "HSub.hSub", |a, b| a - b)?,
        "Int.reduceDiv" => int_reduce_bin(chk, e, "HDiv.hDiv", |a, b| int_ediv_emod(a, b).0)?,
        "Int.reduceMod" => int_reduce_bin(chk, e, "HMod.hMod", |a, b| int_ediv_emod(a, b).1)?,
        "Int.reducePow" => int_reduce_pow(chk, e)?,
        "Int.reduceLT" => reduce_bin_pred(chk, e, "LT.lt", 4, int_from_expr, |a, b| a < b)?,
        "Int.reduceLE" => reduce_bin_pred(chk, e, "LE.le", 4, int_from_expr, |a, b| a <= b)?,
        "Int.reduceGT" => reduce_bin_pred(chk, e, "GT.gt", 4, int_from_expr, |a, b| a > b)?,
        "Int.reduceGE" => reduce_bin_pred(chk, e, "GE.ge", 4, int_from_expr, |a, b| a >= b)?,
        "Int.reduceEq" => reduce_bin_pred(chk, e, "Eq", 3, int_from_expr, |a, b| a == b)?,
        "Int.reduceNe" => reduce_bin_pred(chk, e, "Ne", 3, int_from_expr, |a, b| a != b)?,
        "Int.reduceBEq" => reduce_bool_pred(chk, e, "BEq.beq", int_from_expr, |a, b| a == b)?,
        "Int.reduceBNe" => reduce_bool_pred(chk, e, "bne", int_from_expr, |a, b| a != b)?,
        "Lean.Meta.Grind.unfoldReducibleSimproc" => grind_unfold_reducible(chk, e)?,
        "Lean.Meta.Grind.Arith.normNatAddInst" => norm_inst(chk, e, 3, NormInst::NatHAdd)?,
        "Lean.Meta.Grind.Arith.normNatMulInst" => norm_inst(chk, e, 3, NormInst::NatHMul)?,
        "Lean.Meta.Grind.Arith.normNatSubInst" => norm_inst(chk, e, 3, NormInst::NatHSub)?,
        "Lean.Meta.Grind.Arith.normNatDivInst" => norm_inst(chk, e, 3, NormInst::NatHDiv)?,
        "Lean.Meta.Grind.Arith.normNatModInst" => norm_inst(chk, e, 3, NormInst::NatMod)?,
        "Lean.Meta.Grind.Arith.normNatPowInst" => norm_inst(chk, e, 3, NormInst::NatHPow)?,
        "Lean.Meta.Grind.Arith.normIntNegInst" => norm_inst(chk, e, 1, NormInst::IntNeg)?,
        "Lean.Meta.Grind.Arith.normIntAddInst" => norm_inst(chk, e, 3, NormInst::IntHAdd)?,
        "Lean.Meta.Grind.Arith.normIntMulInst" => norm_inst(chk, e, 3, NormInst::IntHMul)?,
        "Lean.Meta.Grind.Arith.normIntSubInst" => norm_inst(chk, e, 3, NormInst::IntHSub)?,
        "Lean.Meta.Grind.Arith.normIntDivInst" => norm_inst(chk, e, 3, NormInst::IntHDiv)?,
        "Lean.Meta.Grind.Arith.normIntModInst" => norm_inst(chk, e, 3, NormInst::IntMod)?,
        "Lean.Meta.Grind.Arith.normIntPowInst" => norm_inst(chk, e, 3, NormInst::IntHPow)?,
        "Lean.Meta.Grind.Arith.normNatCastInst" => norm_inst(chk, e, 1, NormInst::IntNatCast)?,
        "Lean.Meta.Grind.Arith.normNatOfNatInst" => norm_of_nat_inst(chk, e, false)?,
        "Lean.Meta.Grind.Arith.normIntOfNatInst" => norm_of_nat_inst(chk, e, true)?,
        "Nat.reduceDvd" => reduce_dvd(chk, e, false)?,
        "Int.reduceDvd" => reduce_dvd(chk, e, true)?,
        "Int.reduceNegSucc" => int_of_ctor(chk, e, "Int.negSucc")?,
        "Int.reduceOfNat" => int_of_ctor(chk, e, "Int.ofNat")?,
        "Int.reduceNatCast" => int_nat_cast(chk, e, "NatCast.natCast")?,
        "Int.reduceNatCast'" => int_nat_cast(chk, e, "Nat.cast")?,
        "Int.reduceAbs" => int_to_nat_op(chk, e, "Int.natAbs", |v| v.magnitude().clone())?,
        "Int.reduceToNat" => int_to_nat_op(chk, e, "Int.toNat", |v| {
            if v.sign() == num_bigint::Sign::Minus {
                BigUint::ZERO
            } else {
                v.magnitude().clone()
            }
        })?,
        "List.reduceReplicate" => list_reduce_replicate(chk, e)?,
        "Lean.Meta.Grind.Arith.expandPow01" => expand_pow01(chk, e)?,
        "Lean.Meta.Grind.Arith.expandDiv" => expand_div(chk, e)?,
        "Fin.reduceFinMk" => fin_reduce_mk(chk, e)?,
        "Fin.isValue" => fin_is_value(chk, e)?,
        "Fin.reduceSucc" => fin_reduce_op(chk, e, "Fin.succ", |n, v| (n + 1u32, v + 1u32))?,
        "Fin.reduceRev" => fin_reduce_op(chk, e, "Fin.rev", |n, v| (n.clone(), n - 1u32 - v))?,
        "Fin.reduceLast" => fin_reduce_last(chk, e)?,
        "Fin.reduceAdd" => fin_reduce_bin(chk, e, "HAdd.hAdd", |n, a, b| (a + b) % n)?,
        "Fin.reduceMul" => fin_reduce_bin(chk, e, "HMul.hMul", |n, a, b| (a * b) % n)?,
        "Fin.reduceSub" => fin_reduce_bin(chk, e, "HSub.hSub", |n, a, b| ((n - b) + a) % n)?,
        "Fin.reduceDiv" => fin_reduce_bin(chk, e, "HDiv.hDiv", |_, a, b| {
            if *b == BigUint::ZERO {
                BigUint::ZERO
            } else {
                a / b
            }
        })?,
        "Fin.reduceMod" => fin_reduce_bin(chk, e, "HMod.hMod", |_, a, b| {
            if *b == BigUint::ZERO {
                a.clone()
            } else {
                a % b
            }
        })?,
        "Fin.reduceAnd" => fin_reduce_bin(chk, e, "HAnd.hAnd", |n, a, b| (a & b) % n)?,
        "Fin.reduceOr" => fin_reduce_bin(chk, e, "HOr.hOr", |n, a, b| (a | b) % n)?,
        "Fin.reduceXor" => fin_reduce_bin(chk, e, "HXor.hXor", |n, a, b| (a ^ b) % n)?,
        "Fin.reducePow" => fin_reduce_pow(chk, e)?,
        "Fin.reduceLT" => reduce_bin_pred(chk, e, "LT.lt", 4, fin_val, |a, b| a < b)?,
        "Fin.reduceLE" => reduce_bin_pred(chk, e, "LE.le", 4, fin_val, |a, b| a <= b)?,
        "Fin.reduceGT" => reduce_bin_pred(chk, e, "GT.gt", 4, fin_val, |a, b| a > b)?,
        "Fin.reduceGE" => reduce_bin_pred(chk, e, "GE.ge", 4, fin_val, |a, b| a >= b)?,
        "Fin.reduceEq" => reduce_bin_pred(chk, e, "Eq", 3, fin_val, |a, b| a == b)?,
        "Fin.reduceNe" => reduce_bin_pred(chk, e, "Ne", 3, fin_val, |a, b| a != b)?,
        "Fin.reduceBEq" => reduce_bool_pred(chk, e, "BEq.beq", fin_val, |a, b| a == b)?,
        "Fin.reduceBNe" => reduce_bool_pred(chk, e, "bne", fin_val, |a, b| a != b)?,
        "Fin.reduceOfNat" => fin_reduce_of_nat(chk, e)?,
        "Fin.reduceCastSucc" => fin_reduce_cast(chk, e, FinCast::CastSucc)?,
        "Fin.reduceCastAdd" => fin_reduce_cast(chk, e, FinCast::CastAdd)?,
        "Fin.reduceAddNat" => fin_reduce_cast(chk, e, FinCast::AddNat)?,
        "Fin.reduceNatAdd" => fin_reduce_cast(chk, e, FinCast::NatAdd)?,
        "Fin.reduceCastLT" => fin_reduce_cast(chk, e, FinCast::CastLT)?,
        "Fin.reduceCastLE" => fin_reduce_cast(chk, e, FinCast::CastLE)?,
        "Fin.reduceSubNat" => fin_reduce_cast(chk, e, FinCast::SubNat)?,
        "Fin.reducePred" => fin_reduce_cast(chk, e, FinCast::Pred)?,
        "Lean.Meta.Grind.Arith.normNatCastNum" => norm_cast_num(chk, e, false)?,
        "Lean.Meta.Grind.Arith.normIntCastNum" => norm_cast_num(chk, e, true)?,
        "Lean.Meta.Grind.simpForall" => grind_simp_forall(chk, e, s.call_ctx(false))?,
        "Lean.Meta.Grind.simpExists" => grind_simp_exists(chk, e)?,
        "Lean.Meta.Grind.pushNot" => grind_push_not(chk, e)?,
        "Lean.Meta.Grind.simpEq" => grind_simp_eq(chk, e)?,
        "Lean.Meta.Grind.simpOr" => grind_simp_or(chk, e)?,
        "Lean.Meta.Grind.simpDIte" => grind_simp_dite(chk, e)?,
        "Lean.Meta.Grind.reduceCtorEqCheap" => grind_reduce_ctor_eq_cheap(chk, e)?,
        _ => {
            debug_assert!(
                !IMPLEMENTED.contains(&n_str.as_str()),
                "IMPLEMENTED lists {n_str}, which run does not match"
            );
            // In Lean <= v4.34.1, `Lean.Elab.WF.{paramProj, paramMatcher, paramLet}` were
            // registered with `builtin_dsimproc` (matching `_` globally in every `simp` call).
            // Fast-return `.continue` when their `wfParam` / `let` precondition is absent so they
            // never decline on expressions with native metavariables.
            let is_wf_param = |st: &slean_term::Local<'_>, wf_param: NameId, x: ExprId| -> bool {
                if let ExprView::App(f, _) = st.expr_view(x)
                    && let ExprView::App(h, _) = st.expr_view(f)
                    && let ExprView::Const(nm, _) = st.expr_view(h)
                {
                    nm == wf_param
                } else {
                    false
                }
            };
            match n_str.as_str() {
                "Lean.Elab.WF.paramProj" => {
                    let wf_param = C::static_name(chk, "wfParam");
                    let ok = matches!(
                        chk.st.expr_view(e),
                        ExprView::App(_, arg) if is_wf_param(&chk.st, wf_param, arg)
                    );
                    if !ok {
                        return Ok(Step::Continue(None));
                    }
                }
                "Lean.Elab.WF.paramMatcher" => {
                    let wf_param = C::static_name(chk, "wfParam");
                    let mut cur = e;
                    let mut has_wf = false;
                    while let ExprView::App(f, a) = chk.st.expr_view(cur) {
                        if is_wf_param(&chk.st, wf_param, a) {
                            has_wf = true;
                            break;
                        }
                        cur = f;
                    }
                    if !has_wf {
                        return Ok(Step::Continue(None));
                    }
                }
                "Lean.Elab.WF.paramLet" => {
                    if !matches!(chk.st.expr_view(e), ExprView::Let { .. }) {
                        return Ok(Step::Continue(None));
                    }
                }
                _ => {}
            }
            // Lean runs it, in the context where the engine moved it (`dsimprocCore` runs only
            // a `DSimproc`, whose step has no proof).
            let ctx = s.call_ctx(in_dsimp);
            if let Some(step) = C::simp_foreign_simproc(chk, n, e, ctx)? {
                return Ok(step);
            }
            return crate::decline_with(format!("simp: simproc {n_str}"));
        }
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

/// `dreduceIte` / `dreduceDIte` (BuiltinSimprocs/Core.lean) in `dsimp`: the condition simplified
/// (`simp c`); at `True` or `False`, `whnfD` of the instance's `decide` (`.proj Decidable 0 i`) at
/// a boolean literal chooses the branch (`.visit`; `dite`'s applied to its condition's proof
/// `.proj Decidable 1 i` under `mkExpectedPropHint`, head-beta reduced).
fn dreduce_ite<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &mut Simp,
    e: ExprId,
    dep: bool,
) -> R<Step> {
    let head = if dep { "dite" } else { "ite" };
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, head, 5) else {
        return Ok(Step::Continue(None));
    };
    let (c, i, tb, eb) = (a[1], a[2], a[3], a[4]);
    let r = super::simp(chk, s, c)?;
    let tru = name(chk, "True");
    let fls = name(chk, "False");
    if !matches!(chk.st.expr_view(r.expr), ExprView::Const(k, _) if k == tru || k == fls) {
        return Ok(Step::Continue(None));
    }
    // Lean v4.34.1 / v4.33.1 (`BuiltinSimprocs/Core.lean:61-83`): `Decidable` is a 2-constructor
    // inductive (`Decidable.isTrue _ h` / `Decidable.isFalse _ h`), not a structure with `.proj`.
    let d = crate::funinfo::default_whnf(chk, i)?;
    let (h_fn, h_args) = spine(chk, d);
    if h_args.len() != 2 {
        return Ok(Step::Continue(None));
    }
    let ExprView::Const(cn, _) = chk.st.expr_view(h_fn) else {
        return Ok(Step::Continue(None));
    };
    let (branch, proof) = if cn == name(chk, "Decidable.isTrue") {
        (true, h_args[1])
    } else if cn == name(chk, "Decidable.isFalse") {
        (false, h_args[1])
    } else {
        return Ok(Step::Continue(None));
    };
    let chosen = if branch { tb } else { eb };
    if !dep {
        return Ok(Step::Visit(Res::of(chosen)));
    }
    let app = chk.st.mk_app(chosen, proof);
    Ok(Step::Visit(Res::of(crate::assign::head_beta(chk, app))))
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
/// different constructors is `False` (its `noConfusion` proof: [`ctor_eq_false`]), anything else
/// continues.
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
        (Some(c1), Some(c2)) if c1 != c2 => C::with_config(chk, cfg, |chk| ctor_eq_false(chk, e)),
        _ => Ok(Step::Continue(None)),
    }
}

/// `withLocalDeclD `h e fun h => .done { expr := False, proof? := withDefault <| mkEqFalse'
/// (mkLambdaFVars #[h] (mkNoConfusion False h)) }` (`reduceCtorEq`, `reduceCtorEqCheap`): an
/// equation of two different constructors is `False`. The variable takes a name; `mkNoConfusion`
/// runs at the simproc's transparency, `mkEqFalse'` (`mkAppM ``eq_false'`) at `default`.
fn ctor_eq_false<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let hn = name(chk, "h");
        let h = super::fresh_local(chk, hn, e, slean_term::BinderInfo::Default, None);
        let c = crate::assign::lctx_code(chk, h).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(c);
        crate::synth::with_new_local_instances(chk, &[h], 0)?;
        let f = mk_const(chk, "False", &[]);
        let nc = mk_no_confusion_ctors(chk, f, h)?;
        let lam = super::mk_lambda_fvars(chk, &[h], nc, false)?;
        let mut cfg = chk.ctx.config();
        cfg.transparency = Transparency::Default;
        with_cfg(chk, cfg, |chk| mk_app_m(chk, "eq_false'", &[lam]))
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    let proof = r?;
    let f = mk_const(chk, "False", &[]);
    Ok(Step::Done(Res {
        expr: f,
        proof: Some(proof),
        cache: true,
    }))
}

/// `mkNoConfusion target h` (Lean/Meta/AppBuilder.lean) for `h : a = b` between two different
/// constructors (`constructorApp'?`, their `cidx`): `False.elim target (noConfusion_of_Nat α
/// (I.ctorIdx params) a b h)`. Its other cases (one constructor, no `ctorIdx`) decline.
fn mk_no_confusion_ctors<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    target: ExprId,
    h: ExprId,
) -> R<ExprId> {
    let ty = crate::infer::infer_type(chk, h)?;
    let ty = chk.whnf(ty)?;
    // `type.eq?`
    let Some((alpha, x, y)) = eq_q(chk, ty) else {
        return decline("simp: mkNoConfusion of a non-equation");
    };
    let alpha = crate::funinfo::default_whnf(chk, alpha)?;
    let (head, params) = spine(chk, alpha);
    let ExprView::Const(ind, us) = chk.st.expr_view(head) else {
        return decline("simp: mkNoConfusion at a non-inductive type");
    };
    if !matches!(
        chk.find_or_load_const(ind).as_deref(),
        Some(slean_term::decl::ConstantInfo::Induct(_))
    ) {
        return decline("simp: mkNoConfusion at a non-inductive type");
    }
    let u = get_level(chk, target)?;
    let (Some(ca), Some(cb)) = (constructor_app_name(chk, x)?, constructor_app_name(chk, y)?)
    else {
        return decline("simp: mkNoConfusion without constructors");
    };
    let cidx = |chk: &mut Checker<'_, C>, c: NameId| match chk.find_or_load_const(c).as_deref() {
        Some(slean_term::decl::ConstantInfo::Ctor(v)) => Some(v.cidx),
        _ => None,
    };
    let (Some(ia), Some(ib)) = (cidx(chk, ca), cidx(chk, cb)) else {
        return decline("simp: mkNoConfusion without constructors");
    };
    if ia == ib {
        return decline("simp: mkNoConfusion of one constructor");
    }
    let idx_name = chk.st.mk_name_str(ind, "ctorIdx");
    let ncn = name(chk, "noConfusion_of_Nat");
    if chk.find_or_load_const(idx_name).is_none() || chk.find_or_load_const(ncn).is_none() {
        return decline("simp: mkNoConfusion without ctorIdx");
    }
    let ci = chk.st.mk_const(idx_name, us);
    let ctor_idx = chk.st.mk_apps(ci, &params);
    let v = get_level(chk, alpha)?;
    let nc = mk_const(chk, "noConfusion_of_Nat", &[v]);
    let p = chk.st.mk_apps(nc, &[alpha, ctor_idx, x, y, h]);
    let fe = mk_const(chk, "False.elim", &[u]);
    Ok(chk.st.mk_apps(fe, &[target, p]))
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
    // A string literal stays itself (`litToCtor` has no case for it): its head is no constant.
    if matches!(chk.st.expr_view(e), ExprView::Str(_)) {
        return Ok(None);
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

/// `toExpr (n : Nat)`: `mkNatLit n`.
fn nat_lit<C: SimpHost>(chk: &mut Checker<'_, C>, n: &BigUint) -> ExprId {
    crate::offset::mk_nat_lit(chk, n)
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
    let Some(m) = checked_u32_exponent(&m, threshold) else {
        return decline("simp: Nat.reducePow past exponentiation.threshold (Meta warns)");
    };
    if n > BigUint::from(1u32)
        && m != 0
        && (n.bits() as usize).div_ceil(8) > MAX_POW_BYTES / (m as usize)
    {
        return Ok(Step::Continue(None));
    }
    let v = n.pow(m);
    Ok(done(nat_lit(chk, &v)))
}

/// Cap on result byte size for simproc `Nat.pow` / `Int.pow` (256 MiB).
const MAX_POW_BYTES: usize = 1 << 28;

/// Pure exponent check: fits in `u32` and is `<= threshold` (never truncating `m` mod `2^32`).
fn checked_u32_exponent(m: &BigUint, threshold: u64) -> Option<u32> {
    u32::try_from(m).ok().filter(|&k| u64::from(k) <= threshold)
}
/// `reduceBoolPred declName 4 op` (Nat.lean, Int.lean, Fin.lean): `head` applied to four arguments
/// whose last two `val` reads as literals, `op`'s `Bool` literal.
fn reduce_bool_pred<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    val: impl Fn(&mut Checker<'_, C>, ExprId) -> R<Option<T>>,
    op: impl Fn(&T, &T) -> bool,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, 4) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = val(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = val(chk, y)? else {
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

/// `reduceBinPred declName arity op` (Nat.lean, Int.lean, Fin.lean): `head` applied to `arity`
/// arguments whose last two `val` reads as literals, decided by `op` (`evalPropStep`).
fn reduce_bin_pred<C: SimpHost, T>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    arity: usize,
    val: impl Fn(&mut Checker<'_, C>, ExprId) -> R<Option<T>>,
    op: impl Fn(&T, &T) -> bool,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, arity) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = val(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = val(chk, y)? else {
        return Ok(Step::Continue(None));
    };
    eval_prop_step(chk, e, op(&n, &m))
}

/// `mkDecide p` where Lean's cannot fail (a decidable proposition): [`mk_decide_q`], declining
/// otherwise.
fn mk_decide<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId) -> R<ExprId> {
    match mk_decide_q(chk, p)? {
        Some(d) => Ok(d),
        None => decline("mkDecide: not a decidable proposition"),
    }
}

/// `mkDecide p` (`mkAppOptM ``Decidable.decide #[p, none]`, under `withNewMCtxDepth`): its
/// instance argument a synthetic metavariable, resolved (`mkAppMFinal`'s `synthInstance`, by the
/// native resolution) and assigned; the application instantiated. None where Lean's throws: `p`'s
/// type is not `Prop` (`isDefEq`), or no instance.
fn mk_decide_q<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId) -> R<Option<ExprId>> {
    crate::with_new_mctx_depth(chk, |chk| {
        let f = mk_const(chk, "Decidable.decide", &[]);
        let fty = crate::infer::infer_type(chk, f)?;
        let ExprView::Pi(_, d, b, _) = chk.st.expr_view(fty) else {
            return decline("mkDecide: Decidable.decide's type");
        };
        // `(p : Prop)`: `isDefEq d (← inferType p)`
        let pt = crate::infer::infer_type(chk, p)?;
        if !crate::defeq::is_def_eq(chk, d, pt)? {
            return Ok(None);
        }
        // `[h : Decidable p]`: `mkFreshExprMVar d .synthetic`
        let ExprView::Pi(_, d2, _, _) = chk.st.expr_view(b) else {
            return decline("mkDecide: Decidable.decide's type");
        };
        let d2 = chk.instantiate_rev(d2, &[p]);
        let scope = chk.ctx.mctx().current_lctx();
        let m = chk.ctx.mctx_mut().mk_fresh_expr_mvar_in(
            &mut chk.st,
            d2,
            crate::MVarKind::Synthetic,
            scope,
            0,
        );
        let Some(v) = C::simp_synth_instance(chk, d2)? else {
            return Ok(None);
        };
        chk.ctx.mctx_mut().assign(m, v);
        let e = chk.st.mk_apps(f, &[p, m]);
        let e = inst(chk, e);
        if has_assignable_mvar(chk, e) {
            return decline("mkDecide: a metavariable left");
        }
        Ok(Some(e))
    })
}

/// `simpUsingDecide e` (Lean/Meta/Tactic/Simp/Rewrite.lean): under `decide`, a term without free
/// variables or metavariables, not `True` or `False`, whose `mkDecide` reduces (`whnf` at default
/// transparency) to `true` or `false` is done as `True` (`eq_true_of_decide`) or `False`
/// (`eq_false_of_decide`); where `mkDecide` throws (not a proposition, no instance), continue.
pub(super) fn simp_using_decide<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    s: &Simp,
    e: ExprId,
) -> R<Step> {
    if !s.cfg.decide {
        return Ok(Step::Continue(None));
    }
    let x = chk.st.expr(e);
    if x.has_fvar() || x.has_mvar() {
        return Ok(Step::Continue(None));
    }
    // `e.isTrue || e.isFalse`: after `cleanupAnnotations`.
    let (tru, fls) = (name(chk, "True"), name(chk, "False"));
    let c = crate::simp_arith::cleanup_annotations(chk, e);
    if matches!(chk.st.expr_view(c), ExprView::Const(k, _) if k == tru || k == fls) {
        return Ok(Step::Continue(None));
    }
    let Some(d) = mk_decide_q(chk, e)? else {
        return Ok(Step::Continue(None));
    };
    let mut cfg = chk.ctx.config();
    cfg.transparency = crate::Transparency::Default;
    let r = C::with_config(chk, cfg, |chk| chk.whnf(d))?;
    let (bt, bf) = (name(chk, "Bool.true"), name(chk, "Bool.false"));
    let result = match chk.st.expr_view(r) {
        ExprView::Const(k, _) if k == bt => true,
        ExprView::Const(k, _) if k == bf => false,
        _ => return Ok(Step::Continue(None)),
    };
    let ExprView::App(_, i) = chk.st.expr_view(d) else {
        return decline("mkDecide: not an application");
    };
    let (thm, b) = if result {
        ("eq_true_of_decide", "Bool.true")
    } else {
        ("eq_false_of_decide", "Bool.false")
    };
    let bc = mk_const(chk, b, &[]);
    let refl = mk_eq_refl(chk, bc)?;
    let k = mk_const(chk, thm, &[]);
    let proof = chk.st.mk_apps(k, &[e, i, refl]);
    let expr = mk_const(chk, if result { "True" } else { "False" }, &[]);
    Ok(Step::Done(Res {
        expr,
        proof: Some(proof),
        cache: true,
    }))
}

/// `d.appArg!` of `mkDecide p`: the instance.
fn decide_inst<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId) -> R<ExprId> {
    let d = mk_decide(chk, p)?;
    match chk.st.expr_view(d) {
        ExprView::App(_, i) => Ok(i),
        _ => decline("mkDecide: not an application"),
    }
}

/// `eq_true_of_decide p inst rfl` / `eq_false_of_decide p inst rfl` (`mkEqRefl` of the Boolean).
fn decide_proof<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId, result: bool) -> R<ExprId> {
    let i = decide_inst(chk, p)?;
    let (thm, b) = if result {
        ("eq_true_of_decide", "Bool.true")
    } else {
        ("eq_false_of_decide", "Bool.false")
    };
    let bc = mk_const(chk, b, &[]);
    let refl = mk_eq_refl(chk, bc)?;
    let k = mk_const(chk, thm, &[]);
    Ok(chk.st.mk_apps(k, &[p, i, refl]))
}

/// `Simp.evalPropStep p result`
fn eval_prop_step<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId, result: bool) -> R<Step> {
    let proof = decide_proof(chk, p, result)?;
    let expr = mk_const(chk, if result { "True" } else { "False" }, &[]);
    Ok(Step::Done(Res {
        expr,
        proof: Some(proof),
        cache: true,
    }))
}

/// `mkOfDecideEqTrue p`: `of_decide_eq_true p inst rfl`.
fn of_decide_eq_true<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId) -> R<ExprId> {
    let i = decide_inst(chk, p)?;
    let tr = mk_const(chk, "Bool.true", &[]);
    let refl = mk_eq_refl(chk, tr)?;
    let k = mk_const(chk, "of_decide_eq_true", &[]);
    Ok(chk.st.mk_apps(k, &[p, i, refl]))
}

/// A literal natural number, or a base and a positive offset (`toExpr o` and `o`)
/// (`NatOffset`).
enum NatOffset {
    Const(BigUint),
    Offset(ExprId, ExprId, BigUint),
}

/// `NatOffset.asOffset e` (`e.isAppOfArity`, no annotation dropped): `b + n` with a literal `n`
/// (the instance checked with `matchesInstance`), `Nat.add b n`, `Nat.succ b`.
fn as_offset<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<(ExprId, BigUint)>> {
    let args = |chk: &Checker<'_, C>, e: ExprId, n: usize| -> crate::SpineArgs {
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
    if total == BigUint::ZERO {
        return Ok(None);
    }
    let o = nat_lit(chk, &total);
    Ok(Some(NatOffset::Offset(e, o, total)))
}

fn nat_sub<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let z = LevelId::ZERO;
    let f = mk_const(chk, "HSub.hSub", &[z, z, z]);
    let nat = mk_const(chk, "Nat", &[]);
    let h = mk_const(chk, "instHSub", &[z]);
    let sub = mk_const(chk, "instSubNat", &[]);
    let inst = chk.st.mk_apps(h, &[nat, sub]);
    chk.st.mk_apps(f, &[nat, nat, nat, inst, a, b])
}

fn nat_lt<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, "LT.lt", &[LevelId::ZERO]);
    let nat = mk_const(chk, "Nat", &[]);
    let i = mk_const(chk, "instLTNat", &[]);
    chk.st.mk_apps(f, &[nat, i, a, b])
}

fn nat_eq<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let one = chk.st.mk_succ(LevelId::ZERO);
    let f = mk_const(chk, "Eq", &[one]);
    let nat = mk_const(chk, "Nat", &[]);
    chk.st.mk_apps(f, &[nat, a, b])
}

/// `mkBEqNat`/`mkBneNat`: at `instBEqOfDecidableEq Nat instDecidableEqNat`.
fn nat_beq<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    head: &'static str,
    a: ExprId,
    b: ExprId,
) -> ExprId {
    let z = LevelId::ZERO;
    let f = mk_const(chk, head, &[z]);
    let nat = mk_const(chk, "Nat", &[]);
    let k = mk_const(chk, "instBEqOfDecidableEq", &[z]);
    let d = mk_const(chk, "instDecidableEqNat", &[]);
    let inst = chk.st.mk_apps(k, &[nat, d]);
    chk.st.mk_apps(f, &[nat, inst, a, b])
}

/// `reduceNatEqExpr`'s answer (`EqResult`).
enum EqResult {
    Decide(bool),
    False(ExprId),
    Eq(ExprId, ExprId, ExprId),
}

/// `mkAppN (mkConst lemma) args`, when the environment has the lemma (`applyEqLemma`).
fn lemma_app<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    lemma: &'static str,
    args: &[ExprId],
) -> Option<ExprId> {
    let n = name(chk, lemma);
    chk.find_or_load_const(n)?;
    let k = mk_const(chk, lemma, &[]);
    Some(chk.st.mk_apps(k, args))
}

/// `reduceNatEqExpr x y`
fn reduce_nat_eq_expr<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    x: ExprId,
    y: ExprId,
) -> R<Option<EqResult>> {
    let Some(xno) = nat_offset(chk, x, 0)? else {
        return Ok(None);
    };
    let Some(yno) = nat_offset(chk, y, 0)? else {
        return Ok(None);
    };
    Ok(match (xno, yno) {
        (NatOffset::Const(xn), NatOffset::Const(yn)) => Some(EqResult::Decide(xn == yn)),
        (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
            if xn <= yn {
                let p = nat_le(chk, xo, y);
                let le = of_decide_eq_true(chk, p)?;
                let k = nat_lit(chk, &(&yn - &xn));
                lemma_app(chk, "Nat.Simproc.add_eq_le", &[xb, xo, y, le])
                    .map(|h| EqResult::Eq(xb, k, h))
            } else {
                let p = nat_lt(chk, y, xo);
                let gt = of_decide_eq_true(chk, p)?;
                lemma_app(chk, "Nat.Simproc.add_eq_gt", &[xb, xo, y, gt]).map(EqResult::False)
            }
        }
        (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
            if yn <= xn {
                let p = nat_le(chk, yo, x);
                let le = of_decide_eq_true(chk, p)?;
                let k = nat_lit(chk, &(&xn - &yn));
                lemma_app(chk, "Nat.Simproc.eq_add_le", &[x, yb, yo, le])
                    .map(|h| EqResult::Eq(yb, k, h))
            } else {
                let p = nat_lt(chk, x, yo);
                let gt = of_decide_eq_true(chk, p)?;
                lemma_app(chk, "Nat.Simproc.eq_add_gt", &[x, yb, yo, gt]).map(EqResult::False)
            }
        }
        (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn <= yn {
                let zb = if xn == yn {
                    yb
                } else {
                    let k = nat_lit(chk, &(&yn - &xn));
                    nat_add(chk, yb, k)
                };
                let p = nat_le(chk, xo, yo);
                let le = of_decide_eq_true(chk, p)?;
                lemma_app(chk, "Nat.Simproc.add_eq_add_le", &[xb, yb, xo, yo, le])
                    .map(|h| EqResult::Eq(xb, zb, h))
            } else {
                let k = nat_lit(chk, &(&xn - &yn));
                let zb = nat_add(chk, xb, k);
                // `mkGENat xo yo` is `mkLENat yo xo`.
                let p = nat_le(chk, yo, xo);
                let ge = of_decide_eq_true(chk, p)?;
                lemma_app(chk, "Nat.Simproc.add_eq_add_ge", &[xb, yb, xo, yo, ge])
                    .map(|h| EqResult::Eq(zb, yb, h))
            }
        }
    })
}

/// `reduceEqDiff` / `reduceBeqDiff` / `reduceBneDiff`
fn reduce_eq_diff<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    arity: usize,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, arity) else {
        return Ok(Step::Continue(None));
    };
    let Some(r) = reduce_nat_eq_expr(chk, x, y)? else {
        return Ok(Step::Continue(None));
    };
    let done_with = |expr: ExprId, proof: Option<ExprId>| {
        Step::Done(Res {
            expr,
            proof,
            cache: true,
        })
    };
    Ok(match (head, r) {
        ("Eq", EqResult::Decide(b)) => {
            let proof = decide_proof(chk, e, b)?;
            let c = mk_const(chk, if b { "True" } else { "False" }, &[]);
            done_with(c, Some(proof))
        }
        ("Eq", EqResult::False(p)) => {
            let c = mk_const(chk, "False", &[]);
            done_with(c, Some(p))
        }
        ("Eq", EqResult::Eq(u, v, p)) => {
            let expr = nat_eq(chk, u, v);
            visit(expr, p)
        }
        (_, EqResult::Decide(b)) => {
            // `toExpr b` (`BEq.beq`) or `toExpr (!b)` (`bne`), no proof.
            let v = if head == "bne" { !b } else { b };
            let c = mk_const(chk, if v { "Bool.true" } else { "Bool.false" }, &[]);
            Step::Done(Res::of(c))
        }
        (_, EqResult::False(p)) => {
            let (thm, c) = if head == "bne" {
                ("Nat.Simproc.bneTrueOfEqFalse", "Bool.true")
            } else {
                ("Nat.Simproc.beqFalseOfEqFalse", "Bool.false")
            };
            let k = mk_const(chk, thm, &[]);
            let q = chk.st.mk_apps(k, &[x, y, p]);
            let c = mk_const(chk, c, &[]);
            done_with(c, Some(q))
        }
        (_, EqResult::Eq(u, v, p)) => {
            let thm = if head == "bne" {
                "Nat.Simproc.bneEqOfEqEq"
            } else {
                "Nat.Simproc.beqEqOfEqEq"
            };
            let k = mk_const(chk, thm, &[]);
            let q = chk.st.mk_apps(k, &[x, y, u, v, p]);
            let expr = nat_beq(chk, if head == "bne" { "bne" } else { "BEq.beq" }, u, v);
            visit(expr, q)
        }
    })
}

/// `applySimprocConst expr nm args`
fn simproc_const<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    expr: ExprId,
    lemma: &'static str,
    args: &[ExprId],
) -> Step {
    match lemma_app(chk, lemma, args) {
        Some(h) => visit(expr, h),
        None => Step::Continue(None),
    }
}

/// `reduceLeDiff` (`reduceLTLE LE.le 4 false`)
fn reduce_le_diff<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, "LE.le", 4) else {
        return Ok(Step::Continue(None));
    };
    let Some(xno) = nat_offset(chk, x, 0)? else {
        return Ok(Step::Continue(None));
    };
    let Some(yno) = nat_offset(chk, y, 0)? else {
        return Ok(Step::Continue(None));
    };
    Ok(match (xno, yno) {
        (NatOffset::Const(xn), NatOffset::Const(yn)) => return eval_prop_step(chk, e, xn <= yn),
        (NatOffset::Offset(xb, xo, xn), NatOffset::Const(yn)) => {
            if xn <= yn {
                let k = nat_lit(chk, &(&yn - &xn));
                let fin = nat_le(chk, xb, k);
                let p = nat_le(chk, xo, y);
                let le = of_decide_eq_true(chk, p)?;
                simproc_const(chk, fin, "Nat.Simproc.add_le_le", &[xb, xo, y, le])
            } else {
                let p = nat_lt(chk, y, xo);
                let gt = of_decide_eq_true(chk, p)?;
                let fin = mk_const(chk, "False", &[]);
                simproc_const(chk, fin, "Nat.Simproc.add_le_gt", &[xb, xo, y, gt])
            }
        }
        (NatOffset::Const(xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn <= yn {
                let p = nat_le(chk, x, yo);
                let le = of_decide_eq_true(chk, p)?;
                let fin = mk_const(chk, "True", &[]);
                simproc_const(chk, fin, "Nat.Simproc.le_add_le", &[x, yb, yo, le])
            } else {
                let k = nat_lit(chk, &(&xn - &yn));
                let fin = nat_le(chk, k, yb);
                let p = nat_le(chk, yo, x);
                let ge = of_decide_eq_true(chk, p)?;
                simproc_const(chk, fin, "Nat.Simproc.le_add_ge", &[x, yb, yo, ge])
            }
        }
        (NatOffset::Offset(xb, xo, xn), NatOffset::Offset(yb, yo, yn)) => {
            if xn <= yn {
                let rhs = if xn == yn {
                    yb
                } else {
                    let k = nat_lit(chk, &(&yn - &xn));
                    nat_add(chk, yb, k)
                };
                let fin = nat_le(chk, xb, rhs);
                let p = nat_le(chk, xo, yo);
                let le = of_decide_eq_true(chk, p)?;
                simproc_const(chk, fin, "Nat.Simproc.add_le_add_le", &[xb, yb, xo, yo, le])
            } else {
                let k = nat_lit(chk, &(&xn - &yn));
                let lhs = nat_add(chk, xb, k);
                let fin = nat_le(chk, lhs, yb);
                let p = nat_le(chk, yo, xo);
                let ge = of_decide_eq_true(chk, p)?;
                simproc_const(chk, fin, "Nat.Simproc.add_le_add_ge", &[xb, yb, xo, yo, ge])
            }
        }
    })
}

/// `reduceSubDiff`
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
    let sub = |a: &BigUint, b: &BigUint| if a >= b { a - b } else { BigUint::ZERO };
    Ok(match (pno, qno) {
        (NatOffset::Const(pn), NatOffset::Const(qn)) => {
            let fin = nat_lit(chk, &sub(&pn, &qn));
            let proof = mk_eq_refl(chk, fin)?;
            Step::Done(Res {
                expr: fin,
                proof: Some(proof),
                cache: true,
            })
        }
        (NatOffset::Offset(pb, po, pn), NatOffset::Const(n)) => {
            if pn <= n {
                let fin = if pn == n {
                    pb
                } else {
                    let k = nat_lit(chk, &(&n - &pn));
                    nat_sub(chk, pb, k)
                };
                let c = nat_le(chk, po, q);
                let le = of_decide_eq_true(chk, c)?;
                simproc_const(chk, fin, "Nat.Simproc.add_sub_le", &[pb, po, q, le])
            } else {
                let k = nat_lit(chk, &(&pn - &n));
                let fin = nat_add(chk, pb, k);
                let c = nat_le(chk, q, po);
                let ge = of_decide_eq_true(chk, c)?;
                simproc_const(chk, fin, "Nat.add_sub_assoc", &[po, q, ge, pb])
            }
        }
        (NatOffset::Const(pc), NatOffset::Offset(nb, no, nn)) => {
            let k = nat_lit(chk, &sub(&pc, &nn));
            let fin = nat_sub(chk, k, nb);
            simproc_const(chk, fin, "Nat.Simproc.sub_add_eq_comm", &[p, nb, no])
        }
        (NatOffset::Offset(pb, po, pn), NatOffset::Offset(nb, no, nn)) => {
            if pn <= nn {
                let r = if pn == nn {
                    nb
                } else {
                    let k = nat_lit(chk, &(&nn - &pn));
                    nat_add(chk, nb, k)
                };
                let fin = nat_sub(chk, pb, r);
                let c = nat_le(chk, po, no);
                let le = of_decide_eq_true(chk, c)?;
                simproc_const(
                    chk,
                    fin,
                    "Nat.Simproc.add_sub_add_le",
                    &[pb, nb, po, no, le],
                )
            } else {
                let k = nat_lit(chk, &(&pn - &nn));
                let l = nat_add(chk, pb, k);
                let fin = nat_sub(chk, l, nb);
                let c = nat_le(chk, no, po);
                let ge = of_decide_eq_true(chk, c)?;
                simproc_const(
                    chk,
                    fin,
                    "Nat.Simproc.add_sub_add_ge",
                    &[pb, nb, po, no, ge],
                )
            }
        }
    })
}

// ---------------------------------------------------------------------------------------------
// `grind`'s simp set (Lean/Meta/Tactic/Grind/SimpUtil.lean, Copyright (c) 2025 Amazon.com, Inc. or
// its affiliates, Apache 2.0; `Sym.unfoldReducibleStep`, Lean/Meta/Sym/AlphaShareCommon.lean's
// `isUnfoldReducibleCandidate`).

fn visit(expr: ExprId, proof: ExprId) -> Step {
    Step::Visit(Res {
        expr,
        proof: Some(proof),
        cache: true,
    })
}

/// `match_expr e with | c => …` (a constant, `MetaM`: an mvar-headed term instantiated).
fn is_const<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str) -> bool {
    crate::simp_arith::match_app_meta(chk, e, dotted, 0).is_some()
}

/// Whether `e` is the constant `dotted` itself (`e == mkConst dotted`, no annotation dropped).
fn is_bare_const<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str) -> bool {
    let n = name(chk, dotted);
    matches!(chk.st.expr_view(e), ExprView::Const(c, ls) if c == n && chk.st.levels(ls).is_empty())
}

/// `e.getAppFn`'s constant name.
fn head_const<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> Option<NameId> {
    match chk.st.expr_view(chk.st.app_head(e)) {
        ExprView::Const(c, _) => Some(c),
        _ => None,
    }
}

fn mk_not<C: SimpHost>(chk: &mut Checker<'_, C>, p: ExprId) -> ExprId {
    let n = mk_const(chk, "Not", &[]);
    chk.st.mk_app(n, p)
}

fn mk_bin<C: SimpHost>(chk: &mut Checker<'_, C>, c: &'static str, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, c, &[]);
    chk.st.mk_apps(f, &[a, b])
}

/// `Sym.unfoldReducibleStep e`: a reducible head (not a `grind` gadget nor a projection
/// function) unfolded by `unfoldDefinition?` at the call's transparency.
fn grind_unfold_reducible<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(c) = head_const(chk, e) else {
        return Ok(Step::Continue(None));
    };
    // `isUnfoldReducibleCandidate`
    let gadget = [
        "Lean.Grind.EqMatch",
        "Lean.Grind.MatchCond",
        "Lean.Grind.nestedDecidable",
    ]
    .iter()
    .any(|g| name(chk, g) == c);
    if !C::is_reducible(chk, c) || gadget || C::projection_info(chk, c).is_some() {
        return Ok(Step::Continue(None));
    }
    Ok(match crate::defeq::unfold_definition(chk, e)? {
        Some(v) => Step::Visit(Res::of(v)),
        None => Step::Continue(None),
    })
}

/// `Grind.pushNot`
fn grind_push_not<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Not", 1) else {
        return Ok(Step::Continue(None));
    };
    let p = a[0];
    if is_const(chk, p, "True") {
        let f = mk_const(chk, "False", &[]);
        let h = mk_const(chk, "Lean.Grind.not_true", &[]);
        return Ok(visit(f, h));
    }
    if is_const(chk, p, "False") {
        let t = mk_const(chk, "True", &[]);
        let h = mk_const(chk, "Lean.Grind.not_false", &[]);
        return Ok(visit(t, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "And", 2) {
        let (q, r) = (b[0], b[1]);
        let (nq, nr) = (mk_not(chk, q), mk_not(chk, r));
        let expr = mk_bin(chk, "Or", nq, nr);
        let h = mk_bin(chk, "Lean.Grind.not_and", q, r);
        return Ok(visit(expr, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "Or", 2) {
        let (q, r) = (b[0], b[1]);
        let (nq, nr) = (mk_not(chk, q), mk_not(chk, r));
        let expr = mk_bin(chk, "And", nq, nr);
        let h = mk_bin(chk, "Lean.Grind.not_or", q, r);
        return Ok(visit(expr, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "Not", 1) {
        let q = b[0];
        let k = mk_const(chk, "Lean.Grind.not_not", &[]);
        let h = chk.st.mk_app(k, q);
        return Ok(visit(q, h));
    }
    if let Some((f, b)) = crate::simp_arith::match_app_head(chk, p, "Eq", 3) {
        let (alpha, x, y) = (b[0], b[1], b[2]);
        // `α.isProp`: the sort `Prop` itself.
        if matches!(chk.st.expr_view(alpha), ExprView::Sort(l) if l == LevelId::ZERO) {
            let ny = mk_not(chk, y);
            let expr = chk.st.mk_apps(f, &[alpha, x, ny]);
            let h = mk_bin(chk, "Lean.Grind.not_eq_prop", x, y);
            return Ok(visit(expr, h));
        }
        for (lit, other, thm) in [
            ("Bool.true", "Bool.false", "Bool.not_eq_true"),
            ("Bool.false", "Bool.true", "Bool.not_eq_false"),
        ] {
            if is_const(chk, y, lit) {
                let o = mk_const(chk, other, &[]);
                let expr = chk.st.mk_apps(f, &[alpha, x, o]);
                let k = mk_const(chk, thm, &[]);
                let h = chk.st.mk_app(k, x);
                return Ok(visit(expr, h));
            }
        }
        return Ok(Step::Continue(None));
    }
    if let Some((f, b)) = crate::simp_arith::match_app_head(chk, p, "ite", 5) {
        let (alpha, c, inst, x, y) = (b[0], b[1], b[2], b[3], b[4]);
        let (nx, ny) = (mk_not(chk, x), mk_not(chk, y));
        let expr = chk.st.mk_apps(f, &[alpha, c, inst, nx, ny]);
        let k = mk_const(chk, "Lean.Grind.not_ite", &[]);
        let h = chk.st.mk_apps(k, &[c, inst, x, y]);
        return Ok(visit(expr, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "Exists", 2) {
        let (alpha, q) = (b[0], b[1]);
        // `mkForall `a .default α (mkNot (mkApp q (mkBVar 0)))`
        let bv = chk.st.mk_bvar(0);
        let qb = chk.st.mk_app(q, bv);
        let body = mk_not(chk, qb);
        let a_name = name(chk, "a");
        let expr = chk
            .st
            .mk_pi(a_name, alpha, body, slean_term::BinderInfo::Default);
        let u = get_level(chk, alpha)?;
        let k = mk_const(chk, "Lean.Grind.not_exists", &[u]);
        let h = chk.st.mk_apps(k, &[alpha, q]);
        return Ok(visit(expr, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "LE.le", 4) {
        let (alpha, x, y) = (b[0], b[2], b[3]);
        if is_const(chk, alpha, "Int") {
            let one = int_lit_one(chk);
            let s = int_add(chk, y, one);
            let expr = int_le(chk, s, x);
            let h = mk_bin(chk, "Int.not_le_eq", x, y);
            return Ok(visit(expr, h));
        }
        if is_const(chk, alpha, "Nat") {
            let one = crate::offset::mk_nat_lit(chk, &BigUint::from(1u32));
            let s = nat_add(chk, y, one);
            let expr = nat_le(chk, s, x);
            let h = mk_bin(chk, "Nat.not_le_eq", x, y);
            return Ok(visit(expr, h));
        }
        return Ok(Step::Continue(None));
    }
    // Lean v4.35.0 `SimpUtil.lean:103` matches `e` (`Not p`), not `p`, against `.forallE`:
    // `¬ (p → q)` and `¬ ∀ x, p x` are left untouched on v4.35.0.
    Ok(Step::Continue(None))
}

fn int_lit_one<C: SimpHost>(chk: &mut Checker<'_, C>) -> ExprId {
    // `mkIntLit 1`: `@OfNat.ofNat Int 1 (instOfNat 1)`.
    let r = chk.st.mk_nat_small(1);
    let f = mk_const(chk, "OfNat.ofNat", &[LevelId::ZERO]);
    let int = mk_const(chk, "Int", &[]);
    let i = mk_const(chk, "instOfNat", &[]);
    let inst = chk.st.mk_app(i, r);
    chk.st.mk_apps(f, &[int, r, inst])
}

fn int_add<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let z = LevelId::ZERO;
    let f = mk_const(chk, "HAdd.hAdd", &[z, z, z]);
    let int = mk_const(chk, "Int", &[]);
    let h = mk_const(chk, "instHAdd", &[z]);
    let add = mk_const(chk, "Int.instAdd", &[]);
    let inst = chk.st.mk_apps(h, &[int, add]);
    chk.st.mk_apps(f, &[int, int, int, inst, a, b])
}

fn int_le<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, "LE.le", &[LevelId::ZERO]);
    let int = mk_const(chk, "Int", &[]);
    let i = mk_const(chk, "Int.instLEInt", &[]);
    chk.st.mk_apps(f, &[int, i, a, b])
}

fn nat_add<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let z = LevelId::ZERO;
    let f = mk_const(chk, "HAdd.hAdd", &[z, z, z]);
    let nat = mk_const(chk, "Nat", &[]);
    let h = mk_const(chk, "instHAdd", &[z]);
    let add = mk_const(chk, "instAddNat", &[]);
    let inst = chk.st.mk_apps(h, &[nat, add]);
    chk.st.mk_apps(f, &[nat, nat, nat, inst, a, b])
}

fn nat_le<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = mk_const(chk, "LE.le", &[LevelId::ZERO]);
    let nat = mk_const(chk, "Nat", &[]);
    let i = mk_const(chk, "instLENat", &[]);
    chk.st.mk_apps(f, &[nat, i, a, b])
}

/// `Grind.simpEq`
fn grind_simp_eq<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((f, a)) = crate::simp_arith::match_app_head(chk, e, "Eq", 3) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, lhs, rhs) = (a[0], a[1], a[2]);
    if is_const(chk, alpha, "Bool") {
        let Some(rn) = head_const(chk, rhs) else {
            return Ok(Step::Continue(None));
        };
        let (t, fl) = (name(chk, "Bool.true"), name(chk, "Bool.false"));
        if rn == t || rn == fl {
            return Ok(Step::Continue(None));
        }
        let Some(ln) = head_const(chk, lhs) else {
            return Ok(Step::Continue(None));
        };
        if ln == t || ln == fl {
            let expr = chk.st.mk_apps(f, &[alpha, rhs, lhs]);
            let h = mk_bin(chk, "Lean.Grind.flip_bool_eq", lhs, rhs);
            return Ok(visit(expr, h));
        }
        let target = |chk: &mut Checker<'_, C>, n: NameId| {
            [
                "Bool.and",
                "Bool.or",
                "Bool.not",
                "BEq.beq",
                "Decidable.decide",
            ]
            .iter()
            .any(|c| name(chk, c) == n)
        };
        if target(chk, ln) || target(chk, rn) {
            let tr = mk_const(chk, "Bool.true", &[]);
            let a1 = chk.st.mk_apps(f, &[alpha, lhs, tr]);
            let a2 = chk.st.mk_apps(f, &[alpha, rhs, tr]);
            // `mkEq a₁ a₂`: at the level of `a₁`'s type.
            let ty = crate::infer::infer_type(chk, a1)?;
            let u = get_level(chk, ty)?;
            let eq = mk_const(chk, "Eq", &[u]);
            let expr = chk.st.mk_apps(eq, &[ty, a1, a2]);
            let h = mk_bin(chk, "Lean.Grind.bool_eq_to_prop", lhs, rhs);
            return Ok(visit(expr, h));
        }
        return Ok(Step::Continue(None));
    }
    // `lhs == rhs` (`Expr.eqv`)
    if eqv_key(chk, lhs) == eqv_key(chk, rhs) {
        let ExprView::Const(_, ls) = chk.st.expr_view(f) else {
            return Ok(Step::Continue(None));
        };
        let us = chk.st.levels(ls).to_vec();
        let k = mk_const(chk, "eq_self", &us);
        let h = chk.st.mk_apps(k, &[alpha, lhs]);
        let t = mk_const(chk, "True", &[]);
        return Ok(Step::Done(Res {
            expr: t,
            proof: Some(h),
            cache: true,
        }));
    }
    if is_bare_const(chk, rhs, "True") {
        let k = mk_const(chk, "Lean.Grind.eq_true_eq", &[]);
        let h = chk.st.mk_app(k, lhs);
        return Ok(Step::Done(Res {
            expr: lhs,
            proof: Some(h),
            cache: true,
        }));
    }
    if is_bare_const(chk, rhs, "False") {
        let expr = mk_not(chk, lhs);
        let k = mk_const(chk, "Lean.Grind.eq_false_eq", &[]);
        let h = chk.st.mk_app(k, lhs);
        return Ok(visit(expr, h));
    }
    Ok(Step::Continue(None))
}

/// `Grind.simpOr`
fn grind_simp_or<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Or", 2) else {
        return Ok(Step::Continue(None));
    };
    let (p, q) = (a[0], a[1]);
    if is_const(chk, p, "True") {
        let k = mk_const(chk, "true_or", &[]);
        let h = chk.st.mk_app(k, q);
        return Ok(visit(p, h));
    }
    if is_const(chk, p, "False") {
        let k = mk_const(chk, "false_or", &[]);
        let h = chk.st.mk_app(k, q);
        return Ok(visit(q, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, p, "Or", 2) {
        let (p1, p2) = (b[0], b[1]);
        let inner = mk_bin(chk, "Or", p2, q);
        let expr = mk_bin(chk, "Or", p1, inner);
        let k = mk_const(chk, "Lean.Grind.or_assoc", &[]);
        let h = chk.st.mk_apps(k, &[p1, p2, q]);
        return Ok(visit(expr, h));
    }
    if let Some(b) = crate::simp_arith::match_app_meta(chk, q, "Or", 2) {
        let (q1, r) = (b[0], b[1]);
        let is_forall =
            |chk: &Checker<'_, C>, x: ExprId| matches!(chk.st.expr_view(x), ExprView::Pi(..));
        if is_forall(chk, p) {
            return Ok(Step::Continue(None));
        }
        if is_forall(chk, q1) {
            let inner = mk_bin(chk, "Or", p, r);
            let expr = mk_bin(chk, "Or", q1, inner);
            let k = mk_const(chk, "Lean.Grind.or_swap12", &[]);
            let h = chk.st.mk_apps(k, &[p, q1, r]);
            return Ok(visit(expr, h));
        }
        if is_forall(chk, r) {
            let inner = mk_bin(chk, "Or", q1, p);
            let expr = mk_bin(chk, "Or", r, inner);
            let k = mk_const(chk, "Lean.Grind.or_swap13", &[]);
            let h = chk.st.mk_apps(k, &[p, q1, r]);
            return Ok(visit(expr, h));
        }
        return Ok(Step::Continue(None));
    }
    if is_const(chk, q, "True") {
        let k = mk_const(chk, "or_true", &[]);
        let h = chk.st.mk_app(k, p);
        return Ok(visit(q, h));
    }
    if is_const(chk, q, "False") {
        let k = mk_const(chk, "or_false", &[]);
        let h = chk.st.mk_app(k, p);
        return Ok(visit(p, h));
    }
    Ok(Step::Continue(None))
}

/// `Grind.simpDIte`: a `dite` whose branches ignore their hypothesis is an `ite`.
fn grind_simp_dite<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((f, a)) = crate::simp_arith::match_app_head(chk, e, "dite", 5) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, c, inst, x, y) = (a[0], a[1], a[2], a[3], a[4]);
    let ExprView::Lam(_, _, xb, _) = chk.st.expr_view(x) else {
        return Ok(Step::Continue(None));
    };
    if chk.st.expr(xb).loose_bvar_range() > 0 {
        return Ok(Step::Continue(None));
    }
    let ExprView::Lam(_, _, yb, _) = chk.st.expr_view(y) else {
        return Ok(Step::Continue(None));
    };
    if chk.st.expr(yb).loose_bvar_range() > 0 {
        return Ok(Step::Continue(None));
    }
    let ExprView::Const(_, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    let us = chk.st.levels(ls).to_vec();
    let ite = mk_const(chk, "ite", &us);
    let expr = chk.st.mk_apps(ite, &[alpha, c, inst, xb, yb]);
    let k = mk_const(chk, "dite_eq_ite", &us);
    let h = chk.st.mk_apps(k, &[c, alpha, xb, yb, inst]);
    Ok(visit(expr, h))
}

/// `Grind.reduceCtorEqCheap`: two different constructors (`isConstructorApp?`, no `whnf`) are
/// `False` ([`ctor_eq_false`]); anything else continues.
fn grind_reduce_ctor_eq_cheap<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Eq", 3) else {
        return Ok(Step::Continue(None));
    };
    let Some(c1) = constructor_app(chk, a[1])? else {
        return Ok(Step::Continue(None));
    };
    let Some(c2) = constructor_app(chk, a[2])? else {
        return Ok(Step::Continue(None));
    };
    if c1 == c2 {
        return Ok(Step::Continue(None));
    }
    ctor_eq_false(chk, e)
}

// ---------------------------------------------------------------------------------------------
// BuiltinSimprocs/Int.lean (`Int.fromExpr?` is `getIntValue?`; `toExpr` of an `Int` is
// `OfNat.ofNat` of its absolute value, under `Neg.neg` when negative).

/// `let_expr OfNat.ofNat _ _ _ ← e | return .continue; return .done e`
fn is_value<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> Step {
    if crate::simp_arith::match_app_meta(chk, e, "OfNat.ofNat", 3).is_some() {
        done(e)
    } else {
        Step::Continue(None)
    }
}

/// `Int.reduceNeg` (Lean v4.35.0 `BuiltinSimprocs/Int.lean:60`): `arg.isAppOfArity ``OfNat.ofNat 3`
/// on raw `arg` (no `cleanupAnnotations`, no `-0 → 0` special case; preserves `tests/elab/6467.lean`).
fn int_reduce_neg<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Neg.neg", 3) else {
        return Ok(Step::Continue(None));
    };
    let arg = a[2];
    if is_app_of_arity(chk, arg, "OfNat.ofNat", 3) {
        return Ok(done(e));
    }
    let Some(v) = int_from_expr(chk, arg)? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(int_to_expr(chk, &-v)))
}

/// `Int.reduceBin declName 6 op`
fn int_reduce_bin<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(BigInt, BigInt) -> BigInt,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, 6) else {
        return Ok(Step::Continue(None));
    };
    let Some(a) = int_from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some(b) = int_from_expr(chk, y)? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(int_to_expr(chk, &op(a, b))))
}

/// `Int.reducePow`: past `exponentiation.threshold` declined (Meta may warn).
fn int_reduce_pow<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "HPow.hPow", 6) else {
        return Ok(Step::Continue(None));
    };
    let Some(v1) = int_from_expr(chk, a[4])? else {
        return Ok(Step::Continue(None));
    };
    let Some(v2) = from_expr(chk, a[5])? else {
        return Ok(Step::Continue(None));
    };
    let threshold = C::exponent_threshold(chk);
    let Some(m) = checked_u32_exponent(&v2, threshold) else {
        return decline("simp: Int.reducePow past exponentiation.threshold");
    };
    let mag = v1.magnitude();
    if *mag > BigUint::from(1u32)
        && m != 0
        && (mag.bits() as usize).div_ceil(8) > MAX_POW_BYTES / (m as usize)
    {
        return Ok(Step::Continue(None));
    }
    Ok(done(int_to_expr(chk, &v1.pow(m))))
}

// ---------------------------------------------------------------------------------------------
// `grind`'s arithmetic instance normalizers (Grind/Arith/Simproc.lean, Copyright (c) 2025
// Amazon.com, Inc. or its affiliates, Apache 2.0) and its `∀`/`∃` simprocs (Grind/ForallProp.lean,
// Copyright (c) 2024 Amazon.com, Inc. or its affiliates, Apache 2.0).

/// The standard instances `normInst` puts back (`Nat.mkInstHAdd` …, Lean/Expr.lean). `Mod`'s is
/// `Nat.mkInstMod`/`Int.mkInstMod`, a `Mod` instance at an `HMod` argument, as Lean has it.
#[derive(Clone, Copy)]
enum NormInst {
    NatHAdd,
    NatHMul,
    NatHSub,
    NatHDiv,
    NatMod,
    NatHPow,
    IntNeg,
    IntHAdd,
    IntHMul,
    IntHSub,
    IntHDiv,
    IntMod,
    IntHPow,
    IntNatCast,
}

fn norm_inst_expr<C: SimpHost>(chk: &mut Checker<'_, C>, which: NormInst) -> ExprId {
    let z = LevelId::ZERO;
    let h = |chk: &mut Checker<'_, C>, cls: &'static str, ty: &'static str, base: &'static str| {
        let k = mk_const(chk, cls, &[z]);
        let t = mk_const(chk, ty, &[]);
        let b = mk_const(chk, base, &[]);
        chk.st.mk_apps(k, &[t, b])
    };
    let hpow = |chk: &mut Checker<'_, C>, ty: &'static str, natpow: &'static str| {
        let t = mk_const(chk, ty, &[]);
        let nat = mk_const(chk, "Nat", &[]);
        let np = mk_const(chk, natpow, &[]);
        let pn = mk_const(chk, "instPowNat", &[z]);
        let pow = chk.st.mk_apps(pn, &[t, np]);
        let k = mk_const(chk, "instHPow", &[z, z]);
        chk.st.mk_apps(k, &[t, nat, pow])
    };
    match which {
        NormInst::NatHAdd => h(chk, "instHAdd", "Nat", "instAddNat"),
        NormInst::NatHMul => h(chk, "instHMul", "Nat", "instMulNat"),
        NormInst::NatHSub => h(chk, "instHSub", "Nat", "instSubNat"),
        NormInst::NatHDiv => h(chk, "instHDiv", "Nat", "Nat.instDiv"),
        NormInst::NatMod => mk_const(chk, "Nat.instMod", &[]),
        NormInst::NatHPow => hpow(chk, "Nat", "instNatPowNat"),
        NormInst::IntNeg => mk_const(chk, "Int.instNegInt", &[]),
        NormInst::IntHAdd => h(chk, "instHAdd", "Int", "Int.instAdd"),
        NormInst::IntHMul => h(chk, "instHMul", "Int", "Int.instMul"),
        NormInst::IntHSub => h(chk, "instHSub", "Int", "Int.instSub"),
        NormInst::IntHDiv => h(chk, "instHDiv", "Int", "Int.instDiv"),
        NormInst::IntMod => mk_const(chk, "Int.instMod", &[]),
        NormInst::IntHPow => hpow(chk, "Int", "Int.instNatPow"),
        NormInst::IntNatCast => mk_const(chk, "instNatCastInt", &[]),
    }
}

/// `normInst instPos inst e`: an instance argument `isDefEq` to the standard one
/// (`withReducibleAndInstances`) and not it is replaced by it.
fn norm_inst<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    pos: usize,
    which: NormInst,
) -> R<Step> {
    let (f, mut args) = spine(chk, e);
    if pos >= args.len() {
        return Ok(Step::Continue(None));
    }
    let inst = norm_inst_expr(chk, which);
    let cur = args[pos];
    if eqv_key(chk, inst) == eqv_key(chk, cur) {
        return Ok(Step::Continue(None));
    }
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    if !C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, inst, cur))? {
        return Ok(Step::Continue(None));
    }
    args[pos] = inst;
    Ok(Step::Visit(Res::of(chk.st.mk_apps(f, &args))))
}

/// `normNatOfNatInst` / `normIntOfNatInst`: a numeral in the standard form is done, another
/// one's value made standard (`mkNatLit` / `mkIntLit`).
fn norm_of_nat_inst<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, int: bool) -> R<Step> {
    // `let_expr OfNat.ofNat α n inst := e` (pure: annotations cleaned, nothing instantiated).
    let Some(a) = crate::simp_arith::match_app_pure(chk, e, "OfNat.ofNat", 3) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, n, inst) = (a[0], a[1], a[2]);
    // `isNormNatNum`/`isNormIntNum`
    let (ty, inst_name) = if int {
        ("Int", "instOfNat")
    } else {
        ("Nat", "instOfNatNat")
    };
    let tyn = name(chk, ty);
    let norm = matches!(chk.st.expr_view(alpha), ExprView::Const(c, _) if c == tyn)
        && matches!(
            chk.st.expr_view(n),
            ExprView::NatSmall(_) | ExprView::NatBig(_)
        )
        && is_app_of_arity(chk, inst, inst_name, 1)
        && matches!(chk.st.expr_view(inst), ExprView::App(_, x) if x == n);
    if norm {
        return Ok(done(e));
    }
    if int {
        let Some(v) = int_from_expr(chk, e)? else {
            return Ok(Step::Continue(None));
        };
        return Ok(done(int_lit(chk, &v)));
    }
    let Some(v) = from_expr(chk, e)? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(nat_lit(chk, &v)))
}

/// `mkIntLit n`: as `toExpr`, `Neg.neg` of `OfNat.ofNat` of the absolute value when negative.
fn int_lit<C: SimpHost>(chk: &mut Checker<'_, C>, v: &BigInt) -> ExprId {
    int_to_expr(chk, v)
}

/// `isForallOrNot? e`: a `∀` (its binder name, domain and body), or `Not p` (`a`, `p`, `False`).
fn is_forall_or_not<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> Option<(NameId, ExprId, ExprId)> {
    if let ExprView::Pi(n, d, b, _) = chk.st.expr_view(e) {
        return Some((n, d, b));
    }
    if is_app_of_arity(chk, e, "Not", 1) {
        let ExprView::App(_, p) = chk.st.expr_view(e) else {
            return None;
        };
        let a = name(chk, "a");
        let f = mk_const(chk, "False", &[]);
        return Some((a, p, f));
    }
    None
}

/// `withLocalDeclD n α fun a => getLevel (β.instantiate1 a)`: a new local (it takes a name).
fn level_under<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    alpha: ExprId,
    beta: ExprId,
) -> R<LevelId> {
    let open = chk.ctx.mctx().open_locals.len();
    let insts = C::local_instances(chk).len();
    let r = (|| {
        let x = super::fresh_local(chk, n, alpha, slean_term::BinderInfo::Default, None);
        let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
        chk.ctx.mctx_mut().open_locals.push(c);
        crate::synth::with_new_local_instances(chk, &[x], 0)?;
        let b = chk.instantiate_body(beta, x);
        get_level(chk, b)
    })();
    C::local_instances(chk).truncate(insts);
    chk.ctx.mctx_mut().open_locals.truncate(open);
    r
}

/// `Grind.simpForall` (Lean v4.34.1 `ForallProp.lean`: `forall_imp_eq_or`, `imp_true_eq`
/// guarded by `isProp d`, and `forall_and`; no `forallImpAnd?`).
fn grind_simp_forall<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    _ctx: super::CallCtx,
) -> R<Step> {
    let ExprView::Pi(var, d, b, info) = chk.st.expr_view(e) else {
        return Ok(Step::Continue(None));
    };
    let done_with = |expr: ExprId, proof: ExprId| {
        Step::Done(Res {
            expr,
            proof: Some(proof),
            cache: true,
        })
    };
    if chk.st.expr(b).loose_bvar_range() == 0 {
        if is_const(chk, d, "True") {
            if crate::infer::is_prop(chk, b)? {
                let k = mk_const(chk, "Lean.Grind.true_imp_eq", &[]);
                let h = chk.st.mk_app(k, b);
                return Ok(done_with(b, h));
            }
        } else if is_const(chk, d, "False") {
            if crate::infer::is_prop(chk, b)? {
                let k = mk_const(chk, "Lean.Grind.false_imp_eq", &[]);
                let h = chk.st.mk_app(k, b);
                let t = mk_const(chk, "True", &[]);
                return Ok(done_with(t, h));
            }
        } else if let ExprView::Pi(a_name, alpha, p_raw, info2) = chk.st.expr_view(d) {
            if chk.st.expr(p_raw).loose_bvar_range() > 0 && crate::infer::is_prop(chk, d)? {
                let p = chk.st.mk_lam(a_name, alpha, p_raw, info2);
                let q = b;
                let u = get_level(chk, alpha)?;
                let np = mk_not(chk, p_raw);
                let not_p = chk.st.mk_lam(a_name, alpha, np, info2);
                let ex_k = mk_const(chk, "Exists", &[u]);
                let ex = chk.st.mk_apps(ex_k, &[alpha, not_p]);
                let expr = mk_bin(chk, "Or", ex, q);
                let thm_k = mk_const(chk, "Lean.Grind.forall_imp_eq_or", &[u]);
                let h = chk.st.mk_apps(thm_k, &[alpha, p, q]);
                return Ok(visit(expr, h));
            }
        } else if is_const(chk, b, "True") {
            if crate::infer::is_prop(chk, d)? {
                let k = mk_const(chk, "Lean.Grind.imp_true_eq", &[]);
                let h = chk.st.mk_app(k, d);
                let t = mk_const(chk, "True", &[]);
                return Ok(done_with(t, h));
            }
        } else if is_const(chk, b, "False") {
            if crate::infer::is_prop(chk, d)? {
                let expr = mk_not(chk, d);
                let k = mk_const(chk, "Lean.Grind.imp_false_eq", &[]);
                let h = chk.st.mk_app(k, d);
                return Ok(visit(expr, h));
            }
        } else if crate::infer::is_prop(chk, d)? && crate::defeq::is_def_eq(chk, d, b)? {
            let k = mk_const(chk, "Lean.Grind.imp_self_eq", &[]);
            let h = chk.st.mk_app(k, d);
            let t = mk_const(chk, "True", &[]);
            return Ok(done_with(t, h));
        }
    } else if is_const(chk, d, "True") {
        let intro = mk_const(chk, "True.intro", &[]);
        let p_true = chk.instantiate_body(b, intro);
        if crate::infer::is_prop(chk, p_true)? {
            let p = chk.st.mk_lam(var, d, b, info);
            let k = mk_const(chk, "Lean.Grind.forall_true", &[]);
            let h = chk.st.mk_app(k, p);
            return Ok(done_with(p_true, h));
        }
    } else if is_const(chk, d, "False") {
        let p = chk.st.mk_lam(var, d, b, info);
        let pt = crate::infer::infer_type(chk, p)?;
        let prop = chk.st.mk_sort(LevelId::ZERO);
        let want = chk.st.mk_pi(var, d, prop, info);
        if crate::defeq::is_def_eq(chk, pt, want)? {
            let k = mk_const(chk, "forall_false", &[]);
            let h = chk.st.mk_app(k, p);
            let t = mk_const(chk, "True", &[]);
            return Ok(done_with(t, h));
        }
    }
    // `forall_or_forall` / `forall_forall_or` / `forall_and` (v4.35.0 `ForallProp.lean:224-256`)
    let (bf, bargs) = spine(chk, b);
    if bargs.len() == 2 {
        let ExprView::Const(bn, _) = chk.st.expr_view(bf) else {
            return Ok(Step::Continue(None));
        };
        if bn == name(chk, "Or") {
            let (left, right) = (bargs[0], bargs[1]);
            let alpha = d;
            let found = match is_forall_or_not(chk, left) {
                Some(x) => Some((x, right, true)),
                None => is_forall_or_not(chk, right).map(|x| (x, left, false)),
            };
            if let Some(((bname, beta_raw, q_raw), p_raw, forall_left)) = found {
                let p = chk.st.mk_lam(var, alpha, p_raw, info);
                let inner = chk
                    .st
                    .mk_lam(bname, beta_raw, q_raw, slean_term::BinderInfo::Default);
                let q = chk.st.mk_lam(var, alpha, inner, info);
                let beta = chk.st.mk_lam(var, alpha, beta_raw, info);
                let u = get_level(chk, alpha)?;
                let v = level_under(chk, var, alpha, beta_raw)?;
                let p_lift = slean_kernel::lift_loose_bvars(&mut chk.st, p_raw, 0, 1);
                let or = if forall_left {
                    mk_bin(chk, "Or", q_raw, p_lift)
                } else {
                    mk_bin(chk, "Or", p_lift, q_raw)
                };
                let pi2 = chk
                    .st
                    .mk_pi(bname, beta_raw, or, slean_term::BinderInfo::Default);
                let expr = chk.st.mk_pi(var, alpha, pi2, info);
                let thm = if forall_left {
                    "Lean.Grind.forall_forall_or"
                } else {
                    "Lean.Grind.forall_or_forall"
                };
                let k = mk_const(chk, thm, &[u, v]);
                let h = chk.st.mk_apps(k, &[alpha, beta, p, q]);
                return Ok(visit(expr, h));
            }
        } else if bn == name(chk, "And") {
            let (p_raw, q_raw) = (bargs[0], bargs[1]);
            let p = chk.st.mk_lam(var, d, p_raw, info);
            let q = chk.st.mk_lam(var, d, q_raw, info);
            let fa_p = chk.st.mk_pi(var, d, p_raw, info);
            let fa_q = chk.st.mk_pi(var, d, q_raw, info);
            let expr = mk_bin(chk, "And", fa_p, fa_q);
            let u = get_level(chk, d)?;
            let k = mk_const(chk, "Lean.Grind.forall_and", &[u]);
            let h = chk.st.mk_apps(k, &[d, p, q]);
            return Ok(visit(expr, h));
        }
    }
    Ok(Step::Continue(None))
}

/// `Grind.simpExists`
fn grind_simp_exists<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((ex, a)) = crate::simp_arith::match_app_head_pure(chk, e, "Exists", 2) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, fun) = (a[0], a[1]);
    let ExprView::Lam(x, _, b, _) = chk.st.expr_view(fun) else {
        return Ok(Step::Continue(None));
    };
    let ExprView::Const(_, ls) = chk.st.expr_view(ex) else {
        return Ok(Step::Continue(None));
    };
    let us = chk.st.levels(ls).to_vec();
    let dflt = slean_term::BinderInfo::Default;
    let (bf, bargs) = spine(chk, b);
    if bargs.len() == 2 {
        let ExprView::Const(bn, _) = chk.st.expr_view(bf) else {
            return Ok(Step::Continue(None));
        };
        let (p_raw, q_raw) = (bargs[0], bargs[1]);
        if bn == name(chk, "Or") {
            let p = chk.st.mk_lam(x, alpha, p_raw, dflt);
            let q = chk.st.mk_lam(x, alpha, q_raw, dflt);
            let l = chk.st.mk_apps(ex, &[alpha, p]);
            let r = chk.st.mk_apps(ex, &[alpha, q]);
            let expr = mk_bin(chk, "Or", l, r);
            let k = mk_const(chk, "Lean.Grind.exists_or", &us);
            let h = chk.st.mk_apps(k, &[alpha, p, q]);
            return Ok(visit(expr, h));
        } else if bn == name(chk, "And") {
            if chk.st.expr(p_raw).loose_bvar_range() == 0 {
                let p = chk.st.mk_lam(x, alpha, q_raw, dflt);
                let r = chk.st.mk_apps(ex, &[alpha, p]);
                let expr = mk_bin(chk, "And", p_raw, r);
                let k = mk_const(chk, "Lean.Grind.exists_and_left", &us);
                let h = chk.st.mk_apps(k, &[alpha, p, p_raw]);
                return Ok(visit(expr, h));
            } else if chk.st.expr(q_raw).loose_bvar_range() == 0 {
                let p = chk.st.mk_lam(x, alpha, p_raw, dflt);
                let l = chk.st.mk_apps(ex, &[alpha, p]);
                let expr = mk_bin(chk, "And", l, q_raw);
                let k = mk_const(chk, "Lean.Grind.exists_and_right", &us);
                let h = chk.st.mk_apps(k, &[alpha, p, q_raw]);
                return Ok(visit(expr, h));
            }
        }
    }
    if chk.st.expr(b).loose_bvar_range() == 0 {
        if crate::infer::is_prop(chk, alpha)? {
            let expr = mk_bin(chk, "And", alpha, b);
            let h = mk_bin(chk, "Lean.Grind.exists_prop", alpha, b);
            return Ok(visit(expr, h));
        }
        let ne = mk_const(chk, "Nonempty", &us);
        let nonempty = chk.st.mk_app(ne, alpha);
        if let Some(inst) = C::simp_synth_instance(chk, nonempty)? {
            let k = mk_const(chk, "Lean.Grind.exists_const", &us);
            let h = chk.st.mk_apps(k, &[alpha, inst, b]);
            return Ok(visit(b, h));
        }
    }
    Ok(Step::Continue(None))
}

// ---------------------------------------------------------------------------------------------
// More literal simprocs: `Nat.reduceDvd`, BuiltinSimprocs/Int.lean's `reduceDvd`,
// `reduceNegSucc`, `reduceOfNat`, `reduceNatCast(')`, `reduceAbs`, `reduceToNat`, and
// BuiltinSimprocs/List.lean's `reduceReplicate`.

/// `Nat.reduceDvd` / `Int.reduceDvd`: two literals at the standard instance (`matchesInstance`)
/// decide by the remainder (`eagerReflBoolTrue` proofs).
fn reduce_dvd<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, int: bool) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Dvd.dvd", 4) else {
        return Ok(Step::Continue(None));
    };
    let (i, x, y) = (a[1], a[2], a[3]);
    let inst = mk_const(chk, if int { "Int.instDvd" } else { "Nat.instDvd" }, &[]);
    if !crate::offset::matches_instance(chk, i, inst)? {
        return Ok(Step::Continue(None));
    }
    let divides = if int {
        let Some(va) = int_from_expr(chk, x)? else {
            return Ok(Step::Continue(None));
        };
        let Some(vb) = int_from_expr(chk, y)? else {
            return Ok(Step::Continue(None));
        };
        int_ediv_emod(vb, va).1.sign() == num_bigint::Sign::NoSign
    } else {
        let Some(va) = from_expr(chk, x)? else {
            return Ok(Step::Continue(None));
        };
        let Some(vb) = from_expr(chk, y)? else {
            return Ok(Step::Continue(None));
        };
        let r = if va == BigUint::ZERO { vb } else { &vb % &va };
        r == BigUint::ZERO
    };
    let (c, thm) = match (int, divides) {
        (false, true) => ("True", "Nat.dvd_eq_true_of_mod_eq_zero"),
        (false, false) => ("False", "Nat.dvd_eq_false_of_mod_ne_zero"),
        (true, true) => ("True", "Int.dvd_eq_true_of_mod_eq_zero"),
        (true, false) => ("False", "Int.dvd_eq_false_of_mod_ne_zero"),
    };
    let k = mk_const(chk, thm, &[]);
    let refl = crate::simp_arith::eager_refl_bool_true(chk);
    let proof = chk.st.mk_apps(k, &[x, y, refl]);
    let expr = mk_const(chk, c, &[]);
    Ok(Step::Done(Res {
        expr,
        proof: Some(proof),
        cache: true,
    }))
}

/// `Int.reduceNegSucc` / `Int.reduceOfNat`: a constructor of a literal is its value.
fn int_of_ctor<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, ctor: &'static str) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, ctor, 1) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = from_expr(chk, a[0])? else {
        return Ok(Step::Continue(None));
    };
    let v = BigInt::from(n);
    let v = if ctor == "Int.negSucc" {
        -(v + BigInt::from(1u32))
    } else {
        v
    };
    Ok(done(int_to_expr(chk, &v)))
}

/// `Int.reduceNatCast` / `reduceNatCast'` (`reduceNatCastCore`): the cast of a literal at
/// `instNatCastInt` is its value.
fn int_nat_cast<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, head: &'static str) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, head, 3) else {
        return Ok(Step::Continue(None));
    };
    let (inst, x) = (a[1], a[2]);
    let Some(n) = from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    if !is_const(chk, inst, "instNatCastInt") {
        return Ok(Step::Continue(None));
    }
    Ok(done(int_to_expr(chk, &BigInt::from(n))))
}

/// `reduceNatCore declName op`: `Int.natAbs`/`Int.toNat` of a literal, a `Nat` literal.
fn int_to_nat_op<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(&BigInt) -> BigUint,
) -> R<Step> {
    if !is_app_of_arity(chk, e, head, 1) {
        return Ok(Step::Continue(None));
    }
    let ExprView::App(_, x) = chk.st.expr_view(e) else {
        return Ok(Step::Continue(None));
    };
    let Some(v) = int_from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(nat_lit(chk, &op(&v))))
}

/// `List.reduceReplicate`: `replicate n x` of a literal `n` is the list literal
/// (`mkListLit`, at `getDecLevel α`).
fn list_reduce_replicate<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "List.replicate", 3) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, n, x) = (a[0], a[1], a[2]);
    let Some(n) = from_expr(chk, n)? else {
        return Ok(Step::Continue(None));
    };
    let Some(count) = u64::try_from(&n).ok().filter(|&k| k <= 1 << 16) else {
        return decline("simp: List.reduceReplicate of a long list");
    };
    // `getDecLevel α`: the level of `α`'s sort, normalized, minus one.
    let l = get_level(chk, alpha)?;
    let l = crate::level::normalize(chk, l);
    let LevelView::Succ(u) = chk.st.level_view(l) else {
        return decline("simp: getDecLevel of a level without a successor");
    };
    let nil_c = mk_const(chk, "List.nil", &[u]);
    let mut list = chk.st.mk_app(nil_c, alpha);
    let cons_c = mk_const(chk, "List.cons", &[u]);
    let cons = chk.st.mk_app(cons_c, alpha);
    for _ in 0..count {
        list = chk.st.mk_apps(cons, &[x, list]);
    }
    Ok(done(list))
}

// ---------------------------------------------------------------------------------------------
// `grind`'s numeral casts (Grind/Arith/Simproc.lean): `normNatCastNum`, `normIntCastNum`.

/// `Sym.synthInstanceMeta? type` (Lean/Meta/Sym/SynthInstance.lean) for a class outside its
/// builtin table (`Grind.Semiring`, `Grind.Ring`, `Neg` of a type other than `Int`): the native
/// resolution, `none` on a failure or a stuck search.
fn synth_instance_meta<C: SimpHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<ExprId>> {
    C::simp_synth_instance(chk, ty)
}

/// `mkNumeral type n` (Lean/Meta/AppBuilder.lean): `OfNat.ofNat` at `getDecLevel type` with the
/// synthesized `OfNat` instance. Its errors (no predecessor level, no instance) decline.
fn mk_numeral<C: SimpHost>(chk: &mut Checker<'_, C>, ty: ExprId, n: &BigUint) -> R<ExprId> {
    let l = get_level(chk, ty)?;
    let l = crate::level::normalize(chk, l);
    let LevelView::Succ(u) = chk.st.level_view(l) else {
        return decline("simp: mkNumeral's getDecLevel");
    };
    let lit = chk.st.mk_nat_lit(n);
    let ofnat = mk_const(chk, "OfNat", &[u]);
    let cls = chk.st.mk_apps(ofnat, &[ty, lit]);
    let Some(inst) = C::simp_synth_instance(chk, cls)? else {
        return decline("simp: mkNumeral without an OfNat instance");
    };
    let k = mk_const(chk, "OfNat.ofNat", &[u]);
    Ok(chk.st.mk_apps(k, &[ty, lit, inst]))
}

/// `normNatCastNum` / `normIntCastNum`: the cast of a literal into a (`Grind.`)semiring (ring) is
/// its numeral there (`Grind.Semiring.natCast_eq_ofNat`; `Grind.Ring.intCast_eq_ofNat_of_nonneg`
/// / `_of_nonpos` with `Neg.neg` of the absolute value, `eagerReflBoolTrue`).
fn norm_cast_num<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, int: bool) -> R<Step> {
    let head = if int {
        "IntCast.intCast"
    } else {
        "NatCast.natCast"
    };
    let Some((f, a)) = crate::simp_arith::match_app_head_pure(chk, e, head, 3) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, x) = (a[0], a[2]);
    let ExprView::Const(_, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    let us = chk.st.levels(ls).to_vec();
    if !int {
        let Some(k) = from_expr(chk, x)? else {
            return Ok(Step::Continue(None));
        };
        let sr = mk_const(chk, "Lean.Grind.Semiring", &us);
        let semiring = chk.st.mk_app(sr, alpha);
        let Some(inst) = synth_instance_meta(chk, semiring)? else {
            return Ok(Step::Continue(None));
        };
        let n = mk_numeral(chk, alpha, &k)?;
        let thm = mk_const(chk, "Lean.Grind.Semiring.natCast_eq_ofNat", &us);
        let h = chk.st.mk_apps(thm, &[alpha, inst, x]);
        return Ok(Step::Done(Res {
            expr: n,
            proof: Some(h),
            cache: true,
        }));
    }
    let Some(k) = int_from_expr(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let rg = mk_const(chk, "Lean.Grind.Ring", &us);
    let ring = chk.st.mk_app(rg, alpha);
    let Some(ring_inst) = synth_instance_meta(chk, ring)? else {
        return Ok(Step::Continue(None));
    };
    let n = mk_numeral(chk, alpha, k.magnitude())?;
    let refl = crate::simp_arith::eager_refl_bool_true(chk);
    if k.sign() == num_bigint::Sign::Minus {
        let ng = mk_const(chk, "Neg", &us);
        let neg_cls = chk.st.mk_app(ng, alpha);
        let Some(neg_inst) = synth_instance_meta(chk, neg_cls)? else {
            return Ok(Step::Continue(None));
        };
        let nn = mk_const(chk, "Neg.neg", &us);
        let n = chk.st.mk_apps(nn, &[alpha, neg_inst, n]);
        let thm = mk_const(chk, "Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos", &us);
        let h = chk.st.mk_apps(thm, &[alpha, ring_inst, x, refl]);
        return Ok(Step::Done(Res {
            expr: n,
            proof: Some(h),
            cache: true,
        }));
    }
    let thm = mk_const(chk, "Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg", &us);
    let h = chk.st.mk_apps(thm, &[alpha, ring_inst, x, refl]);
    Ok(Step::Done(Res {
        expr: n,
        proof: Some(h),
        cache: true,
    }))
}

/// `getDecLevel? α`: the normalized level of `α`'s sort minus one; none at `0` or a parameter, the
/// other levels (`max`, `imax`, a metavariable) declined.
fn dec_level_q<C: SimpHost>(chk: &mut Checker<'_, C>, ty: ExprId) -> R<Option<LevelId>> {
    let l = get_level(chk, ty)?;
    let l = crate::level::normalize(chk, l);
    match chk.st.level_view(l) {
        LevelView::Succ(u) => Ok(Some(u)),
        LevelView::Zero | LevelView::Param(_) => Ok(None),
        _ => decline("simp: getDecLevel? of a max or a metavariable"),
    }
}

/// `mkSemiringThm declName α`: the theorem at `α` and its synthesized `Grind.Semiring`.
fn mk_semiring_thm<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    decl: &'static str,
    alpha: ExprId,
) -> R<Option<ExprId>> {
    let Some(u) = dec_level_q(chk, alpha)? else {
        return Ok(None);
    };
    let sr = mk_const(chk, "Lean.Grind.Semiring", &[u]);
    let semiring = chk.st.mk_app(sr, alpha);
    let Some(inst) = synth_instance_meta(chk, semiring)? else {
        return Ok(None);
    };
    let k = mk_const(chk, decl, &[u]);
    Ok(Some(chk.st.mk_apps(k, &[alpha, inst])))
}

/// `expandPow01`: `a^0 = 1` and `a^1 = a` at a `Nat` exponent in a `Grind.Semiring`
/// (`Grind.Semiring.pow_zero`/`pow_one`).
fn expand_pow01<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_pure(chk, e, "HPow.hPow", 6) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, nat, alpha2, x, k) = (a[0], a[1], a[2], a[4], a[5]);
    // `let_expr Nat ← nat`
    let Some(_) = crate::simp_arith::match_app_meta(chk, nat, "Nat", 0) else {
        return Ok(Step::Continue(None));
    };
    let Some(k) = from_expr(chk, k)? else {
        return Ok(Step::Continue(None));
    };
    let one = BigUint::from(1u32);
    if k != BigUint::ZERO && k != one {
        return Ok(Step::Continue(None));
    }
    if !crate::defeq::is_def_eq(chk, alpha, alpha2)? {
        return Ok(Step::Continue(None));
    }
    let thm = if k == BigUint::ZERO {
        "Lean.Grind.Semiring.pow_zero"
    } else {
        "Lean.Grind.Semiring.pow_one"
    };
    let Some(h) = mk_semiring_thm(chk, thm, alpha)? else {
        return Ok(Step::Continue(None));
    };
    let expr = if k == BigUint::ZERO {
        mk_numeral(chk, alpha, &one)?
    } else {
        x
    };
    let proof = chk.st.mk_app(h, x);
    Ok(Step::Done(Res {
        expr,
        proof: Some(proof),
        cache: true,
    }))
}

/// `expandDiv`: `a / b` in a `Grind.Field` (not one of `isNotFieldQuick`'s types) is
/// `a * b⁻¹` (`Grind.Field.div_eq_mul_inv`).
fn expand_div<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some((f, a)) = crate::simp_arith::match_app_head(chk, e, "HDiv.hDiv", 6) else {
        return Ok(Step::Continue(None));
    };
    let (alpha, beta, gamma, x, y) = (a[0], a[1], a[2], a[4], a[5]);
    // `isNotFieldQuick α` (its list names `Int64` twice and not `UInt64`).
    const NOT_FIELD: [&str; 10] = [
        "Nat", "Int", "BitVec", "UInt8", "UInt16", "UInt32", "Int64", "Int8", "Int16", "Int32",
    ];
    if let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(alpha)) {
        let s = chk.st.name_to_string(c);
        if NOT_FIELD.contains(&s.as_str()) {
            return Ok(Step::Continue(None));
        }
    }
    if !crate::defeq::is_def_eq(chk, alpha, beta)? || !crate::defeq::is_def_eq(chk, alpha, gamma)? {
        return Ok(Step::Continue(None));
    }
    let ExprView::Const(_, ls) = chk.st.expr_view(f) else {
        return Ok(Step::Continue(None));
    };
    let us = chk.st.levels(ls).to_vec();
    let [u, _, _] = us[..] else {
        return Ok(Step::Continue(None));
    };
    let fc = mk_const(chk, "Lean.Grind.Field", &[u]);
    let field = chk.st.mk_app(fc, alpha);
    let Some(field_inst) = synth_instance_meta(chk, field)? else {
        return Ok(Step::Continue(None));
    };
    let hm = mk_const(chk, "HMul", &us);
    let hmul = chk.st.mk_apps(hm, &[alpha, alpha, alpha]);
    let Some(mul_inst) = synth_instance_meta(chk, hmul)? else {
        return Ok(Step::Continue(None));
    };
    let iv = mk_const(chk, "Inv", &[u]);
    let inv = chk.st.mk_app(iv, alpha);
    let Some(inv_inst) = synth_instance_meta(chk, inv)? else {
        return Ok(Step::Continue(None));
    };
    let invf = mk_const(chk, "Inv.inv", &[u]);
    let yinv = chk.st.mk_apps(invf, &[alpha, inv_inst, y]);
    let mulf = mk_const(chk, "HMul.hMul", &us);
    let expr = chk
        .st
        .mk_apps(mulf, &[alpha, alpha, alpha, mul_inst, x, yinv]);
    let thm = mk_const(chk, "Lean.Grind.Field.div_eq_mul_inv", &[u]);
    let proof = chk.st.mk_apps(thm, &[alpha, field_inst, x, y]);
    Ok(Step::Visit(Res {
        expr,
        proof: Some(proof),
        cache: true,
    }))
}

/// `Fin.reduceFinMk` (BuiltinSimprocs/Fin.lean): `Fin.mk v _` at a bound `evalNat` computes,
/// non-zero, and a literal `v` is `toExpr (Fin.ofNat n v)` (`OfNat.ofNat (Fin n) (v % n)` at
/// `Fin.instOfNat n (Nat.instNeZeroSucc (n - 1))`).
fn fin_reduce_mk<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "Fin.mk", 3) else {
        return Ok(Step::Continue(None));
    };
    let Some(n) = crate::offset::eval_nat(chk, a[0])? else {
        return Ok(Step::Continue(None));
    };
    let Some(v) = from_expr(chk, a[1])? else {
        return Ok(Step::Continue(None));
    };
    if n == BigUint::ZERO {
        return Ok(Step::Continue(None));
    }
    Ok(done(fin_to_expr(chk, &n, &v)))
}

/// `toExpr (Fin.ofNat n v)` for `n ≠ 0` (Lean/ToExpr.lean): `OfNat.ofNat (Fin n) (v % n)` at
/// `Fin.instOfNat n (Nat.instNeZeroSucc (n - 1))`.
fn fin_to_expr<C: SimpHost>(chk: &mut Checker<'_, C>, n: &BigUint, v: &BigUint) -> ExprId {
    let r = chk.st.mk_nat_lit(&(v % n));
    let ne = nat_lit(chk, n);
    let fin = mk_const(chk, "Fin", &[]);
    let fin_n = chk.st.mk_app(fin, ne);
    let pred = nat_lit(chk, &(n - 1u32));
    let nz = mk_const(chk, "Nat.instNeZeroSucc", &[]);
    let nz = chk.st.mk_app(nz, pred);
    let io = mk_const(chk, "Fin.instOfNat", &[]);
    let inst = chk.st.mk_apps(io, &[ne, nz, r]);
    let of_nat = mk_const(chk, "OfNat.ofNat", &[LevelId::ZERO]);
    chk.st.mk_apps(of_nat, &[fin_n, r, inst])
}

/// `Fin.isValue`: a `Fin n` numeral (`getFinValue?`: `whnfD` of the type's bound is a non-zero
/// literal) below its bound is done as it is, another one normalized (`toExpr`).
fn fin_is_value<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "OfNat.ofNat", 3) else {
        return Ok(Step::Continue(None));
    };
    let m = a[1];
    let Some((n, v)) = fin_value(chk, e)? else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = from_expr(chk, m)? else {
        return Ok(Step::Continue(None));
    };
    if m < n {
        return Ok(done(e));
    }
    Ok(done(fin_to_expr(chk, &n, &v)))
}

/// `getFinValue? e` (Lean/Meta/LitValues.lean): a `Fin n` numeral (`getOfNatValue? e ``Fin`)
/// whose bound's `whnfD` is a non-zero literal: the bound, and the value modulo it
/// (`Fin.ofNat`).
fn fin_value<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<(BigUint, BigUint)>> {
    let Some((v, ty)) = of_nat_value(chk, e, "Fin")? else {
        return Ok(None);
    };
    let ExprView::App(_, bound) = chk.st.expr_view(ty) else {
        return Ok(None);
    };
    let bound = crate::funinfo::default_whnf(chk, bound)?;
    let Some(n) = from_expr(chk, bound)? else {
        return Ok(None);
    };
    if n == BigUint::ZERO {
        return Ok(None);
    }
    let v = v % &n;
    Ok(Some((n, v)))
}

/// [`fin_value`]'s value.
fn fin_val<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<BigUint>> {
    Ok(fin_value(chk, e)?.map(|(_, v)| v))
}

/// `Fin.reduceOp declName 2 f op` (`reduceSucc`, `reduceRev`): `head` of a `Fin n` numeral, the
/// result's bound and value by `op`, `toExpr`ed.
fn fin_reduce_op<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(&BigUint, &BigUint) -> (BigUint, BigUint),
) -> R<Step> {
    if !is_app_of_arity(chk, e, head, 2) {
        return Ok(Step::Continue(None));
    }
    let ExprView::App(_, a) = chk.st.expr_view(e) else {
        return Ok(Step::Continue(None));
    };
    let Some((n, v)) = fin_value(chk, a)? else {
        return Ok(Step::Continue(None));
    };
    let (n2, v2) = op(&n, &v);
    Ok(done(fin_to_expr(chk, &n2, &v2)))
}

/// `Fin.reduceLast`: `Fin.last m` of a literal, `m : Fin (m + 1)`.
fn fin_reduce_last<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    if !is_app_of_arity(chk, e, "Fin.last", 1) {
        return Ok(Step::Continue(None));
    }
    let ExprView::App(_, a) = chk.st.expr_view(e) else {
        return Ok(Step::Continue(None));
    };
    let Some(m) = from_expr(chk, a)? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(fin_to_expr(chk, &(&m + 1u32), &m)))
}

/// `Fin.reduceBin declName 6 op`: two `Fin n` numerals of one bound, `op`'s value (the bound, the
/// values) `toExpr`ed.
fn fin_reduce_bin<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    head: &'static str,
    op: impl Fn(&BigUint, &BigUint, &BigUint) -> BigUint,
) -> R<Step> {
    let Some((x, y)) = last_two(chk, e, head, 6) else {
        return Ok(Step::Continue(None));
    };
    let Some((n1, a)) = fin_value(chk, x)? else {
        return Ok(Step::Continue(None));
    };
    let Some((n2, b)) = fin_value(chk, y)? else {
        return Ok(Step::Continue(None));
    };
    if n1 != n2 {
        return Ok(Step::Continue(None));
    }
    let v = op(&n1, &a, &b);
    Ok(done(fin_to_expr(chk, &n1, &v)))
}

/// `Fin.reducePow`: `HPow.hPow` of a `Fin n` numeral and a natural literal, `Fin.npow`'s value
/// (`Nat.powMod`).
fn fin_reduce_pow<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    let Some(a) = crate::simp_arith::match_app_meta(chk, e, "HPow.hPow", 6) else {
        return Ok(Step::Continue(None));
    };
    let Some((n, v)) = fin_value(chk, a[4])? else {
        return Ok(Step::Continue(None));
    };
    let Some(k) = from_expr(chk, a[5])? else {
        return Ok(Step::Continue(None));
    };
    let r = v.modpow(&k, &n);
    Ok(done(fin_to_expr(chk, &n, &r)))
}

/// `Fin.reduceOfNat`: `Fin.ofNat (n + 1) k` of literals, `k` modulo `n + 1`.
fn fin_reduce_of_nat<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Step> {
    if !is_app_of_arity(chk, e, "Fin.ofNat", 3) {
        return Ok(Step::Continue(None));
    }
    let (_, args) = spine(chk, e);
    let Some(n) = from_expr(chk, args[0])? else {
        return Ok(Step::Continue(None));
    };
    if n == BigUint::ZERO {
        return Ok(Step::Continue(None));
    }
    let Some(k) = from_expr(chk, args[2])? else {
        return Ok(Step::Continue(None));
    };
    Ok(done(fin_to_expr(chk, &n, &k)))
}

/// The casts and offsets of `Fin` the simprocs reduce on literals.
#[derive(Clone, Copy)]
enum FinCast {
    /// `Fin.castSucc i : Fin (n + 1)`
    CastSucc,
    /// `Fin.castAdd m i : Fin (n + m)`
    CastAdd,
    /// `Fin.addNat i m : Fin (n + m)`, `i + m`
    AddNat,
    /// `Fin.natAdd m i : Fin (m + n)`, `m + i`
    NatAdd,
    /// `Fin.castLT i h : Fin n` when `i < n`
    CastLT,
    /// `Fin.castLE h i : Fin m` when `n ≤ m`
    CastLE,
    /// `Fin.subNat m i h : Fin (n - m)`, `i - m`, when `m ≤ i`
    SubNat,
    /// `Fin.pred i h : Fin (n - 1)`, `i - 1`, when `i ≠ 0`
    Pred,
}

/// `Fin.reduceCastSucc`, `reduceCastAdd`, `reduceAddNat`, `reduceNatAdd`, `reduceCastLT`,
/// `reduceCastLE`, `reduceSubNat`, `reducePred`: the `Fin` numeral argument (`fromExpr?`) and the
/// natural literal one, at Lean's argument positions; the result `toExpr`ed, or `.continue` where
/// its condition fails.
fn fin_reduce_cast<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId, k: FinCast) -> R<Step> {
    let (head, arity, fin_at, nat_at) = match k {
        FinCast::CastSucc => ("Fin.castSucc", 2, 1, None),
        FinCast::CastAdd => ("Fin.castAdd", 3, 2, Some(1)),
        FinCast::AddNat => ("Fin.addNat", 3, 1, Some(2)),
        FinCast::NatAdd => ("Fin.natAdd", 3, 2, Some(1)),
        FinCast::CastLT => ("Fin.castLT", 4, 2, Some(0)),
        FinCast::CastLE => ("Fin.castLE", 4, 3, Some(1)),
        FinCast::SubNat => ("Fin.subNat", 4, 2, Some(1)),
        FinCast::Pred => ("Fin.pred", 3, 1, None),
    };
    if !is_app_of_arity(chk, e, head, arity) {
        return Ok(Step::Continue(None));
    }
    let (_, args) = spine(chk, e);
    // Lean reads the natural literal before the numeral where it comes first.
    let mut m = BigUint::ZERO;
    let read_nat = |chk: &mut Checker<'_, C>, m: &mut BigUint| -> R<bool> {
        let Some(i) = nat_at else {
            return Ok(true);
        };
        match from_expr(chk, args[i])? {
            Some(v) => {
                *m = v;
                Ok(true)
            }
            None => Ok(false),
        }
    };
    let nat_first = nat_at.is_some_and(|i| i < fin_at);
    if nat_first && !read_nat(chk, &mut m)? {
        return Ok(Step::Continue(None));
    }
    let Some((n, v)) = fin_value(chk, args[fin_at])? else {
        return Ok(Step::Continue(None));
    };
    if !nat_first && !read_nat(chk, &mut m)? {
        return Ok(Step::Continue(None));
    }
    let (n2, v2) = match k {
        FinCast::CastSucc => (&n + 1u32, v),
        FinCast::CastAdd => (&n + &m, v),
        FinCast::AddNat => (&n + &m, &v + &m),
        FinCast::NatAdd => (&m + &n, &m + &v),
        FinCast::CastLT => {
            if v >= m {
                return Ok(Step::Continue(None));
            }
            (m, v)
        }
        FinCast::CastLE => {
            if n > m {
                return Ok(Step::Continue(None));
            }
            (m, v)
        }
        FinCast::SubNat => {
            if m > v {
                return Ok(Step::Continue(None));
            }
            (&n - &m, &v - &m)
        }
        FinCast::Pred => {
            if v == BigUint::ZERO {
                return Ok(Step::Continue(None));
            }
            (&n - 1u32, &v - 1u32)
        }
    };
    Ok(done(fin_to_expr(chk, &n2, &v2)))
}

#[cfg(test)]
mod exponent_tests {
    use super::checked_u32_exponent;
    use num_bigint::BigUint;

    /// spec 027 FR27: simproc exponent checking must reject exponents past `u32::MAX` even when
    /// `exponentiation.threshold` is raised above `2^32`, never truncating `2^32` to `0`.
    #[test]
    fn checked_exponent_rejects_exponents_past_u32() {
        let hi_threshold = 5_000_000_000u64;
        assert_eq!(
            checked_u32_exponent(&BigUint::from(0u64), hi_threshold),
            Some(0)
        );
        assert_eq!(checked_u32_exponent(&BigUint::from(256u64), 256), Some(256));
        assert_eq!(checked_u32_exponent(&BigUint::from(257u64), 256), None);
        assert_eq!(
            checked_u32_exponent(&BigUint::from(1u64 << 32), hi_threshold),
            None
        );
        assert_eq!(
            checked_u32_exponent(&BigUint::from((1u64 << 32) + 3), hi_threshold),
            None
        );
    }
}
