//! `acLt` (Lean v4.36.0's `src/Lean/Meta/ACLt.lean`, Copyright (c) 2022 Microsoft Corporation,
//! Apache 2.0): the AC-compatible order `tryTheoremCore` checks a permutation theorem's result
//! against (`acLt rhs e .reduceSimpleOnly`), with `Level.normLt` (`src/Lean/Level.lean`),
//! `Name.lt` (`src/Lean/Data/Name.lean`: `Name.cmp`, prefixes first, so a shorter name is
//! smaller) and `Literal.lt` (`src/Lean/Expr.lean`).

use super::*;
use num_bigint::BigUint;
use slean_term::{FVarId, NameView};
use std::cmp::Ordering;

/// `Expr.ctorWeight`
fn ctor_weight<C: SimpHost>(chk: &Checker<'_, C>, e: ExprId) -> u8 {
    match chk.st.expr_view(e) {
        ExprView::BVar(_) => 0,
        ExprView::FVar(_) => 1,
        ExprView::MVar(_) => 2,
        ExprView::Sort(_) => 3,
        ExprView::Const(..) => 4,
        ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) => 5,
        ExprView::MData(..) => 6,
        ExprView::Proj(..) => 7,
        ExprView::App(..) => 8,
        ExprView::Lam(..) => 9,
        ExprView::Pi(..) => 10,
        ExprView::Let(..) => 11,
    }
}

/// `Name.cmp`: prefixes compared first (anonymous is the least), then the last components
/// (a number is less than a string).
fn name_cmp_lean<C: SimpHost>(chk: &Checker<'_, C>, a: NameId, b: NameId) -> Ordering {
    match (chk.st.name_view(a), chk.st.name_view(b)) {
        (NameView::Anonymous, NameView::Anonymous) => Ordering::Equal,
        (NameView::Anonymous, _) => Ordering::Less,
        (_, NameView::Anonymous) => Ordering::Greater,
        (NameView::Num(p1, i1), NameView::Num(p2, i2)) => match name_cmp_lean(chk, p1, p2) {
            Ordering::Equal => i1.cmp(&i2),
            o => o,
        },
        (NameView::Num(..), NameView::Str(..)) => Ordering::Less,
        (NameView::Str(..), NameView::Num(..)) => Ordering::Greater,
        (NameView::Str(p1, s1), NameView::Str(p2, s2)) => match name_cmp_lean(chk, p1, p2) {
            Ordering::Equal => chk.st.str(s1).cmp(chk.st.str(s2)),
            o => o,
        },
    }
}

/// `Level.normLtAux l₁ k₁ l₂ k₂`
fn level_norm_lt_aux<C: SimpHost>(
    chk: &Checker<'_, C>,
    l1: LevelId,
    k1: u64,
    l2: LevelId,
    k2: u64,
) -> R<bool> {
    match (chk.st.level_view(l1), chk.st.level_view(l2)) {
        (LevelView::Succ(a), _) => level_norm_lt_aux(chk, a, k1 + 1, l2, k2),
        (_, LevelView::Succ(b)) => level_norm_lt_aux(chk, l1, k1, b, k2 + 1),
        (LevelView::Max(a1, a2), LevelView::Max(b1, b2))
        | (LevelView::IMax(a1, a2), LevelView::IMax(b1, b2)) => {
            if l1 == l2 {
                Ok(k1 < k2)
            } else if a1 != b1 {
                level_norm_lt_aux(chk, a1, 0, b1, 0)
            } else {
                level_norm_lt_aux(chk, a2, 0, b2, 0)
            }
        }
        (LevelView::Param(n1), LevelView::Param(n2)) => {
            if n1 == n2 {
                Ok(k1 < k2)
            } else {
                Ok(name_cmp_lean(chk, n1, n2) == Ordering::Less)
            }
        }
        (LevelView::MVar(n1), LevelView::MVar(n2)) => {
            if n1 == n2 {
                Ok(k1 < k2)
            } else {
                Ok(name_cmp_lean(chk, n1, n2) == Ordering::Less)
            }
        }
        _ => {
            if l1 == l2 {
                return Ok(k1 < k2);
            }
            // `ctorToNat`: zero, param, mvar, succ, max, imax.
            let ord = |chk: &Checker<'_, C>, l: LevelId| match chk.st.level_view(l) {
                LevelView::Zero => 0,
                LevelView::Param(_) => 1,
                LevelView::MVar(..) => 2,
                LevelView::Succ(_) => 3,
                LevelView::Max(..) => 4,
                LevelView::IMax(..) => 5,
            };
            Ok(ord(chk, l1) < ord(chk, l2))
        }
    }
}

/// The index of a free variable's declaration (`LocalDecl.index`): the question's own, then the
/// engine's binders after all of them, in the order they were opened.
fn fvar_index<C: SimpHost>(chk: &mut Checker<'_, C>, x: FVarId) -> R<(u8, u64)> {
    let FVarId(i) = x;
    if i & crate::ctx::FOREIGN_FVAR != 0 {
        match C::simp_fvar_index(chk, x) {
            Some(k) => Ok((0, k)),
            None => decline("simp: acLt of a variable without a declaration"),
        }
    } else {
        Ok((1, u64::from(i)))
    }
}

/// `ACLt.main a b .reduceSimpleOnly`
pub(super) fn ac_lt<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    LPO_STEPS.with(|n| n.set(0));
    lt(chk, a, b)
}

thread_local! {
    /// The `lpo` steps of the running `acLt`.
    static LPO_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// spec 027 FR27: the `lpo` steps an `acLt` may take before the engine declines. Lean's `lpo` checks the
/// heartbeat budget at every step (`checkSystem "Lean.Meta.acLt"`), which the engine does not
/// count: an exponential comparison Lean times out on (tests/elab/acLt_timeout.lean: 52 million
/// steps and more) is Meta's to answer, and to time out on, while one that small terms make takes a
/// few thousand.
const ACLT_LPO_STEPS: u64 = 1_000_000;

/// `reduce e`: `DiscrTree.reduce` at `{ transparency := .reducible, iota := false, proj := .no }`
/// (`withConfigWithKey`: the other fields at their defaults); a term with loose bound variables
/// as it is.
fn reduce_simple<C: SimpHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    if chk.st.expr(e).loose_bvar_range() > 0 {
        return Ok(e);
    }
    let mut cfg = chk.ctx.config().with_meta_defaults();
    cfg.transparency = Transparency::Reducible;
    cfg.iota = false;
    cfg.proj = crate::ProjMode::No;
    with_cfg(chk, cfg, |chk| crate::discr::reduce_dt(chk, e, false))
}

fn lt<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    if slean_kernel::expr_eqv(&chk.st, a, b) {
        return Ok(false);
    }
    if let ExprView::MData(_, x) = chk.st.expr_view(a) {
        return lt(chk, x, b);
    }
    if let ExprView::MData(_, y) = chk.st.expr_view(b) {
        return lt(chk, a, y);
    }
    let a = reduce_simple(chk, a)?;
    let b = reduce_simple(chk, b)?;
    lpo(chk, a, b)
}

fn lt_pair<C: SimpHost>(
    chk: &mut Checker<'_, C>,
    a1: ExprId,
    a2: ExprId,
    b1: ExprId,
    b2: ExprId,
) -> R<bool> {
    if lt(chk, a1, b1)? {
        Ok(true)
    } else if lt(chk, b1, a1)? {
        Ok(false)
    } else {
        lt(chk, a2, b2)
    }
}

/// `getParamsInfo f numArgs`: `getFunInfoNArgs`'s instance flags, none for a function with loose
/// bound variables.
fn params_is_instance<C: SimpHost>(chk: &mut Checker<'_, C>, f: ExprId, n: usize) -> R<Vec<bool>> {
    if chk.st.expr(f).loose_bvar_range() > 0 {
        return Ok(Vec::new());
    }
    let info = crate::funinfo::full_fun_info(chk, f, n)?;
    Ok(info.params.iter().map(|p| p.info.is_instance).collect())
}

fn lt_app<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let (af, aargs) = spine(chk, a);
    let (bf, bargs) = spine(chk, b);
    if lt(chk, af, bf)? {
        return Ok(true);
    }
    if lt(chk, bf, af)? {
        return Ok(false);
    }
    if aargs.len() != bargs.len() {
        return Ok(aargs.len() < bargs.len());
    }
    let infos = params_is_instance(chk, af, aargs.len())?;
    for i in 0..infos.len() {
        if !infos[i] {
            if lt(chk, aargs[i], bargs[i])? {
                return Ok(true);
            }
            if lt(chk, bargs[i], aargs[i])? {
                return Ok(false);
            }
        }
    }
    for i in infos.len()..aargs.len() {
        if lt(chk, aargs[i], bargs[i])? {
            return Ok(true);
        }
        if lt(chk, bargs[i], aargs[i])? {
            return Ok(false);
        }
    }
    Ok(false)
}

fn lex_same_ctor<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    match (chk.st.expr_view(a), chk.st.expr_view(b)) {
        (ExprView::BVar(i), ExprView::BVar(j)) => Ok(i < j),
        (ExprView::FVar(x), ExprView::FVar(y)) => {
            let ix = fvar_index(chk, x)?;
            let iy = fvar_index(chk, y)?;
            Ok(ix < iy)
        }
        // `Name.lt` of their ids: the engine names the metavariables it makes from Meta's
        // generator, after the question's, in the order Meta makes them.
        (ExprView::MVar(n), ExprView::MVar(m)) => Ok(name_cmp_lean(chk, n, m) == Ordering::Less),
        (ExprView::Sort(u), ExprView::Sort(v)) => level_norm_lt_aux(chk, u, 0, v, 0),
        (ExprView::Const(n, _), ExprView::Const(m, _)) => {
            Ok(name_cmp_lean(chk, n, m) == Ordering::Less)
        }
        (ExprView::Proj(_, i, x), ExprView::Proj(_, j, y)) => {
            if i != j {
                Ok(i < j)
            } else {
                lt(chk, x, y)
            }
        }
        (ExprView::App(..), ExprView::App(..)) => lt_app(chk, a, b),
        (ExprView::Lam(_, d, x, _), ExprView::Lam(_, e, y, _))
        | (ExprView::Pi(_, d, x, _), ExprView::Pi(_, e, y, _)) => lt_pair(chk, d, x, e, y),
        (ExprView::Let(_, _, v, x, _), ExprView::Let(_, _, w, y, _)) => lt_pair(chk, v, x, w, y),
        _ => literal_lt(chk, a, b),
    }
}

/// `Literal.lt`: a number is less than a string; numbers and strings by value.
fn literal_lt<C: SimpHost>(chk: &Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let nat = |e: ExprId| match chk.st.expr_view(e) {
        ExprView::NatSmall(v) => Some(BigUint::from(v)),
        ExprView::NatBig(n) => Some(chk.st.nat(n).clone()),
        _ => None,
    };
    let s = |e: ExprId| match chk.st.expr_view(e) {
        ExprView::Str(s) => Some(chk.st.str(s).to_owned()),
        _ => None,
    };
    match (nat(a), nat(b), s(a), s(b)) {
        (Some(x), Some(y), _, _) => Ok(x < y),
        (Some(_), None, _, Some(_)) => Ok(true),
        (None, None, Some(x), Some(y)) => Ok(x < y),
        _ => Ok(false),
    }
}

fn all_children_lt<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    match chk.st.expr_view(a) {
        ExprView::Proj(_, _, x) => lt(chk, x, b),
        ExprView::App(..) => {
            let (f, args) = spine(chk, a);
            let infos = params_is_instance(chk, f, args.len())?;
            for i in 0..infos.len() {
                if !infos[i] && !lt(chk, args[i], b)? {
                    return Ok(false);
                }
            }
            for &x in &args[infos.len()..] {
                if !lt(chk, x, b)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        ExprView::Lam(_, d, x, _) | ExprView::Pi(_, d, x, _) => {
            Ok(lt(chk, d, b)? && lt(chk, x, b)?)
        }
        ExprView::Let(_, _, v, x, _) => Ok(lt(chk, v, b)? && lt(chk, x, b)?),
        _ => Ok(true),
    }
}

fn lpo<C: SimpHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    let steps = LPO_STEPS.with(|n| {
        n.set(n.get() + 1);
        n.get()
    });
    if steps > ACLT_LPO_STEPS {
        return decline("simp: acLt past the engine's step budget (Lean's heartbeats)");
    }
    // A comparison allocates little: one heartbeat.
    C::simp_check_system(chk, 1)?;
    // Case 1: `a < b` if some child of `b` is `≥ a` (`someChildGe b a`).
    if !all_children_lt(chk, b, a)? {
        return Ok(true);
    }
    let (wa, wb) = (ctor_weight(chk, a), ctor_weight(chk, b));
    if wa > wb {
        return Ok(false);
    }
    if !all_children_lt(chk, a, b)? {
        return Ok(false);
    }
    if wa < wb {
        return Ok(true);
    }
    lex_same_ctor(chk, a, b)
}
