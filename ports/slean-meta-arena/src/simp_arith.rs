//! `simp`'s `arith` step (`simpArith`) on the arena, for natural numbers: the recognizers of
//! Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Arith/Util.lean` and `Arith.lean`, the linear
//! constraints and terms of `Arith/Nat/Basic.lean` and `Arith/Nat/Simp.lean`, and the polynomials
//! of `src/Init/Data/Nat/Internal/Linear.lean` they are normalized as (`toPoly`, `norm`, `cancel`,
//! `isUnsat`, `isValid`, `toExpr`: computed here as the kernel evaluates them when it checks the
//! proof), with `Lean.sortExprs` (`src/Lean/Util/SortExprs.lean`: `Array.qsort` over `Expr.lt`,
//! `src/library/expr_lt.cpp`), `KExprMap` (`src/Lean/Meta/KExprMap.lean`, `HeadIndex.lean`) and
//! `RArray.ofArray`/`RArray.toExpr` (`src/Lean/Data/RArray.lean`). Copyright (c) 2022 Microsoft
//! Corporation, Apache 2.0. Integers (constraints, terms, divisibility) are in [`int`].

use crate::{ArenaCtx, decline};
use num_bigint::{BigInt, BigUint};

mod int;
use crate::Checker;
use rustc_hash::FxHashMap;
use slean_kernel::R;
use slean_term::{
    ExprId, ExprView, FVarId, LevelId, LevelView, NameId, NameView, Terms as _, TermsMut as _,
};
use std::cmp::Ordering;

/// What [`simp_arith`] answers: nothing to do, a rewrite (`.visit` with its proof), or `e` kept
/// uncached (`.continue (some { expr := e, cache := false })`: its parent is a linear term or
/// constraint, which is simplified whole).
pub(crate) enum Arith {
    None,
    Visit(ExprId, ExprId),
    Uncached,
}

/// What the host tells the arithmetic for `Expr.lt`, which orders free variables by their names and
/// metadata by its entries.
pub trait ArithHost: ArenaCtx {
    /// C++ `mdata_data(a) < mdata_data(b)` (`src/util/kvmap.cpp`), if the host has both maps.
    fn mdata_lt(
        chk: &Checker<'_, Self>,
        a: slean_term::MDataId,
        b: slean_term::MDataId,
    ) -> Option<bool>;
    /// The Lean name of free variable `x` (`FVarId.name`), if it has one the engine knows.
    fn fvar_name(chk: &mut Checker<'_, Self>, x: FVarId) -> Option<NameId>;
}

fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: &'static str) -> NameId {
    C::static_name(chk, dotted)
}

fn cnst<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: &'static str, levels: &[LevelId]) -> ExprId {
    let n = name(chk, dotted);
    let ls = chk.st.intern_levels(levels);
    chk.st.mk_const(n, ls)
}

fn level_one<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> LevelId {
    chk.st.mk_succ(LevelId::ZERO)
}

// ---------------------------------------------------------------------------------------------
// `match_expr` as Lean compiles it: `Expr.cleanupAnnotations` of the discriminant, then of each
// function part (`appFnCleanup`), the constant compared with the pattern's at the pattern's arity.

/// `Expr.cleanupAnnotations`: metadata, `optParam`/`autoParam` and `outParam`/`semiOutParam`
/// annotations dropped, until none is left.
fn cleanup<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut e: ExprId) -> ExprId {
    loop {
        let e2 = consume_type_annotations(chk, consume_mdata(chk, e));
        if e2 == e {
            return e;
        }
        e = e2;
    }
}

pub(crate) fn consume_mdata<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    while let ExprView::MData(_, x) = chk.st.expr_view(e) {
        e = x;
    }
    e
}

/// `Expr.consumeTypeAnnotations`: `optParam α d` and `autoParam α t` give `α`, `outParam α` and
/// `semiOutParam α` too. The head is read first: the names are compared only for a constant
/// applied to one argument or two.
fn consume_type_annotations<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut e: ExprId) -> ExprId {
    loop {
        let ExprView::App(f, a) = chk.st.expr_view(e) else {
            return e;
        };
        match chk.st.expr_view(f) {
            ExprView::Const(k, _)
                if k == name(chk, "outParam") || k == name(chk, "semiOutParam") =>
            {
                e = a;
            }
            ExprView::App(g, ty) => match chk.st.expr_view(g) {
                ExprView::Const(k, _)
                    if k == name(chk, "optParam") || k == name(chk, "autoParam") =>
                {
                    e = ty;
                }
                _ => return e,
            },
            _ => return e,
        }
    }
}

/// `match_expr e with | c a₁ … aₙ => …`: the arguments when `e` (cleaned up, each function part
/// too) is `c` applied to exactly `n` of them. `instantiate` is `match_expr`'s `meta := true`
/// (in `MetaM`): a discriminant headed by an assigned metavariable is instantiated first.
fn match_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    n: usize,
    instantiate: bool,
) -> Option<Vec<ExprId>> {
    let e = if instantiate {
        crate::inst_if_mvar_app(chk, e)
    } else {
        e
    };
    let mut e = cleanup(chk, e);
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let ExprView::App(f, a) = chk.st.expr_view(e) else {
            return None;
        };
        args.push(a);
        e = cleanup(chk, f);
    }
    let c = name(chk, dotted);
    if !matches!(chk.st.expr_view(e), ExprView::Const(k, _) if k == c) {
        return None;
    }
    args.reverse();
    Some(args)
}

/// `Expr.cleanupAnnotations e` (for the simprocs).
pub(crate) fn cleanup_annotations<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    cleanup(chk, e)
}

/// `let_expr c a₁ … aₙ ← e` in `MetaM`: the arguments (see [`match_app`]).
pub(crate) fn match_app_meta<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    n: usize,
) -> Option<Vec<ExprId>> {
    match_app(chk, e, dotted, n, true)
}

/// `let_expr c a₁ … aₙ := e` (pure: annotations cleaned up, nothing instantiated).
pub(crate) fn match_app_pure<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    n: usize,
) -> Option<Vec<ExprId>> {
    match_app(chk, e, dotted, n, false)
}

/// `let_expr f@c a₁ … aₙ := e` (pure): the function and the arguments.
pub(crate) fn match_app_head_pure<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    n: usize,
) -> Option<(ExprId, Vec<ExprId>)> {
    let args = match_app(chk, e, dotted, n, false)?;
    let mut f = cleanup(chk, e);
    for _ in 0..n {
        let ExprView::App(g, _) = chk.st.expr_view(f) else {
            return None;
        };
        f = cleanup(chk, g);
    }
    Some((f, args))
}

/// `let_expr f@c a₁ … aₙ ← e` in `MetaM`: the function (the constant, with its universe levels)
/// and the arguments.
pub(crate) fn match_app_head<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    n: usize,
) -> Option<(ExprId, Vec<ExprId>)> {
    let args = match_app(chk, e, dotted, n, true)?;
    // The head as `match_expr` binds it: the function part after `n` arguments, cleaned up.
    let e = crate::inst_if_mvar_app(chk, e);
    let mut f = cleanup(chk, e);
    for _ in 0..n {
        let ExprView::App(g, _) = chk.st.expr_view(f) else {
            return None;
        };
        f = cleanup(chk, g);
    }
    Some((f, args))
}

/// `match_expr e with | c => …` for a constant (no argument).
fn is_const_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
    meta: bool,
) -> bool {
    match_app(chk, e, dotted, 0, meta).is_some()
}

// ---------------------------------------------------------------------------------------------
// Util.lean / Arith.lean: the quick filters (pure `match_expr`).

fn is_supported_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> bool {
    is_const_of(chk, ty, "Nat", false) || is_const_of(chk, ty, "Int", false)
}

fn is_supported_comm_ring_type<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId) -> bool {
    is_const_of(chk, ty, "Int", false)
}

fn is_raw_nat_lit<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(
        chk.st.expr_view(e),
        ExprView::NatSmall(_) | ExprView::NatBig(_)
    )
}

/// `isNumeral`
fn is_numeral<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    if is_raw_nat_lit(chk, e) {
        return true;
    }
    if let Some(a) = match_app(chk, e, "OfNat.ofNat", 3, false) {
        return is_raw_nat_lit(chk, a[1]);
    }
    if let Some(a) = match_app(chk, e, "Neg.neg", 3, false) {
        return match match_app(chk, a[2], "OfNat.ofNat", 3, false) {
            Some(b) => is_raw_nat_lit(chk, b[1]),
            None => false,
        };
    }
    false
}

/// `isLinearTerm? e`: the type of a linear term's operation.
fn is_linear_term<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<ExprId> {
    if let Some(a) = match_app(chk, e, "HAdd.hAdd", 6, false) {
        return is_supported_type(chk, a[0]).then_some(a[0]);
    }
    if let Some(a) = match_app(chk, e, "HMul.hMul", 6, false) {
        if is_numeral(chk, a[4]) || is_numeral(chk, a[5]) {
            return is_supported_type(chk, a[0]).then_some(a[0]);
        }
        return None;
    }
    if let Some(a) = match_app(chk, e, "HSub.hSub", 6, false) {
        return is_supported_comm_ring_type(chk, a[0]).then_some(a[0]);
    }
    if let Some(a) = match_app(chk, e, "Neg.neg", 3, false) {
        return is_supported_comm_ring_type(chk, a[0]).then_some(a[0]);
    }
    if match_app(chk, e, "Nat.succ", 1, false).is_some() {
        return Some(cnst(chk, "Nat", &[]));
    }
    None
}

/// `isLinearPosCnstr e`
fn is_linear_pos_cnstr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    for (c, n) in [("Eq", 3), ("Ne", 3)] {
        if let Some(a) = match_app(chk, e, c, n, false) {
            return is_supported_type(chk, a[0]);
        }
    }
    for c in ["LE.le", "LT.lt", "GT.gt", "GE.ge"] {
        if let Some(a) = match_app(chk, e, c, 4, false) {
            return is_supported_type(chk, a[0]);
        }
    }
    false
}

/// `isLinearCnstr e`
fn is_linear_cnstr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match match_app(chk, e, "Not", 1, false) {
        Some(a) => is_linear_pos_cnstr(chk, a[0]),
        None => is_linear_pos_cnstr(chk, e),
    }
}

/// `isDvdCnstr e`
fn is_dvd_cnstr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    match match_app(chk, e, "Dvd.dvd", 4, false) {
        Some(a) => is_supported_type(chk, a[0]),
        None => false,
    }
}

/// `Arith.parentIsTarget parent?`
fn parent_is_target<C: ArenaCtx>(chk: &mut Checker<'_, C>, parent: Option<ExprId>) -> bool {
    match parent {
        None => false,
        Some(p) => {
            is_linear_term(chk, p).is_some() || is_linear_cnstr(chk, p) || is_dvd_cnstr(chk, p)
        }
    }
}

/// `simpArith e` (Lean/Meta/Tactic/Simp/Rewrite.lean), `arith` on: linear constraints and terms
/// over natural numbers and integers, and integer divisibility constraints, rewritten to their
/// normal forms.
pub(crate) fn simp_arith<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    parent: Option<ExprId>,
) -> R<Arith> {
    if is_linear_cnstr(chk, e) {
        if let Some((e2, h)) = nat_simp_cnstr(chk, e)? {
            return Ok(Arith::Visit(e2, h));
        }
        if let Some((e2, h)) = int::simp_rel(chk, e)? {
            return Ok(Arith::Visit(e2, h));
        }
        if let Some((e2, h)) = int::simp_eq(chk, e)? {
            return Ok(Arith::Visit(e2, h));
        }
        return Ok(Arith::None);
    }
    if let Some(alpha) = is_linear_term(chk, e) {
        if parent_is_target(chk, parent) {
            return Ok(Arith::Uncached);
        }
        if is_const_of(chk, alpha, "Nat", true) {
            if let Some((e2, h)) = nat_simp_expr(chk, e)? {
                return Ok(Arith::Visit(e2, h));
            }
            return Ok(Arith::None);
        }
        if is_const_of(chk, alpha, "Int", true) {
            if let Some((e2, h)) = int::simp_expr(chk, e)? {
                return Ok(Arith::Visit(e2, h));
            }
            return Ok(Arith::None);
        }
        return Ok(Arith::None);
    }
    if is_dvd_cnstr(chk, e) {
        if let Some((e2, h)) = int::simp_dvd(chk, e)? {
            return Ok(Arith::Visit(e2, h));
        }
        return Ok(Arith::None);
    }
    Ok(Arith::None)
}

/// `e.not?` matches: `Not p` syntactically.
fn is_syntactic_not<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let not = name(chk, "Not");
    matches!(chk.st.expr_view(e), ExprView::App(f, _)
        if matches!(chk.st.expr_view(f), ExprView::Const(c, _) if c == not))
}

// ---------------------------------------------------------------------------------------------
// Init/Data/Nat/Internal/Linear.lean

/// `fixedVar`: the variable of a polynomial's constant.
const FIXED_VAR: usize = 100_000_000;

/// `Nat.Internal.Linear.Expr`
#[derive(Clone, PartialEq, Eq, Debug)]
enum LExpr {
    Num(BigUint),
    Var(usize),
    Add(Box<LExpr>, Box<LExpr>),
    MulL(BigUint, Box<LExpr>),
    MulR(Box<LExpr>, BigUint),
}

impl LExpr {
    /// `Expr.inc`
    fn inc(self) -> LExpr {
        LExpr::Add(Box::new(self), Box::new(LExpr::Num(BigUint::from(1u32))))
    }

    /// `Expr.applyPerm`
    fn apply_perm(&self, perm: &FxHashMap<usize, usize>) -> LExpr {
        match self {
            LExpr::Num(v) => LExpr::Num(v.clone()),
            LExpr::Var(i) => LExpr::Var(*perm.get(i).unwrap_or(i)),
            LExpr::Add(a, b) => {
                LExpr::Add(Box::new(a.apply_perm(perm)), Box::new(b.apply_perm(perm)))
            }
            LExpr::MulL(k, a) => LExpr::MulL(k.clone(), Box::new(a.apply_perm(perm))),
            LExpr::MulR(a, k) => LExpr::MulR(Box::new(a.apply_perm(perm)), k.clone()),
        }
    }

    /// `Expr.toPoly`: the monomials in order (`go` with difference lists).
    fn to_poly(&self) -> Poly {
        fn go(coeff: &BigUint, e: &LExpr, out: &mut Poly) {
            match e {
                LExpr::Num(k) => {
                    if *k != BigUint::ZERO {
                        out.push((coeff * k, FIXED_VAR));
                    }
                }
                LExpr::Var(i) => out.push((coeff.clone(), *i)),
                LExpr::Add(a, b) => {
                    go(coeff, a, out);
                    go(coeff, b, out);
                }
                LExpr::MulL(k, a) | LExpr::MulR(a, k) => {
                    if *k != BigUint::ZERO {
                        go(&(coeff * k), a, out);
                    }
                }
            }
        }
        let mut out = Vec::new();
        go(&BigUint::from(1u32), self, &mut out);
        out
    }
}

/// `Nat.Internal.Linear.Poly`: coefficients and variables.
type Poly = Vec<(BigUint, usize)>;

/// `Poly.insert k v p`
fn poly_insert(k: BigUint, v: usize, p: &mut Poly) {
    for i in 0..p.len() {
        let vi = p[i].1;
        if v < vi {
            p.insert(i, (k, v));
            return;
        }
        if v == vi {
            p[i].0 += k;
            return;
        }
    }
    p.push((k, v));
}

/// `Poly.norm p`
fn poly_norm(p: &Poly) -> Poly {
    let mut r = Vec::new();
    for (k, v) in p {
        poly_insert(k.clone(), *v, &mut r);
    }
    r
}

/// `hugeFuel`
const HUGE_FUEL: usize = 1_000_000;

/// `Poly.cancel p₁ p₂` (`cancelAux hugeFuel p₁ p₂ [] []`)
fn poly_cancel(p1: &Poly, p2: &Poly) -> (Poly, Poly) {
    let (mut i, mut j) = (0, 0);
    let (mut r1, mut r2): (Poly, Poly) = (Vec::new(), Vec::new());
    let mut fuel = HUGE_FUEL;
    loop {
        if fuel == 0 {
            r1.extend_from_slice(&p1[i..]);
            r2.extend_from_slice(&p2[j..]);
            return (r1, r2);
        }
        fuel -= 1;
        if j == p2.len() {
            r1.extend_from_slice(&p1[i..]);
            return (r1, r2);
        }
        if i == p1.len() {
            r2.extend_from_slice(&p2[j..]);
            return (r1, r2);
        }
        let ((k1, v1), (k2, v2)) = (&p1[i], &p2[j]);
        if v1 < v2 {
            r1.push((k1.clone(), *v1));
            i += 1;
        } else if v2 < v1 {
            r2.push((k2.clone(), *v2));
            j += 1;
        } else if k1 < k2 {
            r2.push((k2 - k1, *v1));
            i += 1;
            j += 1;
        } else if k2 < k1 {
            r1.push((k1 - k2, *v1));
            i += 1;
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
}

/// `Poly.isNonZero p`
fn poly_is_non_zero(p: &Poly) -> bool {
    for (k, v) in p {
        if *v == FIXED_VAR {
            return *k > BigUint::ZERO;
        }
    }
    false
}

/// `monomialToExpr k v`
fn monomial_to_expr(k: &BigUint, v: usize) -> LExpr {
    if v == FIXED_VAR {
        LExpr::Num(k.clone())
    } else if *k == BigUint::from(1u32) {
        LExpr::Var(v)
    } else {
        LExpr::MulL(k.clone(), Box::new(LExpr::Var(v)))
    }
}

/// `Poly.toExpr p`
fn poly_to_expr(p: &Poly) -> LExpr {
    let Some(((k, v), rest)) = p.split_first() else {
        return LExpr::Num(BigUint::ZERO);
    };
    let mut e = monomial_to_expr(k, *v);
    for (k, v) in rest {
        e = LExpr::Add(Box::new(e), Box::new(monomial_to_expr(k, *v)));
    }
    e
}

/// `Nat.Internal.Linear.ExprCnstr`
#[derive(Clone, PartialEq, Eq, Debug)]
struct LCnstr {
    eq: bool,
    lhs: LExpr,
    rhs: LExpr,
}

// ---------------------------------------------------------------------------------------------
// Arith/Nat/Basic.lean: the terms of a linear expression or constraint, and back.

/// `KExprMap`'s key (`Expr.toHeadIndex`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum HeadIndex {
    FVar(FVarId),
    MVar(NameId),
    Const(NameId),
    Proj(NameId, u32),
    NatLit(BigUint),
    StrLit(slean_term::StrId),
    Sort,
    Lam,
    Pi,
}

/// `Expr.toHeadIndex e`: `toHeadIndexQuick?`, else `toHeadIndexSlow` (a `let` body instantiated
/// with its value).
fn head_index<C: ArenaCtx>(chk: &mut Checker<'_, C>, mut e: ExprId) -> R<HeadIndex> {
    loop {
        return Ok(match chk.st.expr_view(e) {
            ExprView::MVar(n) => HeadIndex::MVar(n),
            ExprView::FVar(x) => HeadIndex::FVar(x),
            ExprView::Const(c, _) => HeadIndex::Const(c),
            ExprView::Proj(s, i, _) => HeadIndex::Proj(s, i),
            ExprView::Sort(_) => HeadIndex::Sort,
            ExprView::Lam(..) => HeadIndex::Lam,
            ExprView::Pi(..) => HeadIndex::Pi,
            ExprView::NatSmall(v) => HeadIndex::NatLit(BigUint::from(v)),
            ExprView::NatBig(n) => HeadIndex::NatLit(chk.st.nat(n).clone()),
            ExprView::Str(s) => HeadIndex::StrLit(s),
            ExprView::App(f, _) => {
                e = f;
                continue;
            }
            ExprView::MData(_, x) => {
                e = x;
                continue;
            }
            ExprView::Let(_, _, v, b, _) => {
                // The quick path's body, or (a loose variable hit) the body with the value.
                e = if chk.st.expr(b).loose_bvar_range() > 0 {
                    chk.instantiate_body(b, v)
                } else {
                    b
                };
                continue;
            }
            ExprView::BVar(_) => return decline("simp: arith: a head index of a loose variable"),
        });
    }
}

/// `ToLinear.State`: the atoms (`vars`) and the `KExprMap` of their indices, a bucket per head
/// index in insertion order.
#[derive(Default)]
struct Atoms {
    map: FxHashMap<HeadIndex, Vec<(ExprId, usize)>>,
    vars: Vec<ExprId>,
}

/// `ToLinear.addAsVar e`: the atom `isDefEq` to `e` (`KExprMap.find?`), else a new one
/// (`KExprMap.insert`, whose `updateList` compares `e` with the bucket again).
fn add_as_var<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<LExpr> {
    Ok(LExpr::Var(add_atom(chk, st, e)?))
}

/// `addAsVar e`'s variable index.
fn add_atom<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<usize> {
    let k = head_index(chk, e)?;
    let bucket = st.map.get(&k).cloned().unwrap_or_default();
    for &(e2, x) in &bucket {
        if crate::defeq::is_def_eq(chk, e, e2)? {
            return Ok(x);
        }
    }
    let x = st.vars.len();
    let mut updated = None;
    for (i, &(e2, _)) in bucket.iter().enumerate() {
        if crate::defeq::is_def_eq(chk, e, e2)? {
            updated = Some(i);
            break;
        }
    }
    let entry = st.map.entry(k).or_default();
    match updated {
        Some(i) => entry[i] = (e, x),
        None => entry.push((e, x)),
    }
    st.vars.push(e);
    Ok(x)
}

/// `getNatValue? e` (`Nat.fromExpr?`, Lean/Meta/LitValues.lean): a raw literal, or
/// `OfNat.ofNat` of one at `Nat`.
pub(crate) fn from_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<BigUint>> {
    let e = consume_mdata(chk, e);
    if let Some(v) = raw_nat(chk, e) {
        return Ok(Some(v));
    }
    Ok(of_nat_value(chk, e, "Nat")?.map(|(n, _)| n))
}

/// `getOfNatValue? e typeDeclName`: `OfNat.ofNat type n _` with `whnfD type` headed by the type
/// and `n` a literal: the value and that type.
pub(crate) fn of_nat_value<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    ty_name: &'static str,
) -> R<Option<(BigUint, ExprId)>> {
    let Some(a) = match_app_meta(chk, e, "OfNat.ofNat", 3) else {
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

/// A raw natural number literal's value.
pub(crate) fn raw_nat<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<BigUint> {
    match chk.st.expr_view(e) {
        ExprView::NatSmall(v) => Some(BigUint::from(v)),
        ExprView::NatBig(n) => Some(chk.st.nat(n).clone()),
        _ => None,
    }
}

/// `getIntValue? e` (Lean/Meta/LitValues.lean): an `Int` numeral, or `Neg.neg` of one.
pub(crate) fn int_from_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<BigInt>> {
    if let Some((n, _)) = of_nat_value(chk, e, "Int")? {
        return Ok(Some(BigInt::from(n)));
    }
    let Some(a) = match_app_meta(chk, e, "Neg.neg", 3) else {
        return Ok(None);
    };
    Ok(of_nat_value(chk, a[2], "Int")?.map(|(n, _)| -BigInt::from(n)))
}

/// `toExpr (i : Int)` and `mkIntLit i` (Lean/Expr.lean): `OfNat.ofNat Int n (instOfNat n)`, under
/// `Neg.neg` at `Int.instNegInt` when negative.
pub(crate) fn int_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, i: &BigInt) -> ExprId {
    let r = chk.st.mk_nat_lit(i.magnitude());
    let f = cnst(chk, "OfNat.ofNat", &[LevelId::ZERO]);
    let int = cnst(chk, "Int", &[]);
    let k = cnst(chk, "instOfNat", &[]);
    let inst = chk.st.mk_app(k, r);
    let n = chk.st.mk_apps(f, &[int, r, inst]);
    if i.sign() != num_bigint::Sign::Minus {
        return n;
    }
    let neg = cnst(chk, "Neg.neg", &[LevelId::ZERO]);
    let ni = cnst(chk, "Int.instNegInt", &[]);
    chk.st.mk_apps(neg, &[int, ni, n])
}

/// `Nat.gcd a b`
pub(crate) fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::ZERO {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// `Int.ediv`/`Int.emod` (`/` and `%` on `Int`): the remainder in `[0, |b|)`; by zero, `0` and
/// `a`.
pub(crate) fn int_ediv_emod(a: BigInt, b: BigInt) -> (BigInt, BigInt) {
    if b.sign() == num_bigint::Sign::NoSign {
        return (BigInt::ZERO, a);
    }
    let babs = BigInt::from(b.magnitude().clone());
    let mut r = &a % &babs;
    if r.sign() == num_bigint::Sign::Minus {
        r += &babs;
    }
    let q = (&a - &r) / &b;
    (q, r)
}

/// `isDefEqI t s`: at transparency `implicit`.
fn is_def_eq_i<C: ArenaCtx>(chk: &mut Checker<'_, C>, t: ExprId, s: ExprId) -> R<bool> {
    let mut cfg = chk.ctx.config();
    cfg.transparency = crate::Transparency::Implicit;
    C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, t, s))
}

/// `Structural.isInst*Nat` then `isDefEqI` with Lean's instance (`DefEq.isInst*Nat`).
fn is_inst_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, which: &'static str, i: ExprId) -> R<bool> {
    let structural = match which {
        // `Structural.isInstLENat`/`isInstLTNat`: `let_expr instLENat ← e`.
        "LE" => is_const_of(chk, i, "instLENat", true),
        "LT" => is_const_of(chk, i, "instLTNat", true),
        _ => crate::offset::is_inst(chk, which, i),
    };
    if structural {
        return Ok(true);
    }
    let inst = match which {
        "Add" => cnst(chk, "instAddNat", &[]),
        "Mul" => cnst(chk, "instMulNat", &[]),
        "LT" => cnst(chk, "instLTNat", &[]),
        "LE" => cnst(chk, "instLENat", &[]),
        "HAdd" => {
            let f = cnst(chk, "instHAdd", &[LevelId::ZERO]);
            let nat = cnst(chk, "Nat", &[]);
            let a = cnst(chk, "instAddNat", &[]);
            chk.st.mk_apps(f, &[nat, a])
        }
        "HMul" => {
            let f = cnst(chk, "instHMul", &[LevelId::ZERO]);
            let nat = cnst(chk, "Nat", &[]);
            let a = cnst(chk, "instMulNat", &[]);
            chk.st.mk_apps(f, &[nat, a])
        }
        _ => return Ok(false),
    };
    is_def_eq_i(chk, i, inst)
}

/// `ToLinear.toLinearExpr e`
fn to_linear_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<LExpr> {
    match chk.st.expr_view(e) {
        ExprView::NatSmall(n) => Ok(LExpr::Num(BigUint::from(n))),
        ExprView::NatBig(n) => Ok(LExpr::Num(chk.st.nat(n).clone())),
        ExprView::MData(_, x) => to_linear_expr(chk, st, x),
        ExprView::Const(c, _) if c == name(chk, "Nat.zero") => Ok(LExpr::Num(BigUint::ZERO)),
        ExprView::App(..) | ExprView::MVar(_) => to_linear_visit(chk, st, e),
        _ => add_as_var(chk, st, e),
    }
}

/// `toLinearExpr.visit e`
fn to_linear_visit<C: ArenaCtx>(chk: &mut Checker<'_, C>, st: &mut Atoms, e: ExprId) -> R<LExpr> {
    if let Some(a) = match_app(chk, e, "OfNat.ofNat", 3, true) {
        let (n, i) = (a[1], a[2]);
        if crate::offset::is_inst(chk, "OfNat", i) {
            return to_linear_expr(chk, st, n);
        }
        let f = cnst(chk, "instOfNatNat", &[]);
        let inst = chk.st.mk_app(f, n);
        if is_def_eq_i(chk, i, inst)? {
            return to_linear_expr(chk, st, n);
        }
        return add_as_var(chk, st, e);
    }
    if let Some(a) = match_app(chk, e, "Nat.succ", 1, true) {
        return Ok(to_linear_expr(chk, st, a[0])?.inc());
    }
    if let Some(a) = match_app(chk, e, "Nat.add", 2, true) {
        let l = to_linear_expr(chk, st, a[0])?;
        let r = to_linear_expr(chk, st, a[1])?;
        return Ok(LExpr::Add(Box::new(l), Box::new(r)));
    }
    if let Some(a) = match_app(chk, e, "Add.add", 4, true) {
        if is_inst_nat(chk, "Add", a[1])? {
            let l = to_linear_expr(chk, st, a[2])?;
            let r = to_linear_expr(chk, st, a[3])?;
            return Ok(LExpr::Add(Box::new(l), Box::new(r)));
        }
        return add_as_var(chk, st, e);
    }
    if let Some(a) = match_app(chk, e, "HAdd.hAdd", 6, true) {
        if is_inst_nat(chk, "HAdd", a[3])? {
            let l = to_linear_expr(chk, st, a[4])?;
            let r = to_linear_expr(chk, st, a[5])?;
            return Ok(LExpr::Add(Box::new(l), Box::new(r)));
        }
        return add_as_var(chk, st, e);
    }
    if let Some(a) = match_app(chk, e, "Nat.mul", 2, true) {
        return to_linear_mul(chk, st, e, a[0], a[1]);
    }
    if let Some(a) = match_app(chk, e, "Mul.mul", 4, true) {
        if is_inst_nat(chk, "Mul", a[1])? {
            return to_linear_mul(chk, st, e, a[2], a[3]);
        }
        return add_as_var(chk, st, e);
    }
    if let Some(a) = match_app(chk, e, "HMul.hMul", 6, true) {
        if is_inst_nat(chk, "HMul", a[3])? {
            return to_linear_mul(chk, st, e, a[4], a[5]);
        }
        return add_as_var(chk, st, e);
    }
    add_as_var(chk, st, e)
}

/// `toLinearExpr.visit`'s `mul a b`: a numeral factor (`evalNat`), else an atom.
fn to_linear_mul<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    st: &mut Atoms,
    e: ExprId,
    a: ExprId,
    b: ExprId,
) -> R<LExpr> {
    if let Some(k) = crate::offset::eval_nat(chk, a) {
        return Ok(LExpr::MulL(k, Box::new(to_linear_expr(chk, st, b)?)));
    }
    if let Some(k) = crate::offset::eval_nat(chk, b) {
        return Ok(LExpr::MulR(Box::new(to_linear_expr(chk, st, a)?), k));
    }
    add_as_var(chk, st, e)
}

/// `ToLinear.toLinearCnstr? e`
fn to_linear_cnstr<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    st: &mut Atoms,
    e: ExprId,
) -> R<Option<LCnstr>> {
    let both =
        |chk: &mut Checker<'_, C>, st: &mut Atoms, a: ExprId, b: ExprId| -> R<(LExpr, LExpr)> {
            let l = to_linear_expr(chk, st, a)?;
            let r = to_linear_expr(chk, st, b)?;
            Ok((l, r))
        };
    if let Some(a) = match_app(chk, e, "Eq", 3, true) {
        if !is_const_of(chk, a[0], "Nat", true) {
            return Ok(None);
        }
        let (lhs, rhs) = both(chk, st, a[1], a[2])?;
        return Ok(Some(LCnstr { eq: true, lhs, rhs }));
    }
    if let Some(a) = match_app(chk, e, "Nat.le", 2, true) {
        let (lhs, rhs) = both(chk, st, a[0], a[1])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs,
            rhs,
        }));
    }
    if let Some(a) = match_app(chk, e, "Nat.lt", 2, true) {
        let (lhs, rhs) = both(chk, st, a[0], a[1])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs: lhs.inc(),
            rhs,
        }));
    }
    if let Some(a) = match_app(chk, e, "LE.le", 4, true) {
        if !is_const_of(chk, a[0], "Nat", true) || !is_inst_nat(chk, "LE", a[1])? {
            return Ok(None);
        }
        let (lhs, rhs) = both(chk, st, a[2], a[3])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs,
            rhs,
        }));
    }
    if let Some(a) = match_app(chk, e, "LT.lt", 4, true) {
        if !is_const_of(chk, a[0], "Nat", true) || !is_inst_nat(chk, "LT", a[1])? {
            return Ok(None);
        }
        let (lhs, rhs) = both(chk, st, a[2], a[3])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs: lhs.inc(),
            rhs,
        }));
    }
    if let Some(a) = match_app(chk, e, "GE.ge", 4, true) {
        if !is_const_of(chk, a[0], "Nat", true) || !is_inst_nat(chk, "LE", a[1])? {
            return Ok(None);
        }
        // `lhs := (← toLinearExpr b), rhs := (← toLinearExpr a)`: `b` first.
        let (lhs, rhs) = both(chk, st, a[3], a[2])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs,
            rhs,
        }));
    }
    if let Some(a) = match_app(chk, e, "GT.gt", 4, true) {
        if !is_const_of(chk, a[0], "Nat", true) || !is_inst_nat(chk, "LT", a[1])? {
            return Ok(None);
        }
        // `lhs := (← toLinearExpr b).inc, rhs := (← toLinearExpr a)`: `b` first.
        let lb = to_linear_expr(chk, st, a[3])?;
        let ra = to_linear_expr(chk, st, a[2])?;
        return Ok(Some(LCnstr {
            eq: false,
            lhs: lb.inc(),
            rhs: ra,
        }));
    }
    Ok(None)
}

// ---------------------------------------------------------------------------------------------
// `Lean.sortExprs` over `Expr.lt` (`src/library/expr_lt.cpp`'s `is_lt` without hashes, and the
// name, level, literal and metadata orders it uses), sorted by `Array.qsort`.

/// The components of a name from the root.
fn name_limbs<C: ArenaCtx>(chk: &Checker<'_, C>, mut n: NameId) -> Vec<NameView> {
    let mut v = Vec::new();
    loop {
        match chk.st.name_view(n) {
            NameView::Anonymous => break,
            view @ NameView::Str(p, _) | view @ NameView::Num(p, _) => {
                v.push(view);
                n = p;
            }
        }
    }
    v.reverse();
    v
}

/// C++ `name::cmp_core`: component by component, numbers before strings, strings by bytes.
fn name_cmp<C: ArenaCtx>(chk: &Checker<'_, C>, a: NameId, b: NameId) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let (la, lb) = (name_limbs(chk, a), name_limbs(chk, b));
    for (x, y) in la.iter().zip(lb.iter()) {
        let o = match (x, y) {
            (NameView::Str(_, s), NameView::Str(_, t)) => {
                chk.st.str(*s).as_bytes().cmp(chk.st.str(*t).as_bytes())
            }
            (NameView::Num(_, i), NameView::Num(_, j)) => i.cmp(j),
            (NameView::Str(..), _) => Ordering::Greater,
            _ => Ordering::Less,
        };
        if o != Ordering::Equal {
            return o;
        }
    }
    la.len().cmp(&lb.len())
}

fn level_kind<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> u8 {
    match chk.st.level_view(l) {
        LevelView::Zero => 0,
        LevelView::Succ(_) => 1,
        LevelView::Max(..) => 2,
        LevelView::IMax(..) => 3,
        LevelView::Param(_) => 4,
        LevelView::MVar(_) => 5,
    }
}

/// `Level.depth`
fn level_depth<C: ArenaCtx>(chk: &Checker<'_, C>, l: LevelId) -> u64 {
    match chk.st.level_view(l) {
        LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => 0,
        LevelView::Succ(a) => level_depth(chk, a) + 1,
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            level_depth(chk, a).max(level_depth(chk, b)) + 1
        }
    }
}

/// C++ `is_lt(level, level, false)`
fn level_lt<C: ArenaCtx>(chk: &Checker<'_, C>, a: LevelId, b: LevelId) -> bool {
    if a == b {
        return false;
    }
    let (da, db) = (level_depth(chk, a), level_depth(chk, b));
    if da != db {
        return da < db;
    }
    let (ka, kb) = (level_kind(chk, a), level_kind(chk, b));
    if ka != kb {
        return ka < kb;
    }
    match (chk.st.level_view(a), chk.st.level_view(b)) {
        (LevelView::Param(x), LevelView::Param(y)) | (LevelView::MVar(x), LevelView::MVar(y)) => {
            name_cmp(chk, x, y) == Ordering::Less
        }
        (LevelView::Max(a1, a2), LevelView::Max(b1, b2))
        | (LevelView::IMax(a1, a2), LevelView::IMax(b1, b2)) => {
            if a1 != b1 {
                level_lt(chk, a1, b1)
            } else {
                level_lt(chk, a2, b2)
            }
        }
        (LevelView::Succ(x), LevelView::Succ(y)) => level_lt(chk, x, y),
        _ => false,
    }
}

/// C++ `is_lt(levels, levels, false)`
fn levels_lt<C: ArenaCtx>(chk: &Checker<'_, C>, a: &[LevelId], b: &[LevelId]) -> bool {
    match (a.split_first(), b.split_first()) {
        (None, rest) => rest.is_some(),
        (Some(_), None) => false,
        (Some((x, xs)), Some((y, ys))) => {
            if x == y {
                levels_lt(chk, xs, ys)
            } else {
                level_lt(chk, *x, *y)
            }
        }
    }
}

/// The `Expr` constructor index (`bvar` … `proj`).
fn expr_kind<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> u8 {
    match chk.st.expr_view(e) {
        ExprView::BVar(_) => 0,
        ExprView::FVar(_) => 1,
        ExprView::MVar(_) => 2,
        ExprView::Sort(_) => 3,
        ExprView::Const(..) => 4,
        ExprView::App(..) => 5,
        ExprView::Lam(..) => 6,
        ExprView::Pi(..) => 7,
        ExprView::Let(..) => 8,
        ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_) => 9,
        ExprView::MData(..) => 10,
        ExprView::Proj(..) => 11,
    }
}

/// C++ `is_lt(expr, expr, false)` (`Expr.lt`), its equality C++'s `is_equal` ([`crate::defeq::eqv`]:
/// binder names and annotations aside). Free variables compare by their names; one the engine has
/// no name for declines.
fn expr_lt<C: ArithHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> R<bool> {
    if crate::defeq::eqv(chk, a, b) {
        return Ok(false);
    }
    let (ka, kb) = (expr_kind(chk, a), expr_kind(chk, b));
    if ka != kb {
        return Ok(ka < kb);
    }
    Ok(match (chk.st.expr_view(a), chk.st.expr_view(b)) {
        (ExprView::BVar(i), ExprView::BVar(j)) => i < j,
        (ExprView::NatSmall(_) | ExprView::NatBig(_), ExprView::Str(_)) => true,
        (ExprView::Str(_), ExprView::NatSmall(_) | ExprView::NatBig(_)) => false,
        (ExprView::Str(s), ExprView::Str(t)) => chk.st.str(s).as_bytes() < chk.st.str(t).as_bytes(),
        (x @ (ExprView::NatSmall(_) | ExprView::NatBig(_)), y) => {
            let nat = |chk: &Checker<'_, C>, v: ExprView| match v {
                ExprView::NatSmall(k) => BigUint::from(k),
                ExprView::NatBig(n) => chk.st.nat(n).clone(),
                _ => BigUint::ZERO,
            };
            nat(chk, x) < nat(chk, y)
        }
        (ExprView::MData(m1, x), ExprView::MData(m2, y)) => {
            if !crate::defeq::eqv(chk, x, y) {
                expr_lt(chk, x, y)?
            } else {
                let Some(lt) = C::mdata_lt(chk, m1, m2) else {
                    return decline("simp: arith: Expr.lt of metadata");
                };
                lt
            }
        }
        (ExprView::Proj(s1, i1, x), ExprView::Proj(s2, i2, y)) => {
            if !crate::defeq::eqv(chk, x, y) {
                expr_lt(chk, x, y)?
            } else if s1 != s2 {
                name_cmp(chk, s1, s2) == Ordering::Less
            } else {
                i1 < i2
            }
        }
        (ExprView::Const(c1, l1), ExprView::Const(c2, l2)) => {
            if c1 != c2 {
                name_cmp(chk, c1, c2) == Ordering::Less
            } else {
                let (l1, l2) = (chk.st.levels(l1).to_vec(), chk.st.levels(l2).to_vec());
                levels_lt(chk, &l1, &l2)
            }
        }
        (ExprView::App(f1, a1), ExprView::App(f2, a2)) => {
            if !crate::defeq::eqv(chk, f1, f2) {
                expr_lt(chk, f1, f2)?
            } else {
                expr_lt(chk, a1, a2)?
            }
        }
        (ExprView::Lam(_, d1, b1, _), ExprView::Lam(_, d2, b2, _))
        | (ExprView::Pi(_, d1, b1, _), ExprView::Pi(_, d2, b2, _)) => {
            if !crate::defeq::eqv(chk, d1, d2) {
                expr_lt(chk, d1, d2)?
            } else {
                expr_lt(chk, b1, b2)?
            }
        }
        (ExprView::Let(_, t1, v1, b1, n1), ExprView::Let(_, t2, v2, b2, n2)) => {
            if n1 != n2 {
                !n1 & n2
            } else if !crate::defeq::eqv(chk, t1, t2) {
                expr_lt(chk, t1, t2)?
            } else if !crate::defeq::eqv(chk, v1, v2) {
                expr_lt(chk, v1, v2)?
            } else {
                expr_lt(chk, b1, b2)?
            }
        }
        (ExprView::Sort(l1), ExprView::Sort(l2)) => level_lt(chk, l1, l2),
        (ExprView::FVar(x), ExprView::FVar(y)) => {
            let (Some(n1), Some(n2)) = (C::fvar_name(chk, x), C::fvar_name(chk, y)) else {
                return decline("simp: arith: Expr.lt of a free variable the engine opened");
            };
            name_cmp(chk, n1, n2) == Ordering::Less
        }
        (ExprView::MVar(x), ExprView::MVar(y)) => name_cmp(chk, x, y) == Ordering::Less,
        _ => false,
    })
}

/// `Lean.sortExprs es lt`: the terms sorted by `Expr.lt` (`Array.qsort`, not stable; with
/// `lt := false`, by its converse), and the new position of each term (`Perm`).
fn sort_exprs<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    es: &[ExprId],
    lt: bool,
) -> R<(Vec<ExprId>, FxHashMap<usize, usize>)> {
    let mut v: Vec<(ExprId, usize)> = es
        .iter()
        .copied()
        .enumerate()
        .map(|(i, e)| (e, i))
        .collect();
    if !v.is_empty() {
        let hi = v.len() - 1;
        qsort(chk, &mut v, 0, hi, lt)?;
    }
    let mut perm = FxHashMap::default();
    for (i, &(_, j)) in v.iter().enumerate() {
        perm.insert(j, i);
    }
    Ok((v.into_iter().map(|(e, _)| e).collect(), perm))
}

/// `Array.qsort`'s `sort as lo hi`.
fn qsort<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    v: &mut [(ExprId, usize)],
    lo: usize,
    hi: usize,
    lt: bool,
) -> R<()> {
    if lo < hi {
        let mid = qpartition(chk, v, lo, hi, lt)?;
        if mid >= hi {
            return Ok(());
        }
        qsort(chk, v, lo, mid, lt)?;
        qsort(chk, v, mid + 1, hi, lt)?;
    }
    Ok(())
}

/// The order `sortExprs` sorts by: `e₁.lt e₂`, or `e₂.lt e₁` with `lt := false`.
fn sort_lt<C: ArithHost>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId, lt: bool) -> R<bool> {
    if lt {
        expr_lt(chk, a, b)
    } else {
        expr_lt(chk, b, a)
    }
}

/// `Array.qpartition as lt lo hi`: the pivot (the median of `lo`, `(lo + hi) / 2` and `hi`) at
/// `hi`, the smaller elements moved before it; answers its final position.
fn qpartition<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    v: &mut [(ExprId, usize)],
    lo: usize,
    hi: usize,
    lt: bool,
) -> R<usize> {
    let mid = (lo + hi) / 2;
    if sort_lt(chk, v[mid].0, v[lo].0, lt)? {
        v.swap(lo, mid);
    }
    if sort_lt(chk, v[hi].0, v[lo].0, lt)? {
        v.swap(lo, hi);
    }
    if sort_lt(chk, v[mid].0, v[hi].0, lt)? {
        v.swap(mid, hi);
    }
    let pivot = v[hi].0;
    let mut i = lo;
    for k in lo..hi {
        if sort_lt(chk, v[k].0, pivot, lt)? {
            v.swap(i, k);
            i += 1;
        }
    }
    v.swap(i, hi);
    Ok(i)
}

// ---------------------------------------------------------------------------------------------
// The terms Lean builds: `mkNatLit`, `mkNatAdd`, … (Lean/Expr.lean), the reflected linear
// expressions and constraints (`LinearExpr.toExpr`, `LinearCnstr.toExpr`), their denotations
// (`toArith`) and the context (`toContextExpr`).

fn nat<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> ExprId {
    cnst(chk, "Nat", &[])
}

/// `mkNatLit n`
fn mk_nat_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: &BigUint) -> ExprId {
    crate::offset::mk_nat_lit(chk, n)
}

/// `mkNatAdd a b` / `mkNatMul a b`: `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a b`.
fn mk_nat_bin<C: ArenaCtx>(chk: &mut Checker<'_, C>, mul: bool, a: ExprId, b: ExprId) -> ExprId {
    let (op, inst, base) = if mul {
        ("HMul.hMul", "instHMul", "instMulNat")
    } else {
        ("HAdd.hAdd", "instHAdd", "instAddNat")
    };
    let z = LevelId::ZERO;
    let f = cnst(chk, op, &[z, z, z]);
    let n = nat(chk);
    let i = cnst(chk, inst, &[z]);
    let b0 = cnst(chk, base, &[]);
    let inst = chk.st.mk_apps(i, &[n, b0]);
    chk.st.mk_apps(f, &[n, n, n, inst, a, b])
}

/// `mkNatLE a b`
fn mk_nat_le<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let f = cnst(chk, "LE.le", &[LevelId::ZERO]);
    let n = nat(chk);
    let i = cnst(chk, "instLENat", &[]);
    chk.st.mk_apps(f, &[n, i, a, b])
}

/// `mkNatEq a b`
fn mk_nat_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let one = level_one(chk);
    let f = cnst(chk, "Eq", &[one]);
    let n = nat(chk);
    chk.st.mk_apps(f, &[n, a, b])
}

/// `mkPropEq a b`
fn mk_prop_eq<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId, b: ExprId) -> ExprId {
    let one = level_one(chk);
    let f = cnst(chk, "Eq", &[one]);
    let prop = chk.st.mk_sort(LevelId::ZERO);
    chk.st.mk_apps(f, &[prop, a, b])
}

/// `mkExpectedPropHint p e`: `@id e p`.
fn mk_expected_prop_hint<C: ArenaCtx>(chk: &mut Checker<'_, C>, p: ExprId, e: ExprId) -> ExprId {
    let f = cnst(chk, "id", &[LevelId::ZERO]);
    chk.st.mk_apps(f, &[e, p])
}

/// `eagerReflBoolTrue`: `eagerReduce (Eq Bool true true) (Eq.refl Bool true)`.
pub(crate) fn eager_refl_bool_true<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> ExprId {
    let one = level_one(chk);
    let er = cnst(chk, "eagerReduce", &[LevelId::ZERO]);
    let eq = cnst(chk, "Eq", &[one]);
    let b = cnst(chk, "Bool", &[]);
    let t = cnst(chk, "Bool.true", &[]);
    let ty = chk.st.mk_apps(eq, &[b, t, t]);
    let refl = cnst(chk, "Eq.refl", &[one]);
    let r = chk.st.mk_apps(refl, &[b, t]);
    chk.st.mk_apps(er, &[ty, r])
}

/// `LinearExpr.toExpr e`
fn lexpr_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: &LExpr) -> ExprId {
    match e {
        LExpr::Num(v) => {
            let f = cnst(chk, "Nat.Internal.Linear.Expr.num", &[]);
            let l = mk_nat_lit(chk, v);
            chk.st.mk_app(f, l)
        }
        LExpr::Var(i) => {
            let f = cnst(chk, "Nat.Internal.Linear.Expr.var", &[]);
            let l = mk_nat_lit(chk, &BigUint::from(*i));
            chk.st.mk_app(f, l)
        }
        LExpr::Add(a, b) => {
            let f = cnst(chk, "Nat.Internal.Linear.Expr.add", &[]);
            let a = lexpr_to_expr(chk, a);
            let b = lexpr_to_expr(chk, b);
            chk.st.mk_apps(f, &[a, b])
        }
        LExpr::MulL(k, a) => {
            let f = cnst(chk, "Nat.Internal.Linear.Expr.mulL", &[]);
            let k = mk_nat_lit(chk, k);
            let a = lexpr_to_expr(chk, a);
            chk.st.mk_apps(f, &[k, a])
        }
        LExpr::MulR(a, k) => {
            let f = cnst(chk, "Nat.Internal.Linear.Expr.mulR", &[]);
            let a = lexpr_to_expr(chk, a);
            let k = mk_nat_lit(chk, k);
            chk.st.mk_apps(f, &[a, k])
        }
    }
}

/// `LinearCnstr.toExpr c`
fn lcnstr_to_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: &LCnstr) -> ExprId {
    let f = cnst(chk, "Nat.Internal.Linear.ExprCnstr.mk", &[]);
    let eq = cnst(chk, if c.eq { "Bool.true" } else { "Bool.false" }, &[]);
    let l = lexpr_to_expr(chk, &c.lhs);
    let r = lexpr_to_expr(chk, &c.rhs);
    chk.st.mk_apps(f, &[eq, l, r])
}

/// `LinearExpr.toArith ctx e`
fn lexpr_to_arith<C: ArenaCtx>(chk: &mut Checker<'_, C>, atoms: &[ExprId], e: &LExpr) -> R<ExprId> {
    Ok(match e {
        LExpr::Num(v) => mk_nat_lit(chk, v),
        LExpr::Var(i) => match atoms.get(*i) {
            Some(&x) => x,
            // `ctx[i]!` out of range panics in Lean: Meta's answer.
            None => return decline("simp: arith: an atom out of range"),
        },
        LExpr::Add(a, b) => {
            let a = lexpr_to_arith(chk, atoms, a)?;
            let b = lexpr_to_arith(chk, atoms, b)?;
            mk_nat_bin(chk, false, a, b)
        }
        LExpr::MulL(k, a) => {
            let k = mk_nat_lit(chk, k);
            let a = lexpr_to_arith(chk, atoms, a)?;
            mk_nat_bin(chk, true, k, a)
        }
        LExpr::MulR(a, k) => {
            let a = lexpr_to_arith(chk, atoms, a)?;
            let k = mk_nat_lit(chk, k);
            mk_nat_bin(chk, true, a, k)
        }
    })
}

/// `LinearCnstr.toArith ctx c`
fn lcnstr_to_arith<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    atoms: &[ExprId],
    c: &LCnstr,
) -> R<ExprId> {
    let l = lexpr_to_arith(chk, atoms, &c.lhs)?;
    let r = lexpr_to_arith(chk, atoms, &c.rhs)?;
    Ok(if c.eq {
        mk_nat_eq(chk, l, r)
    } else {
        mk_nat_le(chk, l, r)
    })
}

/// `toContextExpr ctx`: `RArray.toExpr Nat id (RArray.ofArray ctx)` (a leaf `0` when empty),
/// at universe `getDecLevel Nat` = `0`.
fn context_expr<C: ArenaCtx>(chk: &mut Checker<'_, C>, atoms: &[ExprId]) -> ExprId {
    context_expr_of(chk, atoms, false)
}

/// `toContextExpr atoms` over `Nat` or, for `int`, over `Int` (`RArray.leaf (mkIntLit 0)` when
/// there is no atom).
fn context_expr_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, atoms: &[ExprId], int: bool) -> ExprId {
    fn go<C: ArenaCtx>(
        chk: &mut Checker<'_, C>,
        atoms: &[ExprId],
        lb: usize,
        ub: usize,
        int: bool,
    ) -> ExprId {
        let n = if int { cnst(chk, "Int", &[]) } else { nat(chk) };
        if lb + 1 == ub {
            let leaf = cnst(chk, "Lean.RArray.leaf", &[LevelId::ZERO]);
            return chk.st.mk_apps(leaf, &[n, atoms[lb]]);
        }
        let mid = (lb + ub) / 2;
        let branch = cnst(chk, "Lean.RArray.branch", &[LevelId::ZERO]);
        let p = chk.st.mk_nat_small(mid as u64);
        let l = go(chk, atoms, lb, mid, int);
        let r = go(chk, atoms, mid, ub, int);
        chk.st.mk_apps(branch, &[n, p, l, r])
    }
    if atoms.is_empty() {
        let leaf = cnst(chk, "Lean.RArray.leaf", &[LevelId::ZERO]);
        if int {
            let n = cnst(chk, "Int", &[]);
            let z = int_to_expr(chk, &BigInt::ZERO);
            return chk.st.mk_apps(leaf, &[n, z]);
        }
        let n = nat(chk);
        let z = mk_nat_lit(chk, &BigUint::ZERO);
        return chk.st.mk_apps(leaf, &[n, z]);
    }
    go(chk, atoms, 0, atoms.len(), int)
}

// ---------------------------------------------------------------------------------------------
// Arith/Nat/Simp.lean

/// `Nat.toLinearCnstr? e` (Arith/Nat/Basic.lean): the constraint over its atoms, sorted when
/// there are two or more.
fn nat_to_linear_cnstr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(LCnstr, Vec<ExprId>)>> {
    let mut st = Atoms::default();
    let Some(c) = to_linear_cnstr(chk, &mut st, e)? else {
        return Ok(None);
    };
    if st.vars.len() <= 1 {
        return Ok(Some((c, st.vars)));
    }
    let (atoms, perm) = sort_exprs(chk, &st.vars, true)?;
    let c = LCnstr {
        eq: c.eq,
        lhs: c.lhs.apply_perm(&perm),
        rhs: c.rhs.apply_perm(&perm),
    };
    Ok(Some((c, atoms)))
}

/// `simpCnstrPos? e`
fn nat_simp_cnstr_pos<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    let Some((c, atoms)) = nat_to_linear_cnstr(chk, e)? else {
        return Ok(None);
    };
    let lhs = lcnstr_to_arith(chk, &atoms, &c)?;
    // `c.toPoly`, then `PolyCnstr.norm`: both sides normalized, then cancelled.
    let (pl, pr) = poly_cancel(&poly_norm(&c.lhs.to_poly()), &poly_norm(&c.rhs.to_poly()));
    let unsat = if c.eq {
        (pl.is_empty() && poly_is_non_zero(&pr)) || (poly_is_non_zero(&pl) && pr.is_empty())
    } else {
        poly_is_non_zero(&pl) && pr.is_empty()
    };
    let valid = if c.eq {
        pl.is_empty() && pr.is_empty()
    } else {
        pl.is_empty()
    };
    if unsat || valid {
        let (r, thm) = if unsat {
            (
                cnst(chk, "False", &[]),
                "Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat_k",
            )
        } else {
            (
                cnst(chk, "True", &[]),
                "Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid_k",
            )
        };
        let f = cnst(chk, thm, &[]);
        let ctx = context_expr(chk, &atoms);
        let ce = lcnstr_to_expr(chk, &c);
        let refl = eager_refl_bool_true(chk);
        let p = chk.st.mk_apps(f, &[ctx, ce, refl]);
        let prop = mk_prop_eq(chk, lhs, r);
        let h = mk_expected_prop_hint(chk, p, prop);
        return Ok(Some((r, h)));
    }
    let c2 = LCnstr {
        eq: c.eq,
        lhs: poly_to_expr(&pl),
        rhs: poly_to_expr(&pr),
    };
    let r = lcnstr_to_arith(chk, &atoms, &c2)?;
    if r == lhs {
        return Ok(None);
    }
    let f = cnst(
        chk,
        "Nat.Internal.Linear.ExprCnstr.eq_of_toNormPoly_eq_k",
        &[],
    );
    let ctx = context_expr(chk, &atoms);
    let ce = lcnstr_to_expr(chk, &c);
    let ce2 = lcnstr_to_expr(chk, &c2);
    let refl = eager_refl_bool_true(chk);
    let p = chk.st.mk_apps(f, &[ctx, ce, ce2, refl]);
    let prop = mk_prop_eq(chk, lhs, r);
    let h = mk_expected_prop_hint(chk, p, prop);
    Ok(Some((r, h)))
}

/// `Nat.simpCnstr? e`: a negated `≤`, `≥`, `<` or `>` turned into a `≤` first.
fn nat_simp_cnstr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    // `e.not?`: `Not p` syntactically.
    if !is_syntactic_not(chk, e) {
        return nat_simp_cnstr_pos(chk, e);
    }
    let ExprView::App(_, arg) = chk.st.expr_view(e) else {
        return Ok(None);
    };
    let one = BigUint::from(1u32);
    let mut new: Option<(ExprId, ExprId)> = None;
    for (rel, thm) in [
        ("LE.le", "Nat.not_le_eq"),
        ("GE.ge", "Nat.not_ge_eq"),
        ("LT.lt", "Nat.not_lt_eq"),
        ("GT.gt", "Nat.not_gt_eq"),
    ] {
        let Some(a) = match_app(chk, arg, rel, 4, true) else {
            continue;
        };
        if !is_const_of(chk, a[0], "Nat", true) {
            break;
        }
        let (x, y) = (a[2], a[3]);
        let e_new = match rel {
            "LE.le" => {
                let l = mk_nat_lit(chk, &one);
                let s = mk_nat_bin(chk, false, y, l);
                mk_nat_le(chk, s, x)
            }
            "GE.ge" => {
                let l = mk_nat_lit(chk, &one);
                let s = mk_nat_bin(chk, false, x, l);
                mk_nat_le(chk, s, y)
            }
            "LT.lt" => mk_nat_le(chk, y, x),
            _ => mk_nat_le(chk, x, y),
        };
        let f = cnst(chk, thm, &[]);
        let h1 = chk.st.mk_apps(f, &[x, y]);
        new = Some((e_new, h1));
        break;
    }
    let Some((e_new, h1)) = new else {
        return Ok(None);
    };
    let Some((e_new2, h2)) = nat_simp_cnstr_pos(chk, e_new)? else {
        return Ok(Some((e_new, h1)));
    };
    let one_l = level_one(chk);
    let tr = cnst(chk, "Eq.trans", &[one_l]);
    let prop = chk.st.mk_sort(LevelId::ZERO);
    let h = chk.st.mk_apps(tr, &[prop, e, e_new, e_new2, h1, h2]);
    Ok(Some((e_new2, h)))
}

/// `Nat.simpExpr? input`
fn nat_simp_expr<C: ArithHost>(
    chk: &mut Checker<'_, C>,
    input: ExprId,
) -> R<Option<(ExprId, ExprId)>> {
    let mut st = Atoms::default();
    let e = to_linear_expr(chk, &mut st, input)?;
    let (e, atoms) = if st.vars.len() == 1 {
        (e, st.vars)
    } else {
        let (atoms, perm) = sort_exprs(chk, &st.vars, true)?;
        (e.apply_perm(&perm), atoms)
    };
    let e2 = poly_to_expr(&poly_norm(&e.to_poly()));
    if e2 == e {
        return Ok(None);
    }
    let f = cnst(chk, "Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq_k", &[]);
    let ctx = context_expr(chk, &atoms);
    let le = lexpr_to_expr(chk, &e);
    let le2 = lexpr_to_expr(chk, &e2);
    let refl = eager_refl_bool_true(chk);
    let p = chk.st.mk_apps(f, &[ctx, le, le2, refl]);
    let l = lexpr_to_arith(chk, &atoms, &e)?;
    let r = lexpr_to_arith(chk, &atoms, &e2)?;
    let prop = mk_nat_eq(chk, l, r);
    let h = mk_expected_prop_hint(chk, p, prop);
    Ok(Some((r, h)))
}
