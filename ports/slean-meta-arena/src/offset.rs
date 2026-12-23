//! `isDefEqOffset` (Lean v4.36.0's `src/Lean/Meta/Offset.lean`: `evalNat`, `isOffset?`,
//! `mkOffset`; Copyright (c) 2019 Microsoft Corporation, Apache 2.0): `s + k₁ =?= t + k₂` and
//! numerals, with the structural `Nat` instance tests of `NatInstTesters.lean`.

use crate::Checker;
use crate::R;
use crate::defeq::{LB, is_expr_def_eq_aux};
use crate::terms::name;
use crate::{ArenaCtx, Transparency, inst};
use slean_base::name;
use slean_base::names::NameLit;
use slean_base::number::Natural;
use slean_term::{ExprId, ExprView, LevelView, NameId, NatValue, Terms as _, TermsMut as _};

/// `e.consumeMData` (reads 16-byte `ExprNode` directly, zero cold-table access).
#[inline]
pub fn consume_mdata<C: crate::ReduceCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    loop {
        let n = chk.st.expr(e);
        if n.kind() != slean_term::ExprKind::MData {
            return e;
        }
        e = ExprId(n.raw_b());
    }
}

/// The head and arguments of `e` as `match_expr` sees them: `Expr.cleanupAnnotations` of the
/// term, then of each function part (`appFnCleanup`: a pattern's `succ` is a constant under
/// metadata, applied).
#[inline]
fn clean_spine_small<C: ArenaCtx>(
    chk: &Checker<'_, C>,
    mut e: ExprId,
) -> (ExprId, crate::SpineArgs) {
    let mut args = crate::SpineArgs::new();
    loop {
        let n = chk.st.expr(e);
        match n.kind() {
            slean_term::ExprKind::App => {
                args.push(n.app_arg());
                e = n.app_fn();
            }
            slean_term::ExprKind::MData => e = ExprId(n.raw_b()),
            _ => break,
        }
    }
    args.reverse();
    (e, args)
}

/// What `match_expr`/`let_expr` look at (`meta := true`): `instantiateMVarsIfMVarApp e`, then
/// `Expr.cleanupAnnotations`.
#[inline]
fn matched<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let e = crate::inst_if_mvar_app(chk, e);
    consume_mdata(chk, e)
}

/// The head constant's name and the arguments when `e` is an application of a constant.
#[inline]
fn const_app<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<(NameId, crate::SpineArgs)> {
    let (f, args) = clean_spine_small(chk, e);
    let nf = chk.st.expr(f);
    (nf.kind() == slean_term::ExprKind::Const).then_some((NameId(nf.raw_a()), args))
}

/// The constants `evalNat`, `isOffset?` and `reduceNat?` look at.
const NAT_HEADS: [NameLit; 29] = [
    name!("Nat.succ"),
    name!("Nat.add"),
    name!("Nat.sub"),
    name!("Nat.mul"),
    name!("Nat.div"),
    name!("Nat.mod"),
    name!("Nat.pow"),
    name!("Nat.gcd"),
    name!("Nat.beq"),
    name!("Nat.ble"),
    name!("Nat.land"),
    name!("Nat.lor"),
    name!("Nat.xor"),
    name!("Nat.shiftLeft"),
    name!("Nat.shiftRight"),
    name!("Add.add"),
    name!("HAdd.hAdd"),
    name!("Sub.sub"),
    name!("HSub.hSub"),
    name!("Mul.mul"),
    name!("HMul.hMul"),
    name!("Div.div"),
    name!("HDiv.hDiv"),
    name!("Mod.mod"),
    name!("HMod.hMod"),
    name!("Pow.pow"),
    name!("HPow.hPow"),
    name!("NatPow.pow"),
    name!("OfNat.ofNat"),
];

/// Whether `e`'s head is one of [`NAT_HEADS`]: no other head is looked at (its name is not
/// spelled out).
#[inline]
fn nat_head<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<&'static str> {
    // Every entry in `NAT_HEADS` has arity >= 1 (`Nat.succ`, `Nat.add`, ..., `OfNat.ofNat`):
    // bare constants, fvars, mvars, sorts, binders, and literals can never match.
    let n0 = chk.st.expr(e);
    let mut cur = match n0.kind() {
        slean_term::ExprKind::App => n0.app_fn(),
        slean_term::ExprKind::MData => ExprId(n0.raw_b()),
        _ => return None,
    };
    let c = loop {
        let n = chk.st.expr(cur);
        match n.kind() {
            slean_term::ExprKind::App => cur = n.app_fn(),
            slean_term::ExprKind::MData => cur = ExprId(n.raw_b()),
            slean_term::ExprKind::Const => break NameId(n.raw_a()),
            _ => return None,
        }
    };
    if let Some(hit) = C::lookup_nat_head(chk, c) {
        return hit;
    }
    let h = crate::NatHeads::from_entries(NAT_HEADS.iter().map(|&d| (name(chk, d), d.text())));
    let hit = h.get(c);
    C::set_nat_heads(chk, h);
    hit
}

fn is_const<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, dotted: NameLit) -> bool {
    let n = name(chk, dotted);
    let e = matched(chk, e);
    matches!(chk.st.expr_view(e), ExprView::Const(c, _) if c == n)
}

/// `let_expr inst _ i ← e`: `e` is `inst` applied to `arity` arguments, the last one `i`.
fn app_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: NameLit,
    arity: usize,
) -> Option<crate::SpineArgs> {
    let n = name(chk, dotted);
    let e = matched(chk, e);
    let (c, args) = const_app(chk, e)?;
    (c == n && args.len() == arity).then_some(args)
}

/// The structural instance tests (`Structural.isInst*Nat`).
pub(crate) fn is_inst<C: ArenaCtx>(chk: &mut Checker<'_, C>, which: &str, i: ExprId) -> bool {
    match which {
        "OfNat" => app_of(chk, i, name!("instOfNatNat"), 1).is_some(),
        "Add" => is_const(chk, i, name!("instAddNat")),
        "Sub" => is_const(chk, i, name!("instSubNat")),
        "Mul" => is_const(chk, i, name!("instMulNat")),
        "Div" => is_const(chk, i, name!("Nat.instDiv")),
        "Mod" => is_const(chk, i, name!("Nat.instMod")),
        "NatPow" => is_const(chk, i, name!("instNatPowNat")),
        "Pow" => {
            app_of(chk, i, name!("instPowNat"), 2).is_some_and(|a| is_inst(chk, "NatPow", a[1]))
        }
        "HAdd" => app_of(chk, i, name!("instHAdd"), 2).is_some_and(|a| is_inst(chk, "Add", a[1])),
        "HSub" => app_of(chk, i, name!("instHSub"), 2).is_some_and(|a| is_inst(chk, "Sub", a[1])),
        "HMul" => app_of(chk, i, name!("instHMul"), 2).is_some_and(|a| is_inst(chk, "Mul", a[1])),
        "HDiv" => app_of(chk, i, name!("instHDiv"), 2).is_some_and(|a| is_inst(chk, "Div", a[1])),
        "HMod" => app_of(chk, i, name!("instHMod"), 2).is_some_and(|a| is_inst(chk, "Mod", a[1])),
        "HPow" => app_of(chk, i, name!("instHPow"), 3).is_some_and(|a| is_inst(chk, "Pow", a[2])),
        _ => false,
    }
}

/// How many instances one inside the other `evalNat` tests at the head `s`: `instHAdd` and in it
/// `instAddNat`.
fn inst_levels(s: &str) -> u64 {
    match s {
        "HPow.hPow" => 3,
        "HAdd.hAdd" | "HSub.hSub" | "HMul.hMul" | "HDiv.hDiv" | "HMod.hMod" | "Pow.pow" => 2,
        "OfNat.ofNat" | "Add.add" | "Sub.sub" | "Mul.mul" | "Div.div" | "Mod.mod"
        | "NatPow.pow" => 1,
        _ => 0,
    }
}

/// `evalNat e` (structural instance tests). It charges a heartbeat for each term and instance it
/// looks at (spec 001 FR5): Lean's walk allocates for both, while this one allocates for neither.
/// A comparison that unfolds a function on `2 * n` evaluates `2 * (2 * …)` at every step, one
/// longer each time, so leaving the walk uncounted lets it run far past Lean's limit.
pub(crate) fn eval_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<Natural> {
    chk.ctx.charge_heartbeats(1);
    let e = consume_mdata(chk, e);
    match chk.st.expr_view(e) {
        ExprView::Nat(NatValue::Small(n)) => return Some(Natural::from(n)),
        ExprView::Nat(NatValue::Big(n)) => return Some(chk.st.nat(n).clone()),
        ExprView::Const(c, _) => {
            return (c == name(chk, name!("Nat.zero"))).then(|| Natural::ZERO);
        }
        ExprView::App(..) | ExprView::MVar(_) => {}
        _ => return None,
    }
    // `visit`: a metavariable assigned a raw literal or `Nat.zero` is none of its patterns.
    let e = matched(chk, e);
    let s = nat_head(chk, e)?;
    let (_, a) = const_app(chk, e)?;
    chk.ctx.charge_heartbeats(inst_levels(s));
    let bin = |chk: &mut Checker<'_, C>,
               x: ExprId,
               y: ExprId,
               op: fn(Natural, Natural) -> Option<Natural>| {
        let x = eval_nat(chk, x)?;
        let y = eval_nat(chk, y)?;
        op(x, y)
    };
    let add = |x: Natural, y: Natural| Some(x + y);
    let sub = |x: Natural, y: Natural| Some(x - y);
    let mul = |x: Natural, y: Natural| Some(x * y);
    let div = |x: Natural, y: Natural| Some(x / y);
    let rem = |x: Natural, y: Natural| Some(x % y);
    let pow = |chk: &mut Checker<'_, C>, b: ExprId, n: ExprId| {
        let n = eval_nat(chk, n)?;
        // `guard (← checkExponent n)`: past `exponentiation.threshold`, a warning and no value.
        if !C::check_exponent(chk, &n, true) {
            return None;
        }
        Some(C::nat_pow(&eval_nat(chk, b)?, &n))
    };
    match (s, a.len()) {
        ("OfNat.ofNat", 3) => {
            if !is_inst(chk, "OfNat", a[2]) {
                return None;
            }
            eval_nat(chk, a[1])
        }
        ("Nat.succ", 1) => Some(eval_nat(chk, a[0])? + Natural::ONE),
        ("Nat.add", 2) => bin(chk, a[0], a[1], add),
        ("Add.add", 4) if is_inst(chk, "Add", a[1]) => bin(chk, a[2], a[3], add),
        ("HAdd.hAdd", 6) if is_inst(chk, "HAdd", a[3]) => bin(chk, a[4], a[5], add),
        ("Nat.sub", 2) => bin(chk, a[0], a[1], sub),
        ("Sub.sub", 4) if is_inst(chk, "Sub", a[1]) => bin(chk, a[2], a[3], sub),
        ("HSub.hSub", 6) if is_inst(chk, "HSub", a[3]) => bin(chk, a[4], a[5], sub),
        ("Nat.mul", 2) => bin(chk, a[0], a[1], mul),
        ("Mul.mul", 4) if is_inst(chk, "Mul", a[1]) => bin(chk, a[2], a[3], mul),
        ("HMul.hMul", 6) if is_inst(chk, "HMul", a[3]) => bin(chk, a[4], a[5], mul),
        ("Nat.div", 2) => bin(chk, a[0], a[1], div),
        ("Div.div", 4) if is_inst(chk, "Div", a[1]) => bin(chk, a[2], a[3], div),
        ("HDiv.hDiv", 6) if is_inst(chk, "HDiv", a[3]) => bin(chk, a[4], a[5], div),
        ("Nat.mod", 2) => bin(chk, a[0], a[1], rem),
        ("Mod.mod", 4) if is_inst(chk, "Mod", a[1]) => bin(chk, a[2], a[3], rem),
        ("HMod.hMod", 6) if is_inst(chk, "HMod", a[3]) => bin(chk, a[4], a[5], rem),
        ("Nat.pow", 2) => pow(chk, a[0], a[1]),
        ("NatPow.pow", 4) if is_inst(chk, "NatPow", a[1]) => pow(chk, a[2], a[3]),
        ("Pow.pow", 5) if is_inst(chk, "Pow", a[2]) => pow(chk, a[3], a[4]),
        ("HPow.hPow", 6) if is_inst(chk, "HPow", a[3]) => pow(chk, a[4], a[5]),
        _ => None,
    }
}

/// `matchesInstance i inst`: `withNewMCtxDepth (withTransparency .instances (isDefEq i inst))`.
pub(crate) fn matches_instance<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    i: ExprId,
    inst_e: ExprId,
) -> R<bool> {
    let i = inst(chk, i);
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    crate::with_new_mctx_depth(chk, |chk| {
        C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, i, inst_e))
    })
}

fn nat_ty(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, name!("Nat"));
    let ls = chk.st.intern_levels(&[]);
    chk.st.mk_const(n, ls)
}

fn zero_levels(chk: &mut Checker<'_, impl ArenaCtx>, k: usize) -> slean_term::LevelsId {
    let z = chk.st.intern_level(LevelView::Zero);
    chk.st.intern_levels(&vec![z; k])
}

/// `Nat.mkInstAdd`
pub(crate) fn mk_inst_add(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, name!("instAddNat"));
    let ls = chk.st.intern_levels(&[]);
    chk.st.mk_const(n, ls)
}

/// `Nat.mkInstHAdd`
pub(crate) fn mk_inst_hadd(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, name!("instHAdd"));
    let ls = zero_levels(chk, 1);
    let f = chk.st.mk_const(n, ls);
    let t = nat_ty(chk);
    let a = mk_inst_add(chk);
    chk.st.mk_apps(f, &[t, a])
}

/// `mkNatLit n`: `OfNat.ofNat Nat n (instOfNatNat n)`.
pub(crate) fn mk_nat_lit(chk: &mut Checker<'_, impl ArenaCtx>, v: &Natural) -> ExprId {
    let r = chk.st.mk_nat_lit(v);
    let ofnat = name(chk, name!("OfNat.ofNat"));
    let ls = zero_levels(chk, 1);
    let f = chk.st.mk_const(ofnat, ls);
    let t = nat_ty(chk);
    let i = name(chk, name!("instOfNatNat"));
    let ls0 = chk.st.intern_levels(&[]);
    let ic = chk.st.mk_const(i, ls0);
    let inst_e = chk.st.mk_app(ic, r);
    chk.st.mk_apps(f, &[t, r, inst_e])
}

/// `mkNatAdd a b`
pub(crate) fn mk_nat_add(chk: &mut Checker<'_, impl ArenaCtx>, a: ExprId, b: ExprId) -> ExprId {
    let n = name(chk, name!("HAdd.hAdd"));
    let ls = zero_levels(chk, 3);
    let f = chk.st.mk_const(n, ls);
    let t = nat_ty(chk);
    let i = mk_inst_hadd(chk);
    chk.st.mk_apps(f, &[t, t, t, i, a, b])
}

/// `isOffset? e`
pub(crate) fn is_offset<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(ExprId, Natural)>> {
    let e0 = matched(chk, e);
    let Some(s) = nat_head(chk, e0) else {
        return Ok(None);
    };
    if !matches!(s, "Nat.succ" | "Nat.add" | "Add.add" | "HAdd.hAdd") {
        return Ok(None);
    }
    let Some((_, a)) = const_app(chk, e0) else {
        return Ok(None);
    };
    let add = |chk: &mut Checker<'_, C>, x: ExprId, y: ExprId| -> R<Option<(ExprId, Natural)>> {
        let Some(v) = eval_nat(chk, y) else {
            return Ok(None);
        };
        let (s, k) = get_offset(chk, x)?;
        Ok(Some((s, k + v)))
    };
    match (s, a.len()) {
        ("Nat.succ", 1) => {
            let (s, k) = get_offset(chk, a[0])?;
            Ok(Some((s, k + Natural::ONE)))
        }
        ("Nat.add", 2) => add(chk, a[0], a[1]),
        ("Add.add", 4) => {
            let i = mk_inst_add(chk);
            if !matches_instance(chk, a[1], i)? {
                return Ok(None);
            }
            add(chk, a[2], a[3])
        }
        ("HAdd.hAdd", 6) => {
            let i = mk_inst_hadd(chk);
            if !matches_instance(chk, a[3], i)? {
                return Ok(None);
            }
            add(chk, a[4], a[5])
        }
        _ => Ok(None),
    }
}

/// `getOffset e`
fn get_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<(ExprId, Natural)> {
    Ok(is_offset(chk, e)?.unwrap_or((e, Natural::ZERO)))
}

/// `mkOffset e k`
fn mk_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, k: Natural) -> R<ExprId> {
    Ok(if k == Natural::ZERO {
        e
    } else if eval_nat(chk, e).is_some_and(|v| v == Natural::ZERO) {
        mk_nat_lit(chk, &k)
    } else {
        let lit = mk_nat_lit(chk, &k);
        mk_nat_add(chk, e, lit)
    })
}

/// `cleanupNatOffsetMajor e` (Lean v4.36.0's `src/Lean/Meta/WHNF.lean`): an offset `a + k`
/// (`isOffset?`) as the application of `Nat.succ` a recursor's rule matches, `a.succ` or
/// `(a + (k - 1)).succ`; `a` when `k` is 0, and any other term as it is.
pub fn cleanup_nat_offset_major<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let Some((a, k)) = is_offset(chk, e)? else {
        return Ok(e);
    };
    if k == Natural::ZERO {
        return Ok(a);
    }
    let pred = k - Natural::ONE;
    let a = if pred == Natural::ZERO {
        a
    } else {
        let lit = mk_nat_lit(chk, &pred);
        mk_nat_add(chk, a, lit)
    };
    let succ = name(chk, name!("Nat.succ"));
    let ls = chk.st.intern_levels(&[]);
    let succ = chk.st.mk_const(succ, ls);
    Ok(chk.st.mk_app(succ, a))
}

/// `isDefEqOffset s t`
pub(crate) fn is_def_eq_offset<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    s: ExprId,
    t: ExprId,
) -> R<LB> {
    if !chk.ctx.config().offset_cnstrs {
        return Ok(LB::Undef);
    }
    // `ifNatExpr`: `s`'s type is `Nat` (in a new metavariable context depth: nothing assigned).
    let if_nat = |chk: &mut Checker<'_, C>| -> R<bool> {
        let ty = crate::infer::infer_type(chk, s)?;
        let ty = inst(chk, ty);
        let nat = nat_ty(chk);
        // `withNewMCtxDepth <| Meta.isExprDefEqAux type (mkConst ``Nat)`
        if chk.st.expr(ty).has_mvar() {
            let frozen = chk.ctx.mctx_mut().freeze();
            let (depth, la) = {
                let m = chk.ctx.mctx_mut();
                let prev = (m.depth, m.level_assign_depth);
                m.depth = prev.0 + 1;
                m.level_assign_depth = prev.0 + 1;
                prev
            };
            let r = is_expr_def_eq_aux(chk, ty, nat);
            {
                let m = chk.ctx.mctx_mut();
                m.thaw(frozen);
                m.depth = depth;
                m.level_assign_depth = la;
            }
            return r;
        }
        is_expr_def_eq_aux(chk, ty, nat)
    };
    let def_eq = |chk: &mut Checker<'_, C>, a: ExprId, b: ExprId| -> R<LB> {
        if !if_nat(chk)? {
            return Ok(LB::Undef);
        }
        Ok(LB::of(is_expr_def_eq_aux(chk, a, b)?))
    };
    match is_offset(chk, s)? {
        Some((s1, k1)) => match is_offset(chk, t)? {
            Some((t1, k2)) => {
                if k1 == k2 {
                    def_eq(chk, s1, t1)
                } else if k1 < k2 {
                    let t2 = mk_offset(chk, t1, k2 - k1)?;
                    def_eq(chk, s1, t2)
                } else {
                    let s2 = mk_offset(chk, s1, k1 - k2)?;
                    def_eq(chk, s2, t1)
                }
            }
            None => match eval_nat(chk, t) {
                Some(v2) => {
                    if v2 >= k1 {
                        let lit = mk_nat_lit(chk, &(v2 - k1));
                        def_eq(chk, s1, lit)
                    } else if if_nat(chk)? {
                        Ok(LB::False)
                    } else {
                        Ok(LB::Undef)
                    }
                }
                None => Ok(LB::Undef),
            },
        },
        None => match eval_nat(chk, s) {
            Some(v1) => match is_offset(chk, t)? {
                Some((t1, k2)) => {
                    if v1 >= k2 {
                        let lit = mk_nat_lit(chk, &(v1 - k2));
                        def_eq(chk, lit, t1)
                    } else if if_nat(chk)? {
                        Ok(LB::False)
                    } else {
                        Ok(LB::Undef)
                    }
                }
                None => match eval_nat(chk, t) {
                    Some(v2) => {
                        if if_nat(chk)? {
                            Ok(LB::of(v1 == v2))
                        } else {
                            Ok(LB::Undef)
                        }
                    }
                    None => Ok(LB::Undef),
                },
            },
            None => Ok(LB::Undef),
        },
    }
}

/// `withNatValue a k`'s value: `a` instantiated, without free variables or metavariables, its
/// `whnf` `Nat.zero` or a literal.
fn with_nat_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> R<Option<Natural>> {
    if !chk.st.expr(a).has_expr_mvar() && chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = inst(chk, a);
    if chk.st.expr(a).has_expr_mvar() || chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = chk.whnf(a)?;
    Ok(match chk.st.expr_view(a) {
        ExprView::Const(c, _) if c == name(chk, name!("Nat.zero")) => Some(Natural::ZERO),
        ExprView::Nat(NatValue::Small(n)) => Some(Natural::from(n)),
        ExprView::Nat(NatValue::Big(n)) => Some(chk.st.nat(n).clone()),
        _ => None,
    })
}

/// `reduceNat? e`: a `Nat` operation on literals evaluated (`Nat.succ`, the arithmetic, the
/// comparisons `beq`/`ble`, the bitwise operations and shifts).
pub fn reduce_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<ExprId>> {
    let Some(op) = nat_head(chk, e) else {
        return Ok(None);
    };
    let mut args = Vec::new();
    chk.st.app_spine(e, &mut args);
    if args.len() == 1 {
        if op != "Nat.succ" {
            return Ok(None);
        }
        let Some(a) = with_nat_value(chk, args[0])? else {
            return Ok(None);
        };
        let r = a + Natural::ONE;
        return Ok(Some(chk.st.mk_nat_lit(&r)));
    }
    if args.len() != 2 {
        return Ok(None);
    }
    let known = [
        "Nat.add",
        "Nat.sub",
        "Nat.mul",
        "Nat.div",
        "Nat.mod",
        "Nat.pow",
        "Nat.gcd",
        "Nat.beq",
        "Nat.ble",
        "Nat.land",
        "Nat.lor",
        "Nat.xor",
        "Nat.shiftLeft",
        "Nat.shiftRight",
    ];
    if !known.contains(&op) {
        return Ok(None);
    }
    let Some(a) = with_nat_value(chk, args[0])? else {
        return Ok(None);
    };
    let Some(b) = with_nat_value(chk, args[1])? else {
        return Ok(None);
    };
    let bool_lit = |chk: &mut Checker<'_, C>, v: bool| {
        let n = name(
            chk,
            if v {
                name!("Bool.true")
            } else {
                name!("Bool.false")
            },
        );
        let ls = chk.st.intern_levels(&[]);
        chk.st.mk_const(n, ls)
    };
    let r = match op {
        "Nat.add" => a + b,
        "Nat.sub" => a - b,
        "Nat.mul" => a * b,
        "Nat.div" => a / b,
        "Nat.mod" => a % b,
        "Nat.pow" => {
            // `guard (← checkExponent b)`
            if !C::check_exponent(chk, &b, true) {
                return Ok(None);
            }
            C::nat_pow(&a, &b)
        }
        "Nat.gcd" => a.gcd(&b),
        "Nat.beq" => return Ok(Some(bool_lit(chk, a == b))),
        "Nat.ble" => return Ok(Some(bool_lit(chk, a <= b))),
        "Nat.land" => a & b,
        "Nat.lor" => a | b,
        "Nat.xor" => a ^ b,
        "Nat.shiftLeft" => match crate::rules::shift_left(chk, &a, &b) {
            Some(n) => n,
            None => return Ok(None),
        },
        "Nat.shiftRight" => b.to_usize().map_or(Natural::ZERO, |k| &a >> k),
        _ => return Ok(None),
    };
    Ok(Some(chk.st.mk_nat_lit(&r)))
}

/// `isDefEqNat s t`: closed `Nat` operations on literals evaluated.
pub(crate) fn is_def_eq_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, s: ExprId, t: ExprId) -> R<LB> {
    let closed = |chk: &Checker<'_, C>, e: ExprId| {
        let n = chk.st.expr(e);
        !n.has_fvar() && !n.has_mvar()
    };
    if !closed(chk, s) || !closed(chk, t) {
        return Ok(LB::Undef);
    }
    let s2 = reduce_nat(chk, s)?;
    let t2 = reduce_nat(chk, t)?;
    match (s2, t2) {
        (None, None) => Ok(LB::Undef),
        (s2, t2) => Ok(LB::of(is_expr_def_eq_aux(
            chk,
            s2.unwrap_or(s),
            t2.unwrap_or(t),
        )?)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ctx::{TestCtx, with_test_checker};
    use slean_term::LevelsId;

    fn konst(chk: &mut Checker<'_, TestCtx>, c: &str) -> ExprId {
        let n = chk.st.mk_name_from_dotted(c);
        chk.st.mk_const(n, LevelsId::EMPTY)
    }

    /// spec 027 DEC-2: `NatHeads` finds every head it was made of, and no other name.
    #[test]
    fn nat_heads_bloom_filter_matches_all_entries() {
        let entries = [
            (NameId(1), "Nat.succ"),
            (NameId(17), "Nat.add"),
            (NameId(999), "OfNat.ofNat"),
            (NameId(123_456), "HAdd.hAdd"),
        ];
        let table = crate::NatHeads::from_entries(entries);
        for (id, nm) in entries {
            assert_eq!(table.get(id), Some(nm));
        }
        assert_eq!(table.get(NameId(2)), None);
        assert_eq!(table.get(NameId(543_210)), None);
    }

    /// spec 027 FR20: `Nat.shiftLeft` and `Nat.pow` of literals reduce as Lean v4.37.0's do: a shift only up to
    /// `shiftLeft.threshold`, a power only up to `exponentiation.threshold`.
    #[test]
    fn reduce_nat_shifts_and_powers() {
        with_test_checker(|chk| {
            let shl = konst(chk, "Nat.shiftLeft");
            let pow = konst(chk, "Nat.pow");
            let one = chk.st.mk_nat_small(1);
            let two = chk.st.mk_nat_small(2);

            // `checkShiftLeft` refuses 65,537 (`shiftLeft.threshold` is 65,536).
            let most = chk.st.mk_nat_small(1 << 16);
            let e_shl_most = chk.st.mk_apps(shl, &[one, most]);
            let r_most = reduce_nat(chk, e_shl_most)
                .unwrap()
                .expect("1 <<< 65536 reduces");
            assert!(matches!(
                chk.st.expr_view(r_most),
                ExprView::Nat(NatValue::Big(_))
            ));
            for past in [(1 << 16) + 1, 1 << 25] {
                let past = chk.st.mk_nat_small(past);
                let e_shl_past = chk.st.mk_apps(shl, &[one, past]);
                assert_eq!(reduce_nat(chk, e_shl_past).unwrap(), None);
            }

            // `checkExponent` refuses 257 (`exponentiation.threshold` is 256).
            let past = chk.st.mk_nat_small(257);
            let e_pow_past = chk.st.mk_apps(pow, &[two, past]);
            assert_eq!(reduce_nat(chk, e_pow_past).unwrap(), None);

            let ten = chk.st.mk_nat_small(10);
            let e_pow10 = chk.st.mk_apps(pow, &[two, ten]);
            let expected_1024 = chk.st.mk_nat_small(1024);
            assert_eq!(reduce_nat(chk, e_pow10).unwrap(), Some(expected_1024));
        });
    }
}
