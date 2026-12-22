//! `isDefEqOffset` (Lean v4.36.0's `src/Lean/Meta/Offset.lean`: `evalNat`, `isOffset?`,
//! `mkOffset`; Copyright (c) 2019 Microsoft Corporation, Apache 2.0): `s + k₁ =?= t + k₂` and
//! numerals, with the structural `Nat` instance tests of `NatInstTesters.lean`.

use crate::Checker;
use crate::defeq::{LB, is_expr_def_eq_aux};
use crate::{ArenaCtx, Transparency, inst};
use num_bigint::BigUint;
use slean_kernel::R;
use slean_term::{ExprId, ExprView, LevelView, NameId, Terms as _, TermsMut as _};

fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: &'static str) -> NameId {
    C::static_name(chk, dotted)
}

/// `e` without metadata at its head (reads 16-byte `ExprNode` directly, zero cold-table access).
#[inline]
fn strip_mdata<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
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

/// The head of `e` as `match_expr` sees it ([`clean_spine_small`]).
#[inline]
fn clean_head<C: ArenaCtx>(chk: &Checker<'_, C>, mut e: ExprId) -> ExprId {
    loop {
        let n = chk.st.expr(e);
        match n.kind() {
            slean_term::ExprKind::App => e = n.app_fn(),
            slean_term::ExprKind::MData => e = ExprId(n.raw_b()),
            _ => return e,
        }
    }
}

/// What `match_expr`/`let_expr` look at (`meta := true`: assigned metavariables instantiated,
/// metadata dropped): only the head matters to the match, so `e` is instantiated when its head
/// is an assigned metavariable (the arguments are, when matched in turn).
#[inline]
fn matched<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> ExprId {
    let e = strip_mdata(chk, e);
    if !chk.st.expr(e).has_expr_mvar() {
        return e;
    }
    let h = clean_head(chk, e);
    if chk.st.expr(h).kind() == slean_term::ExprKind::MVar {
        crate::ensure_mvar(chk, h);
        if chk.ctx.mctx().value(h).is_some() {
            let e = inst(chk, e);
            return strip_mdata(chk, e);
        }
    }
    e
}

/// The head constant's name and the arguments when `e` is an application of a constant.
#[inline]
fn const_app<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<(NameId, crate::SpineArgs)> {
    let (f, args) = clean_spine_small(chk, e);
    let nf = chk.st.expr(f);
    (nf.kind() == slean_term::ExprKind::Const).then_some((NameId(nf.raw_a()), args))
}

/// The constants `evalNat`, `isOffset?` and `reduceNat?` look at.
const NAT_HEADS: [&str; 29] = [
    "Nat.succ",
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
    "Add.add",
    "HAdd.hAdd",
    "Sub.sub",
    "HSub.hSub",
    "Mul.mul",
    "HMul.hMul",
    "Div.div",
    "HDiv.hDiv",
    "Mod.mod",
    "HMod.hMod",
    "Pow.pow",
    "HPow.hPow",
    "NatPow.pow",
    "OfNat.ofNat",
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
    let h = crate::NatHeads::from_entries(NAT_HEADS.iter().map(|&d| (name(chk, d), d)));
    let hit = h.get(c);
    C::set_nat_heads(chk, h);
    hit
}

fn is_const<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str) -> bool {
    let n = name(chk, dotted);
    let e = matched(chk, e);
    matches!(chk.st.expr_view(e), ExprView::Const(c, _) if c == n)
}

/// `let_expr inst _ i ← e`: `e` is `inst` applied to `arity` arguments, the last one `i`.
fn app_of<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    dotted: &'static str,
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
        "OfNat" => app_of(chk, i, "instOfNatNat", 1).is_some(),
        "Add" => is_const(chk, i, "instAddNat"),
        "Sub" => is_const(chk, i, "instSubNat"),
        "Mul" => is_const(chk, i, "instMulNat"),
        "Div" => is_const(chk, i, "Nat.instDiv"),
        "Mod" => is_const(chk, i, "Nat.instMod"),
        "NatPow" => is_const(chk, i, "instNatPowNat"),
        "Pow" => app_of(chk, i, "instPowNat", 2).is_some_and(|a| is_inst(chk, "NatPow", a[1])),
        "HAdd" => app_of(chk, i, "instHAdd", 2).is_some_and(|a| is_inst(chk, "Add", a[1])),
        "HSub" => app_of(chk, i, "instHSub", 2).is_some_and(|a| is_inst(chk, "Sub", a[1])),
        "HMul" => app_of(chk, i, "instHMul", 2).is_some_and(|a| is_inst(chk, "Mul", a[1])),
        "HDiv" => app_of(chk, i, "instHDiv", 2).is_some_and(|a| is_inst(chk, "Div", a[1])),
        "HMod" => app_of(chk, i, "instHMod", 2).is_some_and(|a| is_inst(chk, "Mod", a[1])),
        "HPow" => app_of(chk, i, "instHPow", 3).is_some_and(|a| is_inst(chk, "Pow", a[2])),
        _ => false,
    }
}

/// `evalNat e` (structural instance tests): none past an exponent `checkExponent` refuses.
pub(crate) fn eval_nat<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<BigUint>> {
    let mut over = false;
    let v = eval_nat_core(chk, e, &mut over);
    if over {
        return Ok(None);
    }
    Ok(v)
}

/// `checkExponent n`: `n` within `exponentiation.threshold` and 32 bits, else `None` and Meta's
/// warning.
fn check_exponent<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: &BigUint) -> Option<u32> {
    let th = C::exponent_threshold(chk);
    let k = u32::try_from(n).ok().filter(|&k| u64::from(k) <= th);
    if k.is_none() {
        C::warn_unevaluated(chk, crate::Unevaluated::Exponent, &n.to_u64_digits());
    }
    k
}

/// `checkShiftLeft a n` for a nonzero `a`: `n` within `shiftLeft.threshold` and 32 bits, else
/// `None` and Meta's warning.
fn check_shift_left<C: ArenaCtx>(chk: &mut Checker<'_, C>, n: &BigUint) -> Option<u32> {
    let th = C::shift_left_threshold(chk);
    let k = u32::try_from(n).ok().filter(|&k| u64::from(k) <= th);
    if k.is_none() {
        C::warn_unevaluated(chk, crate::Unevaluated::ShiftLeft, &n.to_u64_digits());
    }
    k
}

/// [`eval_nat`]'s evaluation: `over` set when an exponent is refused.
fn eval_nat_core<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    over: &mut bool,
) -> Option<BigUint> {
    let e = matched(chk, e);
    match chk.st.expr_view(e) {
        ExprView::NatSmall(n) => return Some(BigUint::from(n)),
        ExprView::NatBig(n) => return Some(chk.st.nat(n).clone()),
        ExprView::Const(c, _) => {
            return (c == name(chk, "Nat.zero")).then(|| BigUint::from(0u32));
        }
        ExprView::App(..) => {}
        _ => return None,
    }
    let s = nat_head(chk, e)?;
    let (_, a) = const_app(chk, e)?;
    let bin = |chk: &mut Checker<'_, C>,
               over: &mut bool,
               x: ExprId,
               y: ExprId,
               op: fn(BigUint, BigUint) -> Option<BigUint>| {
        let x = eval_nat_core(chk, x, over)?;
        let y = eval_nat_core(chk, y, over)?;
        op(x, y)
    };
    let add = |x: BigUint, y: BigUint| Some(x + y);
    let sub = |x: BigUint, y: BigUint| Some(if x >= y { x - y } else { BigUint::from(0u32) });
    let mul = |x: BigUint, y: BigUint| Some(x * y);
    let div = |x: BigUint, y: BigUint| {
        Some(if y == BigUint::from(0u32) {
            BigUint::from(0u32)
        } else {
            x / y
        })
    };
    let rem = |x: BigUint, y: BigUint| Some(if y == BigUint::from(0u32) { x } else { x % y });
    let pow = |chk: &mut Checker<'_, C>, over: &mut bool, b: ExprId, n: ExprId| {
        let n = eval_nat_core(chk, n, over)?;
        let Some(k) = check_exponent(chk, &n) else {
            *over = true;
            return None;
        };
        let b = eval_nat_core(chk, b, over)?;
        if b > BigUint::from(1u32)
            && k != 0
            && (b.bits() as usize).div_ceil(8) > MAX_META_NAT_BYTES / (k as usize)
        {
            *over = true;
            return None;
        }
        Some(b.pow(k))
    };
    match (s, a.len()) {
        ("OfNat.ofNat", 3) => {
            if !is_inst(chk, "OfNat", a[2]) {
                return None;
            }
            eval_nat_core(chk, a[1], over)
        }
        ("Nat.succ", 1) => Some(eval_nat_core(chk, a[0], over)? + 1u32),
        ("Nat.add", 2) => bin(chk, over, a[0], a[1], add),
        ("Add.add", 4) if is_inst(chk, "Add", a[1]) => bin(chk, over, a[2], a[3], add),
        ("HAdd.hAdd", 6) if is_inst(chk, "HAdd", a[3]) => bin(chk, over, a[4], a[5], add),
        ("Nat.sub", 2) => bin(chk, over, a[0], a[1], sub),
        ("Sub.sub", 4) if is_inst(chk, "Sub", a[1]) => bin(chk, over, a[2], a[3], sub),
        ("HSub.hSub", 6) if is_inst(chk, "HSub", a[3]) => bin(chk, over, a[4], a[5], sub),
        ("Nat.mul", 2) => bin(chk, over, a[0], a[1], mul),
        ("Mul.mul", 4) if is_inst(chk, "Mul", a[1]) => bin(chk, over, a[2], a[3], mul),
        ("HMul.hMul", 6) if is_inst(chk, "HMul", a[3]) => bin(chk, over, a[4], a[5], mul),
        ("Nat.div", 2) => bin(chk, over, a[0], a[1], div),
        ("Div.div", 4) if is_inst(chk, "Div", a[1]) => bin(chk, over, a[2], a[3], div),
        ("HDiv.hDiv", 6) if is_inst(chk, "HDiv", a[3]) => bin(chk, over, a[4], a[5], div),
        ("Nat.mod", 2) => bin(chk, over, a[0], a[1], rem),
        ("Mod.mod", 4) if is_inst(chk, "Mod", a[1]) => bin(chk, over, a[2], a[3], rem),
        ("HMod.hMod", 6) if is_inst(chk, "HMod", a[3]) => bin(chk, over, a[4], a[5], rem),
        ("Nat.pow", 2) => pow(chk, over, a[0], a[1]),
        ("NatPow.pow", 4) if is_inst(chk, "NatPow", a[1]) => pow(chk, over, a[2], a[3]),
        ("Pow.pow", 5) if is_inst(chk, "Pow", a[2]) => pow(chk, over, a[3], a[4]),
        ("HPow.hPow", 6) if is_inst(chk, "HPow", a[3]) => pow(chk, over, a[4], a[5]),
        _ => None,
    }
}

/// `matchesInstance i inst`: `isDefEq i inst` at `instances` transparency in a new metavariable
/// context depth (`withNewMCtxDepth (allowLevelAssignments := false)`, nothing outside assigned).
pub(crate) fn matches_instance<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    i: ExprId,
    inst_e: ExprId,
) -> R<bool> {
    let i = inst(chk, i);
    // `withNewMCtxDepth (withTransparency .instances (isDefEq e inst))`: Meta's `isDefEq`, which
    // takes the generator's names as Meta's does.
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    if chk.st.expr(i).has_mvar() {
        let frozen = chk.ctx.mctx_mut().freeze();
        let (depth, la) = {
            let m = chk.ctx.mctx_mut();
            let prev = (m.depth, m.level_assign_depth);
            m.depth = prev.0 + 1;
            m.level_assign_depth = prev.0 + 1;
            prev
        };
        let r = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, i, inst_e));
        {
            let m = chk.ctx.mctx_mut();
            m.thaw(frozen);
            m.depth = depth;
            m.level_assign_depth = la;
            m.def_eq_trans.clear();
        }
        return r;
    }
    // The same check again in the question: the answer is the same (no metavariable, the same
    // environment), and so are the names Meta's would take, those of its binders and telescopes;
    // the computations it made on misses of Meta's caches hit there now, taking none. Its
    // `isDefEq` empties `defEqPerm` (`resetDefEqPermCaches`) and leaves there what its run cached,
    // the same pairs again: the replay leaves them too.
    let key = (i, inst_e, cfg.lean_key());
    if let Some((r, names, perm)) = chk.ctx.mctx().match_memo.get(&key).cloned() {
        let m = chk.ctx.mctx_mut();
        m.def_eq_perm = (*perm).clone();
        for _ in 0..names {
            m.skip_name();
        }
        return Ok(r);
    }
    let (idx, miss) = (chk.ctx.mctx().ngen.idx, chk.ctx.mctx().miss_names);
    let r = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, i, inst_e))?;
    let m = chk.ctx.mctx_mut();
    // Recorded where its names are counted: not inside a computation that takes none, nor inside
    // a miss of Meta's caches (whose names the replay would count twice).
    if m.miss_depth == 0 && m.silent == 0 {
        let names = (m.ngen.idx - idx) - (m.miss_names - miss);
        let perm = std::rc::Rc::new(m.def_eq_perm.clone());
        m.match_memo.insert(key, (r, names, perm));
    }
    Ok(r)
}

fn nat_ty(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, "Nat");
    let ls = chk.st.intern_levels(&[]);
    chk.st.mk_const(n, ls)
}

fn zero_levels(chk: &mut Checker<'_, impl ArenaCtx>, k: usize) -> slean_term::LevelsId {
    let z = chk.st.intern_level(LevelView::Zero);
    chk.st.intern_levels(&vec![z; k])
}

/// `Nat.mkInstAdd`
pub(crate) fn mk_inst_add(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, "instAddNat");
    let ls = chk.st.intern_levels(&[]);
    chk.st.mk_const(n, ls)
}

/// `Nat.mkInstHAdd`
pub(crate) fn mk_inst_hadd(chk: &mut Checker<'_, impl ArenaCtx>) -> ExprId {
    let n = name(chk, "instHAdd");
    let ls = zero_levels(chk, 1);
    let f = chk.st.mk_const(n, ls);
    let t = nat_ty(chk);
    let a = mk_inst_add(chk);
    chk.st.mk_apps(f, &[t, a])
}

/// `mkNatLit n`: `OfNat.ofNat Nat n (instOfNatNat n)`.
pub(crate) fn mk_nat_lit(chk: &mut Checker<'_, impl ArenaCtx>, v: &BigUint) -> ExprId {
    let r = chk.st.mk_nat_lit(v);
    let ofnat = name(chk, "OfNat.ofNat");
    let ls = zero_levels(chk, 1);
    let f = chk.st.mk_const(ofnat, ls);
    let t = nat_ty(chk);
    let i = name(chk, "instOfNatNat");
    let ls0 = chk.st.intern_levels(&[]);
    let ic = chk.st.mk_const(i, ls0);
    let inst_e = chk.st.mk_app(ic, r);
    chk.st.mk_apps(f, &[t, r, inst_e])
}

/// `mkNatAdd a b`
/// `mkNatAdd e (toExpr k)`: `e + k` as `HAdd.hAdd` of a literal `OfNat.ofNat`.
pub fn mk_nat_add_lit(chk: &mut Checker<'_, impl ArenaCtx>, e: ExprId, k: u64) -> ExprId {
    let lit = mk_nat_lit(chk, &BigUint::from(k));
    mk_nat_add(chk, e, lit)
}

fn mk_nat_add(chk: &mut Checker<'_, impl ArenaCtx>, a: ExprId, b: ExprId) -> ExprId {
    let n = name(chk, "HAdd.hAdd");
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
) -> R<Option<(ExprId, BigUint)>> {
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
    let add = |chk: &mut Checker<'_, C>, x: ExprId, y: ExprId| -> R<Option<(ExprId, BigUint)>> {
        let Some(v) = eval_nat(chk, y)? else {
            return Ok(None);
        };
        let (s, k) = get_offset(chk, x)?;
        Ok(Some((s, k + v)))
    };
    match (s, a.len()) {
        ("Nat.succ", 1) => {
            let (s, k) = get_offset(chk, a[0])?;
            Ok(Some((s, k + 1u32)))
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
fn get_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<(ExprId, BigUint)> {
    Ok(is_offset(chk, e)?.unwrap_or((e, BigUint::from(0u32))))
}

/// `mkOffset e k`
fn mk_offset<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, k: BigUint) -> R<ExprId> {
    Ok(if k == BigUint::from(0u32) {
        e
    } else if eval_nat(chk, e)?.is_some_and(|v| v == BigUint::from(0u32)) {
        mk_nat_lit(chk, &k)
    } else {
        let lit = mk_nat_lit(chk, &k);
        mk_nat_add(chk, e, lit)
    })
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
            None => match eval_nat(chk, t)? {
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
        None => match eval_nat(chk, s)? {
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
                None => match eval_nat(chk, t)? {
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
fn with_nat_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, a: ExprId) -> R<Option<BigUint>> {
    if !chk.st.expr(a).has_expr_mvar() && chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = inst(chk, a);
    if chk.st.expr(a).has_expr_mvar() || chk.st.expr(a).has_fvar() {
        return Ok(None);
    }
    let a = chk.whnf(a)?;
    Ok(match chk.st.expr_view(a) {
        ExprView::Const(c, _) if c == name(chk, "Nat.zero") => Some(BigUint::from(0u32)),
        ExprView::NatSmall(n) => Some(BigUint::from(n)),
        ExprView::NatBig(n) => Some(chk.st.nat(n).clone()),
        _ => None,
    })
}

/// `Nat.gcd`
fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    let zero = BigUint::from(0u32);
    while b != zero {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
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
        let r = a + BigUint::from(1u32);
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
    let zero = BigUint::from(0u32);
    let bool_lit = |chk: &mut Checker<'_, C>, v: bool| {
        let n = name(chk, if v { "Bool.true" } else { "Bool.false" });
        let ls = chk.st.intern_levels(&[]);
        chk.st.mk_const(n, ls)
    };
    let small = |b: &BigUint| -> Option<usize> {
        u64::try_from(b).ok().and_then(|v| usize::try_from(v).ok())
    };
    let r = match op {
        "Nat.add" => a + b,
        "Nat.sub" => {
            if a >= b {
                a - b
            } else {
                zero
            }
        }
        "Nat.mul" => a * b,
        "Nat.div" => {
            if b == zero {
                zero
            } else {
                a / b
            }
        }
        "Nat.mod" => {
            if b == zero {
                a
            } else {
                a % b
            }
        }
        "Nat.pow" => {
            let Some(k) = check_exponent(chk, &b) else {
                return Ok(None);
            };
            // Past `MAX_META_NAT_BYTES`, left unreduced without hanging or OOMing.
            if a > BigUint::from(1u32)
                && k != 0
                && (a.bits() as usize).div_ceil(8) > MAX_META_NAT_BYTES / (k as usize)
            {
                return Ok(None);
            }
            a.pow(k)
        }
        "Nat.gcd" => gcd(a, b),
        "Nat.beq" => return Ok(Some(bool_lit(chk, a == b))),
        "Nat.ble" => return Ok(Some(bool_lit(chk, a <= b))),
        "Nat.land" => a & b,
        "Nat.lor" => a | b,
        "Nat.xor" => a ^ b,
        "Nat.shiftLeft" => {
            if a == zero {
                zero
            } else {
                let Some(k) = check_shift_left(chk, &b) else {
                    return Ok(None);
                };
                if (a.bits() as usize).div_ceil(8) + (k as usize) / 8 >= MAX_META_NAT_BYTES {
                    C::record_defeq_stop(chk, crate::DefEqStop::NatShiftLeftTooBig);
                    return slean_kernel::error::decline("Nat.shiftLeft exponent is too big");
                }
                a << (k as usize)
            }
        }
        "Nat.shiftRight" => match small(&b) {
            Some(k) => a >> k,
            None => zero,
        },
        _ => return Ok(None),
    };
    Ok(Some(chk.st.mk_nat_lit(&r)))
}

/// Cap on intermediate/result byte size for Meta `Nat.pow` / `Nat.shiftLeft` reduction (256 MiB):
/// large enough for valid shifts such as `1 <<< (1 << 25)` (4 MiB) and tests above the kernel's
/// default `LEAN_NAT_MAX_SIZE`, while preventing hangs/OOMs on huge raised thresholds.
const MAX_META_NAT_BYTES: usize = 1 << 28;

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
