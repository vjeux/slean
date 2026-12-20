//! Native `grind` / `Sym` structural preprocessing passes and cached Meta queries on
//! `slean-term` and `slean-meta-arena` (spec 027 FR26).

use crate::grind::{SymArenaCache, alpha_key};
use crate::{ArenaCtx, Checker, Transparency, decline};
use slean_kernel::R;
use slean_kernel::level::LevelOps as _;
use slean_term::{ExprId, ExprView, LevelId, LevelView, Local, NameId, Terms as _, TermsMut as _};

/// Bitflags returned by [`scan_flags_in_store`]: whether a term contains subterms that the
/// corresponding `grind` preprocessing pass needs to rewrite.
pub const FLAG_MDATA_OUTSIDE_BINDER: u8 = 1 << 0;
/// Term contains an `Expr::Proj` node (so `foldProjs` has work to do).
pub const FLAG_PROJ: u8 = 1 << 1;
/// Term contains a `Sort` or `Const` whose universe level is not cheaply normalized.
pub const FLAG_UNNORM_LEVEL: u8 = 1 << 2;
/// Term contains a `Lean.Grind.PreMatchCond _` application.
pub const FLAG_PRE_MATCH_COND: u8 = 1 << 3;
/// Term contains a `Lean.Grind.simpMatchDiscrsOnly _ _` application.
pub const FLAG_SIMP_MATCH_DISCRS: u8 = 1 << 4;

/// Interned constant names recognized by [`scan_flags_in_store`].
#[derive(Clone, Copy, Debug)]
pub struct PreprocessNames {
    /// `Lean.Grind.PreMatchCond`
    pub pre_match_cond: NameId,
    /// `Lean.Grind.simpMatchDiscrsOnly`
    pub simp_match_discrs_only: NameId,
}

impl PreprocessNames {
    /// Interns the preprocessing marker names into `st`.
    pub fn intern(st: &mut Local<'_>) -> Self {
        Self {
            pre_match_cond: st.mk_name_from_dotted("Lean.Grind.PreMatchCond"),
            simp_match_discrs_only: st.mk_name_from_dotted("Lean.Grind.simpMatchDiscrsOnly"),
        }
    }
}

/// Lean's `Level.isAlreadyNormalizedCheap`: `zero`, `param`, `mvar`, or `succ` of one.
#[inline]
fn level_already_normalized_cheap(st: &Local<'_>, mut l: LevelId) -> bool {
    loop {
        match st.level_view(l) {
            LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => return true,
            LevelView::Succ(inner) => l = inner,
            LevelView::Max(_, _) | LevelView::IMax(_, _) => return false,
        }
    }
}

/// Single memoized DAG scan over `e` computing all five [`FLAG_MDATA_OUTSIDE_BINDER`]..
/// [`FLAG_SIMP_MATCH_DISCRS`] flags at once.
///
/// `FLAG_MDATA_OUTSIDE_BINDER` tracks metadata strictly outside `Lam`/`Let` bodies (matching
/// `Lean.Meta.Grind.eraseIrrelevantMData`, which stops at `Lam` and `Let`), whereas `FLAG_PROJ`,
/// `FLAG_UNNORM_LEVEL`, `FLAG_PRE_MATCH_COND`, and `FLAG_SIMP_MATCH_DISCRS` descend everywhere.
pub fn scan_flags_in_store(
    st: &Local<'_>,
    cache: &mut SymArenaCache,
    names: PreprocessNames,
    e: ExprId,
) -> u8 {
    if let Some(&f) = cache.preprocess_flags.get(&e) {
        return f;
    }
    let flags = match st.expr_view(e) {
        ExprView::Sort(u) => {
            if level_already_normalized_cheap(st, u) {
                0
            } else {
                FLAG_UNNORM_LEVEL
            }
        }
        ExprView::Const(_, ls) => {
            let unnorm = st
                .levels(ls)
                .iter()
                .any(|&u| !level_already_normalized_cheap(st, u));
            if unnorm { FLAG_UNNORM_LEVEL } else { 0 }
        }
        ExprView::MData(_, x) => {
            FLAG_MDATA_OUTSIDE_BINDER | scan_flags_in_store(st, cache, names, x)
        }
        ExprView::Proj(_, _, x) => FLAG_PROJ | scan_flags_in_store(st, cache, names, x),
        ExprView::App(f, a) => {
            let mut fl =
                scan_flags_in_store(st, cache, names, f) | scan_flags_in_store(st, cache, names, a);
            // Match `PreMatchCond p` (arity 1) and `simpMatchDiscrsOnly α e` (arity 2).
            match st.expr_view(f) {
                ExprView::Const(n, _) if n == names.pre_match_cond => {
                    fl |= FLAG_PRE_MATCH_COND;
                }
                ExprView::App(ff, _) => {
                    if let ExprView::Const(n, _) = st.expr_view(ff)
                        && n == names.simp_match_discrs_only
                    {
                        fl |= FLAG_SIMP_MATCH_DISCRS;
                    }
                }
                _ => {}
            }
            fl
        }
        ExprView::Pi(_, d, b, _) => {
            scan_flags_in_store(st, cache, names, d) | scan_flags_in_store(st, cache, names, b)
        }
        ExprView::Lam(_, d, b, _) => {
            // `eraseIrrelevantMData` stops at `Lam` — mask out `FLAG_MDATA_OUTSIDE_BINDER`.
            (scan_flags_in_store(st, cache, names, d) | scan_flags_in_store(st, cache, names, b))
                & !FLAG_MDATA_OUTSIDE_BINDER
        }
        ExprView::Let(_, d, v, b, _) => {
            // `eraseIrrelevantMData` stops at `Let` — mask out `FLAG_MDATA_OUTSIDE_BINDER`.
            (scan_flags_in_store(st, cache, names, d)
                | scan_flags_in_store(st, cache, names, v)
                | scan_flags_in_store(st, cache, names, b))
                & !FLAG_MDATA_OUTSIDE_BINDER
        }
        _ => 0,
    };
    cache.preprocess_flags.insert(e, flags);
    flags
}

/// Native `Lean.Meta.Grind.eraseIrrelevantMData` on `slean-term`: strips `MData` outside `Lam`
/// and `Let`, skipping in O(1) when [`FLAG_MDATA_OUTSIDE_BINDER`] is unset.
pub fn erase_irrelevant_mdata_in_store(
    st: &mut Local<'_>,
    cache: &mut SymArenaCache,
    names: PreprocessNames,
    e: ExprId,
) -> ExprId {
    if scan_flags_in_store(st, cache, names, e) & FLAG_MDATA_OUTSIDE_BINDER == 0 {
        return e;
    }
    if let Some(&r) = cache.erased_mdata.get(&e) {
        return r;
    }
    let r = match st.expr_view(e) {
        ExprView::Lam(..) | ExprView::Let(..) => e,
        ExprView::MData(_, x) => erase_irrelevant_mdata_in_store(st, cache, names, x),
        ExprView::App(f, a) => {
            let f2 = erase_irrelevant_mdata_in_store(st, cache, names, f);
            let a2 = erase_irrelevant_mdata_in_store(st, cache, names, a);
            if f2 == f && a2 == a {
                e
            } else {
                st.mk_app(f2, a2)
            }
        }
        ExprView::Pi(n, d, b, bi) => {
            let d2 = erase_irrelevant_mdata_in_store(st, cache, names, d);
            let b2 = erase_irrelevant_mdata_in_store(st, cache, names, b);
            if d2 == d && b2 == b {
                e
            } else {
                st.mk_pi(n, d2, b2, bi)
            }
        }
        ExprView::Proj(s, i, x) => {
            let x2 = erase_irrelevant_mdata_in_store(st, cache, names, x);
            if x2 == x { e } else { st.mk_proj(s, i, x2) }
        }
        _ => e,
    };
    cache.erased_mdata.insert(e, r);
    r
}

/// Native `Lean.Meta.Sym.normalizeLevels` using Lean's exact `Level.normalize` ordering
/// (`crate::level::normalize`, `src/Lean/Level.lean`), skipping in O(1) when
/// [`FLAG_UNNORM_LEVEL`] is unset.
pub fn normalize_levels<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cache: &mut SymArenaCache,
    names: PreprocessNames,
    e: ExprId,
) -> ExprId {
    if scan_flags_in_store(&chk.st, cache, names, e) & FLAG_UNNORM_LEVEL == 0 {
        return e;
    }
    if let Some(&r) = cache.norm_levels.get(&e) {
        return r;
    }
    let r = match chk.st.expr_view(e) {
        ExprView::Sort(u) => {
            let u2 = crate::level::normalize(chk, u);
            if u2 == u { e } else { chk.st.mk_sort(u2) }
        }
        ExprView::Const(c, ls) => {
            let orig: Vec<LevelId> = chk.st.levels(ls).to_vec();
            let mut changed = false;
            let mut out = Vec::with_capacity(orig.len());
            for u in orig {
                let u2 = crate::level::normalize(chk, u);
                if u2 != u {
                    changed = true;
                }
                out.push(u2);
            }
            if !changed {
                e
            } else {
                let ls2 = chk.st.intern_levels(&out);
                chk.st.mk_const(c, ls2)
            }
        }
        ExprView::App(f, a) => {
            let f2 = normalize_levels(chk, cache, names, f);
            let a2 = normalize_levels(chk, cache, names, a);
            if f2 == f && a2 == a {
                e
            } else {
                chk.st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, d, b, bi) => {
            let d2 = normalize_levels(chk, cache, names, d);
            let b2 = normalize_levels(chk, cache, names, b);
            if d2 == d && b2 == b {
                e
            } else {
                chk.st.mk_lam(n, d2, b2, bi)
            }
        }
        ExprView::Pi(n, d, b, bi) => {
            let d2 = normalize_levels(chk, cache, names, d);
            let b2 = normalize_levels(chk, cache, names, b);
            if d2 == d && b2 == b {
                e
            } else {
                chk.st.mk_pi(n, d2, b2, bi)
            }
        }
        ExprView::Let(n, d, v, b, nondep) => {
            let d2 = normalize_levels(chk, cache, names, d);
            let v2 = normalize_levels(chk, cache, names, v);
            let b2 = normalize_levels(chk, cache, names, b);
            if d2 == d && v2 == v && b2 == b {
                e
            } else {
                chk.st.mk_let(n, d2, v2, b2, nondep)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = normalize_levels(chk, cache, names, x);
            if x2 == x { e } else { chk.st.mk_mdata(m, x2) }
        }
        ExprView::Proj(s, i, x) => {
            let x2 = normalize_levels(chk, cache, names, x);
            if x2 == x { e } else { chk.st.mk_proj(s, i, x2) }
        }
        _ => e,
    };
    cache.norm_levels.insert(e, r);
    r
}

/// Store-only `normalizeLevels` helper (used by unit tests without a [`Checker`]).
pub fn normalize_levels_in_store(
    st: &mut Local<'_>,
    cache: &mut SymArenaCache,
    names: PreprocessNames,
    e: ExprId,
) -> ExprId {
    if scan_flags_in_store(st, cache, names, e) & FLAG_UNNORM_LEVEL == 0 {
        return e;
    }
    if let Some(&r) = cache.norm_levels.get(&e) {
        return r;
    }
    let r = match st.expr_view(e) {
        ExprView::Sort(u) => {
            let u2 = st.normalize(u);
            if u2 == u { e } else { st.mk_sort(u2) }
        }
        ExprView::Const(c, ls) => {
            let orig: Vec<LevelId> = st.levels(ls).to_vec();
            let mut changed = false;
            let mut out = Vec::with_capacity(orig.len());
            for u in orig {
                let u2 = st.normalize(u);
                if u2 != u {
                    changed = true;
                }
                out.push(u2);
            }
            if !changed {
                e
            } else {
                let ls2 = st.intern_levels(&out);
                st.mk_const(c, ls2)
            }
        }
        ExprView::App(f, a) => {
            let f2 = normalize_levels_in_store(st, cache, names, f);
            let a2 = normalize_levels_in_store(st, cache, names, a);
            if f2 == f && a2 == a {
                e
            } else {
                st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, d, b, bi) => {
            let d2 = normalize_levels_in_store(st, cache, names, d);
            let b2 = normalize_levels_in_store(st, cache, names, b);
            if d2 == d && b2 == b {
                e
            } else {
                st.mk_lam(n, d2, b2, bi)
            }
        }
        ExprView::Pi(n, d, b, bi) => {
            let d2 = normalize_levels_in_store(st, cache, names, d);
            let b2 = normalize_levels_in_store(st, cache, names, b);
            if d2 == d && b2 == b {
                e
            } else {
                st.mk_pi(n, d2, b2, bi)
            }
        }
        ExprView::Let(n, d, v, b, nondep) => {
            let d2 = normalize_levels_in_store(st, cache, names, d);
            let v2 = normalize_levels_in_store(st, cache, names, v);
            let b2 = normalize_levels_in_store(st, cache, names, b);
            if d2 == d && v2 == v && b2 == b {
                e
            } else {
                st.mk_let(n, d2, v2, b2, nondep)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = normalize_levels_in_store(st, cache, names, x);
            if x2 == x { e } else { st.mk_mdata(m, x2) }
        }
        ExprView::Proj(s, i, x) => {
            let x2 = normalize_levels_in_store(st, cache, names, x);
            if x2 == x { e } else { st.mk_proj(s, i, x2) }
        }
        _ => e,
    };
    cache.norm_levels.insert(e, r);
    r
}

/// Native `Meta.inferType e` cached in [`SymArenaCache`] under `(epoch, alpha_key(e))`.
pub fn infer_type_cached<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cache: &mut SymArenaCache,
    epoch: u64,
    e: ExprId,
) -> R<ExprId> {
    let ke = alpha_key(&mut chk.st, &mut cache.alpha_of, e);
    if let Some(&ty) = cache.infer_type.get(&(epoch, ke)) {
        return Ok(ty);
    }
    let ty = crate::infer::infer_type(chk, e)?;
    cache.infer_type.insert((epoch, ke), ty);
    Ok(ty)
}

/// Native `Meta.getLevel ty` cached in [`SymArenaCache`] under `(epoch, alpha_key(ty))`.
pub fn get_level_cached<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cache: &mut SymArenaCache,
    epoch: u64,
    ty: ExprId,
) -> R<LevelId> {
    let kt = alpha_key(&mut chk.st, &mut cache.alpha_of, ty);
    if let Some(&u) = cache.get_level.get(&(epoch, kt)) {
        return Ok(u);
    }
    let t = crate::infer::infer_type(chk, ty)?;
    let w = chk.whnf(t)?;
    let ExprView::Sort(u) = chk.st.expr_view(w) else {
        return decline("getLevel: sort expected");
    };
    cache.get_level.insert((epoch, kt), u);
    Ok(u)
}

/// Native `Lean.Meta.Grind.hasSameType a b` (`inferType a`, `inferType b`, `isDefEqD ta tb`) on
/// `slean-meta-arena`, with O(1) alpha-key cache and O(1) `ta == tb` fast path.
///
/// Caller guarantees `a` and `b` carry no metavariables (so the verdict is pure and makes no
/// metavariable assignments).
pub fn has_same_type_cached<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cache: &mut SymArenaCache,
    epoch: u64,
    a: ExprId,
    b: ExprId,
) -> R<bool> {
    let ka = alpha_key(&mut chk.st, &mut cache.alpha_of, a);
    let kb = alpha_key(&mut chk.st, &mut cache.alpha_of, b);
    if ka == kb {
        return Ok(true);
    }
    let pair = if ka.0 <= kb.0 {
        (epoch, ka, kb)
    } else {
        (epoch, kb, ka)
    };
    if let Some(&ans) = cache.has_same_type.get(&pair) {
        return Ok(ans);
    }
    let ta = infer_type_cached(chk, cache, epoch, a)?;
    let tb = infer_type_cached(chk, cache, epoch, b)?;
    let kta = alpha_key(&mut chk.st, &mut cache.alpha_of, ta);
    let ktb = alpha_key(&mut chk.st, &mut cache.alpha_of, tb);
    if kta == ktb {
        cache.has_same_type.insert(pair, true);
        return Ok(true);
    }
    if chk.st.expr(ta).has_mvar() || chk.st.expr(tb).has_mvar() {
        return decline("hasSameType: inferred type has mvars");
    }
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Default;
    let ans = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, ta, tb))?;
    cache.has_same_type.insert(pair, ans);
    Ok(ans)
}

/// Native `Lean.Meta.Sym.isDefEqI a b` (`isDefEq` at `Transparency::Instances`) on
/// `slean-meta-arena`, cached in [`SymArenaCache`] under `(epoch, alpha_a, alpha_b)`.
///
/// Caller guarantees `a` and `b` carry no metavariables.
pub fn is_def_eq_i_cached<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    cache: &mut SymArenaCache,
    epoch: u64,
    a: ExprId,
    b: ExprId,
) -> R<bool> {
    let ka = alpha_key(&mut chk.st, &mut cache.alpha_of, a);
    let kb = alpha_key(&mut chk.st, &mut cache.alpha_of, b);
    if ka == kb {
        return Ok(true);
    }
    let pair = (epoch, ka, kb);
    if let Some(&ans) = cache.def_eq_i.get(&pair) {
        return Ok(ans);
    }
    let mut cfg = chk.ctx.config();
    cfg.transparency = Transparency::Instances;
    let ans = C::with_config(chk, cfg, |chk| crate::defeq::is_def_eq(chk, a, b))?;
    cache.def_eq_i.insert(pair, ans);
    Ok(ans)
}
