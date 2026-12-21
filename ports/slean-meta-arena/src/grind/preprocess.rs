//! Native `grind` / `Sym` structural preprocessing passes and cached Meta queries on
//! `slean-term` and `slean-meta-arena` (spec 027 FR26), and the definitional passes grind's
//! preprocessor runs on a fact (spec 027 FR45).

use crate::grind::{SymArenaCache, alpha_key};
use crate::simp::{SimpHost, SimpThrow};
use crate::synth::{BindingFlags, Bound};
use crate::{ArenaCtx, Checker, Transparency, decline};
use rustc_hash::FxHashMap;
use slean_kernel::R;
use slean_kernel::level::LevelOps as _;
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelView, LevelsId, Local, NameId, Terms as _,
    TermsMut as _,
};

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

// ---------------------------------------------------------------------------------------------
// `preprocessImpl`'s definitional passes on `simp`'s result (Lean v4.36.0's
// `src/Lean/Meta/Tactic/Grind/Simp.lean`), `preprocessLight`'s and `markProof`'s, on the engine's
// terms (spec 027 FR45): `Sym.unfoldReducible`, `abstractNestedProofs`,
// `markNestedSubsingletons`, `eraseIrrelevantMData` and `Sym.normalizeLevels`; `foldProjs`, on a
// term with kernel projections, is Lean's.

/// Lean's side of the passes: the steps they hand to Lean's code.
pub trait PreprocessHost: SimpHost {
    /// `mkAuxTheorem type proof (zetaDelta := true) (cache := cache)` (Lean v4.36.0's
    /// `src/Lean/Meta/Closure.lean`, `abstractProof`'s last step) run by Lean at the binders the
    /// engine is under: the auxiliary theorem applied to the closure's arguments.
    fn pre_mk_aux_theorem(
        chk: &mut Checker<'_, Self>,
        ty: ExprId,
        proof: ExprId,
        cache: bool,
    ) -> R<ExprId>;

    /// `Sym.foldProjs e` (Lean v4.36.0's `src/Lean/Meta/Sym/SymM.lean`) run by Lean on a term
    /// with kernel projections: each one folded into an application of its projection function.
    fn pre_fold_projs(chk: &mut Checker<'_, Self>, e: ExprId) -> R<ExprId>;

    /// Whether the environment the question found holds `n` (`Environment.contains`).
    fn pre_env_contains(chk: &mut Checker<'_, Self>, n: NameId) -> bool;

    /// `withoutExporting k`: `k` with the environment's private declarations visible.
    fn pre_without_exporting<T>(
        chk: &mut Checker<'_, Self>,
        k: impl FnOnce(&mut Checker<'_, Self>) -> R<T>,
    ) -> R<T>;
}

/// The heartbeats a `checkSystem` point of the passes charges (a `transform` visit, an
/// `abstractNestedProofs` visit): about what the Obj ports allocated there (DIFFERENCES.md,
/// Heartbeats).
const STEP_HEARTBEATS: u64 = 8;

/// The constants the passes look for.
#[derive(Clone, Copy)]
struct Names {
    nested_proof: NameId,
    nested_decidable: NameId,
    decidable: NameId,
    sorry_ax: NameId,
    eq_match: NameId,
    match_cond: NameId,
}

/// The passes' state in one question: the recursion depth from the caller's and its limit
/// (`withIncRecDepth`), the constants they look for, and their memos.
pub struct Pre {
    depth: u64,
    max_depth: u64,
    names: Names,
    pnames: PreprocessNames,
    /// `eraseIrrelevantMData`'s and `normalizeLevels`' structural memos.
    structural: SymArenaCache,
    /// `isUnfoldReducibleCandidate`, by constant.
    candidates: FxHashMap<NameId, bool>,
    /// `isUnfoldReducibleTarget`, by term.
    targets: FxHashMap<ExprId, bool>,
    /// `hasSorry`, by term.
    sorry: FxHashMap<ExprId, bool>,
}

impl Pre {
    /// The passes' state at the caller's recursion depth.
    pub fn new<C: PreprocessHost>(chk: &mut Checker<'_, C>) -> Pre {
        let (depth, max) = C::simp_rec_depth(chk);
        let names = Names {
            nested_proof: C::static_name(chk, "Lean.Grind.nestedProof"),
            nested_decidable: C::static_name(chk, "Lean.Grind.nestedDecidable"),
            decidable: C::static_name(chk, "Decidable"),
            sorry_ax: C::static_name(chk, "sorryAx"),
            eq_match: C::static_name(chk, "Lean.Grind.EqMatch"),
            match_cond: C::static_name(chk, "Lean.Grind.MatchCond"),
        };
        let pnames = PreprocessNames {
            pre_match_cond: C::static_name(chk, "Lean.Grind.PreMatchCond"),
            simp_match_discrs_only: C::static_name(chk, "Lean.Grind.simpMatchDiscrsOnly"),
        };
        Pre {
            depth,
            max_depth: if max == 0 { u64::MAX - 1 } else { max },
            names,
            pnames,
            structural: SymArenaCache::default(),
            candidates: FxHashMap::default(),
            targets: FxHashMap::default(),
            sorry: FxHashMap::default(),
        }
    }
}

/// `preprocessImpl`'s passes on `simp`'s result `e`: `instantiateMVars`, `Sym.unfoldReducible`,
/// `abstractNestedProofs`, `markNestedSubsingletons`, `eraseIrrelevantMData`, `foldProjs`,
/// `Sym.normalizeLevels` (its match passes, `canon` and `shareCommon` are Lean's): the term, and
/// the match gadgets it holds ([`FLAG_PRE_MATCH_COND`], [`FLAG_SIMP_MATCH_DISCRS`]), which those
/// later passes look for.
pub fn post_simp<C: PreprocessHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<(ExprId, u8)> {
    let mut pre = Pre::new(chk);
    let e = crate::inst(chk, e);
    let e = unfold_reducible(chk, &mut pre, e)?;
    let e = abstract_nested_proofs(chk, &mut pre, e)?;
    let mut cache = FxHashMap::default();
    let e = mark_visit(chk, &mut pre, &mut cache, e)?;
    let e = structural_tail(chk, &mut pre, e)?;
    let flags = scan_flags_in_store(&chk.st, &mut pre.structural, pre.pnames, e)
        & (FLAG_PRE_MATCH_COND | FLAG_SIMP_MATCH_DISCRS);
    Ok((e, flags))
}

/// `preprocessLight`'s passes on `e`: `instantiateMVars`, `Sym.unfoldReducible`,
/// `markNestedSubsingletons`, `eraseIrrelevantMData`, `foldProjs`, `Sym.normalizeLevels` (its
/// `canon` and `shareCommon` are Lean's).
pub fn light<C: PreprocessHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let mut pre = Pre::new(chk);
    let e = crate::inst(chk, e);
    let e = unfold_reducible(chk, &mut pre, e)?;
    let mut cache = FxHashMap::default();
    let e = mark_visit(chk, &mut pre, &mut cache, e)?;
    structural_tail(chk, &mut pre, e)
}

/// `markNestedSubsingletons e`.
pub fn mark_nested_subsingletons<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<ExprId> {
    let mut pre = Pre::new(chk);
    let mut cache = FxHashMap::default();
    mark_visit(chk, &mut pre, &mut cache, e)
}

/// `markProof e`'s `markNestedProof e`: `Grind.nestedProof` of `e`'s type, preprocessed as
/// `markNestedSubsingletons.preprocess` does, and `e`.
pub fn mark_proof<C: PreprocessHost>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let mut pre = Pre::new(chk);
    let ty = crate::infer::infer_type(chk, e)?;
    let mut cache = FxHashMap::default();
    let p = mark_preprocess(chk, &mut pre, &mut cache, ty)?;
    Ok(mk_app2(chk, pre.names.nested_proof, p, e))
}

/// `eraseIrrelevantMData`, `foldProjs`, then `Sym.normalizeLevels`: each a no-op on a term
/// without metadata outside binders, kernel projections or unnormalized levels.
fn structural_tail<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<ExprId> {
    let e = erase_irrelevant_mdata_in_store(&mut chk.st, &mut pre.structural, pre.pnames, e);
    let e = fold_projs(chk, pre, e)?;
    Ok(normalize_levels(chk, &mut pre.structural, pre.pnames, e))
}

/// `mkApp2 (mkConst c) a b`
fn mk_app2<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameId, a: ExprId, b: ExprId) -> ExprId {
    let f = chk.st.mk_const(c, LevelsId::EMPTY);
    chk.st.mk_apps(f, &[a, b])
}

/// `withIncRecDepth`: one level deeper than the caller's, Lean's exception at `maxRecDepth`.
fn with_depth<C: PreprocessHost, T>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    f: impl FnOnce(&mut Checker<'_, C>, &mut Pre) -> R<T>,
) -> R<T> {
    if pre.depth == pre.max_depth {
        return Err(C::simp_throw(chk, SimpThrow::MaxRecDepth));
    }
    pre.depth += 1;
    let r = f(chk, pre);
    pre.depth -= 1;
    r
}

/// `checkSystem place`: Lean's exception past the elaboration's `maxHeartbeats`.
fn check_system<C: PreprocessHost>(chk: &mut Checker<'_, C>, place: &'static str) -> R<()> {
    C::simp_check_system(chk, STEP_HEARTBEATS, place)
}

/// The local context and local instances binders opened since [`Scope::enter`], closed by
/// [`Scope::leave`].
struct Scope {
    open: usize,
    insts: usize,
}

impl Scope {
    fn enter<C: ArenaCtx>(chk: &mut Checker<'_, C>) -> Scope {
        Scope {
            open: chk.ctx.mctx().open_locals.len(),
            insts: C::local_instances(chk).len(),
        }
    }

    fn leave<C: ArenaCtx>(self, chk: &mut Checker<'_, C>) {
        C::local_instances(chk).truncate(self.insts);
        chk.ctx.mctx_mut().open_locals.truncate(self.open);
    }
}

/// A fresh variable `mkFreshFVarId` names (with `value`, a `let`'s), in the local context of the
/// metavariables made and the terms handed to Lean under it.
fn open_local<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    bi: BinderInfo,
    value: Option<ExprId>,
) -> ExprId {
    let x = crate::fresh_local(chk, n, ty, bi, value);
    let c = crate::assign::lctx_code(chk, x).expect("a binder's variable");
    chk.ctx.mctx_mut().open_locals.push(c);
    x
}

/// `withLocalDecl n bi ty` (`withLetDecl n ty value` for a `let`): [`open_local`], then
/// `withNewFVar`'s `isClass?`.
fn with_local_decl<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    n: NameId,
    ty: ExprId,
    bi: BinderInfo,
    value: Option<ExprId>,
) -> R<ExprId> {
    let x = open_local(chk, n, ty, bi, value);
    crate::synth::with_new_local_instances(chk, &[x], 0)?;
    Ok(x)
}

/// `mkLambdaFVars`/`mkForallFVars`/`mkLetFVars xs e` (`isLambda` with `lambda`): `elimMVarDeps xs
/// e`, then `mkBinding`.
fn mk_binding<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    lambda: bool,
    xs: &[ExprId],
    bound: impl Fn(usize) -> Bound,
    e: ExprId,
    flags: BindingFlags,
) -> R<ExprId> {
    if xs.is_empty() {
        return Ok(e);
    }
    let e = crate::assign::elim_mvar_deps(chk, xs, e)?;
    crate::synth::mk_binding_of(chk, lambda, xs, bound, e, flags)
}

/// `e.isAtomic`
fn is_atomic<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(
        chk.st.expr_view(e),
        ExprView::Const(..)
            | ExprView::Sort(_)
            | ExprView::BVar(_)
            | ExprView::NatSmall(_)
            | ExprView::NatBig(_)
            | ExprView::Str(_)
            | ExprView::MVar(_)
            | ExprView::FVar(_)
    )
}

/// `e.isAppOf c`: `e`'s head is the constant `c`.
fn is_app_of<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId, c: NameId) -> bool {
    matches!(chk.st.expr_view(chk.st.app_head(e)), ExprView::Const(n, _) if n == c)
}

// ----- `Meta.transform` (Lean v4.36.0's `src/Lean/Meta/Transform.lean`)

/// A `TransformStep` the passes' `pre` takes (none is `.done`).
#[derive(Clone, Copy)]
enum TStep {
    Visit(ExprId),
    Continue(Option<ExprId>),
}

/// The `pre` of one of the passes' `Meta.transform`s (their `post` is the default).
#[derive(Clone, Copy)]
enum TPass {
    /// `Sym.unfoldReducible`: `pre := unfoldReducibleStep`.
    UnfoldReducible,
    /// `zetaReduce` (`zetaDelta`, `zetaHave` and `beta` on): `pre` unfolds a `let` variable at
    /// an application's head; the transform's own variables are those numbered from `own` on
    /// (`decl.index ≥ n`).
    ZetaReduce { own: u32 },
}

/// One `Meta.transform` (`transformWithCache` from an empty cache, `skipConstInApp := false`):
/// its pass, `usedLetOnly`, its cache (`ExprStructEq`: a hash-consed term is its structure) and
/// the values of the `let`s it opened (a `have`'s too).
struct Transform {
    pass: TPass,
    used_let_only: bool,
    cache: FxHashMap<ExprId, ExprId>,
    lets: FxHashMap<ExprId, ExprId>,
}

impl Transform {
    fn new(pass: TPass, used_let_only: bool) -> Transform {
        Transform {
            pass,
            used_let_only,
            cache: FxHashMap::default(),
            lets: FxHashMap::default(),
        }
    }
}

/// `transformWithCache`'s `visit`: the cache, `withIncRecDepth`, `checkSystem "transform"`,
/// `pre`, then the term's parts (`post` is the default, `.done e`).
fn t_visit<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    t: &mut Transform,
    e: ExprId,
) -> R<ExprId> {
    if let Some(&r) = t.cache.get(&e) {
        return Ok(r);
    }
    let r = with_depth(chk, pre, |chk, pre| {
        check_system(chk, "transform")?;
        match t_pre(chk, pre, t, e)? {
            TStep::Visit(e2) => t_visit(chk, pre, t, e2),
            TStep::Continue(e2) => {
                let e = e2.unwrap_or(e);
                match chk.st.expr_view(e) {
                    ExprView::Pi(..) => t_visit_binders(chk, pre, t, e, true),
                    ExprView::Lam(..) => t_visit_binders(chk, pre, t, e, false),
                    ExprView::Let(..) => t_visit_let(chk, pre, t, e),
                    ExprView::App(..) => {
                        let (f, args) = crate::app_spine_small(&chk.st, e);
                        let f2 = t_visit(chk, pre, t, f)?;
                        let mut args2 = crate::SpineArgs::with_capacity(args.len());
                        for &a in &args {
                            args2.push(t_visit(chk, pre, t, a)?);
                        }
                        let e2 = chk.st.mk_apps(f2, &args2);
                        Ok(e2)
                    }
                    ExprView::MData(m, b) => {
                        let b2 = t_visit(chk, pre, t, b)?;
                        Ok(if b2 == b { e } else { chk.st.mk_mdata(m, b2) })
                    }
                    ExprView::Proj(n, i, b) => {
                        let b2 = t_visit(chk, pre, t, b)?;
                        Ok(if b2 == b { e } else { chk.st.mk_proj(n, i, b2) })
                    }
                    _ => Ok(e),
                }
            }
        }
    })?;
    t.cache.insert(e, r);
    Ok(r)
}

/// `visitForall #[] e` (`visitLambda #[] e` unless `pi`): each domain visited, then its variable
/// (`withLocalDecl`), then the body, abstracted again (`mkForallFVars`/`mkLambdaFVars
/// (usedLetOnly := usedLetOnly)`), inside the binders.
fn t_visit_binders<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    t: &mut Transform,
    e: ExprId,
    pi: bool,
) -> R<ExprId> {
    let scope = Scope::enter(chk);
    let r = (|| {
        let mut xs = Vec::new();
        let mut cur = e;
        loop {
            let (n, d, b, bi) = match chk.st.expr_view(cur) {
                ExprView::Pi(n, d, b, bi) if pi => (n, d, b, bi),
                ExprView::Lam(n, d, b, bi) if !pi => (n, d, b, bi),
                _ => break,
            };
            let d = chk.instantiate_rev(d, &xs);
            let d2 = t_visit(chk, pre, t, d)?;
            xs.push(with_local_decl(chk, n, d2, bi, None)?);
            cur = b;
        }
        let body = chk.instantiate_rev(cur, &xs);
        let body2 = t_visit(chk, pre, t, body)?;
        let flags = BindingFlags {
            used_let_only: t.used_let_only,
            ..BindingFlags::DEFAULT
        };
        let e2 = mk_binding(chk, !pi, &xs, |_| Bound::Local, body2, flags)?;
        Ok(e2)
    })();
    scope.leave(chk);
    r
}

/// `visitLet #[] e`: each `let`'s type and value visited, then its variable (`withLetDecl`), then
/// the body, abstracted again (`mkLetFVars (usedLetOnly := usedLetOnly) (generalizeNondepLet :=
/// false)`), inside the binders. A `have`'s variable is declared without its value
/// (`LocalDecl.value?` hides it).
fn t_visit_let<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    t: &mut Transform,
    e: ExprId,
) -> R<ExprId> {
    let scope = Scope::enter(chk);
    let r = (|| {
        let mut xs = Vec::new();
        let mut bounds = Vec::new();
        let mut cur = e;
        while let ExprView::Let(n, ty, v, b, nondep) = chk.st.expr_view(cur) {
            let ty = chk.instantiate_rev(ty, &xs);
            let ty2 = t_visit(chk, pre, t, ty)?;
            let v = chk.instantiate_rev(v, &xs);
            let v2 = t_visit(chk, pre, t, v)?;
            let x = with_local_decl(chk, n, ty2, BinderInfo::Default, (!nondep).then_some(v2))?;
            t.lets.insert(x, v2);
            xs.push(x);
            bounds.push(Bound::Let { value: v2, nondep });
            cur = b;
        }
        let body = chk.instantiate_rev(cur, &xs);
        let body2 = t_visit(chk, pre, t, body)?;
        let flags = BindingFlags {
            used_only: false,
            used_let_only: t.used_let_only,
            eta_reduce: false,
            generalize_nondep_let: false,
        };
        let e2 = mk_binding(chk, true, &xs, |i| bounds[i], body2, flags)?;
        Ok(e2)
    })();
    scope.leave(chk);
    r
}

/// The transform's `pre`.
fn t_pre<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    t: &Transform,
    e: ExprId,
) -> R<TStep> {
    match t.pass {
        // `unfoldReducibleStep e`
        TPass::UnfoldReducible => {
            let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
                return Ok(TStep::Continue(None));
            };
            if !is_unfold_reducible_candidate(chk, pre, c) {
                return Ok(TStep::Continue(None));
            }
            Ok(match chk.unfold_definition_ctx(e)? {
                Some(v) => TStep::Visit(v),
                None => TStep::Continue(None),
            })
        }
        // `let .fvar fvarId := e.getAppFn | .continue; let some value ← unfold? fvarId |
        // .continue; .visit <| (← instantiateMVars value).beta e.getAppArgs`
        TPass::ZetaReduce { own } => {
            let (f, args) = crate::app_spine_small(&chk.st, e);
            let Some(v) = zeta_value(chk, t, own, f) else {
                return Ok(TStep::Continue(None));
            };
            let v = crate::inst(chk, v);
            Ok(TStep::Visit(crate::beta_rev(chk, v, &args, false)))
        }
    }
}

/// `zetaReduce`'s `unfold? fvarId` at `x` (zeta-delta on): a `let`'s value, a `have`'s too where
/// the transform made it (`decl.value? (allowNondep := zetaHave && decl.index ≥ n)`).
fn zeta_value<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    t: &Transform,
    own: u32,
    x: ExprId,
) -> Option<ExprId> {
    let ExprView::FVar(FVarId(i)) = chk.st.expr_view(x) else {
        return None;
    };
    if i & crate::ctx::FOREIGN_FVAR == 0 && i >= own {
        return t.lets.get(&x).copied();
    }
    let v = chk.local_decl(x)?.value?;
    if C::is_nondep_let(chk, x) {
        return None;
    }
    Some(v)
}

/// `isUnfoldReducibleCandidate env c` (Lean v4.36.0's `src/Lean/Meta/Sym/AlphaShareCommon.lean`):
/// `@[reducible]`, not one of grind's gadgets (`isGrindGadget`) and not a projection function.
fn is_unfold_reducible_candidate<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    c: NameId,
) -> bool {
    if let Some(&b) = pre.candidates.get(&c) {
        return b;
    }
    let n = pre.names;
    let b = C::is_reducible(chk, c)
        && c != n.eq_match
        && c != n.match_cond
        && c != n.nested_decidable
        && C::projection_info(chk, c).is_none();
    pre.candidates.insert(c, b);
    b
}

/// `isUnfoldReducibleTarget e`: some constant of `e` is a candidate.
fn is_unfold_reducible_target<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> bool {
    if let Some(&b) = pre.targets.get(&e) {
        return b;
    }
    let b = match chk.st.expr_view(e) {
        ExprView::Const(c, _) => is_unfold_reducible_candidate(chk, pre, c),
        ExprView::App(f, a) => {
            is_unfold_reducible_target(chk, pre, f) || is_unfold_reducible_target(chk, pre, a)
        }
        ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
            is_unfold_reducible_target(chk, pre, d) || is_unfold_reducible_target(chk, pre, b)
        }
        ExprView::Let(_, ty, v, b, _) => {
            is_unfold_reducible_target(chk, pre, ty)
                || is_unfold_reducible_target(chk, pre, v)
                || is_unfold_reducible_target(chk, pre, b)
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => is_unfold_reducible_target(chk, pre, x),
        _ => false,
    };
    pre.targets.insert(e, b);
    b
}

/// `Sym.unfoldReducible e`: unless `e` has no candidate, `Meta.transform e (pre :=
/// unfoldReducibleStep)`.
fn unfold_reducible<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<ExprId> {
    if !is_unfold_reducible_target(chk, pre, e) {
        return Ok(e);
    }
    t_visit(
        chk,
        pre,
        &mut Transform::new(TPass::UnfoldReducible, false),
        e,
    )
}

/// `Sym.foldProjs e`: Lean's, unless `e` has no kernel projection.
fn fold_projs<C: PreprocessHost>(chk: &mut Checker<'_, C>, pre: &mut Pre, e: ExprId) -> R<ExprId> {
    if scan_flags_in_store(&chk.st, &mut pre.structural, pre.pnames, e) & FLAG_PROJ == 0 {
        return Ok(e);
    }
    C::pre_fold_projs(chk, e)
}

/// `zetaReduce e` (`zetaDelta`, `zetaHave`, `beta`): `Meta.transform e (usedLetOnly := true)`
/// unfolding `let` variables at applications' heads.
fn zeta_reduce<C: PreprocessHost>(chk: &mut Checker<'_, C>, pre: &mut Pre, e: ExprId) -> R<ExprId> {
    let own = chk.lctx.len() as u32;
    t_visit(
        chk,
        pre,
        &mut Transform::new(TPass::ZetaReduce { own }, true),
        e,
    )
}

/// `Core.betaReduce e`: `Core.transform e (pre := fun e => if e.isHeadBetaTarget then .visit
/// e.headBeta else .continue)`, its own cache.
fn core_beta_reduce<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<ExprId> {
    let mut cache = FxHashMap::default();
    core_beta_visit(chk, pre, &mut cache, e)
}

/// `Core.transform`'s `visit` for [`core_beta_reduce`]: the cache, `withIncRecDepth`,
/// `checkSystem "transform"`, then a head beta-redex reduced and visited again, or the term's
/// parts (bodies with their loose bound variables).
fn core_beta_visit<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    e: ExprId,
) -> R<ExprId> {
    if let Some(&r) = cache.get(&e) {
        return Ok(r);
    }
    let r = with_depth(chk, pre, |chk, pre| {
        check_system(chk, "transform")?;
        // A head beta-redex always reduces to another term.
        let beta = crate::assign::head_beta(chk, e);
        if beta != e {
            return core_beta_visit(chk, pre, cache, beta);
        }
        Ok(match chk.st.expr_view(e) {
            ExprView::Pi(n, d, b, bi) | ExprView::Lam(n, d, b, bi) => {
                let d2 = core_beta_visit(chk, pre, cache, d)?;
                let b2 = core_beta_visit(chk, pre, cache, b)?;
                if (d2, b2) == (d, b) {
                    e
                } else if matches!(chk.st.expr_view(e), ExprView::Pi(..)) {
                    chk.st.mk_pi(n, d2, b2, bi)
                } else {
                    chk.st.mk_lam(n, d2, b2, bi)
                }
            }
            ExprView::Let(n, ty, v, b, nondep) => {
                let ty2 = core_beta_visit(chk, pre, cache, ty)?;
                let v2 = core_beta_visit(chk, pre, cache, v)?;
                let b2 = core_beta_visit(chk, pre, cache, b)?;
                if (ty2, v2, b2) == (ty, v, b) {
                    e
                } else {
                    chk.st.mk_let(n, ty2, v2, b2, nondep)
                }
            }
            ExprView::App(..) => {
                let (f, args) = crate::app_spine_small(&chk.st, e);
                let f2 = core_beta_visit(chk, pre, cache, f)?;
                let mut args2 = crate::SpineArgs::with_capacity(args.len());
                for &a in &args {
                    args2.push(core_beta_visit(chk, pre, cache, a)?);
                }
                chk.st.mk_apps(f2, &args2)
            }
            ExprView::MData(m, b) => {
                let b2 = core_beta_visit(chk, pre, cache, b)?;
                if b2 == b { e } else { chk.st.mk_mdata(m, b2) }
            }
            ExprView::Proj(n, i, b) => {
                let b2 = core_beta_visit(chk, pre, cache, b)?;
                if b2 == b { e } else { chk.st.mk_proj(n, i, b2) }
            }
            _ => e,
        })
    })?;
    cache.insert(e, r);
    Ok(r)
}

// ----- `markNestedSubsingletons` (Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean`)

/// `QuickResult`
#[derive(Clone, Copy, PartialEq, Eq)]
enum Quick {
    No,
    Proof,
    Decidable,
    Undef,
}

/// `ProofOrDecidableResult`
enum ProofOrDecidable {
    No,
    Proof(ExprId),
    Decidable(ExprId),
}

/// `isMarkedSubsingletonApp e`: `Grind.nestedProof` or `Grind.nestedDecidable` applied to exactly
/// its two arguments (an over-applied one is marked again).
fn is_marked_subsingleton_app<C: ArenaCtx>(chk: &Checker<'_, C>, pre: &Pre, e: ExprId) -> bool {
    matches!(chk.st.expr_view(chk.st.app_head(e)),
        ExprView::Const(c, _) if c == pre.names.nested_proof || c == pre.names.nested_decidable)
        && chk.st.app_num_args(e) == 2
}

/// `markNestedSubsingletons.visit e`: its cache (`ExprPtr`'s: a hash-consed term is its pointer).
fn mark_visit<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    e: ExprId,
) -> R<ExprId> {
    if is_marked_subsingleton_app(chk, pre, e) {
        return Ok(e);
    }
    if let Some(&r) = cache.get(&e) {
        return Ok(r);
    }
    let marker = match is_proof_or_decidable(chk, pre, e)? {
        ProofOrDecidable::Proof(ty) => Some((pre.names.nested_proof, ty)),
        ProofOrDecidable::Decidable(p) => Some((pre.names.nested_decidable, p)),
        ProofOrDecidable::No => None,
    };
    if let Some((c, p)) = marker {
        let p = mark_preprocess(chk, pre, cache, p)?;
        let e2 = mk_app2(chk, c, p, e);
        cache.insert(e, e2);
        return Ok(e2);
    }
    let e2 = match chk.st.expr_view(e) {
        ExprView::App(..) => {
            let (f, args) = crate::app_spine_small(&chk.st, e);
            let mut args2 = args.clone();
            let mut modified = false;
            for (i, &a) in args.iter().enumerate() {
                let a2 = mark_visit(chk, pre, cache, a)?;
                if a2 != a {
                    args2[i] = a2;
                    modified = true;
                }
            }
            if modified {
                chk.st.mk_apps(f, &args2)
            } else {
                e
            }
        }
        ExprView::Proj(n, i, b) => {
            let b2 = mark_visit(chk, pre, cache, b)?;
            if b2 == b { e } else { chk.st.mk_proj(n, i, b2) }
        }
        ExprView::MData(m, b) => {
            let b2 = mark_visit(chk, pre, cache, b)?;
            if b2 == b { e } else { chk.st.mk_mdata(m, b2) }
        }
        ExprView::Pi(..) => mark_binders(chk, pre, cache, e, true)?,
        ExprView::Lam(..) => mark_binders(chk, pre, cache, e, false)?,
        _ => return Ok(e),
    };
    cache.insert(e, e2);
    Ok(e2)
}

/// `visitForall root` (`visitLambda root` unless `pi`): each domain visited, then its variable
/// (`withLocalDecl`), then the body; `root` itself when nothing changed, else abstracted again
/// (`mkForallFVars`/`mkLambdaFVars`).
fn mark_binders<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    root: ExprId,
    pi: bool,
) -> R<ExprId> {
    let scope = Scope::enter(chk);
    let r = (|| {
        let mut xs = Vec::new();
        let mut modified = false;
        let mut cur = root;
        loop {
            let (n, d, b, bi) = match chk.st.expr_view(cur) {
                ExprView::Pi(n, d, b, bi) if pi => (n, d, b, bi),
                ExprView::Lam(n, d, b, bi) if !pi => (n, d, b, bi),
                _ => break,
            };
            let d = chk.instantiate_rev(d, &xs);
            let d2 = mark_visit(chk, pre, cache, d)?;
            xs.push(with_local_decl(chk, n, d2, bi, None)?);
            modified |= d2 != d;
            cur = b;
        }
        let body = chk.instantiate_rev(cur, &xs);
        let body2 = mark_visit(chk, pre, cache, body)?;
        if modified || body2 != body {
            mk_binding(
                chk,
                !pi,
                &xs,
                |_| Bound::Local,
                body2,
                BindingFlags::DEFAULT,
            )
        } else {
            Ok(root)
        }
    })();
    scope.leave(chk);
    r
}

/// `markNestedSubsingletons.preprocess e`: `instantiateMVars`, `Core.betaReduce`,
/// `Sym.unfoldReducible`, its own proofs marked (the call's cache), `eraseIrrelevantMData`,
/// `foldProjs`, `Sym.normalizeLevels`.
fn mark_preprocess<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    e: ExprId,
) -> R<ExprId> {
    let e = crate::inst(chk, e);
    let e = core_beta_reduce(chk, pre, e)?;
    let e = unfold_reducible(chk, pre, e)?;
    let e = mark_visit(chk, pre, cache, e)?;
    structural_tail(chk, pre, e)
}

/// `isProofOrDecidable e`: `isProofOrDecidableQuick`, then `e`'s type's `isProp` and `isDecidable`
/// where it does not decide.
fn is_proof_or_decidable<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<ProofOrDecidable> {
    match is_proof_or_decidable_quick(chk, pre, e)? {
        Quick::No => Ok(ProofOrDecidable::No),
        Quick::Proof => Ok(ProofOrDecidable::Proof(crate::infer::infer_type(chk, e)?)),
        Quick::Decidable | Quick::Undef => {
            let ty = crate::infer::infer_type(chk, e)?;
            if crate::infer::is_prop(chk, ty)? {
                return Ok(ProofOrDecidable::Proof(ty));
            }
            // `isDecidable`: `match_expr (← whnfCore ty) with | Decidable p => some p`
            let w = chk.whnf_core(ty, false, false)?;
            if let ExprView::App(f, p) = chk.st.expr_view(w)
                && matches!(chk.st.expr_view(f), ExprView::Const(c, _) if c == pre.names.decidable)
            {
                return Ok(ProofOrDecidable::Decidable(p));
            }
            Ok(ProofOrDecidable::No)
        }
    }
}

/// `isProofOrDecidableQuick e`
fn is_proof_or_decidable_quick<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<Quick> {
    match chk.st.expr_view(e) {
        ExprView::NatSmall(_)
        | ExprView::NatBig(_)
        | ExprView::Str(_)
        | ExprView::Sort(_)
        | ExprView::Pi(..) => Ok(Quick::No),
        ExprView::BVar(_) | ExprView::MVar(_) | ExprView::Proj(..) => Ok(Quick::Undef),
        ExprView::MData(_, b) | ExprView::Let(_, _, _, b, _) => {
            is_proof_or_decidable_quick(chk, pre, b)
        }
        ExprView::Lam(_, _, b, _) => Ok(match is_proof_or_decidable_quick(chk, pre, b)? {
            Quick::Proof => Quick::Proof,
            Quick::Undef => Quick::Undef,
            _ => Quick::No,
        }),
        ExprView::FVar(_) => {
            let Some(d) = chk.local_decl(e) else {
                return decline("markNestedSubsingletons: an unknown free variable");
            };
            classify_result_type(chk, pre, d.ty)
        }
        ExprView::Const(c, ls) => {
            // `(← getConstInfo declName).instantiateTypeLevelParams lvls`
            let t = crate::infer::infer_const_type(chk, e, c, ls)?;
            classify_result_type(chk, pre, t)
        }
        ExprView::App(..) => {
            let (f, args) = crate::app_spine_small(&chk.st, e);
            let t = match chk.st.expr_view(f) {
                ExprView::Const(c, ls) => crate::infer::infer_const_type(chk, f, c, ls)?,
                ExprView::FVar(_) => match chk.local_decl(f) {
                    Some(d) => d.ty,
                    None => return decline("markNestedSubsingletons: an unknown free variable"),
                },
                _ => return Ok(Quick::Undef),
            };
            classify_arrow(chk, pre, t, &args)
        }
    }
}

/// `classifyResultType rt`
fn classify_result_type<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    rt: ExprId,
) -> R<Quick> {
    if is_app_of(chk, rt, pre.names.decidable) {
        return Ok(Quick::Decidable);
    }
    use crate::defeq::LB;
    match crate::infer::is_prop_quick(chk, rt)? {
        LB::True => Ok(Quick::Proof),
        LB::Undef => Ok(Quick::Undef),
        LB::False => match chk.st.expr_view(rt) {
            ExprView::Sort(_) | ExprView::Pi(..) => Ok(Quick::No),
            _ => {
                let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(rt)) else {
                    return Ok(Quick::Undef);
                };
                let Some(info) = chk.find_or_load_const(c) else {
                    return decline("markNestedSubsingletons: an unknown constant");
                };
                Ok(
                    if matches!(*info, slean_term::decl::ConstantInfo::Induct(_)) {
                        Quick::No
                    } else {
                        Quick::Undef
                    },
                )
            }
        },
    }
}

/// `classifyArrow headType args`: `args.size` binders of `headType` peeled, the type left
/// classified (a peeled binder's variable by its argument).
fn classify_arrow<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    head_type: ExprId,
    args: &[ExprId],
) -> R<Quick> {
    let mut ty = head_type;
    let mut i = 0;
    loop {
        if i == args.len() {
            if let ExprView::BVar(idx) = chk.st.expr_view(ty) {
                let idx = idx as usize;
                return if idx < i && i - 1 - idx < args.len() {
                    classify_result_type(chk, pre, args[i - 1 - idx])
                } else {
                    Ok(Quick::Undef)
                };
            }
            return classify_result_type(chk, pre, ty);
        }
        ty = match chk.st.expr_view(ty) {
            ExprView::Pi(_, _, b, _) => {
                i += 1;
                b
            }
            ExprView::MData(_, b) => b,
            _ => return Ok(Quick::Undef),
        };
    }
}

// ----- `abstractNestedProofs` (Lean v4.36.0's `src/Lean/Meta/AbstractNestedProofs.lean`)

/// `Meta.abstractNestedProofs e (cache := true)` (grind's `abstractNestedProofs`): `e` itself
/// when it is a proof, else its visit.
fn abstract_nested_proofs<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<ExprId> {
    if crate::infer::is_proof(chk, e)? {
        return Ok(e);
    }
    let mut cache = FxHashMap::default();
    abs_visit(chk, pre, &mut cache, e)
}

/// `e.hasSorry`: some constant of `e` is `sorryAx`.
fn has_sorry<C: ArenaCtx>(chk: &Checker<'_, C>, pre: &mut Pre, e: ExprId) -> bool {
    if let Some(&b) = pre.sorry.get(&e) {
        return b;
    }
    let b = match chk.st.expr_view(e) {
        ExprView::Const(c, _) => c == pre.names.sorry_ax,
        ExprView::App(f, a) => has_sorry(chk, pre, f) || has_sorry(chk, pre, a),
        ExprView::Lam(_, d, b, _) | ExprView::Pi(_, d, b, _) => {
            has_sorry(chk, pre, d) || has_sorry(chk, pre, b)
        }
        ExprView::Let(_, ty, v, b, _) => {
            has_sorry(chk, pre, ty) || has_sorry(chk, pre, v) || has_sorry(chk, pre, b)
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => has_sorry(chk, pre, x),
        _ => false,
    };
    pre.sorry.insert(e, b);
    b
}

/// `AbstractNestedProofs.isNonTrivialProof e`: a proof (`withoutExporting`), not a
/// `Grind.nestedProof`, whose body under its `fun`s is not an atom applied to atoms (or has a
/// head constant the environment lacks).
fn is_non_trivial_proof<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    e: ExprId,
) -> R<bool> {
    if !C::pre_without_exporting(chk, |chk| crate::infer::is_proof(chk, e))? {
        return Ok(false);
    }
    if is_app_of(chk, e, pre.names.nested_proof) {
        return Ok(false);
    }
    // `getLambdaBody e`
    let mut body = e;
    while let ExprView::Lam(_, _, b, _) = chk.st.expr_view(body) {
        body = b;
    }
    let (f, args) = crate::app_spine_small(&chk.st, body);
    if !is_atomic(chk, f) {
        return Ok(true);
    }
    if let ExprView::Const(c, _) = chk.st.expr_view(f)
        && !C::pre_env_contains(chk, c)
    {
        return Ok(true);
    }
    Ok(args.iter().any(|&a| !is_atomic(chk, a)))
}

/// `AbstractNestedProofs.visit e`: `checkSystem`, an atom as it is, the cache (`ExprStructEq`),
/// a non-trivial proof without `sorry` abstracted (`abstractProof`), else its parts (binders by
/// telescopes whose declarations are visited: `visitBinders`).
fn abs_visit<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    e: ExprId,
) -> R<ExprId> {
    check_system(chk, "abstract nested proofs")?;
    if is_atomic(chk, e) {
        return Ok(e);
    }
    if let Some(&r) = cache.get(&e) {
        return Ok(r);
    }
    let r = if is_non_trivial_proof(chk, pre, e)? && !has_sorry(chk, pre, e) {
        abstract_proof(chk, pre, cache, e)?
    } else {
        match chk.st.expr_view(e) {
            ExprView::Lam(..) | ExprView::Let(..) => {
                // `lambdaLetTelescope e fun xs b => visitBinders xs do mkLambdaFVars xs (← visit
                // b) (usedLetOnly := false) (generalizeNondepLet := false)`
                lambda_let_telescope(chk, e, |chk, xs, bounds, b| {
                    let mut bounds = bounds.to_vec();
                    abs_visit_binders(chk, pre, cache, xs, &mut bounds)?;
                    let b2 = abs_visit(chk, pre, cache, b)?;
                    let flags = BindingFlags {
                        used_only: false,
                        used_let_only: false,
                        eta_reduce: false,
                        generalize_nondep_let: false,
                    };
                    mk_binding(chk, true, xs, |i| bounds[i], b2, flags)
                })?
            }
            ExprView::Pi(..) => {
                // `forallTelescope e fun xs b => visitBinders xs do mkForallFVars xs (← visit b)`
                forall_telescope(chk, e, |chk, xs, b| {
                    let mut bounds = vec![Bound::Local; xs.len()];
                    abs_visit_binders(chk, pre, cache, xs, &mut bounds)?;
                    let b2 = abs_visit(chk, pre, cache, b)?;
                    mk_binding(chk, false, xs, |_| Bound::Local, b2, BindingFlags::DEFAULT)
                })?
            }
            ExprView::MData(m, b) => {
                let b2 = abs_visit(chk, pre, cache, b)?;
                if b2 == b { e } else { chk.st.mk_mdata(m, b2) }
            }
            ExprView::Proj(n, i, b) => {
                let b2 = abs_visit(chk, pre, cache, b)?;
                if b2 == b { e } else { chk.st.mk_proj(n, i, b2) }
            }
            ExprView::App(..) => {
                let (f, args) = crate::app_spine_small(&chk.st, e);
                let f2 = abs_visit(chk, pre, cache, f)?;
                let mut args2 = crate::SpineArgs::with_capacity(args.len());
                for &a in &args {
                    args2.push(abs_visit(chk, pre, cache, a)?);
                }
                chk.st.mk_apps(f2, &args2)
            }
            _ => e,
        }
    };
    cache.insert(e, r);
    Ok(r)
}

/// `visitBinders xs k`'s declarations: each one's type visited, then its value (a `have`'s too:
/// `value? (allowNondep := true)`), all in the telescope's context, then set (`withLCtx`).
fn abs_visit_binders<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    xs: &[ExprId],
    bounds: &mut [Bound],
) -> R<()> {
    let mut visited = Vec::with_capacity(xs.len());
    for (i, &x) in xs.iter().enumerate() {
        let ty = chk.local_decl(x).expect("a telescope's variable").ty;
        let ty = abs_visit(chk, pre, cache, ty)?;
        let value = match bounds[i] {
            Bound::Let { value, .. } => Some(abs_visit(chk, pre, cache, value)?),
            Bound::Local => None,
        };
        visited.push((ty, value));
    }
    for (i, (&x, (ty, value))) in xs.iter().zip(visited).enumerate() {
        let ExprView::FVar(FVarId(k)) = chk.st.expr_view(x) else {
            unreachable!("a telescope's variable");
        };
        let decl = &mut chk.lctx[k as usize];
        decl.ty = ty;
        if let (Bound::Let { nondep, .. }, Some(v)) = (bounds[i], value) {
            if decl.value.is_some() {
                decl.value = Some(v);
            }
            bounds[i] = Bound::Let { value: v, nondep };
        }
    }
    Ok(())
}

/// `lambdaLetTelescope e k` (`lambdaTelescopeImp e true true (preserveNondepLet := true)`): each
/// `fun`'s and `let`'s variable (`mkFreshFVarId`; a `have`'s declared without its value), then
/// `withNewLocalInstances`, then `k` with them, how each is bound, and the body.
fn lambda_let_telescope<C: PreprocessHost, T>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], &[Bound], ExprId) -> R<T>,
) -> R<T> {
    let scope = Scope::enter(chk);
    let r = (|| {
        let mut xs = Vec::new();
        let mut bounds = Vec::new();
        let mut cur = e;
        loop {
            match chk.st.expr_view(cur) {
                ExprView::Lam(n, d, b, bi) => {
                    let d = chk.instantiate_rev(d, &xs);
                    xs.push(open_local(chk, n, d, bi, None));
                    bounds.push(Bound::Local);
                    cur = b;
                }
                ExprView::Let(n, ty, v, b, nondep) => {
                    let ty = chk.instantiate_rev(ty, &xs);
                    let v = chk.instantiate_rev(v, &xs);
                    xs.push(open_local(
                        chk,
                        n,
                        ty,
                        BinderInfo::Default,
                        (!nondep).then_some(v),
                    ));
                    bounds.push(Bound::Let { value: v, nondep });
                    cur = b;
                }
                _ => break,
            }
        }
        let body = chk.instantiate_rev(cur, &xs);
        crate::synth::with_new_local_instances(chk, &xs, 0)?;
        k(chk, &xs, &bounds, body)
    })();
    scope.leave(chk);
    r
}

/// `forallTelescope e k`: each `∀`'s variable (`mkFreshFVarId`), then `withNewLocalInstances`, then
/// `k` with them and the body.
fn forall_telescope<C: PreprocessHost, T>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    k: impl FnOnce(&mut Checker<'_, C>, &[ExprId], ExprId) -> R<T>,
) -> R<T> {
    let scope = Scope::enter(chk);
    let r = (|| {
        let mut xs = Vec::new();
        let mut cur = e;
        while let ExprView::Pi(n, d, b, bi) = chk.st.expr_view(cur) {
            let d = chk.instantiate_rev(d, &xs);
            xs.push(open_local(chk, n, d, bi, None));
            cur = b;
        }
        let body = chk.instantiate_rev(cur, &xs);
        crate::synth::with_new_local_instances(chk, &xs, 0)?;
        k(chk, &xs, body)
    })();
    scope.leave(chk);
    r
}

/// `abstractProof proof (cache := true) (postprocessType := visit)`: the proof's type
/// (`withoutExporting`), beta-reduced, zeta-reduced and visited, then Lean's `mkAuxTheorem`
/// (cached unless the proof has `sorry`).
fn abstract_proof<C: PreprocessHost>(
    chk: &mut Checker<'_, C>,
    pre: &mut Pre,
    cache: &mut FxHashMap<ExprId, ExprId>,
    proof: ExprId,
) -> R<ExprId> {
    let ty = C::pre_without_exporting(chk, |chk| crate::infer::infer_type(chk, proof))?;
    let ty = core_beta_reduce(chk, pre, ty)?;
    let ty = zeta_reduce(chk, pre, ty)?;
    let ty = abs_visit(chk, pre, cache, ty)?;
    let cache_proof = !has_sorry(chk, pre, proof);
    C::pre_mk_aux_theorem(chk, ty, proof, cache_proof)
}
