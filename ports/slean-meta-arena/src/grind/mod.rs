//! Native flat-arena engine for `grind` and `Sym` on `slean-term` and `slean-meta-arena`
//! (spec 027 FR26, Step 4c).
//!
//! Nothing here knows Lean's `Obj` representation: terms are 4-byte `ExprId`s in `slean-term`'s
//! hash-consed overlay, equivalence-class nodes are dense `NodeId(u32)` indices, and all
//! `Sym`/`grind` caches are flat hash tables keyed by `ExprId` (with alpha-equivalence
//! canonicalization matching Lean v4.36.0's `Sym.AlphaShareCommon`).

pub mod egraph;
pub mod preprocess;

use rustc_hash::FxHashMap;
use slean_term::{BinderInfo, ExprId, ExprView, LevelId, Local, NameId, Terms as _, TermsMut as _};

/// Dense index of an E-node inside a native `grind` E-graph (`0, 1, 2, …`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

impl NodeId {
    /// Sentinel representing the absence of a node (e.g. proof-forest tree root).
    pub const NONE: Self = Self(u32::MAX);

    /// Returns `true` iff this id is not [`NodeId::NONE`].
    #[inline(always)]
    pub const fn is_some(self) -> bool {
        self.0 != u32::MAX
    }
}

impl NodeId {
    /// Index into a flat node slice.
    #[inline(always)]
    pub const fn idx(self) -> usize {
        self.0 as usize
    }
}

/// Canonical alpha-equivalence key of `e` in `st`, matching Lean v4.36.0's
/// `Lean.Meta.Sym.AlphaShareCommon` (`alphaEq` / `alphaHash`):
/// - Binder names and `BinderInfo` on `Lam` and `Pi` are stripped to `NameId::ANONYMOUS` and
///   `BinderInfo::Default`.
/// - On `Let`, binder name is stripped to `NameId::ANONYMOUS` and its type is normalized to
///   `Sort 0` (v4.36's `AlphaShareCommon.alphaEq` compares `nonDep`, `value` and `body`, ignoring
///   the let-bound type).
/// - Atoms and binder-free subtrees reuse `e` directly without allocating new arena nodes.
pub fn alpha_key(st: &mut Local<'_>, memo: &mut FxHashMap<ExprId, ExprId>, e: ExprId) -> ExprId {
    if let Some(&r) = memo.get(&e) {
        return r;
    }
    let r = match st.expr_view(e) {
        ExprView::App(f, a) => {
            let f2 = alpha_key(st, memo, f);
            let a2 = alpha_key(st, memo, a);
            if f2 == f && a2 == a {
                e
            } else {
                st.mk_app(f2, a2)
            }
        }
        ExprView::Lam(n, t, b, bi) => {
            let t2 = alpha_key(st, memo, t);
            let b2 = alpha_key(st, memo, b);
            if n == NameId::ANONYMOUS && bi == BinderInfo::Default && t2 == t && b2 == b {
                e
            } else {
                st.mk_lam(NameId::ANONYMOUS, t2, b2, BinderInfo::Default)
            }
        }
        ExprView::Pi(n, t, b, bi) => {
            let t2 = alpha_key(st, memo, t);
            let b2 = alpha_key(st, memo, b);
            if n == NameId::ANONYMOUS && bi == BinderInfo::Default && t2 == t && b2 == b {
                e
            } else {
                st.mk_pi(NameId::ANONYMOUS, t2, b2, BinderInfo::Default)
            }
        }
        ExprView::Let(n, t, v, b, nondep) => {
            let v2 = alpha_key(st, memo, v);
            let b2 = alpha_key(st, memo, b);
            let unit_ty = st.mk_sort(LevelId::ZERO);
            if n == NameId::ANONYMOUS && t == unit_ty && v2 == v && b2 == b {
                e
            } else {
                st.mk_let(NameId::ANONYMOUS, unit_ty, v2, b2, nondep)
            }
        }
        ExprView::MData(m, x) => {
            let x2 = alpha_key(st, memo, x);
            if x2 == x { e } else { st.mk_mdata(m, x2) }
        }
        ExprView::Proj(s, i, x) => {
            let x2 = alpha_key(st, memo, x);
            if x2 == x { e } else { st.mk_proj(s, i, x2) }
        }
        _ => e,
    };
    memo.insert(e, r);
    r
}

/// Per-thread flat arena caches shared across a `grind` / `Sym` session on one `slean-term::Local`
/// overlay (spec 027 FR26).
#[derive(Default)]
pub struct SymArenaCache {
    /// Memo of [`alpha_key`]: maps any `ExprId` to its v4.36 alpha-canonical `ExprId`.
    pub alpha_of: FxHashMap<ExprId, ExprId>,
    /// Structural preprocessing bitflags per `ExprId` (see [`preprocess`]).
    pub preprocess_flags: FxHashMap<ExprId, u8>,
    /// Memo of [`preprocess::erase_irrelevant_mdata`].
    pub erased_mdata: FxHashMap<ExprId, ExprId>,
    /// Memo of [`preprocess::normalize_levels`].
    pub norm_levels: FxHashMap<ExprId, ExprId>,
    /// Cached `hasSameType a b` verdicts keyed by `(env_lctx_epoch, alpha_a, alpha_b)`.
    pub has_same_type: FxHashMap<(u64, ExprId, ExprId), bool>,
    /// Cached `Sym.isDefEqI a b` verdicts keyed by `(env_lctx_epoch, alpha_a, alpha_b)`.
    pub def_eq_i: FxHashMap<(u64, ExprId, ExprId), bool>,
    /// Cached `Sym.inferType e` results keyed by `(env_lctx_epoch, alpha_e)`.
    pub infer_type: FxHashMap<(u64, ExprId), ExprId>,
    /// Cached `Sym.getLevel ty` results keyed by `(env_lctx_epoch, alpha_ty)`.
    pub get_level: FxHashMap<(u64, ExprId), LevelId>,
}

/// Room past which [`SymArenaCache::clear`] frees backing memory instead of keeping capacity.
const MAX_KEPT_ROOM: usize = 1 << 16;

impl SymArenaCache {
    /// Empties all caches (called when the `Local` overlay resets).
    pub fn clear(&mut self) {
        fn reset<K, V>(m: &mut FxHashMap<K, V>) {
            if m.capacity() > MAX_KEPT_ROOM {
                *m = FxHashMap::default();
            } else {
                m.clear();
            }
        }
        reset(&mut self.alpha_of);
        reset(&mut self.preprocess_flags);
        reset(&mut self.erased_mdata);
        reset(&mut self.norm_levels);
        reset(&mut self.has_same_type);
        reset(&mut self.def_eq_i);
        reset(&mut self.infer_type);
        reset(&mut self.get_level);
    }

    /// Empties context-sensitive reduction caches while keeping pure structural term caches
    /// (`alpha_of`, `preprocess_flags`, `erased_mdata`, `norm_levels`).
    pub fn clear_context_caches(&mut self) {
        self.has_same_type.clear();
        self.def_eq_i.clear();
        self.infer_type.clear();
        self.get_level.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::preprocess::{
        FLAG_MDATA_OUTSIDE_BINDER, FLAG_PRE_MATCH_COND, FLAG_PROJ, FLAG_SIMP_MATCH_DISCRS,
        FLAG_UNNORM_LEVEL, PreprocessNames, erase_irrelevant_mdata_in_store,
        normalize_levels_in_store, scan_flags_in_store,
    };
    use super::*;
    use slean_term::{KVMap, LevelsId, Store};

    /// spec 027 FR26: alpha_key equates alpha-equivalent lambdas, pis and lets (ignoring binder
    /// names, binder infos, and v4.36 let types) while preserving binder-free subtrees.
    #[test]
    fn alpha_key_equates_alpha_equivalent_binders() {
        let frozen = Store::new().freeze();
        let mut st = frozen.local();
        let mut memo = FxHashMap::default();

        let nat_n = st.mk_name_from_dotted("Nat");
        let nat = st.mk_const(nat_n, LevelsId::EMPTY);
        let x = st.mk_name_from_dotted("x");
        let y = st.mk_name_from_dotted("y");
        let b0 = st.mk_bvar(0);

        let lam_x = st.mk_lam(x, nat, b0, BinderInfo::Default);
        let lam_y = st.mk_lam(y, nat, b0, BinderInfo::Implicit);
        assert_ne!(lam_x, lam_y);
        assert_eq!(
            alpha_key(&mut st, &mut memo, lam_x),
            alpha_key(&mut st, &mut memo, lam_y)
        );

        let pi_x = st.mk_pi(x, nat, b0, BinderInfo::StrictImplicit);
        let pi_y = st.mk_pi(y, nat, b0, BinderInfo::InstImplicit);
        assert_eq!(
            alpha_key(&mut st, &mut memo, pi_x),
            alpha_key(&mut st, &mut memo, pi_y)
        );

        let int_n = st.mk_name_from_dotted("Int");
        let int = st.mk_const(int_n, LevelsId::EMPTY);
        let let1 = st.mk_let(x, nat, b0, b0, false);
        let let2 = st.mk_let(y, int, b0, b0, false);
        assert_eq!(
            alpha_key(&mut st, &mut memo, let1),
            alpha_key(&mut st, &mut memo, let2)
        );
        // `nondep` distinguishes `let` from `have`.
        let have1 = st.mk_let(x, nat, b0, b0, true);
        assert_ne!(
            alpha_key(&mut st, &mut memo, let1),
            alpha_key(&mut st, &mut memo, have1)
        );
        // Binder-free subtrees reuse their exact ExprId.
        let app = st.mk_app(nat, int);
        assert_eq!(alpha_key(&mut st, &mut memo, app), app);
    }

    /// spec 027 FR26: erase_irrelevant_mdata strips metadata outside `let` and `lam` while leaving
    /// metadata inside `let` and `lam` untouched, matching Lean's `Grind.eraseIrrelevantMData`.
    #[test]
    fn erase_irrelevant_mdata_respects_lam_and_let_boundaries() {
        let frozen = Store::new().freeze();
        let mut st = frozen.local();
        let mut cache = SymArenaCache::default();

        let names = PreprocessNames::intern(&mut st);
        let f_n = st.mk_name_from_dotted("f");
        let f = st.mk_const(f_n, LevelsId::EMPTY);
        let a_n = st.mk_name_from_dotted("a");
        let a = st.mk_const(a_n, LevelsId::EMPTY);
        let m = st.intern_mdata(KVMap::default());
        let ma = st.mk_mdata(m, a);

        // Outside binder: mdata is stripped.
        let app_m = st.mk_app(f, ma);
        assert_ne!(
            scan_flags_in_store(&st, &mut cache, names, app_m) & FLAG_MDATA_OUTSIDE_BINDER,
            0
        );
        let erased = erase_irrelevant_mdata_in_store(&mut st, &mut cache, names, app_m);
        assert_eq!(erased, st.mk_app(f, a));

        // Inside lambda body: mdata is preserved untouched.
        let x = st.mk_name_from_dotted("x");
        let lam_m = st.mk_lam(x, f, ma, BinderInfo::Default);
        assert_eq!(
            scan_flags_in_store(&st, &mut cache, names, lam_m) & FLAG_MDATA_OUTSIDE_BINDER,
            0
        );
        assert_eq!(
            erase_irrelevant_mdata_in_store(&mut st, &mut cache, names, lam_m),
            lam_m
        );

        // Inside let value: mdata is preserved untouched.
        let let_m = st.mk_let(x, f, ma, a, false);
        assert_eq!(
            scan_flags_in_store(&st, &mut cache, names, let_m) & FLAG_MDATA_OUTSIDE_BINDER,
            0
        );
        assert_eq!(
            erase_irrelevant_mdata_in_store(&mut st, &mut cache, names, let_m),
            let_m
        );
    }

    /// spec 027 FR26: scan_flags detects projections, unnormalized universe levels, and grind
    /// match gadgets in one memoized pass, and normalize_levels simplifies non-canonical levels.
    #[test]
    fn scan_flags_and_normalize_levels() {
        let frozen = Store::new().freeze();
        let mut st = frozen.local();
        let mut cache = SymArenaCache::default();
        let names = PreprocessNames::intern(&mut st);

        let u_n = st.mk_name_from_dotted("u");
        let u = st.mk_param(u_n);
        let unnorm = st.mk_max(LevelId::ZERO, u);
        let s_unnorm = st.mk_sort(unnorm);
        assert_ne!(
            scan_flags_in_store(&st, &mut cache, names, s_unnorm) & FLAG_UNNORM_LEVEL,
            0
        );
        let s_norm = normalize_levels_in_store(&mut st, &mut cache, names, s_unnorm);
        assert_eq!(s_norm, st.mk_sort(u));
        assert_eq!(
            scan_flags_in_store(&st, &mut cache, names, s_norm) & FLAG_UNNORM_LEVEL,
            0
        );

        let prod_n = st.mk_name_from_dotted("Prod");
        let p = st.mk_proj(prod_n, 0, s_norm);
        assert_ne!(
            scan_flags_in_store(&st, &mut cache, names, p) & FLAG_PROJ,
            0
        );

        let pmc = st.mk_const(names.pre_match_cond, LevelsId::EMPTY);
        let pmc_app = st.mk_app(pmc, s_norm);
        assert_ne!(
            scan_flags_in_store(&st, &mut cache, names, pmc_app) & FLAG_PRE_MATCH_COND,
            0
        );

        let smd = st.mk_const(names.simp_match_discrs_only, LevelsId::EMPTY);
        let smd1 = st.mk_app(smd, s_norm);
        let smd_app = st.mk_app(smd1, s_norm);
        assert_ne!(
            scan_flags_in_store(&st, &mut cache, names, smd_app) & FLAG_SIMP_MATCH_DISCRS,
            0
        );
    }
}
