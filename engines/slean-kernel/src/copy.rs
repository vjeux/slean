//! Terms copied from one overlay of a store into another (spec 014 FR9): the reference port
//! decodes a declaration Lean's elaborator adds into its own overlay, and the evaluation-based
//! checker, whose overlay is another of the same store, decides on copies of its terms.

use rustc_hash::FxHashMap;
use slean_term::*;

/// Copies terms between two overlays of one store. An id of the shared base is the same in
/// both and stays; one of the source's overlay is rebuilt in the destination, once. Metadata is
/// left out (`mdata m e` becomes `e`'s copy): the copies are type-checked, which reads through it.
#[derive(Default)]
pub(crate) struct Copier {
    exprs: FxHashMap<ExprId, ExprId>,
    names: FxHashMap<NameId, NameId>,
    levels: FxHashMap<LevelId, LevelId>,
    lists: FxHashMap<LevelsId, LevelsId>,
}

impl Copier {
    /// Forgets the copies made (for another destination, or after it reset).
    pub(crate) fn clear(&mut self) {
        self.exprs.clear();
        self.names.clear();
        self.levels.clear();
        self.lists.clear();
    }

    pub(crate) fn name(&mut self, src: &impl Terms, dst: &mut impl TermsMut, n: NameId) -> NameId {
        if !n.is_local() || n.is_none() {
            return n;
        }
        if let Some(&c) = self.names.get(&n) {
            return c;
        }
        let c = match src.name_view(n) {
            NameView::Anonymous => NameId::ANONYMOUS,
            NameView::Str(p, s) => {
                let p = self.name(src, dst, p);
                dst.mk_name_str(p, src.str(s))
            }
            NameView::Num(p, v) => {
                let p = self.name(src, dst, p);
                dst.mk_name_num(p, v)
            }
        };
        self.names.insert(n, c);
        c
    }

    pub(crate) fn level(
        &mut self,
        src: &impl Terms,
        dst: &mut impl TermsMut,
        l: LevelId,
    ) -> LevelId {
        if !l.is_local() || l.is_none() {
            return l;
        }
        if let Some(&c) = self.levels.get(&l) {
            return c;
        }
        let v = match src.level_view(l) {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(self.level(src, dst, a)),
            LevelView::Max(a, b) => {
                LevelView::Max(self.level(src, dst, a), self.level(src, dst, b))
            }
            LevelView::IMax(a, b) => {
                LevelView::IMax(self.level(src, dst, a), self.level(src, dst, b))
            }
            LevelView::Param(n) => LevelView::Param(self.name(src, dst, n)),
            LevelView::MVar(n) => LevelView::MVar(self.name(src, dst, n)),
        };
        let c = dst.intern_level(v);
        self.levels.insert(l, c);
        c
    }

    pub(crate) fn levels(
        &mut self,
        src: &impl Terms,
        dst: &mut impl TermsMut,
        ls: LevelsId,
    ) -> LevelsId {
        if !ls.is_local() || ls.is_none() {
            return ls;
        }
        if let Some(&c) = self.lists.get(&ls) {
            return c;
        }
        let items: Vec<LevelId> = src.levels(ls).to_vec();
        let items: Vec<LevelId> = items.into_iter().map(|l| self.level(src, dst, l)).collect();
        let c = dst.intern_levels(&items);
        self.lists.insert(ls, c);
        c
    }

    /// The copy of `e`; `None` past `depth` nested terms (the caller decides without it).
    pub(crate) fn expr(
        &mut self,
        src: &impl Terms,
        dst: &mut impl TermsMut,
        e: ExprId,
        depth: usize,
    ) -> Option<ExprId> {
        if !e.is_local() || e.is_none() {
            return Some(e);
        }
        if let Some(&c) = self.exprs.get(&e) {
            return Some(c);
        }
        let d = depth.checked_sub(1)?;
        let v = match src.expr_view(e) {
            ExprView::MData(_, b) => return self.expr(src, dst, b, d),
            ExprView::BVar(i) => ExprView::BVar(i),
            ExprView::FVar(f) => ExprView::FVar(f),
            ExprView::MVar(n) => ExprView::MVar(self.name(src, dst, n)),
            ExprView::Sort(l) => ExprView::Sort(self.level(src, dst, l)),
            ExprView::Const(n, ls) => {
                ExprView::Const(self.name(src, dst, n), self.levels(src, dst, ls))
            }
            ExprView::App(f, a) => {
                ExprView::App(self.expr(src, dst, f, d)?, self.expr(src, dst, a, d)?)
            }
            ExprView::Lam(x, t, b, bi) => ExprView::Lam(
                self.name(src, dst, x),
                self.expr(src, dst, t, d)?,
                self.expr(src, dst, b, d)?,
                bi,
            ),
            ExprView::Pi(x, t, b, bi) => ExprView::Pi(
                self.name(src, dst, x),
                self.expr(src, dst, t, d)?,
                self.expr(src, dst, b, d)?,
                bi,
            ),
            ExprView::Let(x, t, v, b, nondep) => ExprView::Let(
                self.name(src, dst, x),
                self.expr(src, dst, t, d)?,
                self.expr(src, dst, v, d)?,
                self.expr(src, dst, b, d)?,
                nondep,
            ),
            ExprView::NatSmall(v) => ExprView::NatSmall(v),
            ExprView::NatBig(n) => ExprView::NatBig(if n.is_local() {
                dst.intern_big_nat(src.nat(n).clone())
            } else {
                n
            }),
            ExprView::Str(s) => ExprView::Str(if s.is_local() {
                dst.intern_str(src.str(s))
            } else {
                s
            }),
            ExprView::Proj(n, i, b) => {
                ExprView::Proj(self.name(src, dst, n), i, self.expr(src, dst, b, d)?)
            }
        };
        let c = dst.intern_expr(v);
        self.exprs.insert(e, c);
        Some(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR9: a term of one overlay, copied into another overlay of the same store, is
    /// the same term there: base ids stay, the overlay's names, levels, literals and nodes are
    /// rebuilt, and metadata is left out.
    #[test]
    fn a_term_copied_between_overlays_is_the_same_term() {
        let store = Store::new();
        let base = {
            let mut b = store.builder();
            let n = b.mk_name_str(NameId::ANONYMOUS, "Base");
            b.mk_const(n, LevelsId::EMPTY)
        };
        let store = store.freeze();
        let (mut a, mut b) = (store.local(), store.local());
        // An overlay node in `b` first, so that the two overlays' ids differ.
        let _ = b.mk_name_str(NameId::ANONYMOUS, "unrelated");
        let x = a.mk_name_str(NameId::ANONYMOUS, "x");
        let u = a.mk_name_str(NameId::ANONYMOUS, "u");
        let pu = a.mk_param(u);
        let su = a.mk_succ(pu);
        let sort = a.mk_sort(su);
        let lit = a.mk_str_lit("hello");
        let big = a.mk_nat_lit(&(BigUint::from(u64::MAX) * 3u32));
        let app = a.mk_app(base, lit);
        let app = a.mk_app(app, big);
        let m = a.intern_mdata(KVMap::default());
        let md = a.mk_mdata(m, app);
        let pi = a.mk_pi(x, sort, md, BinderInfo::Implicit);
        let mut c = Copier::default();
        let copied = c.expr(&a, &mut b, pi, 64).expect("shallow");
        // Built in `b` directly: the same id, since `b` interns.
        let (x2, u2) = (
            b.mk_name_str(NameId::ANONYMOUS, "x"),
            b.mk_name_str(NameId::ANONYMOUS, "u"),
        );
        let pu2 = b.mk_param(u2);
        let su2 = b.mk_succ(pu2);
        let sort2 = b.mk_sort(su2);
        let lit2 = b.mk_str_lit("hello");
        let big2 = b.mk_nat_lit(&(BigUint::from(u64::MAX) * 3u32));
        let app2 = b.mk_app(base, lit2);
        let app2 = b.mk_app(app2, big2);
        let want = b.mk_pi(x2, sort2, app2, BinderInfo::Implicit);
        assert_eq!(copied, want);
        assert_eq!(c.expr(&a, &mut b, base, 64), Some(base), "a base id stays");
        assert_eq!(c.expr(&a, &mut b, pi, 2), Some(copied), "copied once");
        let mut fresh = Copier::default();
        assert_eq!(fresh.expr(&a, &mut b, pi, 2), None, "too deep");
    }
}
