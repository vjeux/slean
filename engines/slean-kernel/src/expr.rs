//! Term utilities: instantiation, abstraction, lifting, universe instantiation.
//!
//! Ported from Lean 4's `src/kernel/instantiate.cpp`, `abstract.cpp`, `expr.cpp` and
//! `local_ctx.cpp` (v4.37.0). Every traversal is a DAG traversal memoized per call, and
//! skips subterms whose cached loose bound variable range or flags show that nothing
//! changes.

use rustc_hash::FxHashMap;
use slean_term::*;

use crate::level::LevelOps;

/// Rebuilds an expression node with new children (same kind and payload).
fn rebuild<T: TermsMut>(s: &mut T, v: ExprView, kids: &[ExprId]) -> ExprId {
    match v {
        ExprView::App(..) => s.mk_app(kids[0], kids[1]),
        ExprView::Lam(n, _, _, bi) => s.mk_lam(n, kids[0], kids[1], bi),
        ExprView::Pi(n, _, _, bi) => s.mk_pi(n, kids[0], kids[1], bi),
        ExprView::Let(n, _, _, _, nd) => s.mk_let(n, kids[0], kids[1], kids[2], nd),
        ExprView::MData(m, _) => s.mk_mdata(m, kids[0]),
        ExprView::Proj(n, i, _) => s.mk_proj(n, i, kids[0]),
        _ => unreachable!("rebuild of a leaf"),
    }
}

type MemoMap = FxHashMap<(u32, u32), ExprId>;

thread_local! {
    /// Emptied memo tables, reused by the next traversals (a traversal may start another one
    /// inside its callback, so this is a pool rather than a single table).
    static MEMO_POOL: std::cell::RefCell<Vec<MemoMap>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A traversal's memo on `(expr, offset)`, made only after its first visits, from
/// [`MEMO_POOL`]. Most traversals are small, and a table taken (and cleared) for each one
/// hashed every node they visited for nothing; a large one grew a fresh table again, as a
/// table past 1024 entries was not kept (`instantiate_rev` and `instantiate_from` under the
/// native Meta engine: their memo inserts were 0.75% of Mathlib's Algebra/Field/Basic). A
/// node visited twice before the memo exists is rebuilt twice, to the same term.
pub(crate) struct Memo {
    visits: u32,
    map: Option<MemoMap>,
}

impl Memo {
    /// Visits made before the memo exists.
    const UNRECORDED: u32 = 64;
    /// The most tables the pool keeps, and the largest room a kept one may have.
    const POOLED: usize = 4;
    const POOLED_ROOM: usize = 1 << 16;

    fn new() -> Memo {
        Memo {
            visits: 0,
            map: None,
        }
    }

    #[inline]
    fn get(&self, k: (u32, u32)) -> Option<ExprId> {
        self.map.as_ref().and_then(|m| m.get(&k).copied())
    }

    #[inline]
    fn insert(&mut self, k: (u32, u32), r: ExprId) {
        self.visits += 1;
        if self.visits <= Self::UNRECORDED {
            return;
        }
        self.map
            .get_or_insert_with(|| MEMO_POOL.with(|p| p.borrow_mut().pop()).unwrap_or_default())
            .insert(k, r);
    }
}

impl Drop for Memo {
    fn drop(&mut self) {
        if let Some(mut m) = self.map.take()
            && m.capacity() <= Self::POOLED_ROOM
        {
            m.clear();
            MEMO_POOL.with(|p| {
                let mut p = p.borrow_mut();
                if p.len() < Self::POOLED {
                    p.push(m);
                }
            });
        }
    }
}

/// What a traversal of a term's DAG has visited: recorded from its [`Seen::UNRECORDED`]-th visit
/// on, as [`Memo`] does (spec 014 FR75). Most traversals visit a few nodes, and the table each
/// allocated, filled and dropped was a quarter of an inductive block's check on p11 (hash table
/// inserts, growth, allocation and zeroing: 0.25 G of 1.94 G, Dec 21).
struct Seen<K> {
    visits: u32,
    map: Option<FxHashMap<K, ()>>,
}

impl<K: std::hash::Hash + Eq> Seen<K> {
    /// Visits made before any is recorded: a node visited twice among them is visited again,
    /// as cheap as looking it up.
    const UNRECORDED: u32 = 64;

    fn new() -> Self {
        Seen {
            visits: 0,
            map: None,
        }
    }

    /// Whether `k` was visited before (as far as recorded), recording it.
    #[inline]
    fn visited(&mut self, k: K) -> bool {
        if self.visits < Self::UNRECORDED {
            self.visits += 1;
            return false;
        }
        self.map
            .get_or_insert_with(FxHashMap::default)
            .insert(k, ())
            .is_some()
    }
}

/// Generic replace with an offset (number of binders crossed), memoized on
/// `(expr, offset)` within the call. `f` returns `Some` to replace a subterm, `None`
/// to descend.
pub(crate) fn replace<T: TermsMut>(
    s: &mut T,
    e: ExprId,
    offset: u32,
    f: &mut impl FnMut(&mut T, ExprId, u32) -> Option<ExprId>,
) -> ExprId {
    replace_rec(s, e, offset, f, &mut Memo::new())
}

/// Generic replace with an offset (number of binders crossed), memoized on
/// `(expr, offset)`. `f` returns `Some` to replace a subterm, `None` to descend.
pub(crate) fn replace_rec<T: TermsMut>(
    s: &mut T,
    e: ExprId,
    offset: u32,
    f: &mut impl FnMut(&mut T, ExprId, u32) -> Option<ExprId>,
    cache: &mut Memo,
) -> ExprId {
    if let Some(r) = f(s, e, offset) {
        return r;
    }
    let key = (e.raw(), offset);
    if let Some(r) = cache.get(key) {
        return r;
    }
    let v = s.expr_view(e);
    let r = match v {
        ExprView::App(fun, a) => {
            let f2 = replace_rec(s, fun, offset, f, cache);
            let a2 = replace_rec(s, a, offset, f, cache);
            if f2 == fun && a2 == a {
                e
            } else {
                rebuild(s, v, &[f2, a2])
            }
        }
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
            let t2 = replace_rec(s, t, offset, f, cache);
            let b2 = replace_rec(s, b, offset + 1, f, cache);
            if t2 == t && b2 == b {
                e
            } else {
                rebuild(s, v, &[t2, b2])
            }
        }
        ExprView::Let(_, t, val, b, _) => {
            let t2 = replace_rec(s, t, offset, f, cache);
            let v2 = replace_rec(s, val, offset, f, cache);
            let b2 = replace_rec(s, b, offset + 1, f, cache);
            if t2 == t && v2 == val && b2 == b {
                e
            } else {
                rebuild(s, v, &[t2, v2, b2])
            }
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => {
            let x2 = replace_rec(s, x, offset, f, cache);
            if x2 == x { e } else { rebuild(s, v, &[x2]) }
        }
        _ => e,
    };
    cache.insert(key, r);
    r
}

/// Lifts loose bound variables `>= s` by `d`.
pub fn lift_loose_bvars<T: TermsMut>(st: &mut T, e: ExprId, s: u32, d: u32) -> ExprId {
    if d == 0 || s >= st.expr(e).loose_bvar_range() {
        return e;
    }
    replace(st, e, 0, &mut |st, m, off| {
        let s1 = s.saturating_add(off);
        let n = st.expr(m);
        if s1 >= n.loose_bvar_range() {
            return Some(m);
        }
        if let Shape::BVar(i) = n.shape()
            && i >= s1
        {
            let i = i.checked_add(d).expect("a variable's index in 32 bits");
            return Some(st.mk_bvar(i));
        }
        None
    })
}

/// Lowers loose bound variables `>= s` by `d` (requires `s >= d`).
pub fn lower_loose_bvars<T: TermsMut>(st: &mut T, e: ExprId, s: u32, d: u32) -> ExprId {
    if d == 0 || s >= st.expr(e).loose_bvar_range() {
        return e;
    }
    replace(st, e, 0, &mut |st, m, off| {
        let s1 = s.saturating_add(off);
        let n = st.expr(m);
        if s1 >= n.loose_bvar_range() {
            return Some(m);
        }
        if let Shape::BVar(i) = n.shape()
            && i >= s1
        {
            return Some(st.mk_bvar(i - d));
        }
        None
    })
}

/// Replaces loose bound variable `s + i` by `subst[i]` for `i < n`, and lowers the
/// loose bound variables above them by `n` (Lean's `instantiate(e, s, n, subst)`).
pub(crate) fn instantiate_from<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    s: u32,
    subst: &[ExprId],
) -> ExprId {
    let n = subst.len() as u32;
    if n == 0 || s >= st.expr(e).loose_bvar_range() {
        return e;
    }
    replace(st, e, 0, &mut |st, m, off| {
        let s1 = s.saturating_add(off);
        let node = st.expr(m);
        if s1 >= node.loose_bvar_range() {
            return Some(m);
        }
        if let Shape::BVar(vidx) = node.shape()
            && vidx >= s1
        {
            return Some(if vidx - s1 < n {
                let v = subst[(vidx - s1) as usize];
                lift_loose_bvars(st, v, 0, off)
            } else {
                st.mk_bvar(vidx - n)
            });
        }
        None
    })
}

/// `instantiate(e, v)` for a single value: bound variable 0 becomes `v`.
pub fn instantiate1<T: TermsMut>(st: &mut T, e: ExprId, v: ExprId) -> ExprId {
    instantiate_from(st, e, 0, &[v])
}

/// `instantiate_rev(e, subst)`: bound variable `i` becomes `subst[n - 1 - i]`.
pub fn instantiate_rev<T: TermsMut>(st: &mut T, e: ExprId, subst: &[ExprId]) -> ExprId {
    let n = subst.len() as u32;
    if n == 0 || st.expr(e).loose_bvar_range() == 0 {
        return e;
    }
    // The store keeps the results: the same body is instantiated at the same terms again and
    // again (three calls in four in Mathlib's `Module.FinitePresentation`).
    let raw: smallvec::SmallVec<[u32; 8]> = subst.iter().map(|a| a.raw()).collect();
    if let Some(r) = st
        .subst_memo()
        .and_then(|m| m.get(e, slean_term::Subst::Rev, &raw, &[]))
    {
        return r;
    }
    let r = replace(st, e, 0, &mut |st, m, off| {
        let node = st.expr(m);
        if off >= node.loose_bvar_range() {
            return Some(m);
        }
        if let Shape::BVar(vidx) = node.shape()
            && vidx >= off
        {
            return Some(if vidx - off < n {
                let v = subst[(n - (vidx - off) - 1) as usize];
                lift_loose_bvars(st, v, 0, off)
            } else {
                st.mk_bvar(vidx - n)
            });
        }
        None
    });
    if let Some(m) = st.subst_memo() {
        m.insert(e, slean_term::Subst::Rev, &raw, &[], r);
    }
    r
}

/// Replaces the free variables `fvars[i]` by bound variables, the last one becoming
/// `#0` (Lean's `abstract`).
pub fn abstract_fvars<T: TermsMut>(st: &mut T, e: ExprId, fvars: &[ExprId]) -> ExprId {
    abstract_fvars_with(st, e, fvars.len() as u32, |_, m| {
        fvars.iter().rposition(|&x| x == m).map(|i| i as u32)
    })
}

/// [`abstract_fvars`] of `n` free variables, `pos` giving the position among them of a free
/// variable's term (the last, if it is there twice). A caller that knows a variable's position
/// from its id finds it without a scan of the `n`, and each bound variable is made once a call
/// (spec 014 FR75: an inductive block's check abstracts every term it checks over all the
/// block's variables).
pub(crate) fn abstract_fvars_with<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    n: u32,
    pos: impl Fn(&T, ExprId) -> Option<u32>,
) -> ExprId {
    if n == 0 || !st.expr(e).has_fvar() {
        return e;
    }
    // The bound variables made, by index: room for those of the `n` under a few binders.
    let mut bvars: smallvec::SmallVec<[Option<ExprId>; 32]> =
        smallvec::SmallVec::from_elem(None, n as usize + 8);
    replace(st, e, 0, &mut |st, m, off| {
        let node = st.expr(m);
        if !node.has_fvar() {
            return Some(m);
        }
        if node.kind() == ExprKind::FVar {
            let Some(i) = pos(st, m) else {
                return Some(m);
            };
            let v = (n - i - 1)
                .checked_add(off)
                .expect("a variable's index in 32 bits");
            let k = v as usize;
            if bvars.len() <= k {
                bvars.resize(k + 1, None);
            }
            return Some(*bvars[k].get_or_insert_with(|| st.mk_bvar(v)));
        }
        None
    })
}

/// Whether bound variable `i` occurs loose in `e`.
pub fn has_loose_bvar<T: Terms>(st: &T, e: ExprId, i: u32) -> bool {
    fn go<T: Terms>(st: &T, e: ExprId, i: u32, seen: &mut Seen<(u32, u32)>) -> bool {
        let n = st.expr(e);
        if i >= n.loose_bvar_range() {
            return false;
        }
        // A term of range at most 31 without a `let` keeps its support in its node.
        if let Some(m) = n.support_mask() {
            return m >> i & 1 != 0;
        }
        if seen.visited((e.raw(), i)) {
            return false;
        }
        match n.shape() {
            Shape::BVar(v) => v == i,
            Shape::App(f, a) => go(st, f, i, seen) || go(st, a, i, seen),
            Shape::Lam(t, b) | Shape::Pi(t, b) => go(st, t, i, seen) || go(st, b, i + 1, seen),
            Shape::Let(t, v) => {
                go(st, t, i, seen) || go(st, v, i, seen) || go(st, st.let_body(e), i + 1, seen)
            }
            Shape::MData(_, x) | Shape::Proj(_, x) => go(st, x, i, seen),
            _ => false,
        }
    }
    go(st, e, i, &mut Seen::new())
}

/// Replaces universe parameters `ps[i]` by `ls[i]` everywhere in `e`, rebuilding universes as
/// the kernel does or, with `meta`, as Meta's `Expr.instantiateLevelParams` does
/// ([`crate::level::LevelOps::instantiate_level`]).
pub fn instantiate_lparams<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    ps: &[NameId],
    ls: &[LevelId],
    meta: bool,
) -> ExprId {
    if ps.is_empty() || !st.expr(e).has_level_param() {
        return e;
    }
    let kind = slean_term::Subst::LParams(meta);
    let ps_raw: smallvec::SmallVec<[u32; 8]> = ps.iter().map(|p| p.raw()).collect();
    let ls_raw: smallvec::SmallVec<[u32; 8]> = ls.iter().map(|l| l.raw()).collect();
    if let Some(r) = st
        .subst_memo()
        .and_then(|m| m.get(e, kind, &ps_raw, &ls_raw))
    {
        return r;
    }
    let mut lcache: FxHashMap<u32, LevelsId> = FxHashMap::default();
    let r = replace(st, e, 0, &mut |st, m, _| {
        let node = st.expr(m);
        if !node.has_level_param() {
            return Some(m);
        }
        match node.shape() {
            Shape::Sort(l) => {
                let l2 = st.instantiate_level(l, ps, ls, meta);
                Some(st.mk_sort(l2))
            }
            Shape::Const(c, us) => {
                let us2 = if let Some(&r) = lcache.get(&us.raw()) {
                    r
                } else {
                    let old: Vec<LevelId> = st.levels(us).to_vec();
                    let new: Vec<LevelId> = old
                        .iter()
                        .map(|&l| st.instantiate_level(l, ps, ls, meta))
                        .collect();
                    let r = st.intern_levels(&new);
                    lcache.insert(us.raw(), r);
                    r
                };
                Some(st.mk_const(c, us2))
            }
            _ => None,
        }
    });
    if let Some(m) = st.subst_memo() {
        m.insert(e, kind, &ps_raw, &ls_raw, r);
    }
    r
}

/// Lean's `cheap_beta_reduce`.
pub fn cheap_beta_reduce<T: TermsMut>(st: &mut T, e: ExprId) -> ExprId {
    if st.expr(e).kind() != ExprKind::App {
        return e;
    }
    let mut args = Vec::new();
    let mut f = st.app_spine(e, &mut args);
    if st.expr(f).kind() != ExprKind::Lam {
        return e;
    }
    let mut i = 0;
    while st.expr(f).kind() == ExprKind::Lam && i < args.len() {
        i += 1;
        f = st.expr(f).binder_body();
    }
    let fnode = st.expr(f);
    if fnode.loose_bvar_range() == 0 {
        st.mk_apps(f, &args[i..])
    } else if let Shape::BVar(v) = fnode.shape()
        && (v as usize) < i
    {
        // A variable bound outside the consumed lambdas (a term with loose variables) is left
        // alone (spec 014 FR20).
        let h = args[i - v as usize - 1];
        st.mk_apps(h, &args[i..])
    } else {
        e
    }
}

/// Lean's `consume_type_annotations`: strips `optParam`, `autoParam`, `outParam` and
/// `semiOutParam` wrappers.
pub(crate) fn consume_type_annotations<T: TermsMut>(
    st: &mut T,
    names: &crate::names::Names,
    mut e: ExprId,
) -> ExprId {
    loop {
        let mut args = Vec::new();
        let f = st.app_spine(e, &mut args);
        if let ExprView::Const(c, _) = st.expr_view(f) {
            if (c == names.opt_param || c == names.auto_param) && args.len() == 2 {
                e = args[0];
                continue;
            }
            if (c == names.out_param || c == names.semi_out_param) && args.len() == 1 {
                e = args[0];
                continue;
            }
        }
        return e;
    }
}

/// Structural equality ignoring binder names and binder infos (Lean's `==` on `expr`,
/// `expr_eq_fn` without binder info comparison).
pub fn expr_eqv<T: Terms>(st: &T, a: ExprId, b: ExprId) -> bool {
    fn go<T: Terms>(st: &T, a: ExprId, b: ExprId, seen: &mut Seen<(u32, u32)>) -> bool {
        if a == b {
            return true;
        }
        let (na, nb) = (st.expr(a), st.expr(b));
        if na.kind() != nb.kind() || na.loose_bvar_range() != nb.loose_bvar_range() {
            return false;
        }
        if seen.visited((a.raw(), b.raw())) {
            return true;
        }
        match (na.shape(), nb.shape()) {
            (Shape::App(f1, a1), Shape::App(f2, a2)) => {
                go(st, f1, f2, seen) && go(st, a1, a2, seen)
            }
            (Shape::Lam(t1, b1), Shape::Lam(t2, b2)) | (Shape::Pi(t1, b1), Shape::Pi(t2, b2)) => {
                go(st, t1, t2, seen) && go(st, b1, b2, seen)
            }
            (Shape::Let(t1, v1), Shape::Let(t2, v2)) => {
                na.let_nondep() == nb.let_nondep()
                    && go(st, t1, t2, seen)
                    && go(st, v1, v2, seen)
                    && go(st, st.let_body(a), st.let_body(b), seen)
            }
            (Shape::MData(m1, x1), Shape::MData(m2, x2)) => {
                mdata_eqv(st, m1, m2) && go(st, x1, x2, seen)
            }
            (Shape::Proj(i1, x1), Shape::Proj(i2, x2)) => {
                st.proj_struct(a) == st.proj_struct(b) && i1 == i2 && go(st, x1, x2, seen)
            }
            (sa, sb) => sa == sb,
        }
    }
    go(st, a, b, &mut Seen::new())
}

/// Lean's `has_loose_bvars_in_domain` used by `infer_implicit`.
fn has_loose_bvars_in_domain<T: Terms>(st: &T, b: ExprId, vidx: u32, strict: bool) -> bool {
    if let ExprView::Pi(_, d, body, bi) = st.expr_view(b) {
        if has_loose_bvar(st, d, vidx) {
            if bi == BinderInfo::Default {
                return true;
            } else if has_loose_bvars_in_domain(st, body, 0, strict) {
                return true;
            }
        }
        has_loose_bvars_in_domain(st, body, vidx + 1, strict)
    } else if !strict {
        has_loose_bvar(st, b, vidx)
    } else {
        false
    }
}

/// Lean's `infer_implicit(t, strict)` over all leading binders.
pub(crate) fn infer_implicit<T: TermsMut>(st: &mut T, t: ExprId, strict: bool) -> ExprId {
    if let ExprView::Pi(n, d, body, bi) = st.expr_view(t) {
        let new_body = infer_implicit(st, body, strict);
        if bi != BinderInfo::Default {
            st.mk_pi(n, d, new_body, bi)
        } else if has_loose_bvars_in_domain(st, new_body, 0, strict) {
            st.mk_pi(n, d, new_body, BinderInfo::Implicit)
        } else {
            st.mk_pi(n, d, new_body, bi)
        }
    } else {
        t
    }
}

/// Lean's `==` on metadata: syntax is compared without where it stands in the source
/// (`Syntax.structEq`, Init/Meta/Defs.lean, which `DataValue`'s `BEq` uses).
pub(crate) fn mdata_eqv<T: Terms>(st: &T, a: MDataId, b: MDataId) -> bool {
    fn text<'t, T: Terms>(st: &'t T, s: &Substring) -> Option<&'t str> {
        let (from, to) = (usize::try_from(s.start), usize::try_from(s.stop));
        st.str(s.str).get(from.ok()?..to.ok()?)
    }
    fn same<T: Terms>(st: &T, a: SyntaxId, b: SyntaxId) -> bool {
        a == b
            || match (st.syntax(a), st.syntax(b)) {
                (SyntaxNode::Missing, SyntaxNode::Missing) => true,
                (
                    SyntaxNode::Node { kind, args, .. },
                    SyntaxNode::Node {
                        kind: k, args: xs, ..
                    },
                ) => {
                    kind == k
                        && args.len() == xs.len()
                        && args.iter().zip(xs).all(|(&x, &y)| same(st, x, y))
                }
                (SyntaxNode::Atom { val, .. }, SyntaxNode::Atom { val: v, .. }) => val == v,
                (
                    SyntaxNode::Ident {
                        raw_val,
                        val,
                        preresolved,
                        ..
                    },
                    SyntaxNode::Ident {
                        raw_val: r,
                        val: v,
                        preresolved: p,
                        ..
                    },
                ) => {
                    (raw_val == r || text(st, raw_val).is_some_and(|a| text(st, r) == Some(a)))
                        && val == v
                        && preresolved == p
                }
                _ => false,
            }
    }
    if a == b {
        return true;
    }
    let (a, b) = (&st.mdata(a).0, &st.mdata(b).0);
    a.len() == b.len()
        && a.iter().zip(b).all(|((n, x), (m, y))| {
            n == m
                && match (x, y) {
                    (&DataValue::Syntax(x), &DataValue::Syntax(y)) => same(st, x, y),
                    _ => x == y,
                }
        })
}

/// Whether `e` contains a subterm satisfying `p` (memoized).
pub(crate) fn find<T: Terms>(
    st: &T,
    e: ExprId,
    p: &mut impl FnMut(ExprId, &ExprNode) -> bool,
) -> bool {
    fn go<T: Terms>(
        st: &T,
        e: ExprId,
        p: &mut impl FnMut(ExprId, &ExprNode) -> bool,
        seen: &mut Seen<u32>,
    ) -> bool {
        if seen.visited(e.raw()) {
            return false;
        }
        let n = st.expr(e);
        if p(e, n) {
            return true;
        }
        match n.shape() {
            Shape::App(f, a) => go(st, f, p, seen) || go(st, a, p, seen),
            Shape::Lam(t, b) | Shape::Pi(t, b) => go(st, t, p, seen) || go(st, b, p, seen),
            Shape::Let(t, v) => {
                go(st, t, p, seen) || go(st, v, p, seen) || go(st, st.let_body(e), p, seen)
            }
            Shape::MData(_, x) | Shape::Proj(_, x) => go(st, x, p, seen),
            _ => false,
        }
    }
    go(st, e, p, &mut Seen::new())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR20 (audit M4): `cheap_beta_reduce` leaves alone a body whose variable is bound
    /// outside the lambdas it consumes (a term with loose variables), instead of indexing past
    /// the arguments.
    #[test]
    fn a_loose_variable_is_not_beta_reduced() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let x = b.mk_name_from_dotted("x");
        let prop = b.mk_sort(LevelId::ZERO);
        let loose = b.mk_bvar(3);
        let f = b.mk_lam(x, prop, loose, BinderInfo::Default);
        let e = b.mk_app(f, prop);
        assert_eq!(cheap_beta_reduce(&mut b, e), e);
        let bound = b.mk_bvar(0);
        let id = b.mk_lam(x, prop, bound, BinderInfo::Default);
        let e = b.mk_app(id, prop);
        assert_eq!(cheap_beta_reduce(&mut b, e), prop);
    }

    /// spec 014 FR75: a traversal records its visits only from its `Seen::UNRECORDED`-th on
    /// (a small one allocates no table), and still visits a shared node once after that: the
    /// searches over a term of 2^40 paths, each level the application of the level below to
    /// itself, end, and find what is there and nothing else.
    #[test]
    fn a_traversal_records_its_visits_once_it_is_long() {
        let mut seen: Seen<u32> = Seen::new();
        for _ in 0..2 {
            for k in 0..Seen::<u32>::UNRECORDED / 2 {
                assert!(!seen.visited(k));
            }
        }
        assert!(seen.map.is_none());
        assert!(!seen.visited(1000));
        assert!(seen.visited(1000));
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let x = b.mk_name_from_dotted("x");
        let prop = b.mk_sort(LevelId::ZERO);
        let v0 = b.mk_bvar(0);
        let mut e = b.mk_app(prop, v0);
        for _ in 0..40 {
            e = b.mk_app(e, e);
        }
        assert!(has_loose_bvar(&b, e, 0));
        assert!(!has_loose_bvar(&b, e, 1));
        let l = b.mk_lam(x, prop, e, BinderInfo::Default);
        assert!(!has_loose_bvar(&b, l, 0));
        let mut hits = 0;
        assert!(find(&b, e, &mut |_, n| {
            hits += 1;
            n.kind() == ExprKind::BVar
        }));
        assert!(hits > 0);
        assert!(!find(&b, e, &mut |_, n| n.kind() == ExprKind::Lam));
        let v1 = b.mk_bvar(1);
        let mut e2 = b.mk_app(prop, v1);
        for _ in 0..40 {
            e2 = b.mk_app(e2, e2);
        }
        assert!(expr_eqv(&b, e, e));
        assert!(!expr_eqv(&b, e, e2));
    }

    /// spec 014 FR75: [`abstract_fvars_with`] abstracts the free variables its positions name as
    /// [`abstract_fvars`] does the same list (the last of a variable listed twice), under
    /// binders too, each bound variable made once.
    #[test]
    fn abstracting_by_position_is_abstracting_by_list() {
        let store = slean_term::Store::new();
        let mut b = store.builder();
        let x = b.mk_name_from_dotted("x");
        let prop = b.mk_sort(LevelId::ZERO);
        let fvs: Vec<ExprId> = (0..5).map(|i| b.mk_fvar(FVarId(i))).collect();
        let a = b.mk_app(fvs[1], fvs[3]);
        let a = b.mk_app(a, fvs[1]);
        let lam = b.mk_lam(x, fvs[0], a, BinderInfo::Default);
        let e = b.mk_app(lam, fvs[4]);
        let e = b.mk_app(e, prop);
        for k in 0..=5 {
            let by_list = abstract_fvars(&mut b, e, &fvs[..k]);
            let by_pos = abstract_fvars_with(&mut b, e, k as u32, |st, m| match st.expr_view(m) {
                ExprView::FVar(FVarId(i)) if (i as usize) < k => Some(i),
                _ => None,
            });
            assert_eq!(by_list, by_pos, "{k}");
        }
        // A list naming a variable twice: the last position is its.
        let twice = [fvs[1], fvs[2], fvs[1]];
        let by_list = abstract_fvars(&mut b, e, &twice);
        let by_pos = abstract_fvars_with(&mut b, e, 3, |st, m| match st.expr_view(m) {
            ExprView::FVar(FVarId(1)) => Some(2),
            ExprView::FVar(FVarId(2)) => Some(1),
            _ => None,
        });
        assert_eq!(by_list, by_pos);
    }

    /// spec 014 FR15: `expr_eqv` compares `MData` `KVMap` payloads (matching Lean's `expr_eq_fn`),
    /// so distinct metadata annotations (such as `@&` vs `no_index`) are not conflated in nested
    /// inductive deduplication or generated-constant verification.
    #[test]
    fn expr_eqv_distinguishes_mdata_payloads() {
        let s = Store::new();
        let mut b = s.builder();
        let k_borrowed = b.mk_name_str(NameId::ANONYMOUS, "borrowed");
        let k_noindex = b.mk_name_str(NameId::ANONYMOUS, "noindex");
        let m_borrowed = b.intern_mdata(KVMap(vec![(k_borrowed, DataValue::Bool(true))]));
        let m_noindex = b.intern_mdata(KVMap(vec![(k_noindex, DataValue::Bool(true))]));
        let inner = b.mk_sort(LevelId::ZERO);
        let e1 = b.mk_mdata(m_borrowed, inner);
        let e2 = b.mk_mdata(m_noindex, inner);
        let e1_again = b.mk_mdata(m_borrowed, inner);
        assert!(expr_eqv(&b, e1, e1_again));
        assert!(!expr_eqv(&b, e1, e2));
        // Equal KVMap contents across base Store and Local overlay compare equal.
        drop(b);
        let frozen = s.freeze();
        let mut local = Local::new(&frozen);
        let k_borrowed_l = local.mk_name_str(NameId::ANONYMOUS, "borrowed");
        let m_borrowed_l = local.intern_mdata(KVMap(vec![(k_borrowed_l, DataValue::Bool(true))]));
        let e1_local = local.mk_mdata(m_borrowed_l, inner);
        assert!(expr_eqv(&local, e1, e1_local));
        assert!(!expr_eqv(&local, e2, e1_local));
    }
}
