//! Term utilities: instantiation, abstraction, lifting, universe instantiation.
//!
//! Ported from Lean 4's `src/kernel/instantiate.cpp`, `abstract.cpp`, `expr.cpp` and
//! `local_ctx.cpp` (v4.36.0). Every traversal is a DAG traversal memoized per call, and
//! skips subterms whose cached loose bound variable range or flags show that nothing
//! changes.

use crate::walk::{Counted, Memo, Remembers, Seen, Walk};
use slean_base::hash::table::FxHashMap;
use slean_term::*;

use crate::level::LevelOps;

/// Rebuilds an expression node with new children (same kind and payload).
pub fn rebuild<T: TermsMut>(s: &mut T, v: ExprView, kids: &[ExprId]) -> ExprId {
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

/// Generic replace with an offset (number of binders crossed), memoized on
/// `(expr, offset)` within the call. `f` returns `Some` to replace a subterm, `None`
/// to descend.
pub fn replace<T: TermsMut>(
    s: &mut T,
    e: ExprId,
    offset: u32,
    f: &mut impl FnMut(&mut T, ExprId, u32) -> Option<ExprId>,
) -> ExprId {
    replace_rec(s, e, offset, f, &mut Memo::default())
}

/// Generic replace with an offset (number of binders crossed), memoized on
/// `(expr, offset)`. `f` returns `Some` to replace a subterm, `None` to descend.
pub(crate) fn replace_rec<T: TermsMut>(
    s: &mut T,
    e: ExprId,
    offset: u32,
    f: &mut impl FnMut(&mut T, ExprId, u32) -> Option<ExprId>,
    cache: &mut impl Remembers<(ExprId, u32)>,
) -> ExprId {
    if let Some(r) = f(s, e, offset) {
        return r;
    }
    let key = (e, offset);
    if let Some(r) = cache.get(key) {
        return r;
    }
    let v = s.expr_view(e);
    let made = match v {
        ExprView::App(fun, a) => {
            let f2 = replace_rec(s, fun, offset, f, cache);
            let a2 = replace_rec(s, a, offset, f, cache);
            (f2 != fun || a2 != a).then(|| rebuild(s, v, &[f2, a2]))
        }
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
            let t2 = replace_rec(s, t, offset, f, cache);
            let b2 = replace_rec(s, b, offset + 1, f, cache);
            (t2 != t || b2 != b).then(|| rebuild(s, v, &[t2, b2]))
        }
        ExprView::Let(_, t, val, b, _) => {
            let t2 = replace_rec(s, t, offset, f, cache);
            let v2 = replace_rec(s, val, offset, f, cache);
            let b2 = replace_rec(s, b, offset + 1, f, cache);
            (t2 != t || v2 != val || b2 != b).then(|| rebuild(s, v, &[t2, v2, b2]))
        }
        ExprView::MData(_, x) | ExprView::Proj(_, _, x) => {
            let x2 = replace_rec(s, x, offset, f, cache);
            (x2 != x).then(|| rebuild(s, v, &[x2]))
        }
        _ => None,
    };
    if made.is_some() {
        cache.made(key);
    }
    let r = made.unwrap_or(e);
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

/// `e` with its loose bound variable `i` replaced by `value(i)` for `i < n`, and the loose bound variables above them lowered by
/// `n`. The number is how many terms Lean's `instantiate` makes of `e`'s parts: one for each that has such a variable and isn't it,
/// once at each number of binders. (A part that's there as two objects is made twice by Lean's. And what it makes to put a value
/// under binders isn't counted.)
fn instantiate<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    n: u32,
    value: impl Fn(u32) -> ExprId,
) -> (ExprId, u32) {
    let mut parts = Counted::new();
    let put = &mut |st: &mut T, m: ExprId, off: u32| {
        let node = st.expr(m);
        if off >= node.loose_bvar_range() {
            return Some(m);
        }
        if let Shape::BVar(i) = node.shape()
            && i >= off
        {
            return Some(if i - off < n {
                lift_loose_bvars(st, value(i - off), 0, off)
            } else {
                st.mk_bvar(i - n)
            });
        }
        None
    };
    let r = replace_rec(st, e, 0, put, &mut parts);
    (r, parts.count())
}

/// `instantiate(e, v)` for a single value: bound variable 0 becomes `v`.
pub fn instantiate1<T: TermsMut>(st: &mut T, e: ExprId, v: ExprId) -> ExprId {
    instantiate1_counted(st, e, v).0
}

/// [`instantiate1`], and how many terms Lean's makes for it.
pub fn instantiate1_counted<T: TermsMut>(st: &mut T, e: ExprId, v: ExprId) -> (ExprId, u32) {
    if st.expr(e).loose_bvar_range() == 0 {
        return (e, 0);
    }
    instantiate(st, e, 1, |_| v)
}

/// `instantiate_rev(e, subst)`: bound variable `i` becomes `subst[n - 1 - i]`.
pub fn instantiate_rev<T: TermsMut>(st: &mut T, e: ExprId, subst: &[ExprId]) -> ExprId {
    instantiate_rev_counted(st, e, subst).0
}

/// [`instantiate_rev`], and how many terms Lean's makes for it.
pub fn instantiate_rev_counted<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    subst: &[ExprId],
) -> (ExprId, u32) {
    let n = subst.len() as u32;
    if n == 0 || st.expr(e).loose_bvar_range() == 0 {
        return (e, 0);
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
    let r = instantiate(st, e, n, |i| subst[(n - i - 1) as usize]);
    if let Some(m) = st.subst_memo() {
        m.insert(e, slean_term::Subst::Rev, &raw, &[], r);
    }
    r
}

/// How many terms Lean's makes where the first `n` loose bound variables of `e` get values, whatever these are
/// ([`instantiate_rev_counted`]), for who doesn't make them. `e` can have others past them, that somebody has given a value to by then:
/// a part that has only these isn't counted, nor one of which the node doesn't say which it has.
pub fn terms_of_values<T: TermsMut>(st: &mut T, e: ExprId, n: u32) -> u32 {
    if n == 0 || st.expr(e).loose_bvar_range() == 0 {
        return 0;
    }
    let kind = slean_term::Subst::Unmade;
    if let Some((_, made)) = st.subst_memo().and_then(|m| m.get(e, kind, &[n], &[])) {
        return made;
    }
    let all = st.expr(e).loose_bvar_range() <= n;
    let mut made = 0u32;
    let mut walk: Walk<(ExprId, u32)> = Walk::new(e);
    while let Some((x, under)) = walk.next(st, |(_, under), n| under < n.loose_bvar_range()) {
        let node = st.expr(x);
        let has_one = all
            || node.support_mask().is_some_and(|has| {
                let first = u32::MAX >> 32u32.saturating_sub(n).min(31);
                has.checked_shr(under).unwrap_or(0) & first != 0
            });
        if has_one && node.kind() != ExprKind::BVar {
            made = made.saturating_add(1);
        }
    }
    if let Some(m) = st.subst_memo() {
        m.insert(e, kind, &[n], &[], (e, made));
    }
    made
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

/// `e` with what `var` gives for its loose bound variable `i` in the place of each.
pub fn fill_loose_bvars<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    var: &mut impl FnMut(&mut T, u32) -> ExprId,
) -> ExprId {
    replace(st, e, 0, &mut |st, m, off| {
        let n = st.expr(m);
        if off >= n.loose_bvar_range() {
            return Some(m);
        }
        match n.shape() {
            Shape::BVar(i) if i >= off => Some(var(st, i - off)),
            _ => None,
        }
    })
}

/// [`fill_loose_bvars`] undone: `e` with the loose bound variable whose index `of` gives in the place of each free
/// variable that has one.
pub(crate) fn loose_bvars_of_fvars<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    of: impl Fn(ExprId) -> Option<u32>,
) -> ExprId {
    replace(st, e, 0, &mut |st, m, off| {
        let n = st.expr(m);
        if !n.has_fvar() {
            return Some(m);
        }
        (n.kind() == ExprKind::FVar).then(|| match of(m) {
            Some(i) => st.mk_bvar(i.checked_add(off).expect("a variable's index in 32 bits")),
            None => m,
        })
    })
}

/// The loose bound variables of `e`: bit `i % 64` of word `i / 64` for variable `i`.
pub(crate) fn loose_bvars<T: Terms>(st: &T, e: ExprId) -> Vec<u64> {
    let mut found = vec![0; st.expr(e).loose_bvar_range().div_ceil(64) as usize];
    let mut walk: Walk<(ExprId, u32)> = Walk::new(e);
    while let Some((x, under)) = walk.next(st, |(_, under), n| under < n.loose_bvar_range()) {
        if let Shape::BVar(i) = st.expr(x).shape() {
            let i = i - under;
            if let Some(w) = found.get_mut((i / 64) as usize) {
                *w |= 1 << (i % 64);
            }
        }
    }
    found
}

/// For `e`, a binder's body, and each body of a binder that follows from there on (`λ y, λ z, …`): whether it reads its
/// binder's variable. One walk for all of them.
pub(crate) fn bodies_that_read<T: Terms>(st: &T, e: ExprId) -> Vec<(ExprId, bool)> {
    let mut bodies = vec![(e, false)];
    // Notes what `part` reads, which has all of the binders so far around it.
    let note = |part: ExprId, bodies: &mut Vec<(ExprId, bool)>| {
        let mut walk: Walk<(ExprId, u32)> = Walk::new(part);
        while let Some((x, under)) = walk.next(st, |(_, under), n| under < n.loose_bvar_range()) {
            if let Shape::BVar(i) = st.expr(x).shape() {
                let from_the_last = (i - under) as usize + 1;
                let binder = bodies.len().checked_sub(from_the_last);
                if let Some((_, read)) = binder.and_then(|k| bodies.get_mut(k)) {
                    *read = true;
                }
            }
        }
    };
    let mut x = e;
    loop {
        x = match st.expr(x).shape() {
            Shape::Lam(t, b) | Shape::Pi(t, b) => {
                note(t, &mut bodies);
                b
            }
            Shape::Let(t, v) => {
                note(t, &mut bodies);
                note(v, &mut bodies);
                st.let_body(x)
            }
            _ => {
                note(x, &mut bodies);
                return bodies;
            }
        };
        bodies.push((x, false));
    }
}

/// Whether bound variable `i` occurs loose in `e`.
pub fn has_loose_bvar<T: Terms>(st: &T, e: ExprId, i: u32) -> bool {
    fn go<T: Terms>(st: &T, e: ExprId, i: u32, seen: &mut Seen<(ExprId, u32)>) -> bool {
        let n = st.expr(e);
        if i >= n.loose_bvar_range() {
            return false;
        }
        // A term of range at most 31 without a `let` keeps its support in its node.
        if let Some(m) = n.support_mask() {
            return m >> i & 1 != 0;
        }
        if !seen.first((e, i)) {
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
    go(st, e, i, &mut Seen::default())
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
    let all = instantiate_lparams_while(st, e, ps, ls, meta, |_| true);
    all.expect("nothing stops it")
}

/// [`instantiate_lparams`], unless `goes_on` says no at one of the term's parts: whoever has little stack asks how much is left.
pub(crate) fn instantiate_lparams_while<T: TermsMut>(
    st: &mut T,
    e: ExprId,
    ps: &[NameId],
    ls: &[LevelId],
    meta: bool,
    mut goes_on: impl FnMut(&T) -> bool,
) -> Option<ExprId> {
    if ps.is_empty() || !st.expr(e).has_level_param() {
        return Some(e);
    }
    // (Nobody asks how many terms this makes.)
    let kind = slean_term::Subst::LParams(meta);
    let ps_raw: smallvec::SmallVec<[u32; 8]> = ps.iter().map(|p| p.raw()).collect();
    let ls_raw: smallvec::SmallVec<[u32; 8]> = ls.iter().map(|l| l.raw()).collect();
    if let Some(r) = st
        .subst_memo()
        .and_then(|m| m.get(e, kind, &ps_raw, &ls_raw))
    {
        return Some(r.0);
    }
    let mut lcache: FxHashMap<u32, LevelsId> = FxHashMap::default();
    let mut stopped = false;
    let r = replace(st, e, 0, &mut |st, m, _| {
        stopped |= !goes_on(st);
        let node = st.expr(m);
        if stopped || !node.has_level_param() {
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
    if stopped {
        return None;
    }
    if let Some(m) = st.subst_memo() {
        m.insert(e, kind, &ps_raw, &ls_raw, (r, 0));
    }
    Some(r)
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

/// Lean's `consume_type_annotations` (`Expr.consumeTypeAnnotations`): `optParam α d` and
/// `autoParam α t` give `α`, `outParam α` and `semiOutParam α` too, as often as they nest.
pub fn consume_type_annotations<T: Terms>(
    st: &T,
    names: &crate::names::Names,
    mut e: ExprId,
) -> ExprId {
    while let ExprView::App(f, a) = st.expr_view(e) {
        e = match st.expr_view(f) {
            ExprView::Const(c, _) if c == names.out_param || c == names.semi_out_param => a,
            ExprView::App(g, ty)
                if matches!(st.expr_view(g), ExprView::Const(c, _)
                    if c == names.opt_param || c == names.auto_param) =>
            {
                ty
            }
            _ => break,
        };
    }
    e
}

/// Structural equality ignoring binder names and binder infos (Lean's `==` on `expr`,
/// `expr_eq_fn` without binder info comparison).
pub fn expr_eqv<T: Terms>(st: &T, a: ExprId, b: ExprId) -> bool {
    fn go<T: Terms>(st: &T, a: ExprId, b: ExprId, seen: &mut Seen<(ExprId, ExprId)>) -> bool {
        if a == b {
            return true;
        }
        let (na, nb) = (st.expr(a), st.expr(b));
        if na.kind() != nb.kind() || na.loose_bvar_range() != nb.loose_bvar_range() {
            return false;
        }
        if !seen.first((a, b)) {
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
    go(st, a, b, &mut Seen::default())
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
                    (DataValue::Kept(x), DataValue::Kept(y)) => x.first() == y.first(),
                    _ => x == y,
                }
        })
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

    /// spec 001 FR5: the terms that putting values into a term makes, as Lean counts them, are one for each part with a variable that
    /// is replaced, at each number of binders, and for no part twice: neither in a term of a few parts, whose walk remembers none,
    /// nor in one of many, nor where the store has the result from before.
    #[test]
    fn a_part_is_made_once() {
        use slean_base::random::Random;
        let base = slean_term::Store::new().freeze();
        // The parts with a variable under `off` binders that isn't one of theirs.
        fn parts<T: Terms>(st: &T, e: ExprId, off: u32, seen: &mut FxHashMap<(ExprId, u32), ()>) {
            let node = st.expr(e);
            if off >= node.loose_bvar_range() || seen.contains_key(&(e, off)) {
                return;
            }
            let under = match st.expr_view(e) {
                ExprView::BVar(_) => return,
                ExprView::App(f, a) => vec![(f, 0), (a, 0)],
                ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => vec![(t, 0), (b, 1)],
                ExprView::Let(_, t, v, b, _) => vec![(t, 0), (v, 0), (b, 1)],
                ExprView::MData(_, x) | ExprView::Proj(_, _, x) => vec![(x, 0)],
                _ => vec![],
            };
            seen.insert((e, off), ());
            for (x, more) in under {
                parts(st, x, off + more, seen);
            }
        }
        let (mut sizes, mut lets, mut fewer) = ([0; 2], 0, 0);
        for case in 0..400 {
            let r = &mut Random::of_case(135, case);
            let mut st = base.local();
            let n = st.mk_name_from_dotted("x");
            let c = st.mk_name_from_dotted("S");
            let values: Vec<ExprId> = (0..3).map(|i| st.mk_fvar(FVarId(i))).collect();
            let mut terms = vec![st.mk_sort(LevelId::ZERO)];
            terms.extend((0..4).map(|i| st.mk_bvar(i)));
            for _ in 0..r.pick(&[5, 40, 300]) + r.below(20) {
                let mut some = || *r.pick(&terms[terms.len().saturating_sub(12)..]);
                let (a, b, c2) = (some(), some(), some());
                terms.push(match r.below(8u32) {
                    0 => st.mk_lam(n, a, b, BinderInfo::Default),
                    1 => st.mk_pi(n, a, b, BinderInfo::Implicit),
                    2 => st.mk_let(n, a, b, c2, false),
                    3 => st.mk_proj(c, 0, a),
                    _ => st.mk_app(a, b),
                });
            }
            let e = *terms.last().expect("there are some");
            let mut seen = FxHashMap::default();
            parts(&st, e, 0, &mut seen);
            let made = seen.len() as u32;
            sizes[usize::from(made > 64)] += 1;
            let first = instantiate_rev_counted(&mut st, e, &values);
            assert_eq!(first.1, made, "case {case}");
            assert_eq!(instantiate_rev_counted(&mut st, e, &values), first);
            let one = instantiate1_counted(&mut st, e, values[2]);
            assert_eq!(one.1, made, "case {case}, one value");
            // Counted without being made: for all variables twice, and for the first `n` where the others have closed values already. A part
            // that has one of these counts, unless the node doesn't say which it has, for it has a `let`. Where there are no others all count.
            for _ in 0..2 {
                assert_eq!(terms_of_values(&mut st, e, 4), made, "case {case}");
            }
            for n in 1..4 {
                let has = |&&(x, off): &&_| (off..off + n).any(|i| has_loose_bvar(&st, x, i));
                let of_these: Vec<_> = seen.keys().filter(has).collect();
                let says = |x: &&&(ExprId, u32)| st.expr(x.0).support_mask().is_some();
                let counted = match st.expr(e).loose_bvar_range() <= n {
                    true => of_these.len(),
                    false => of_these.iter().filter(says).count(),
                };
                lets += usize::from(counted != of_these.len());
                let ours = terms_of_values(&mut st, e, n);
                assert_eq!(ours as usize, counted, "case {case}, {n} values");
                // (Lean's makes them of the term in which the others have theirs, where two of these parts can be one)
                let after = fill_loose_bvars(&mut st, e, &mut |st, i| match i < n {
                    true => st.mk_bvar(i),
                    false => values[0],
                });
                let leans = instantiate_rev_counted(&mut st, after, &values[..n as usize]).1;
                assert!(leans as usize <= of_these.len(), "case {case}, {n} values");
                fewer += usize::from((leans as usize) < of_these.len());
            }
        }
        assert!(lets > 100 && fewer > 100, "{lets}, {fewer}");
        assert!(sizes.iter().all(|&n| n > 100), "{sizes:?}");
    }

    /// spec 001 FR5: a node says which variables it has up to the 31st. So a part that has one past that, too, isn't counted for the first few of them,
    /// and it's counted for all.
    #[test]
    fn a_part_with_a_variable_past_the_31st_counts_for_all_of_them_alone() {
        let base = slean_term::Store::new().freeze();
        for (far, for_the_first) in [(30, 3), (31, 1), (40, 1)] {
            let st = &mut base.local();
            let [first, last, value] = [st.mk_bvar(0), st.mk_bvar(far), st.mk_fvar(FVarId(0))];
            // `#0 #0 #far (#0 #0)`
            let two = st.mk_app(first, first);
            let three = st.mk_app(two, last);
            let e = st.mk_app(three, two);
            assert_eq!(terms_of_values(st, e, 1), for_the_first, "#{far}");
            assert_eq!(terms_of_values(st, e, far + 1), 3, "#{far}");
            let all = vec![value; far as usize + 1];
            assert_eq!(instantiate_rev_counted(st, e, &all).1, 3, "#{far}");
        }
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
        let frozen = s.freeze();
        let mut local = Local::new(&frozen);
        let k_borrowed_l = local.mk_name_str(NameId::ANONYMOUS, "borrowed");
        let m_borrowed_l = local.intern_mdata(KVMap(vec![(k_borrowed_l, DataValue::Bool(true))]));
        let e1_local = local.mk_mdata(m_borrowed_l, inner);
        assert!(expr_eqv(&local, e1, e1_local));
        assert!(!expr_eqv(&local, e2, e1_local));
    }
}
