//! spec 014 FR31: how deep Lean's kernel recurses to check a term.
//!
//! Lean counts the nested calls of `infer_type_core`, `whnf_core` and `is_def_eq_core`
//! (src/kernel/type_checker.cpp, v4.36.0) and raises `deepRecursion` past `maxRecDepth × 16`
//! (`scope_rec_depth`, src/runtime/interrupt.cpp). slean-kernel makes other calls, but those of
//! `infer_type_core` on the terms a `type_checker` is given to check, a declaration's own or what an
//! inductive type generates, follow from the terms alone, and are counted here: in Lean's order, with
//! its cache, a chain of binders in one call. Lean's kernel nests at least as deep (it also reduces and
//! compares types), so a term past the limit here is `deepRecursion` there, and no declaration Lean
//! accepts is refused for its depth.

use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_term::{BinderInfo, ExprId, ExprView, FVarId, NameId, TermsMut};

/// Whether one `type_checker` that checks the terms `roots`, one after the other, nests more than `limit`
/// calls of `infer_type_core`. Their free variables have numbers below `first`. (To be asked where one of
/// them is nested so deep, [`nested_past`]: most are not, and need no count.)
pub fn past_limit<T: TermsMut>(st: &mut T, roots: &[ExprId], limit: usize, first: u32) -> bool {
    infer_type_depth(st, roots, limit, first) > limit
}

/// Whether a term of `root` is under `limit` others or more: one nested less deep makes no more calls than
/// that. (No recursion here nor below: the terms are nested deep.)
pub fn nested_past<T: TermsMut>(st: &T, root: ExprId, limit: usize) -> bool {
    let mut heights: FxHashMap<ExprId, usize> = FxHashMap::default();
    let mut stack = vec![root];
    while let Some(&e) = stack.last() {
        let parts = match st.expr_view(e) {
            ExprView::App(a, b) | ExprView::Lam(_, a, b, _) | ExprView::Pi(_, a, b, _) => {
                [Some(a), Some(b), None]
            }
            ExprView::Let(_, a, b, c, _) => [Some(a), Some(b), Some(c)],
            ExprView::MData(_, a) | ExprView::Proj(_, _, a) => [Some(a), None, None],
            _ => [None; 3],
        };
        let (waiting, mut height) = (stack.len(), 1);
        for part in parts.into_iter().flatten() {
            match heights.get(&part) {
                Some(&h) => height = height.max(h + 1),
                None => stack.push(part),
            }
        }
        if stack.len() == waiting {
            if height > limit {
                return true;
            }
            heights.insert(e, height);
            stack.pop();
        }
    }
    false
}

/// The most nested calls of `infer_type_core` that checking the terms `roots` makes, one after the
/// other, each binder a local of its own, numbered from `first`; past `limit`, how many the first call
/// past it makes, where Lean's kernel stops too: a term whose binders of two kinds alternate is opened
/// again at each level, which on a deep one takes both kernels seconds up to the limit, and would take
/// minutes to its end.
fn infer_type_depth<T: TermsMut>(st: &mut T, roots: &[ExprId], limit: usize, first: u32) -> usize {
    let mut cached: FxHashSet<ExprId> = FxHashSet::default();
    let (mut locals, mut deepest) = (first, 0);
    for &root in roots {
        let mut calls = vec![(opened(st, root, &[]), 1)];
        while let Some((e, depth)) = calls.pop() {
            deepest = deepest.max(depth);
            if deepest > limit {
                return deepest;
            }
            if !cached.insert(e) {
                continue;
            }
            let from = calls.len();
            match st.expr_view(e) {
                ExprView::App(f, a) => calls.extend([(f, depth + 1), (a, depth + 1)]),
                ExprView::MData(_, x) | ExprView::Proj(_, _, x) => calls.push((x, depth + 1)),
                // `infer_lambda`, `infer_pi` and `infer_let`: a loop over the binders of one kind,
                // each a new local, then their body.
                ExprView::Lam(..) | ExprView::Pi(..) | ExprView::Let(..) => {
                    let kind = st.expr(e).kind();
                    let mut fvars = Vec::new();
                    let mut body = e;
                    while st.expr(body).kind() == kind {
                        let (ty, value, next) = match st.expr_view(body) {
                            ExprView::Lam(_, ty, b, _) | ExprView::Pi(_, ty, b, _) => (ty, None, b),
                            ExprView::Let(_, ty, v, b, _) => (ty, Some(v), b),
                            _ => break,
                        };
                        for x in std::iter::once(ty).chain(value) {
                            calls.push((opened(st, x, &fvars), depth + 1));
                        }
                        fvars.push(st.mk_fvar(FVarId(locals)));
                        locals += 1;
                        body = next;
                    }
                    calls.push((opened(st, body, &fvars), depth + 1));
                }
                _ => {}
            }
            // The first call is the next to pop.
            calls[from..].reverse();
        }
    }
    deepest
}

/// `root` with `fvars` for its loose bound variables, the last for `#0` (`instantiate_rev`), and
/// binders of no name, which Lean's cache does not compare.
fn opened<T: TermsMut>(st: &mut T, root: ExprId, fvars: &[ExprId]) -> ExprId {
    if !fvars.is_empty() && st.expr(root).loose_bvar_range() == 0 {
        return root;
    }
    // By term and binders crossed.
    let mut done: FxHashMap<(ExprId, u32), ExprId> = FxHashMap::default();
    let mut stack = vec![(root, 0)];
    while let Some(&(e, off)) = stack.last() {
        if done.contains_key(&(e, off)) {
            stack.pop();
            continue;
        }
        let v = st.expr_view(e);
        // Under a binder, one more is crossed; with no variable to replace, a term is the same
        // whatever was crossed.
        let under = if fvars.is_empty() { 0 } else { off + 1 };
        let parts: [Option<(ExprId, u32)>; 3] = match v {
            // A term with no variable to replace had its binders' names dropped when the root was opened.
            _ if !fvars.is_empty() && st.expr(e).loose_bvar_range() <= off => [None; 3],
            ExprView::App(f, a) => [Some((f, off)), Some((a, off)), None],
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => {
                [Some((t, off)), Some((b, under)), None]
            }
            ExprView::Let(_, t, v, b, _) => [Some((t, off)), Some((v, off)), Some((b, under))],
            ExprView::MData(_, x) | ExprView::Proj(_, _, x) => [Some((x, off)), None, None],
            _ => [None; 3],
        };
        let waiting = stack.len();
        stack.extend(
            parts
                .into_iter()
                .flatten()
                .filter(|p| !done.contains_key(p)),
        );
        if stack.len() > waiting {
            continue;
        }
        let part = |i: usize| parts.get(i).copied().flatten().map_or(e, |p| done[&p]);
        let (a, b, c) = (part(0), part(1), part(2));
        let v = match v {
            _ if parts[0].is_none() => match v {
                ExprView::BVar(i) if i >= off => fvars
                    .iter()
                    .rev()
                    .nth((i - off) as usize)
                    .map_or(v, |&x| st.expr_view(x)),
                v => v,
            },
            ExprView::App(..) => ExprView::App(a, b),
            ExprView::Lam(..) => ExprView::Lam(NameId::ANONYMOUS, a, b, BinderInfo::Default),
            ExprView::Pi(..) => ExprView::Pi(NameId::ANONYMOUS, a, b, BinderInfo::Default),
            ExprView::Let(_, _, _, _, nondep) => ExprView::Let(NameId::ANONYMOUS, a, b, c, nondep),
            ExprView::MData(m, _) => ExprView::MData(m, a),
            ExprView::Proj(s, i, _) => ExprView::Proj(s, i, a),
            v => v,
        };
        let r = st.intern_expr(v);
        done.insert((e, off), r);
        stack.pop();
    }
    done[&(root, 0)]
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::Store;

    /// spec 014 FR31: the nested calls `infer_type_core` makes on a term: one for each application
    /// and argument, one for a whole chain of binders of a kind, none below a term it met before,
    /// whatever its binders are called and however its variables are counted.
    #[test]
    fn the_nested_calls_of_infer_type_core_are_counted() {
        let store = Store::new();
        let mut b = store.builder();
        let st = &mut b;
        let [x, y, f, c, t] =
            ["x", "y", "f", "c", "t"].map(|s| st.mk_name_str(NameId::ANONYMOUS, s));
        let ls = st.intern_levels(&[]);
        let [f, c, t] = [f, c, t].map(|n| st.mk_const(n, ls));
        // `f (f … e)`
        let nest = |st: &mut _, n: usize, mut e: ExprId| {
            for _ in 0..n {
                e = TermsMut::mk_app(st, f, e);
            }
            e
        };
        let check = |st: &mut _, what: &str, roots: &[ExprId], depth: usize| {
            assert_eq!(infer_type_depth(st, roots, usize::MAX, 0), depth, "{what}");
            let past = |st: &mut _, limit| {
                roots.iter().any(|&e| nested_past(st, e, limit)) && past_limit(st, roots, limit, 0)
            };
            assert!(!past(st, depth), "{what}");
            assert!(past(st, depth - 1), "{what}");
        };
        check(st, "a constant", &[c], 1);
        let deep = nest(st, 100, c);
        check(st, "nested arguments", &[deep], 101);
        let mut wide = f;
        for _ in 0..100 {
            wide = st.mk_app(wide, c);
        }
        check(st, "one application's arguments", &[wide], 101);
        let (mut lams, mut pis, mut lets) = (c, t, c);
        for _ in 0..100 {
            lams = st.mk_lam(x, t, lams, BinderInfo::Default);
            pis = st.mk_pi(x, t, pis, BinderInfo::Default);
            lets = st.intern_expr(ExprView::Let(x, t, c, lets, false));
        }
        check(st, "a chain of lambdas", &[lams], 2);
        check(st, "a chain of function types", &[pis], 2);
        check(st, "a chain of `let`s", &[lets], 2);
        let mixed = st.mk_lam(x, t, lets, BinderInfo::Default);
        check(st, "a `let` under a lambda", &[mixed], 3);
        // `f` of a term met before, 100 deep, under 50 more applications.
        let again = nest(st, 50, deep);
        let both = st.mk_app(deep, again);
        check(st, "a term met before", &[both], 102);
        check(st, "a term met in the type", &[deep, again], 101);
        check(st, "the deeper one first", &[again, deep], 151);
        // The same under names of their own: `fun x => f … x` and `fun y => f … y`.
        let v0 = st.mk_bvar(0);
        let body = nest(st, 100, v0);
        let named = [x, y].map(|n| st.mk_lam(n, t, body, BinderInfo::Default));
        let far = nest(st, 50, named[1]);
        let both = st.mk_app(named[0], far);
        check(st, "a function met before under another name", &[both], 103);
        // `fun x => (f … x) (f … (fun y => f … x))`: `x` is `#0`, then `#1`.
        let v1 = st.mk_bvar(1);
        let inner = nest(st, 100, v1);
        let inner = st.mk_lam(y, t, inner, BinderInfo::Default);
        let far = nest(st, 50, inner);
        let both = st.mk_app(body, far);
        let both = st.mk_lam(x, t, both, BinderInfo::Default);
        check(st, "a term met before outside a binder", &[both], 103);
        // `fun x => (f … x) (f … (fun y => f … y))`: another variable, another term.
        let far = nest(st, 50, named[1]);
        let both = st.mk_app(body, far);
        let both = st.mk_lam(x, t, both, BinderInfo::Default);
        check(st, "a term of another variable", &[both], 154);
    }
}
