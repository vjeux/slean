//! `Lean.Expr.instantiateLevelParams` (Lean v4.36.0 `src/Lean/Util/InstantiateLevelParams.lean`),
//! behind the hook of `lean-patches/0050-meta-instantiate-level-params.patch`, on SAFETY.md's safe
//! API.
//!
//! Lean's version is `Expr.replace` (C++ `lean_replace_expr`, `src/kernel/replace_fn.cpp`) calling
//! the closure `instantiateLevelParamsCore.replaceFn` on every visited node. This one walks the
//! term the same way: shared nodes cached by address, children in the same order, nodes rebuilt
//! through Lean's own `update*!` functions only when a child changed; the universe levels of
//! `const` and `sort` nodes are substituted as `Level.substParams` does, through Lean's
//! `Level.update*!`. The hook is an export! `hook` entry: with its module off (`SLEAN_RUST`
//! without `Lean.Util.InstantiateLevelParams`) it runs Lean's body, and `SLEAN_RUST_CHECK`
//! compares the two call by call.

#![forbid(unsafe_code)]

use lean_calls::lean::level as lcl;
use lean_obj::PtrMap;
use lean_types::lean::level::{Level, LevelView};
use lean_types::{List, ListApi};
use slean_core::rt::views::*;

lean_obj::export! {
    natives hook_entries;
    hook fn slean_meta_instantiate_level_params(e: &lean_types::lean::expr::Expr, ps: lean_types::List<lean_types::init::prelude::Name>, us: lean_types::List<lean_types::lean::level::Level>) -> lean_types::lean::expr::Expr = crate::level_params::instantiate original slean_meta_lean_instantiate_level_params owned module "Lean.Util.InstantiateLevelParams";
}

/// The substitution `ps ↦ us` and the cache of shared nodes.
struct Ilp<'a> {
    ps: &'a List<Name>,
    us: &'a List<Level>,
    cache: PtrMap<Expr, Expr>,
}

impl Ilp<'_> {
    /// `getParamSubst ps us n`: the level of the first parameter named `n`.
    fn param_subst(&self, n: &Name) -> Option<Level> {
        self.ps
            .iter()
            .zip(self.us.iter())
            .find(|(p, _)| *p == n)
            .map(|(_, u)| u.clone())
    }

    /// `Level.substParams.go u`.
    fn subst_level(&self, u: &Level) -> Level {
        match u.view() {
            LevelView::Succ { a0 } if u.has_param() => {
                lcl::update_succ_bang_impl(u, self.subst_level(a0))
            }
            LevelView::Max { a0, a1 } if u.has_param() => {
                lcl::update_max_bang_impl(u, self.subst_level(a0), self.subst_level(a1))
            }
            LevelView::Imax { a0, a1 } if u.has_param() => {
                lcl::update_i_max_bang_impl(u, self.subst_level(a0), self.subst_level(a1))
            }
            LevelView::Param { a0 } => self.param_subst(a0).unwrap_or_else(|| u.clone()),
            _ => u.clone(),
        }
    }

    /// `replace_rec_fn::apply`: the cached result of a shared node, or the node visited.
    fn visit(&mut self, e: &Expr) -> Expr {
        let shared = !e.as_obj().is_exclusive();
        if shared && let Some(r) = self.cache.get(e) {
            return r.clone();
        }
        let r = self.visit_core(e);
        if shared {
            self.cache.insert(e.clone(), r.clone());
        }
        r
    }

    fn visit_core(&mut self, e: &Expr) -> Expr {
        // `replaceFn`: `some e` without level parameters, the substituted levels of `const` and
        // `sort`; `none` otherwise, so the children are visited.
        if !e.has_level_param() {
            return e.clone();
        }
        match e.view() {
            ExprView::Const { us, .. } => {
                let us2 = List::from_vec(us.iter().map(|u| self.subst_level(u)).collect());
                e.update_const(us2)
            }
            ExprView::Sort { u } => {
                let u2 = self.subst_level(u);
                e.update_sort(u2)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(expr);
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(r#struct);
                e.update_proj(b)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.visit(r#fn);
                let a = self.visit(arg);
                e.update_app(f, a)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(binder_type);
                let b = self.visit(body);
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(binder_type);
                let b = self.visit(body);
                e.update_forall(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(r#type);
                let v = self.visit(value);
                let b = self.visit(body);
                e.update_let(t, v, b)
            }
            // Leaves without level parameters were returned above.
            _ => e.clone(),
        }
    }
}

/// The hook's Rust side: `e.instantiateLevelParams ps us` (the lists non-empty).
pub fn instantiate(e: &Expr, ps: List<Name>, us: List<Level>) -> Expr {
    thread_local! {
        /// One cache per thread, reused by every call (cleared after each); a nested call on the
        /// same thread finds it taken and uses its own.
        static CACHE: std::cell::Cell<Option<PtrMap<Expr, Expr>>> =
            const { std::cell::Cell::new(None) };
    }
    let mut st = Ilp {
        ps: &ps,
        us: &us,
        cache: CACHE.take().unwrap_or_default(),
    };
    let r = st.visit(e);
    st.cache.clear();
    CACHE.set(Some(st.cache));
    r
}

/// The other entries of `src/Lean/Util/InstantiateLevelParams.lean`: the substitution is the same
/// (the first parameter of that name, while both lists last), so each runs [`instantiate`].
pub mod exports {
    use super::*;
    use lean_obj::LArray;

    /// `e.instantiateLevelParams ps us`: `e` itself when either list is empty.
    pub fn instantiate_level_params(e: &Expr, ps: List<Name>, us: List<Level>) -> Expr {
        if ps.iter().next().is_none() || us.iter().next().is_none() {
            return e.clone();
        }
        instantiate(e, ps, us)
    }

    /// `e.instantiateLevelParamsNoCache ps us`: Lean's version only skips the cache of shared
    /// nodes, which changes no result.
    pub fn instantiate_level_params_no_cache(e: Expr, ps: List<Name>, us: List<Level>) -> Expr {
        if ps.iter().next().is_none() || us.iter().next().is_none() {
            return e;
        }
        instantiate(&e, ps, us)
    }

    /// `e.instantiateLevelParamsArray ps us`.
    pub fn instantiate_level_params_array(e: &Expr, ps: LArray<Name>, us: LArray<Level>) -> Expr {
        if ps.is_empty() || us.is_empty() {
            return e.clone();
        }
        let ps = List::from_vec(ps.iter().cloned().collect());
        let us = List::from_vec(us.iter().cloned().collect());
        instantiate(e, ps, us)
    }
}
