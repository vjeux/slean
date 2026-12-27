//! `Expr.instantiateBetaRevRange` (Lean v4.36.0's `src/Lean/Meta/InferType.lean`; Copyright (c) 2019 Microsoft Corporation,
//! Apache 2.0), by which `Meta` puts an application's arguments into its function's type, for both forms of a term.

use super::{Form, View};
use slean_base::hash::table::FxHashMap;
use std::hash::Hash;

/// A form that puts terms in the places of bound variables.
pub trait Instantiate: Form {
    /// A term in a table where Lean's has an `ExprStructEq`: equal where the terms are, binders' names included.
    type Structural: Eq + Hash;

    /// `e` as an `ExprStructEq`.
    fn structural(&mut self, e: Self::Expr) -> Self::Structural;
    /// `e.instantiateRev xs`
    fn instantiate_rev(&mut self, e: Self::Expr, xs: &[Self::Expr]) -> Self::Expr;
    /// `e.liftLooseBVars 0 d`
    fn lift_loose_bvars(&mut self, e: Self::Expr, d: u32) -> Self::Expr;
    /// `f.beta args`
    fn beta(&mut self, f: Self::Expr, args: &[Self::Expr]) -> Self::Expr;
    /// `i - n`
    fn lower_index(&mut self, i: Self::Index, n: u32) -> Self::Index;
    /// spec 001 FR5: Lean's `instantiateBetaRevRange` made so many terms, and so many small objects beside them, which aren't there.
    fn allocated(&mut self, terms: u64, beside: u64);
}

/// What Lean's `visit` allocates for each part it comes to, beside the new one: the key, the place in the table or what's found
/// there, and the result with the table.
const PART: u64 = 3;

/// `e.instantiateBetaRevRange 0 args.size args`: the loose bound variables of `e` instantiated with `args`
/// (`instantiateRevRange`), an application whose head becomes one of them beta-reduced (`betaRev`).
pub fn instantiate_beta_rev<F: Instantiate>(f: &mut F, e: F::Expr, args: &[F::Expr]) -> F::Expr {
    if !f.has_loose_bvars(e) || args.is_empty() {
        return e;
    }
    // `a.consumeMData.isLambda`
    let is_lambda = |mut a: F::Expr| {
        while let View::MData(_, x) = f.view(a) {
            a = x;
        }
        matches!(f.view(a), View::Lam(..))
    };
    if !args.iter().any(|&a| is_lambda(a)) {
        return f.instantiate_rev(e, args);
    }
    let mut b = BetaRev {
        f,
        args,
        cache: FxHashMap::default(),
        parts: 0,
    };
    let r = b.visit(e, 0);
    let (made, parts) = (b.cache.len() as u64, b.parts);
    f.allocated(made, PART * parts);
    r
}

/// `instantiateBetaRevRange`'s traversal; one cache for both visits, as Lean's.
struct BetaRev<'x, F: Instantiate> {
    f: &'x mut F,
    args: &'x [F::Expr],
    cache: FxHashMap<(F::Structural, u32), F::Expr>,
    /// The parts visited, those that the cache had, too.
    parts: u64,
}

impl<F: Instantiate> BetaRev<'_, F> {
    /// `visitBVar`
    fn visit_bvar(&mut self, i: F::Index, offset: u32) -> F::Expr {
        let n = self.args.len();
        // (`offset <= i`, since the term has a loose variable there)
        let at = self.f.small_index(i).map(|i| (i - offset) as usize);
        match at.filter(|&at| at < n) {
            Some(at) => self.f.lift_loose_bvars(self.args[n - at - 1], offset),
            None => {
                let i = self.f.lower_index(i, n as u32);
                self.f.mk(View::BVar(i))
            }
        }
    }

    /// `checkCache`
    fn cached(&mut self, e: F::Expr, offset: u32, k: impl FnOnce(&mut Self) -> F::Expr) -> F::Expr {
        self.parts += 1;
        if let Some(&r) = self.cache.get(&(self.f.structural(e), offset)) {
            return r;
        }
        let r = k(self);
        self.cache.insert((self.f.structural(e), offset), r);
        r
    }

    /// `visitWithoutBeta`
    fn visit_without_beta(&mut self, e: F::Expr, offset: u32) -> F::Expr {
        if offset >= self.f.loose_bvar_range(e) {
            return e;
        }
        match self.f.view(e) {
            View::App(g, a) => self.cached(e, offset, |s| s.visit_app(e, g, a, offset)),
            _ => self.visit(e, offset),
        }
    }

    /// `visitApp`
    fn visit_app(&mut self, e: F::Expr, g: F::Expr, a: F::Expr, offset: u32) -> F::Expr {
        let g = self.visit_without_beta(g, offset);
        let a = self.visit(a, offset);
        self.f.update(e, View::App(g, a))
    }

    /// `visit`
    fn visit(&mut self, e: F::Expr, offset: u32) -> F::Expr {
        if offset >= self.f.loose_bvar_range(e) {
            return e;
        }
        self.cached(e, offset, |s| {
            let v = match s.f.view(e) {
                View::Pi(n, d, b, bi) => {
                    let d = s.visit(d, offset);
                    View::Pi(n, d, s.visit(b, offset + 1), bi)
                }
                View::Lam(n, d, b, bi) => {
                    let d = s.visit(d, offset);
                    View::Lam(n, d, s.visit(b, offset + 1), bi)
                }
                View::Let(n, t, v, b, nondep) => {
                    let (t, v) = (s.visit(t, offset), s.visit(v, offset));
                    View::Let(n, t, v, s.visit(b, offset + 1), nondep)
                }
                View::MData(d, b) => View::MData(d, s.visit(b, offset)),
                View::Proj(c, i, b) => View::Proj(c, i, s.visit(b, offset)),
                View::BVar(i) => return s.visit_bvar(i, offset),
                View::App(g, a) => {
                    let (h, mut args) = s.f.spine(e);
                    if !matches!(s.f.view(h), View::BVar(_)) {
                        return s.visit_app(e, g, a, offset);
                    }
                    let h = s.visit(h, offset);
                    // (`getAppRevArgs`: from the last to the first)
                    for a in args.iter_mut().rev() {
                        *a = s.visit(*a, offset);
                    }
                    return s.f.beta(h, &args);
                }
                _ => unreachable!("a term with loose bound variables"),
            };
            s.f.update(e, v)
        })
    }
}
