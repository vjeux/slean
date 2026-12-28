//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Arith/VarRename.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): renaming and collecting the variables of the commutative ring
//! solver's monomials and polynomials, in blocks (a program's chains go through Lean's own code), and of
//! its `Expr` (`Lean.Meta.Tactic.Grind.VarRename`'s `VarRename` and `VarCollector`).
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use lean_obj::Nat;
use lean_types::init::grind::ring::comm_solver::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::var_rename::{VarRename, VarRenameApi};
use lean_types::prelude::*;
use slean_base::number::Natural;
use slean_base::ring::{Mon as Monomial, Poly as Polynomial};
use slean_rt::containers::HashMapExt;

/// `VarCollector`'s state.
type Vars = lean_types::lean_std::data::hash_set::basic::HashSet<Nat>;

/// `f x` for `f : VarRename`, a one-field structure, so its `map : Std.HashMap Var Var` itself:
/// `f.map[x]?.getD 0`.
pub(crate) fn rename_var(f: &VarRename, x: &Nat) -> Nat {
    f.map().get(x).cloned().unwrap_or_else(|| Nat::small(0))
}

/// `m.renameVars f`
pub fn renamed_mon(m: &Monomial, f: impl Fn(&Natural) -> Natural) -> Monomial {
    let powers = m.powers().into_iter().map(|(x, k)| (f(&x), k));
    Monomial::new(powers.collect())
}

/// `p.renameVars f`
pub fn renamed_poly(p: &Polynomial, f: impl Fn(&Natural) -> Natural) -> Polynomial {
    let terms = p
        .terms()
        .iter()
        .map(|(k, m)| (k.clone(), renamed_mon(m, &f)));
    Polynomial::new(terms.collect(), p.constant().clone())
}

/// `Expr.renameVars e f`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.renameVars", lends = [0], boxed)]
pub fn expr_rename_vars(e: &Expr, f: &VarRename) -> Expr {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => e.clone(),
        ExprView::Var { i } => Expr::var(rename_var(f, i)),
        ExprView::Neg { a } => Expr::neg(expr_rename_vars(a, f)),
        ExprView::Add { a, b } => Expr::add(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Sub { a, b } => Expr::sub(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Mul { a, b } => Expr::mul(expr_rename_vars(a, f), expr_rename_vars(b, f)),
        ExprView::Pow { a, k } => Expr::pow(expr_rename_vars(a, f), k.clone()),
    }
}

/// The variables of `m`, in order.
pub fn vars_of_mon(m: &Monomial) -> impl Iterator<Item = Natural> {
    m.powers().into_iter().map(|(x, _)| x)
}

/// The variables of `p`, in order.
pub fn vars_of_poly(p: &Polynomial) -> impl Iterator<Item = Natural> {
    p.terms().iter().flat_map(|(_, m)| vars_of_mon(m))
}

/// `Expr.collectVars e s`: the variables, left to right.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.collectVars", lends = [0])]
pub fn expr_collect_vars(e: &Expr, s: Vars) -> Vars {
    match e.view() {
        ExprView::Num { .. } | ExprView::NatCast { .. } | ExprView::IntCast { .. } => s,
        ExprView::Var { i } => crate::grind::var_rename::collect_var(i.clone(), s),
        ExprView::Neg { a } | ExprView::Pow { a, .. } => expr_collect_vars(a, s),
        ExprView::Add { a, b } | ExprView::Sub { a, b } | ExprView::Mul { a, b } => {
            expr_collect_vars(b, expr_collect_vars(a, s))
        }
    }
}

// ----- C entries' signatures (their `#[lean_export]` attributes): owned arguments by value.

/// `s.toArray` of a set of variables (in its iteration order).
pub(crate) fn vars_to_array(s: &Vars) -> Vec<Nat> {
    use slean_rt::containers::HashSetExt;
    s.fold(Vec::new(), |mut v, x| {
        v.push(x.clone());
        v
    })
}
