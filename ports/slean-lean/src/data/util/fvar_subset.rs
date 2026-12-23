//! Lean/Util/FVarSubset.lean: whether the free variables of `a` are among those of `b`.

use lean_obj::Value;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::util::collect_f_vars::StateApi;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet as HashSet;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

/// `a.findExt? f |>.isNone` for `fvarsSubset`'s `f`: no free variable of `a` outside `s`
/// (subterms without free variables are skipped; each shared subterm is visited once).
fn all_fvars_in(
    e: &Expr,
    s: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
) -> bool {
    fn go(
        e: &Expr,
        s: &lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>,
        seen: &mut HashSet<usize>,
    ) -> bool {
        if !seen.insert(e.as_obj().addr()) || !e.has_fvar() {
            return true;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => s.contains(
                |a: &FVarId, b: &FVarId| {
                    quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
                },
                fvar_id,
            ),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => go(binder_type, s, seen) && go(body, s, seen),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, s, seen) && go(value, s, seen) && go(body, s, seen),
            ExprView::App { r#fn, arg } => go(r#fn, s, seen) && go(arg, s, seen),
            ExprView::Mdata { expr, .. } => go(expr, s, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, s, seen),
            _ => true,
        }
    }
    go(e, s, &mut HashSet::default())
}

/// `Expr.fvarsSubset a b`.
#[lean_obj::lean_export("Lean.Expr.fvarsSubset", boxed)]
pub fn fvars_subset(a: &Expr, b: Expr) -> bool {
    if !a.has_fvar() {
        return true;
    }
    if !b.has_fvar() {
        return false;
    }
    let s = super::collect_fvars::collect_fvars(empty_state(), b);
    all_fvars_in(a, s.fvar_set())
}

/// `{}` : `CollectFVars.State`.
fn empty_state() -> lean_types::lean::util::collect_f_vars::State {
    use slean_rt::containers::HashSetExt;
    lean_types::lean::util::collect_f_vars::State::mk(
        lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
        lean_obj::LArray::new(),
    )
}
