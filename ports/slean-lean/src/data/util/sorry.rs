//! Lean/Util/Sorry.lean: recognizing `sorryAx` applications.

use crate::data::vocab::closed;
use lean_obj::{Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};

use slean_base::hash::table::FxHashSet as HashSet;

/// `e.isAppOf ``sorryAx` (`e.getAppFn.isConstOf`), read in place: the searches below test it on
/// every subterm.
fn is_sorry_app(e: &Expr) -> bool {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    is_const_of(f, closed::SORRY_AX.get())
}

/// `sorryAx _ b ..` with `b` the constant `c`.
fn is_sorry_with(e: &Expr, c: &'static lean_obj::LeanLazy<Name>) -> bool {
    if !is_sorry_app(e) {
        return false;
    }
    let n = crate::data::vocab::expr::get_app_num_args(e);
    n >= Nat::from_u64(2)
        && crate::data::vocab::expr::is_const_of(
            &crate::data::vocab::expr_odb::more_entries::get_arg_bang(e, &Nat::from_u64(1), &n),
            c.get(),
        )
}

/// `Expr.isSorry e`.
#[lean_obj::lean_export("Lean.Expr.isSorry", boxed)]
pub fn is_sorry(e: &Expr) -> bool {
    is_sorry_app(e)
}
/// `Expr.isSyntheticSorry e`.
#[lean_obj::lean_export("Lean.Expr.isSyntheticSorry", boxed)]
pub fn is_synthetic_sorry(e: &Expr) -> bool {
    is_sorry_with(e, &closed::BOOL_TRUE)
}
/// `Expr.isNonSyntheticSorry e`.
#[lean_obj::lean_export("Lean.Expr.isNonSyntheticSorry", boxed)]
pub fn is_non_synthetic_sorry(e: &Expr) -> bool {
    is_sorry_with(e, &closed::BOOL_FALSE)
}

/// Whether some subterm satisfies `p` (`e.find? p |>.isSome`), in `lean_find_expr`'s preorder
/// (src/kernel/for_each_fn.cpp): constants, bound variables and sorts are tested without the
/// visited set, and only subterms that may be shared go into it (`is_likely_unshared`: a node
/// with one reference has one parent in the tree, so it is never reached twice).
fn any_subterm(e: &Expr, p: &impl Fn(&Expr) -> bool) -> bool {
    fn go(e: &Expr, p: &impl Fn(&Expr) -> bool, seen: &mut HashSet<usize>) -> bool {
        let v = e.view();
        if matches!(
            v,
            ExprView::Const { .. } | ExprView::Bvar { .. } | ExprView::Sort { .. }
        ) {
            return p(e);
        }
        if !e.as_obj().is_likely_unshared() && !seen.insert(e.as_obj().addr()) {
            return false;
        }
        if p(e) {
            return true;
        }
        match v {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => go(binder_type, p, seen) || go(body, p, seen),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, p, seen) || go(value, p, seen) || go(body, p, seen),
            ExprView::App { r#fn, arg } => go(r#fn, p, seen) || go(arg, p, seen),
            ExprView::Mdata { expr, .. } => go(expr, p, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, p, seen),
            _ => false,
        }
    }
    go(e, p, &mut HashSet::default())
}

/// Whether some subterm is a `sorryAx _ b ..` application whose `b` is `c`
/// (`e.find? (isSorryWith c) |>.isSome`): [`any_subterm`] with the spine's head read once per
/// application spine. Only an application whose head is `sorryAx` can match, and every prefix of
/// a spine has the same head, so a spine with another head is not tested node by node (the test
/// walked the spine at each of its nodes: quadratic in its length). The answer is the same: the
/// search only reports whether a match exists, and the subterms it skips testing cannot match.
fn any_sorry_with(e: &Expr, c: &'static lean_obj::LeanLazy<Name>) -> bool {
    fn go(
        e: &Expr,
        c: &'static lean_obj::LeanLazy<Name>,
        seen: &mut HashSet<usize>,
        head_is_sorry: Option<bool>,
    ) -> bool {
        let v = e.view();
        if matches!(
            v,
            ExprView::Const { .. } | ExprView::Bvar { .. } | ExprView::Sort { .. }
        ) {
            // a constant, bound variable or sort is no application: no match
            return false;
        }
        if !e.as_obj().is_likely_unshared() && !seen.insert(e.as_obj().addr()) {
            return false;
        }
        match v {
            ExprView::App { r#fn, arg } => {
                // the spine's head, read once from its top
                let sorry_head = head_is_sorry.unwrap_or_else(|| is_sorry_app(e));
                if sorry_head && is_sorry_with(e, c) {
                    return true;
                }
                go(r#fn, c, seen, Some(sorry_head)) || go(arg, c, seen, None)
            }
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => go(binder_type, c, seen, None) || go(body, c, seen, None),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, c, seen, None) || go(value, c, seen, None) || go(body, c, seen, None),
            ExprView::Mdata { expr, .. } => go(expr, c, seen, None),
            ExprView::Proj { r#struct, .. } => go(r#struct, c, seen, None),
            _ => false,
        }
    }
    go(e, c, &mut HashSet::default(), None)
}
/// `Expr.isConstOf e c`, read in place.
fn is_const_of(e: &Expr, c: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == c)
}
/// `Expr.hasSorry e`: answered by `e`'s summary when one was computed (spec 023 FR9: `addDecl`'s
/// check of a definition whose value the pre-definition pipeline summarized), else by a traversal.
#[lean_obj::lean_export("Lean.Expr.hasSorry", boxed)]
pub fn has_sorry(e: &Expr) -> bool {
    let c = closed::SORRY_AX.get();
    if let Some(s) = crate::data::util::fold_consts::summary_if_known(e) {
        return s.has_const(|n| n == c);
    }
    any_subterm(e, &|x| is_const_of(x, c))
}
/// `Expr.hasSyntheticSorry e`.
#[lean_obj::lean_export("Lean.Expr.hasSyntheticSorry", boxed)]
pub fn has_synthetic_sorry(e: &Expr) -> bool {
    any_sorry_with(e, &closed::BOOL_TRUE)
}
/// `Expr.hasNonSyntheticSorry e`.
#[lean_obj::lean_export("Lean.Expr.hasNonSyntheticSorry", boxed)]
pub fn has_non_synthetic_sorry(e: &Expr) -> bool {
    any_sorry_with(e, &closed::BOOL_FALSE)
}

/// The expressions `Declaration.foldExprM` visits, in its order (src/Lean/Declaration.lean).
pub(crate) fn declaration_exprs(d: &lean_types::lean::declaration::Declaration) -> Vec<Expr> {
    use lean_types::lean::declaration::DeclarationView;
    use lean_types::prelude::*;
    let mut out = Vec::new();
    match d.view() {
        DeclarationView::QuotDecl => {}
        DeclarationView::AxiomDecl { val } => out.push(val.to_constant_val().r#type().clone()),
        DeclarationView::DefnDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::OpaqueDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::ThmDecl { val } => {
            out.push(val.to_constant_val().r#type().clone());
            out.push(val.value().clone());
        }
        DeclarationView::MutualDefnDecl { defns } => {
            for v in defns.iter() {
                out.push(v.to_constant_val().r#type().clone());
                out.push(v.value().clone());
            }
        }
        DeclarationView::InductDecl { types, .. } => {
            for t in types.iter() {
                out.push(t.r#type().clone());
                for c in t.ctors().iter() {
                    out.push(c.r#type().clone());
                }
            }
        }
        _ => {}
    }
    out
}

/// `Declaration.hasSorry d` (src/Lean/Util/Sorry.lean): `d.foldExprM (fun r e => r ||
/// e.hasSorry) false`, stopping at the first expression with a `sorry` (`||` short-circuits).
#[lean_obj::lean_export("Lean.Declaration.hasSorry", boxed)]
pub fn declaration_has_sorry(d: &lean_types::lean::declaration::Declaration) -> bool {
    declaration_exprs(d).iter().any(has_sorry)
}

/// `Declaration.foldExprM d f a` (src/Lean/Declaration.lean): `f` over the declaration's types and
/// values in `declaration_exprs`' order.
#[lean_obj::lean_export("Lean.Declaration.foldExprM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn declaration_fold_expr_m(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    d: lean_types::lean::declaration::Declaration,
    f: lean_obj::Obj,
    a: lean_obj::Obj,
) -> lean_obj::Obj {
    let items: Vec<lean_obj::Obj> = declaration_exprs(&d)
        .into_iter()
        .map(|e| e.into_obj())
        .collect();
    crate::data::monad::Dict::new(&inst).fold_with(
        lean_obj::LArray::from_vec(items),
        0,
        a,
        vec![f],
        crate::data::monad::step_item,
    )
}

/// `Declaration.hasSyntheticSorry d`: `d.foldExprM (fun r e => r || e.hasSyntheticSorry) false`.
#[lean_obj::lean_export("Lean.Declaration.hasSyntheticSorry", boxed)]
pub fn declaration_has_synthetic_sorry(d: &lean_types::lean::declaration::Declaration) -> bool {
    declaration_exprs(d).iter().any(has_synthetic_sorry)
}

/// `Declaration.hasNonSyntheticSorry d`: `d.foldExprM (fun r e => r || e.hasNonSyntheticSorry)
/// false`.
#[lean_obj::lean_export("Lean.Declaration.hasNonSyntheticSorry", boxed)]
pub fn declaration_has_non_synthetic_sorry(d: &lean_types::lean::declaration::Declaration) -> bool {
    declaration_exprs(d).iter().any(has_non_synthetic_sorry)
}
