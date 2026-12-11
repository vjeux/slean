//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/Basic.lean` (Copyright
//! Microsoft Corporation, Apache 2.0). `Positions.groupAndSort` and the `[Monad m]`-generic
//! `Positions.mapMwith` stay compiled.

use lean_calls::lean::expr::{get_app_num_args, get_arg_bang, is_app_of};
use lean_obj::{LArray, Nat, PtrMap};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};

/// Whether some subterm of `e` satisfies `p` (`Expr.find?`'s `isSome`; each shared subterm is
/// visited once).
fn any_subterm(e: &Expr, p: &impl Fn(&Expr) -> bool, seen: &mut PtrMap<Expr, ()>) -> bool {
    if seen.contains(e) {
        return false;
    }
    if p(e) {
        return true;
    }
    seen.insert(e.clone(), ());
    match e.view() {
        ExprView::App { r#fn, arg } => any_subterm(r#fn, p, seen) || any_subterm(arg, p, seen),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => any_subterm(binder_type, p, seen) || any_subterm(body, p, seen),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            any_subterm(r#type, p, seen)
                || any_subterm(value, p, seen)
                || any_subterm(body, p, seen)
        }
        ExprView::Mdata { expr, .. } => any_subterm(expr, p, seen),
        ExprView::Proj { r#struct, .. } => any_subterm(r#struct, p, seen),
        _ => false,
    }
}

/// `recArgHasLooseBVarsAt recFnName recArgPos e`: whether `e` contains an application
/// `recFnName .. t ..` whose recursive argument `t` (at `recArgPos`) has loose bound variables.
pub fn rec_arg_has_loose_bvars_at(rec_fn_name: Name, rec_arg_pos: Nat, e: &Expr) -> bool {
    let p = |e: &Expr| {
        if !is_app_of(e, &rec_fn_name) {
            return false;
        }
        let n = get_app_num_args(e);
        n > rec_arg_pos && get_arg_bang(e, &rec_arg_pos, &n).loose_bvar_range() > 0
    };
    any_subterm(e, &p, &mut PtrMap::new())
}

/// `Positions.numIndices positions`: the number of indices in all groups.
pub fn positions_num_indices(positions: &LArray<LArray<Nat>>) -> Nat {
    positions.iter().fold(Nat::from_u64(0), |s, poss| {
        s.add(&Nat::from_u64(poss.len() as u64))
    })
}
