//! `Lean.Meta.Match.MVarRenaming` (`Lean/Meta/Match/MVarRenaming.lean`): a mapping from
//! metavariables to metavariables, and its application to expressions.

use crate::util::*;
use lean_containers::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::r#match::m_var_renaming::{MVarRenaming, MVarRenamingApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use std::cmp::Ordering;

/// `MVarIdMap`'s order: `Name.quickCmp` of the names.
fn mvar_id_cmp(a: &MVarId, b: &MVarId) -> Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

fn map_of(s: &MVarRenaming) -> &TreeMap<MVarId, MVarId> {
    TreeMap::cast_ref(s.map())
}

/// `s.isEmpty`.
pub fn is_empty(s: &MVarRenaming) -> bool {
    map_of(s).is_empty()
}

/// `s.find? mvarId`.
pub fn find_q(s: &MVarRenaming, mvar_id: &MVarId) -> Option<MVarId> {
    map_of(s).get(mvar_id_cmp, mvar_id).cloned()
}

/// `s.insert mvarId mvarId'`.
pub fn insert(s: MVarRenaming, mvar_id: MVarId, mvar_id2: MVarId) -> MVarRenaming {
    let map = TreeMap::<MVarId, MVarId>::from_obj(s.map().clone());
    MVarRenaming::mk(map.insert(mvar_id_cmp, mvar_id, mvar_id2).into_obj())
}

/// `s.apply e`: `e` with each metavariable of the mapping replaced by its image.
pub fn apply(s: &MVarRenaming, e: &Expr) -> Expr {
    if !has_mvar(e) {
        return e.clone();
    }
    if is_empty(s) {
        return e.clone();
    }
    let s = s.clone();
    let f = Closure::from_fn(1, move |mut args: Vec<Obj>| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let r: Option<Expr> = match e.view() {
            ExprView::Mvar { mvar_id } => match find_q(&s, mvar_id) {
                None => Some(e.clone()),
                Some(new_mvar_id) => Some(mk_mvar(&new_mvar_id)),
            },
            _ => None,
        };
        lean_types::Option::from_option(r).into_obj()
    });
    lean_calls::lean::util::replace_expr::replace(&f.into_obj(), e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn is_empty(s: &MVarRenaming) -> bool {
        super::is_empty(s)
    }

    pub fn find_q(s: &MVarRenaming, mvar_id: &MVarId) -> lean_types::Option<MVarId> {
        lean_types::Option::from_option(super::find_q(s, mvar_id))
    }

    pub fn insert(s: MVarRenaming, mvar_id: MVarId, mvar_id2: MVarId) -> MVarRenaming {
        super::insert(s, mvar_id, mvar_id2)
    }

    pub fn apply(s: MVarRenaming, e: &Expr) -> Expr {
        super::apply(&s, e)
    }
}
