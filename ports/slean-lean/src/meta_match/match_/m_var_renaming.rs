//! `Lean.Meta.Match.MVarRenaming` (`Lean/Meta/Match/MVarRenaming.lean`): a mapping from
//! metavariables to metavariables, and its application to expressions.

use crate::meta_match::util::*;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::r#match::m_var_renaming::{MVarRenaming, MVarRenamingApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt;
use std::cmp::Ordering;

/// `MVarIdMap`'s order: `Name.quickCmp` of the names.
fn mvar_id_cmp(a: &MVarId, b: &MVarId) -> Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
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

/// `s.find! mvarId` (`(s.find? mvarId).get!`, its panic `Option.get!`'s).
pub fn find_bang(s: &MVarRenaming, mvar_id: &MVarId) -> MVarId {
    match find_q(s, mvar_id) {
        Some(id) => id,
        None => {
            let inst: lean_types::init::prelude::Inhabited<MVarId> =
                lean_obj::Value::from_obj(lean_obj::Obj::boxed(0));
            ::lean_obj::retype(slean_init::system::init::util::panic_with_pos_with_decl(
                ::lean_obj::retype_ref(&inst),
                &lean_obj::LString::new("Init.Data.Option.BasicAux"),
                &lean_obj::LString::new("Option.get!"),
                lean_obj::Nat::small(22),
                lean_obj::Nat::small(14),
                &lean_obj::LString::new("value is none"),
            ))
        }
    }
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
    // The renaming is the closure's capture (spec 003 FR13).
    let f = Closure::from_fn_with(vec![s.clone().into_obj()], 1, |caps, mut args: Vec<Obj>| {
        let s = MVarRenaming::cast_ref(&caps[0]);
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let r: Option<Expr> = match e.view() {
            ExprView::Mvar { mvar_id } => match find_q(s, mvar_id) {
                None => Some(e.clone()),
                Some(new_mvar_id) => Some(mk_mvar(&new_mvar_id)),
            },
            _ => None,
        };
        lean_types::Option::from_option(r).into_obj()
    });
    crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.MVarRenaming.isEmpty", boxed)]
    pub fn is_empty(s: &MVarRenaming) -> bool {
        super::is_empty(s)
    }

    #[lean_obj::lean_export("Lean.Meta.MVarRenaming.find?", boxed)]
    pub fn find_q(s: &MVarRenaming, mvar_id: &MVarId) -> lean_types::Option<MVarId> {
        lean_types::Option::from_option(super::find_q(s, mvar_id))
    }

    #[lean_obj::lean_export("Lean.Meta.MVarRenaming.find!", boxed)]
    pub fn find_bang(s: &MVarRenaming, mvar_id: &MVarId) -> MVarId {
        super::find_bang(s, mvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.MVarRenaming.insert")]
    pub fn insert(s: MVarRenaming, mvar_id: MVarId, mvar_id2: MVarId) -> MVarRenaming {
        super::insert(s, mvar_id, mvar_id2)
    }

    #[lean_obj::lean_export("Lean.Meta.MVarRenaming.apply", boxed)]
    pub fn apply(s: MVarRenaming, e: &Expr) -> Expr {
        super::apply(&s, e)
    }
}
