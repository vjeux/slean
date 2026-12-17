//! Port of Lean v4.36.0's `src/Lean/Meta/KExprMap.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: maps keyed by expressions up to `isDefEq`, bucketed by
//! head index. `KExprMap α` is a trivial structure, so its value is the `PHashMap` itself.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::Value;
use lean_types::lean::data::assoc_list::{AssocList, AssocListApi as _, AssocListView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::head_index::HeadIndex;
use lean_types::lean::meta::k_expr_map::{KExprMap, KExprMapApi as _};
use slean_rt::containers::PersistentHashMapExt as _;

type Map<T> = PersistentHashMap<HeadIndex, AssocList<Expr, T>>;

/// `KExprMap.find? m e`.
pub fn find_q<T: Value + Clone>(
    m: &mut MetaM<'_>,
    map: &KExprMap<T>,
    e: &Expr,
) -> MetaResult<Option<T>> {
    let k = crate::core::head_index::to_head_index(e.clone());
    let Some(ps) = Map::<T>::cast_ref(map.map()).find(&k).cloned() else {
        return Ok(None);
    };
    let mut ps = ps;
    loop {
        let next = match ps.view() {
            AssocListView::Nil => return Ok(None),
            AssocListView::Cons { key, value, tail } => {
                if m.is_def_eq(e.clone(), key.clone())? {
                    return Ok(Some(value.clone()));
                }
                tail.clone()
            }
            _ => unreachable!("AssocList has two constructors"),
        };
        ps = next;
    }
}

/// `updateList ps e v`.
fn update_list<T: Value + Clone>(
    m: &mut MetaM<'_>,
    ps: AssocList<Expr, T>,
    e: &Expr,
    v: T,
) -> MetaResult<AssocList<Expr, T>> {
    match ps.view() {
        AssocListView::Nil => Ok(AssocList::cons(e.clone(), v, ps.clone())),
        AssocListView::Cons { key, value, tail } => {
            if m.is_def_eq(e.clone(), key.clone())? {
                Ok(AssocList::cons(e.clone(), v, tail.clone()))
            } else {
                let (key, value, tail) = (key.clone(), value.clone(), tail.clone());
                let rest = update_list(m, tail, e, v)?;
                Ok(AssocList::cons(key, value, rest))
            }
        }
        _ => unreachable!("AssocList has two constructors"),
    }
}

/// `KExprMap.insert m e v`.
pub fn insert<T: Value + Clone>(
    m: &mut MetaM<'_>,
    map: KExprMap<T>,
    e: &Expr,
    v: T,
) -> MetaResult<KExprMap<T>> {
    let k = crate::core::head_index::to_head_index(e.clone());
    let found = Map::<T>::cast_ref(map.map()).find(&k).cloned();
    let phm = Map::<T>::from_obj(map.into_obj());
    let r = match found {
        None => phm.insert(k, AssocList::cons(e.clone(), v, AssocList::nil())),
        Some(ps) => {
            let ps = update_list(m, ps, e, v)?;
            phm.insert(k, ps)
        }
    };
    Ok(KExprMap::mk(r.into_obj()))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.KExprMap.find?", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn find_q(
        m: &mut MetaM<'_>,
        map: &KExprMap<lean_obj::Obj>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_obj::Obj>> {
        Ok(lean_types::Option::from_option(super::find_q(m, map, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.KExprMap.insert", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn insert(
        m: &mut MetaM<'_>,
        map: KExprMap<lean_obj::Obj>,
        e: Expr,
        v: lean_obj::Obj,
    ) -> MetaResult<KExprMap<lean_obj::Obj>> {
        super::insert(m, map, &e, v)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "k_expr_map/derived.rs"]
pub mod derived;
