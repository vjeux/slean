//! `Lean.Meta.Tactic.FVarSubst` (`Lean/Meta/Tactic/FVarSubst.lean`): substitutions of free
//! variables by expressions, which tactics such as `subst` and `cases` track (an association
//! list from free variables to expressions).

use crate::meta::meta_tactic::calls;
use lean_types::List;
use lean_types::lean::data::assoc_list::{AssocList, AssocListApi, AssocListView};
use lean_types::lean::expr::{Expr, ExprApi, FVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclApi, LocalDeclView};
use lean_types::lean::meta::tactic::f_var_subst::{FVarSubst, FVarSubstApi};
use lean_types::prelude::*;

type Map = AssocList<FVarId, Expr>;

/// The entries of an association list, in order.
fn entries(l: &Map) -> Vec<(FVarId, Expr)> {
    let mut out = Vec::new();
    let mut l = l;
    while let AssocListView::Cons { key, value, tail } = l.view() {
        out.push((key.clone(), value.clone()));
        l = tail;
    }
    out
}

fn from_entries(es: Vec<(FVarId, Expr)>) -> Map {
    es.into_iter()
        .rev()
        .fold(Map::nil(), |tail, (k, v)| Map::cons(k, v, tail))
}

/// `FVarSubst.empty`.
#[lean_obj::lean_export("Lean.Meta.FVarSubst.empty", module = "Lean.Meta.Tactic.FVarSubst")]
pub fn empty() -> FVarSubst {
    FVarSubst::mk(Map::nil())
}

/// `s.isEmpty`.
pub fn is_empty(s: &FVarSubst) -> bool {
    matches!(s.map().view(), AssocListView::Nil)
}

/// `s.find? fvarId`: the first entry for `fvarId`.
pub fn find(s: &FVarSubst, fvar_id: &FVarId) -> Option<Expr> {
    let mut l = s.map();
    while let AssocListView::Cons { key, value, tail } = l.view() {
        if key == fvar_id {
            return Some(value.clone());
        }
        l = tail;
    }
    None
}

/// `s.contains fvarId`.
pub fn contains(s: &FVarSubst, fvar_id: &FVarId) -> bool {
    find(s, fvar_id).is_some()
}

/// `s.insert fvarId v`: unless `s` has an entry for `fvarId`, `fvarId` is replaced by `v` in
/// every value, and `fvarId ↦ v` is added in front.
pub fn insert(s: FVarSubst, fvar_id: FVarId, v: Expr) -> FVarSubst {
    if contains(&s, &fvar_id) {
        return s;
    }
    let map = from_entries(
        entries(s.map())
            .into_iter()
            .map(|(k, e)| (k, calls::replace_fvar_id(&e, &fvar_id, &v)))
            .collect(),
    );
    FVarSubst::mk(Map::cons(fvar_id, v, map))
}

/// `s.erase fvarId`: without the first entry for `fvarId`.
pub fn erase(s: &FVarSubst, fvar_id: &FVarId) -> FVarSubst {
    let mut es = entries(s.map());
    if let Some(i) = es.iter().position(|(k, _)| k == fvar_id) {
        es.remove(i);
        return FVarSubst::mk(from_entries(es));
    }
    s.clone()
}

/// `s.get fvarId`: the replacement of `fvarId`, itself when it has none.
pub fn get(s: &FVarSubst, fvar_id: &FVarId) -> Expr {
    find(s, fvar_id).unwrap_or_else(|| Expr::fvar(fvar_id.clone()))
}

/// `s.apply e`: every free variable of `e` with an entry replaced by its value.
pub fn apply(s: &FVarSubst, e: &Expr) -> Expr {
    if is_empty(s) || !e.has_fvar() {
        return e.clone();
    }
    crate::meta::meta_tactic::expr_util::replace_fvars(e, &|id| find(s, id))
}

/// `s.domain`: the free variables with an entry, last first (`foldl` consing).
pub fn domain(s: &FVarSubst) -> List<FVarId> {
    entries(s.map())
        .into_iter()
        .fold(List::nil(), |r, (k, _)| List::cons(k, r))
}

/// `s.any p`.
pub fn any(s: &FVarSubst, mut p: impl FnMut(&FVarId, &Expr) -> bool) -> bool {
    entries(s.map()).iter().any(|(k, v)| p(k, v))
}

/// `s.append t`: `s` followed by `t` (`(s.append t).apply e = t.apply (s.apply e)`).
pub fn append(s: &FVarSubst, t: &FVarSubst) -> FVarSubst {
    entries(s.map())
        .into_iter()
        .fold(t.clone(), |acc, (k, v)| insert(acc, k, apply(t, &v)))
}

/// `localDecl.applyFVarSubst s`.
pub fn local_decl_apply(s: &FVarSubst, d: &LocalDecl) -> LocalDecl {
    match d.view() {
        LocalDeclView::Cdecl {
            index,
            fvar_id,
            user_name,
            r#type,
            bi,
            kind,
        } => LocalDecl::cdecl(
            index.clone(),
            fvar_id.clone(),
            user_name.clone(),
            apply(s, r#type),
            bi,
            kind,
        ),
        LocalDeclView::Ldecl {
            index,
            fvar_id,
            user_name,
            r#type,
            value,
            nondep,
            kind,
        } => LocalDecl::ldecl(
            index.clone(),
            fvar_id.clone(),
            user_name.clone(),
            apply(s, r#type),
            apply(s, value),
            nondep,
            kind,
        ),
        _ => unreachable!(),
    }
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.any", boxed)]
    pub fn any(p: lean_obj::Obj, s: FVarSubst) -> bool {
        use lean_obj::Value;
        let p = lean_obj::closure::Closure::from_obj(p);
        super::any(&s, |k, v| {
            lean_types::Boxed::<bool>::from_obj(
                p.apply(vec![k.clone().into_obj(), v.clone().into_obj()]),
            )
            .get()
        })
    }
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.isEmpty", boxed)]
    pub fn is_empty(s: &FVarSubst) -> bool {
        super::is_empty(s)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.contains", boxed)]
    pub fn contains(s: &FVarSubst, fvar_id: &FVarId) -> bool {
        super::contains(s, fvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.insert")]
    pub fn insert(s: FVarSubst, fvar_id: FVarId, v: Expr) -> FVarSubst {
        super::insert(s, fvar_id, v)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.erase", boxed)]
    pub fn erase(s: FVarSubst, fvar_id: &FVarId) -> FVarSubst {
        super::erase(&s, fvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.find?", boxed)]
    pub fn find_q(s: &FVarSubst, fvar_id: &FVarId) -> lean_types::Option<Expr> {
        match super::find(s, fvar_id) {
            Some(e) => lean_types::Option::some(e),
            None => lean_types::Option::none(),
        }
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.get", boxed)]
    pub fn get(s: &FVarSubst, fvar_id: FVarId) -> Expr {
        super::get(s, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.apply", boxed)]
    pub fn apply(s: FVarSubst, e: &Expr) -> Expr {
        super::apply(&s, e)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.domain", boxed)]
    pub fn domain(s: &FVarSubst) -> List<FVarId> {
        super::domain(s)
    }

    #[lean_obj::lean_export("Lean.Meta.FVarSubst.append")]
    pub fn append(s: FVarSubst, t: FVarSubst) -> FVarSubst {
        super::append(&s, &t)
    }

    #[lean_obj::lean_export("Lean.LocalDecl.applyFVarSubst")]
    pub fn local_decl_apply(s: FVarSubst, d: LocalDecl) -> LocalDecl {
        super::local_decl_apply(&s, &d)
    }

    #[lean_obj::lean_export("Lean.Expr.applyFVarSubst", boxed)]
    pub fn expr_apply(s: FVarSubst, e: &Expr) -> Expr {
        super::apply(&s, e)
    }
}
