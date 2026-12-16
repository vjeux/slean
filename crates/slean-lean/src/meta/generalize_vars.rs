//! Port of Lean v4.36.0's `src/Lean/Meta/GeneralizeVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the free variables `induction`/`cases`/`generalize`
//! revert along with their targets (`getFVarsToGeneralize`), and the forbidden set of variables
//! the targets' types depend on (`mkGeneralizationForbiddenSet`).

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_containers::TreeSetExt as _;
use lean_containers::name::quick_cmp;
use lean_obj::LArray;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
slean_version::if_lt_4_37! {
    // Used up to v4.36 only (the ports below are held on v4.37).
    use lean_containers::HashSetExt as _;
    use lean_types::lean::util::collect_f_vars::State;
    use lean_types::lean_std::data::hash_set::basic::HashSet;
}
use crate::core::rt::views::*;

type R<T> = MetaResult<T>;
type FVarIdSet = TreeSet<FVarId>;

fn cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

fn fvar_id(e: &Expr) -> Option<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

slean_version::if_lt_4_37! {
fn state_with(set: FVarIdSet) -> State {
    State::mk(HashSet::empty(), set, LArray::new())
}
}

slean_version::if_lt_4_37! {
fn collect(s: State, e: Expr) -> State {
    crate::data::util::collect_fvars::collect_fvars(s, e)
}
}

slean_version::if_lt_4_37! {
/// `mkGeneralizationForbiddenSet.visit fvarId todo s`.
fn visit(
    m: &mut MetaM<'_>,
    id: &FVarId,
    mut todo: Vec<FVarId>,
    mut s: FVarIdSet,
) -> R<(Vec<FVarId>, FVarIdSet)> {
    let decl = m.get_fvar_local_decl(&Expr::fvar(id.clone()))?;
    let ty = m.instantiate_mvars(crate::data::vocab::local_context::ty(&decl));
    let mut s2 = collect(state_with(TreeSet::empty()), ty);
    if let Some(v) = crate::data::vocab::local_context::value_q(&decl, false).get() {
        let v = m.instantiate_mvars(v.clone());
        s2 = collect(s2, v);
    }
    let ids: Vec<FVarId> = s2.fvar_set().foldl(Vec::new(), |mut acc, k| {
        acc.push(k.clone());
        acc
    });
    for f in ids {
        if !s.contains(cmp, &f) {
            // `todo := fvarId :: todo`: the list's head is the vector's end.
            todo.push(f.clone());
            s = s.insert(cmp, f);
        }
    }
    Ok((todo, s))
}
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lean.Meta.mkGeneralizationForbiddenSet targets forbidden`: v4.37's compiled original.
        fn mk_generalization_forbidden_set_v437(m: &mut lean_types::monad::MetaM<'_>, targets0: &LArray<Expr>, forbidden1: FVarIdSet) -> core::result::Result<FVarIdSet, lean_types::lean::exception::Exception> = "l_Lean_Meta_mkGeneralizationForbiddenSet"(targets0, forbidden1, m..4);
    }
}

/// `mkGeneralizationForbiddenSet targets forbidden`.
pub fn mk_generalization_forbidden_set(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    forbidden: FVarIdSet,
) -> R<FVarIdSet> {
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    slean_version::if_else_ge_4_37!({
        mk_generalization_forbidden_set_v437(m, &LArray::from_vec(targets.to_vec()), forbidden)
    } else {{
    let mut s = state_with(forbidden);
    let mut todo: Vec<FVarId> = Vec::new();
    for t in targets {
        if let Some(id) = fvar_id(t) {
            todo.push(id);
        } else {
            let ty = m.infer_type(t.clone())?;
            let ty = m.instantiate_mvars(ty);
            s = collect(s, ty);
        }
    }
    // `loop todo.toList s.fvarSet`, the list's head being the vector's end.
    todo.reverse();
    let mut set = s.fvar_set().clone();
    while let Some(id) = todo.pop() {
        if set.contains(cmp, &id) {
            continue;
        }
        let (t, s2) = visit(m, &id, todo, set.insert(cmp, id.clone()))?;
        todo = t;
        set = s2;
    }
    Ok(set)
    }})
}

/// `getFVarSetToGeneralize targets forbidden ignoreLetDecls`.
pub fn get_fvar_set_to_generalize(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    forbidden: &FVarIdSet,
    ignore_let_decls: bool,
) -> R<FVarIdSet> {
    let mut s: FVarIdSet = TreeSet::empty();
    for t in targets {
        if let Some(id) = fvar_id(t) {
            s = s.insert(cmp, id);
        }
    }
    let mut r: FVarIdSet = TreeSet::empty();
    let lctx = m.lctx().clone();
    for decl in crate::meta::expr_def_eq::local_decls(&lctx) {
        let id = crate::data::vocab::local_context::fvar_id(&decl);
        if forbidden.contains(cmp, &id) {
            continue;
        }
        if crate::data::vocab::local_context::is_aux_decl(&decl)
            || (crate::data::vocab::local_context::binder_info(&decl) as u8)
                == BinderInfo::InstImplicit as u8
            || (ignore_let_decls && crate::data::vocab::local_context::is_let(&decl, false))
        {
            continue;
        }
        let members: Vec<FVarId> = s.foldl(Vec::new(), |mut acc, k| {
            acc.push(k.clone());
            acc
        });
        if crate::meta::expr_def_eq::find_local_decl_depends_on(m, &decl, &members)? {
            r = r.insert(cmp, id.clone());
            s = s.insert(cmp, id);
        }
    }
    Ok(r)
}

/// `getFVarsToGeneralize targets forbidden ignoreLetDecls`.
pub fn get_fvars_to_generalize(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    forbidden: FVarIdSet,
    ignore_let_decls: bool,
) -> R<Vec<FVarId>> {
    let forbidden = mk_generalization_forbidden_set(m, targets, forbidden)?;
    let s = get_fvar_set_to_generalize(m, targets, &forbidden, ignore_let_decls)?;
    let arr: Vec<FVarId> = s.foldl(Vec::new(), |mut acc, k| {
        acc.push(k.clone());
        acc
    });
    let sorted = crate::meta::basic_misc::exports::sort_fvar_ids(m, LArray::from_vec(arr))?;
    Ok(sorted.iter().cloned().collect())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    fn v(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }

    pub fn mk_generalization_forbidden_set(
        m: &mut MetaM<'_>,
        targets: &LArray<Expr>,
        forbidden: FVarIdSet,
    ) -> R<FVarIdSet> {
        super::mk_generalization_forbidden_set(m, &v(&targets), forbidden)
    }
    pub fn get_fvar_set_to_generalize(
        m: &mut MetaM<'_>,
        targets: &LArray<Expr>,
        forbidden: &FVarIdSet,
        ignore_let_decls: bool,
    ) -> R<FVarIdSet> {
        super::get_fvar_set_to_generalize(m, &v(&targets), &forbidden, ignore_let_decls)
    }
    pub fn get_fvars_to_generalize(
        m: &mut MetaM<'_>,
        targets: &LArray<Expr>,
        forbidden: FVarIdSet,
        ignore_let_decls: bool,
    ) -> R<LArray<FVarId>> {
        Ok(LArray::from_vec(super::get_fvars_to_generalize(
            m,
            &v(&targets),
            forbidden,
            ignore_let_decls,
        )?))
    }
}
