//! Port of Lean v4.37.0's `src/Lean/Meta/CollectMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `getMVars` and `getMVarsNoDelayed`, the metavariables of
//! an instantiated expression, following delayed assignments to their pending metavariables.
//! `getMVarsAtDecl` collects over a declaration's expressions in `Declaration.foldExprM`'s order.
//! `MVarId.getMVarDependencies` runs `addMVars`/`go` over a Rust-held `Std.HashSet`, in Lean's
//! order. The `StateRefT` entries (`collectMVars`, `collectMVarsAtDecl`) stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::LArray;
use lean_types::lean::util::collect_m_vars::State;
use slean_rt::containers::PersistentHashMapExt as _;

type R<T> = MetaResult<T>;

/// `collectMVars e` on the state `s`.
fn collect_mvars(m: &mut MetaM<'_>, e: Expr, s: State) -> State {
    let e = m.instantiate_mvars(e);
    let saved = s.result().len();
    let s = crate::data::util::collect_mvars::collect_mvars(s, e);
    let new: Vec<MVarId> = s.result().iter().skip(saved).cloned().collect();
    let mut s = s;
    for mvar_id in new {
        let pending = m
            .mctx()
            .d_assignment()
            .find(&mvar_id)
            .map(|d| d.mvar_id_pending().clone());
        if let Some(p) = pending {
            s = collect_mvars(m, Expr::mvar(p), s);
        }
    }
    s
}

/// `{} : CollectMVars.State`: v4.37 added the `mvarSet` field and visits by pointer
/// (Lean/Util/CollectMVars.lean), so it takes slean-data's default there.
fn empty_state() -> State {
    lean_obj::Value::from_obj(crate::data::util::collect_mvars::inst_inhabited_state())
}

/// `getMVars e`.
pub fn get_mvars(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<MVarId>> {
    let s0 = empty_state();
    let s = collect_mvars(m, e.clone(), s0);
    Ok(s.result().iter().cloned().collect())
}

/// `getMVarsNoDelayed e`.
pub fn get_mvars_no_delayed(m: &mut MetaM<'_>, e: &Expr) -> R<Vec<MVarId>> {
    let ids = get_mvars(m, e)?;
    Ok(ids
        .into_iter()
        .filter(|id| !m.mctx().d_assignment().contains(id))
        .collect())
}

pub type MVarSet = lean_types::lean_std::data::hash_set::basic::HashSet<MVarId>;

/// `addMVars e includeDelayed` (private): the metavariables of `e` (delayed-assigned ones only
/// with `includeDelayed`) inserted, then `go` on each of them.
fn add_mvars(m: &mut MetaM<'_>, e: &Expr, include_delayed: bool, s: &mut MVarSet) -> R<()> {
    use slean_rt::containers::HashSetExt as _;
    let mvars = get_mvars(m, e)?;
    // `let mut s ← get; set {}` (the state not shared while it is updated).
    let mut st = std::mem::replace(s, MVarSet::empty());
    for mvar_id in &mvars {
        if include_delayed || !m.mctx().d_assignment().contains(mvar_id) {
            st = st.insert(mvar_id.clone());
        }
    }
    *s = st;
    for mvar_id in mvars {
        mvar_dependencies_go(m, mvar_id, include_delayed, s)?;
    }
    Ok(())
}

/// `go mvarId includeDelayed` (private): the metavariables of `mvarId`'s type and local context
/// (types and values), then of its delayed assignment's pending metavariable (inserted when it is
/// not assigned).
fn mvar_dependencies_go(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    include_delayed: bool,
    s: &mut MVarSet,
) -> R<()> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    use slean_rt::containers::HashSetExt as _;
    m.with_inc_rec_depth(|m| {
        let mdecl = m.get_mvar_decl(&mvar_id)?;
        add_mvars(m, mdecl.r#type(), include_delayed, s)?;
        for ldecl in crate::meta::expr_def_eq::local_decls(mdecl.lctx()) {
            use crate::meta::basic::LocalDeclExt as _;
            add_mvars(m, ldecl.type_(), include_delayed, s)?;
            if let Some(val) = crate::data::vocab::local_context::value_q(&ldecl, false).get() {
                add_mvars(m, val, include_delayed, s)?;
            }
        }
        let pending = m
            .mctx()
            .d_assignment()
            .find(&mvar_id)
            .map(|d| d.mvar_id_pending().clone());
        if let Some(pending) = pending {
            let mctx = m.mctx();
            let assigned =
                mctx.e_assignment().contains(&pending) || mctx.d_assignment().contains(&pending);
            if !assigned {
                let st = std::mem::replace(s, MVarSet::empty());
                *s = st.insert(pending.clone());
            }
            mvar_dependencies_go(m, pending, include_delayed, s)?;
        }
        Ok(())
    })
}

/// `mvarId.getMVarDependencies includeDelayed`: the metavariables `mvarId` depends on,
/// transitively, in an `Std.HashSet` built in Lean's insertion order.
pub fn get_mvar_dependencies(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    include_delayed: bool,
) -> R<MVarSet> {
    use slean_rt::containers::HashSetExt as _;
    let mut s = MVarSet::empty();
    mvar_dependencies_go(m, mvar_id, include_delayed, &mut s)?;
    Ok(s)
}

/// `e.getMVarDependencies includeDelayed`: the metavariables of `e` and those they depend on,
/// transitively (`addMVars` from an empty set).
pub fn expr_get_mvar_dependencies(
    m: &mut MetaM<'_>,
    e: &Expr,
    include_delayed: bool,
) -> R<MVarSet> {
    use slean_rt::containers::HashSetExt as _;
    let mut s = MVarSet::empty();
    add_mvars(m, e, include_delayed, &mut s)?;
    Ok(s)
}

/// The expressions `Declaration.foldExprM` visits, in its order: each type, then its value; an
/// inductive's type, then its constructors' types.
pub fn declaration_exprs(d: &lean_types::lean::declaration::Declaration) -> Vec<Expr> {
    use lean_types::lean::declaration::*;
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
        _ => unreachable!(),
    }
    out
}

/// `getMVarsAtDecl d`.
pub fn get_mvars_at_decl(
    m: &mut MetaM<'_>,
    d: &lean_types::lean::declaration::Declaration,
) -> R<Vec<MVarId>> {
    let mut s = empty_state();
    for e in declaration_exprs(d) {
        s = collect_mvars(m, e, s);
    }
    Ok(s.result().iter().cloned().collect())
}

/// The compiled entries.
pub mod exports {

    /// `MVarId.getMVarDependencies mvarId includeDelayed`.
    #[lean_obj::lean_export("Lean.MVarId.getMVarDependencies", boxed)]
    pub fn get_mvar_dependencies(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        include_delayed: bool,
    ) -> R<super::MVarSet> {
        super::get_mvar_dependencies(m, mvar_id, include_delayed)
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getMVars", boxed)]
    pub fn get_mvars(m: &mut MetaM<'_>, e: Expr) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getMVarsNoDelayed", boxed)]
    pub fn get_mvars_no_delayed(m: &mut MetaM<'_>, e: Expr) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars_no_delayed(m, &e)?))
    }
    /// `collectMVars e` in `StateRefT CollectMVars.State MetaM`: the state taken out of its cell (an
    /// empty one left meanwhile) so the collection updates it in place, then put back.
    #[lean_obj::lean_export("Lean.Meta.collectMVars", boxed)]
    pub fn collect_mvars(m: &mut lean_types::monad::CollectMVarsM<'_>, e: Expr) -> R<()> {
        let mut taken = None;
        m.state().update(|s| {
            taken = Some(s);
            empty_state()
        });
        let s = taken.expect("the state cell holds the state");
        let s = super::collect_mvars(m.inner_mut(), e, s);
        m.state().set(s);
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.getMVarsAtDecl", boxed)]
    pub fn get_mvars_at_decl(
        m: &mut MetaM<'_>,
        d: lean_types::lean::declaration::Declaration,
    ) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::get_mvars_at_decl(m, &d)?))
    }
}
