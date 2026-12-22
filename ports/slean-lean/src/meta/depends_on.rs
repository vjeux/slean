<<<<<<< branch
//! The dependency tests of Lean v4.37.0's `src/Lean/MetavarContext.lean` (`localDeclDependsOn`,
//! `findLocalDeclDependsOn`, `findExprDependsOn`; Copyright Microsoft Corporation, Apache 2.0) at
||||||| base
//! The dependency tests of Lean v4.36.0's `src/Lean/MetavarContext.lean` (`localDeclDependsOn`,
//! `findLocalDeclDependsOn`, `findExprDependsOn`; Copyright Microsoft Corporation, Apache 2.0) at
=======
//! The dependency tests of Lean v4.36.0's `src/Lean/MetavarContext.lean` (`localDeclDependsOn`,
//! `findLocalDeclDependsOn`, `findExprDependsOn`, `exprDependsOn`; Copyright Microsoft
//! Corporation, Apache 2.0) and `src/Lean/Util/OccursCheck.lean` (`occursCheck`) at
>>>>>>> main
//! `MetaM`, directly on the state's metavariable context: slean-data's port of `DependsOn`
//! (`mk_binding`'s `Dep`) run on the context moved out of the state and back, which the walk updates
//! as Lean's `setMCtx` does. Rust callers use these instead of running the monad-generic
//! declarations through `MetaM`'s `Monad`/`MonadMCtx` dictionaries, which built and bound closures
//! for every call.

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::lean::metavar_context::MetavarContext;
use std::collections::HashSet;

/// `localDeclDependsOn localDecl fvarId generalizeNondepLet`.
pub fn local_decl_depends_on(
    m: &mut MetaM<'_>,
    decl: &LocalDecl,
    fvar_id: &FVarId,
    generalize_nondep_let: bool,
) -> bool {
    let mut r = false;
    m.modify_mctx(|mut mctx| {
        r = crate::data::vocab::mk_binding::local_decl_depends_on_in(
            &mut mctx,
            decl,
            fvar_id,
            generalize_nondep_let,
        );
        mctx
    });
    r
}

/// `findLocalDeclDependsOn localDecl pf (pm := fun _ => false) generalizeNondepLet`: `pf` is asked
/// of every free variable met, those of metavariables' local contexts included.
pub fn find_local_decl_depends_on(
    m: &mut MetaM<'_>,
    decl: &LocalDecl,
    pf: &dyn Fn(&FVarId) -> bool,
    generalize_nondep_let: bool,
) -> bool {
    let mut r = false;
    m.modify_mctx(|mut mctx| {
        r = crate::data::vocab::mk_binding::find_local_decl_depends_on_in(
            &mut mctx,
            decl,
            pf,
            generalize_nondep_let,
        );
        mctx
    });
    r
}

/// `findExprDependsOn e pf (pm := fun _ => false)`.
pub fn find_expr_depends_on(m: &mut MetaM<'_>, e: &Expr, pf: &dyn Fn(&FVarId) -> bool) -> bool {
    let mut r = false;
    m.modify_mctx(|mut mctx| {
        r = crate::data::vocab::mk_binding::find_expr_depends_on_in(&mut mctx, e, pf);
        mctx
    });
    r
}

/// `exprDependsOn e fvarId`: `findExprDependsOn e (fvarId == ·)`.
pub fn expr_depends_on(m: &mut MetaM<'_>, e: &Expr, fvar_id: &FVarId) -> MetaResult<bool> {
    Ok(find_expr_depends_on(m, e, &|x| x == fvar_id))
}

/// The local context's declarations, in order (`lctx.foldl (·.push ·) #[]`).
pub fn local_decls(lctx: &LocalContext) -> Vec<LocalDecl> {
    let n = crate::data::vocab::local_context::num_indices(lctx.clone())
        .to_small()
        .unwrap_or(usize::MAX);
    let mut out = Vec::new();
    for i in 0..n {
        if let Some(d) = crate::data::vocab::local_context::get_at_q(lctx, &Nat::small(i)).get() {
            out.push(d.clone());
        }
    }
    out
}

/// A node of [`occurs_check`]'s walk, up to `Expr.equal`.
struct StructEq(Expr);

impl PartialEq for StructEq {
    fn eq(&self, o: &Self) -> bool {
        self.0.as_obj().addr() == o.0.as_obj().addr()
            || slean_leanobj::expr_eq::expr_equal(&self.0, &o.0)
    }
}
impl Eq for StructEq {}
impl std::hash::Hash for StructEq {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

/// `occursCheck mvarId e`: whether `e` does not mention `mvarId`, through assignments and
/// delayed assignments.
pub fn occurs_check(m: &MetaM<'_>, id: &MVarId, e: &Expr) -> bool {
    if !e.has_expr_mvar() {
        return true;
    }
    m.with_mctx_ref(|mctx| {
        let mut visited: HashSet<StructEq> = HashSet::new();
        let r = occurs_check_walk(mctx, id, e, &mut visited);
        // spec 001 FR5: Lean's walk records each node in its `ExprSet` at the cost of two small
        // objects (the bucket's `AssocList.cons` and the visit's pair), which this walk does not
        // allocate: it charges their heartbeats.
        slean_leanobj::abi::add_heartbeats(2 * visited.len() as u64);
        r
    })
}

/// `occursCheck`'s walk, recording the nodes it meets in `visited`.
fn occurs_check_walk(
    mctx: &MetavarContext,
    id: &MVarId,
    e: &Expr,
    visited: &mut HashSet<StructEq>,
) -> bool {
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_expr_mvar() {
            continue;
        }
        if !visited.insert(StructEq(e.clone())) {
            continue;
        }
        match e.view() {
            ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Mvar { mvar_id } => {
                let mut cur = mvar_id.clone();
                loop {
                    if &cur == id {
                        return false;
                    }
                    if let Some(v) = crate::meta::meta_basic::mctx_expr_assignment(mctx, &cur) {
                        stack.push(v.clone());
                        break;
                    }
                    match crate::meta::meta_basic::mctx_delayed_assignment(mctx, &cur) {
                        Some(d) => cur = d.mvar_id_pending().clone(),
                        None => break,
                    }
                }
            }
            _ => {}
        }
    }
    true
}
