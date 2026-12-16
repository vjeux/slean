//! The dependency tests of Lean v4.36.0's `src/Lean/MetavarContext.lean` (`localDeclDependsOn`,
//! `findLocalDeclDependsOn`, `findExprDependsOn`; Copyright Microsoft Corporation, Apache 2.0) at
//! `MetaM`, directly on the state's metavariable context: slean-data's port of `DependsOn`
//! (`mk_binding`'s `Dep`) run on the context moved out of the state and back, which the walk updates
//! as Lean's `setMCtx` does. Rust callers use these instead of running the monad-generic
//! declarations through `MetaM`'s `Monad`/`MonadMCtx` dictionaries, which built and bound closures
//! for every call.

use crate::meta::basic::{MetaM, MetaOps as _};
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean::local_context::LocalDecl;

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
