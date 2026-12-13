//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/IsClass.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `isClass?` without reduction or metavariable instantiation.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use lean_calls::lean::class::is_class as env_is_class;
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;

/// `isClass? env type`: the class at the head of `type`, under binders, `let`s and annotations.
pub fn is_class(env: LeanEnvironment, ty: &Expr) -> LOption<Name> {
    let mut e = ty;
    loop {
        match e.view() {
            ExprView::LetE { body, .. } => e = body,
            ExprView::ForallE { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Const { decl_name, .. } => {
                return if env_is_class(env, decl_name) {
                    LOption::some(decl_name.clone())
                } else {
                    LOption::none()
                };
            }
            _ => return LOption::none(),
        }
    }
}

slean_version::if_ge_4_37! {
/// `getConclusionHead e` (v4.37): the head of the conclusion of `e`, under binders, `let`s,
/// annotations and applications, without reduction.
fn conclusion_head(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::LetE { body, .. } | ExprView::ForallE { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::App { r#fn, .. } => e = r#fn,
            _ => return e.clone(),
        }
    }
}

/// `isClassHead? env head` (v4.37).
fn is_class_head(env: LeanEnvironment, head: &Expr) -> LOption<Name> {
    match head.view() {
        ExprView::Const { decl_name, .. } if env_is_class(env, decl_name) => {
            LOption::some(decl_name.clone())
        }
        _ => LOption::none(),
    }
}
}

/// `isClass? type` at `MetaM` (v4.37's form, spec 036 FR4): the class at the head of the
/// conclusion of `type`, instantiating `type`'s metavariables only when that head is an assigned
/// (or delayed-assigned) one. On v4.36 it is [`is_class`] (no instantiation).
pub fn is_class_m(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: &Expr,
) -> Result<LOption<Name>, lean_types::lean::exception::Exception> {
    use slean_core::rt::core_m::CoreOps as _;
    slean_version::if_else_ge_4_37!({{
        use slean_meta::basic::MetaOps as _;
        let head = conclusion_head(ty);
        if let ExprView::Mvar { mvar_id } = head.view() {
            let assigned = m.with_mctx_ref(|mctx| {
                slean_meta::meta_basic::mctx_expr_assignment(mctx, mvar_id).is_some()
                    || slean_meta::meta_basic::mctx_delayed_assignment(mctx, mvar_id).is_some()
            });
            if !assigned {
                return Ok(LOption::none());
            }
            let ty2 = m.instantiate_mvars(ty.clone());
            let env = m.inner().env();
            return Ok(is_class_head(env, &conclusion_head(&ty2)));
        }
        let env = m.inner().env();
        Ok(is_class_head(env, &head))
    }} else {{
        let env = m.inner().env();
        Ok(is_class(env, ty))
    }})
}

/// `isClass? type`'s v4.37 entry (`MetaM`).
pub fn entry_is_class_m(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: Expr,
) -> Result<LOption<Name>, lean_types::lean::exception::Exception> {
    is_class_m(m, &ty)
}
