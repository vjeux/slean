//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/IsClass.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `isClass?` without reduction or metavariable instantiation.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;

/// `isClass? env type`: the class at the head of `type`, under binders, `let`s and annotations.
#[lean_obj::lean_export("Lean.Meta.Sym.isClass?", boxed)]
pub fn is_class(env: LeanEnvironment, ty: &Expr) -> LOption<Name> {
    let mut e = ty;
    loop {
        match e.view() {
            ExprView::LetE { body, .. } => e = body,
            ExprView::ForallE { body, .. } => e = body,
            ExprView::Mdata { expr, .. } => e = expr,
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Const { decl_name, .. } => {
                return if crate::env::class::is_class(env, decl_name) {
                    LOption::some(decl_name.clone())
                } else {
                    LOption::none()
                };
            }
            _ => return LOption::none(),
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
    use crate::core::rt::core_m::CoreOps as _;
    {
        let env = m.inner().env();
        Ok(is_class(env, ty))
    }
}

/// `isClass? type`'s v4.37 entry (`MetaM`).
pub fn entry_is_class_m(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: Expr,
) -> Result<LOption<Name>, lean_types::lean::exception::Exception> {
    is_class_m(m, &ty)
}
