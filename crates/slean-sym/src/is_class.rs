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
