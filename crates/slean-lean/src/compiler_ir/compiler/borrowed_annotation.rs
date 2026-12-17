//! Port of `Lean.Compiler.BorrowedAnnotation` (`src/Lean/Compiler/BorrowedAnnotation.lean`).

use lean_types::OptionApi;
use lean_types::lean::expr::Expr;

crate::static_name! {
    BORROWED = "borrowed";
}

/// `Lean.markBorrowed`: `mkAnnotation `borrowed e`.
#[lean_obj::lean_export("Lean.markBorrowed")]
pub fn mark_borrowed(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_annotation(BORROWED.get().clone(), e)
}

/// `Lean.isMarkedBorrowed`: `annotation? `borrowed e |>.isSome`.
#[lean_obj::lean_export("Lean.isMarkedBorrowed", boxed)]
pub fn is_marked_borrowed(e: &Expr) -> bool {
    crate::data::vocab::expr3::annotation_q(BORROWED.get(), e)
        .get()
        .is_some()
}
