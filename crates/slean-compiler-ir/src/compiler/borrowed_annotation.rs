//! Port of `Lean.Compiler.BorrowedAnnotation` (`src/Lean/Compiler/BorrowedAnnotation.lean`).

use lean_types::OptionApi;
use lean_types::lean::expr::Expr;

slean_core::static_name! {
    BORROWED = "borrowed";
}

/// `Lean.markBorrowed`: `mkAnnotation `borrowed e`.
pub fn mark_borrowed(e: Expr) -> Expr {
    slean_data::vocab::expr3::mk_annotation(BORROWED.get().clone(), e)
}

/// `Lean.isMarkedBorrowed`: `annotation? `borrowed e |>.isSome`.
pub fn is_marked_borrowed(e: &Expr) -> bool {
    slean_data::vocab::expr3::annotation_q(BORROWED.get(), e)
        .get()
        .is_some()
}
