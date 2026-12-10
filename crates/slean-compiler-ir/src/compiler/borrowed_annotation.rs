//! Port of `Lean.Compiler.BorrowedAnnotation` (`src/Lean/Compiler/BorrowedAnnotation.lean`).

use lean_types::OptionApi;
use lean_types::lean::expr::Expr;

slean_core::static_name! {
    BORROWED = "borrowed";
}

/// `Lean.markBorrowed`: `mkAnnotation `borrowed e`.
pub fn mark_borrowed(e: Expr) -> Expr {
    lean_calls::lean::expr::mk_annotation(BORROWED.get().clone(), e)
}

/// `Lean.isMarkedBorrowed`: `annotation? `borrowed e |>.isSome`.
pub fn is_marked_borrowed(e: &Expr) -> bool {
    lean_calls::lean::expr::annotation_q(BORROWED.get(), e)
        .get()
        .is_some()
}
