//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MarkNestedSubsingletons.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): nested proofs and `Decidable` instances wrapped in
//! `Lean.Grind.nestedProof`/`nestedDecidable`, which the congruence closure treats specially.
//!
//! The GrindM entry points (`markNestedSubsingletons`, `markProof`) answer on the native engine
//! (spec 027 FR45, `slean_meta_arena::grind::preprocess`); the recognizers are ported here. The
//! `M`-typed auxiliary definitions stay Lean's for their other callers.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::Res;
use crate::meta::arena::simp_native::preprocess_host::Pass;
use crate::name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::GrindM;

name! {
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
}

/// `isMarkedSubsingletonConst e`: `Grind.nestedProof` or `Grind.nestedDecidable`.
#[lean_obj::lean_export("Lean.Meta.Grind.isMarkedSubsingletonConst", boxed)]
pub fn is_marked_subsingleton_const(e: &Expr) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => {
            decl_name == NESTED_PROOF.get() || decl_name == NESTED_DECIDABLE.get()
        }
        _ => false,
    }
}

/// `e.getAppFn` and `e.getAppNumArgs`.
fn app_fn_num_args(e: &Expr) -> (&Expr, usize) {
    let mut n = 0;
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        n += 1;
        f = r#fn;
    }
    (f, n)
}

/// `isMarkedSubsingletonApp e`: a marker applied to exactly its two arguments (over-applied
/// markers are marked again).
#[lean_obj::lean_export("Lean.Meta.Grind.isMarkedSubsingletonApp", boxed)]
pub fn is_marked_subsingleton_app(e: &Expr) -> bool {
    let (f, n) = app_fn_num_args(e);
    is_marked_subsingleton_const(f) && n == 2
}

/// `markNestedSubsingletons e`: the nested proofs and `Decidable` instances of `e` marked, on the
/// native engine (spec 027 FR45), under the profiler's "grind mark subsingleton" (Lean's
/// `profileitM`; spec 023 FR51).
#[lean_obj::lean_export("Lean.Meta.Grind.markNestedSubsingletons", boxed)]
pub fn mark_nested_subsingletons(g: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    crate::grind::simp::native_preprocess_marked(g, e, Pass::Mark).map(|(e, _)| e)
}

/// `markProof e`: the proof `e` marked with `Lean.Grind.nestedProof`, on the native engine (spec
/// 027 FR45).
#[lean_obj::lean_export("Lean.Meta.Grind.markProof", boxed)]
pub fn mark_proof(g: &mut GrindM<'_>, e: Expr) -> Res<Expr> {
    let (f, _) = app_fn_num_args(&e);
    if matches!(f.view(), ExprView::Const { decl_name, .. } if decl_name == NESTED_PROOF.get()) {
        return Ok(e);
    }
    crate::grind::simp::native_preprocess(g, e, Pass::MarkProof).map(|(e, _)| e)
}
