//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/SimpTheorems.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: the pretty printers of theorem origins.

use lean_types::lean::expr::ExprApi as _;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginView, SimpTheorem, SimpTheoremApi,
};
use slean_core::m;
use slean_core::rt::message::{of_expr, of_name, of_syntax, of_text};

/// `ppOrigin o`.
pub fn pp_origin(o: &Origin) -> MessageData {
    match o.view() {
        OriginView::Decl {
            decl_name,
            post,
            inv,
        } => {
            let r = lean_calls::lean::message::of_const_name(decl_name.clone(), false);
            match (post, inv) {
                (true, true) => m!("← ", r),
                (true, false) => r,
                (false, true) => m!("↓ ← ", r),
                (false, false) => m!("↓ ", r),
            }
        }
        OriginView::Fvar { fvar_id } => {
            of_expr(&lean_types::lean::expr::Expr::fvar(fvar_id.clone()))
        }
        OriginView::Stx { r#ref, .. } => of_syntax(r#ref),
        OriginView::Other { name } => of_name(name),
    }
}

/// `ppSimpTheorem s`.
pub fn pp_simp_theorem(s: &SimpTheorem) -> MessageData {
    let perm = if s.perm() { ":perm" } else { "" };
    let name = pp_origin(s.origin());
    let prio = m!(":", of_text(&s.priority().to_string()));
    m!(name, prio, perm)
}
