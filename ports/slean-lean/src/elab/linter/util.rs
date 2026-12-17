//! Port of part of Lean v4.36.0's `src/Lean/Linter/Util.lean` (Copyright Lars König, Apache 2.0)
//! on lean-obj's safe API: the declarations an info tree elaborated (`getDeclsByBody`,
//! `getNewDecls`), which the `defProp` and `checkUnivs` linters run on every command.

#![forbid(unsafe_code)]

use lean_types::init::prelude::Name;
use lean_types::lean::elab::info_tree::types::{InfoTree, InfoView};
use lean_types::lean::expr::ExprView;
use lean_types::prelude::*;

use crate::core::rt::names::name;

/// `getDeclsByBody t`: the parent declarations of the `BodyInfo` custom infos, bottom-up.
pub fn get_decls_by_body(t: &InfoTree) -> Vec<Name> {
    use lean_types::lean::elab::info_tree::types::{ContextInfoApi as _, CustomInfoApi as _};
    let body_info = name(&["Lean", "Elab", "Term", "BodyInfo"]);
    crate::elab::linter::info_util::collect_nodes_bottom_up(t, None, &mut |ctx, i, mut decls| {
        if let InfoView::OfCustomInfo { i: ci } = i.view() {
            if crate::elab::linter::info_util::dynamic_type_name(ci.value()).as_ref()
                == Some(&body_info)
            {
                if let Some(d) = ctx.parent_decl_q().get() {
                    decls.insert(0, d.clone());
                }
            }
        }
        decls
    })
    .unwrap_or_default()
}

/// `getNewDecls t`: the constants of the binder term infos, bottom-up.
pub fn get_new_decls(t: &InfoTree) -> Vec<Name> {
    use lean_types::lean::elab::info_tree::types::TermInfoApi as _;
    crate::elab::linter::info_util::collect_nodes_bottom_up(t, None, &mut |_, i, mut acc| {
        if let InfoView::OfTermInfo { i: ti } = i.view() {
            if ti.is_binder() {
                if let ExprView::Const { decl_name, .. } = ti.expr().view() {
                    acc.insert(0, decl_name.clone());
                }
            }
        }
        acc
    })
    .unwrap_or_default()
}

/// Port entries of the linter utilities.
pub mod entries {
    use super::*;

    /// `getDeclsByBody`.
    #[lean_obj::lean_export("Lean.Linter.getDeclsByBody")]
    pub fn get_decls_by_body(t: InfoTree) -> lean_types::List<Name> {
        lean_types::List::from_vec(super::get_decls_by_body(&t))
    }
    /// `getNewDecls`.
    #[lean_obj::lean_export("Lean.Linter.getNewDecls")]
    pub fn get_new_decls(t: InfoTree) -> lean_types::List<Name> {
        lean_types::List::from_vec(super::get_new_decls(&t))
    }
}
