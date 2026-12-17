//! Port of Lean v4.36.0's `src/Lean/Meta/PPBinder.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: a local hypothesis displayed as a binder (`(x : α)`, `{x : α}`,
//! `⦃x : α⦄`, `[x : α]`).

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_types::lean::local_context::LocalDeclView;

/// `localDecl.ppAsBinder`.
pub fn local_decl_pp_as_binder(decl: &LocalDecl) -> Option<MessageData> {
    let LocalDeclView::Cdecl {
        fvar_id,
        r#type,
        bi: binder_info,
        ..
    } = decl.view()
    else {
        return None;
    };
    let (l, r) = match binder_info {
        BinderInfo::Implicit => ("{", "}"),
        BinderInfo::StrictImplicit => ("⦃", "⦄"),
        BinderInfo::InstImplicit => ("[", "]"),
        BinderInfo::Default => ("(", ")"),
    };
    let body = m!(Expr::fvar(fvar_id.clone()), " : ", r#type.clone());
    Some(crate::data::vocab::message::message_bracket(
        lean_obj::LString::new(l),
        body,
        lean_obj::LString::new(r),
    ))
}

/// `fvarId.ppAsBinder`.
pub fn fvar_id_pp_as_binder(
    m: &mut MetaM<'_>,
    fvar_id: &FVarId,
) -> MetaResult<Option<MessageData>> {
    let decl = m.get_fvar_local_decl(&Expr::fvar(fvar_id.clone()))?;
    Ok(local_decl_pp_as_binder(&decl))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.LocalDecl.ppAsBinder")]
    pub fn local_decl_pp_as_binder(decl: LocalDecl) -> lean_types::Option<MessageData> {
        lean_types::Option::from_option(super::local_decl_pp_as_binder(&decl))
    }
    #[lean_obj::lean_export("Lean.FVarId.ppAsBinder", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_pp_as_binder(
        m: &mut MetaM<'_>,
        fvar_id: FVarId,
    ) -> MetaResult<lean_types::Option<MessageData>> {
        Ok(lean_types::Option::from_option(
            super::fvar_id_pp_as_binder(m, &fvar_id)?,
        ))
    }
}
