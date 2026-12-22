//! Port of `Lean.Compiler.LCNF.LCtx` (`src/Lean/Compiler/LCNF/LCtx.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: erasing declarations from the LCNF local context and its
//! conversion to a Lean `LocalContext`. (Additions are `compiler_m.rs`' `lctx_add_*`.)

use crate::compiler::lcnf::basic::alt_code;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, CasesApi as _, Code, CodeView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _,
    Param, ParamApi as _, Purity,
};
use lean_types::lean::compiler::lcnf::l_ctx::{LCtx, LCtxApi as _};
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::prelude::*;
use slean_rt::containers::hash_map::HashMapExt;

/// `LCtx.eraseParam lctx param`.
pub fn erase_param(lctx: LCtx, pu: Purity, p: &Param) -> LCtx {
    match pu {
        Purity::Pure => lctx.update_params_pure(|m| m.erase(p.fvar_id())),
        Purity::Impure => lctx.update_params_impure(|m| m.erase(p.fvar_id())),
    }
}

/// `LCtx.eraseParams lctx ps`.
pub fn erase_params(lctx: LCtx, pu: Purity, ps: &LArray<Param>) -> LCtx {
    match pu {
        Purity::Pure => lctx.update_params_pure(|m| ps.iter().fold(m, |m, p| m.erase(p.fvar_id()))),
        Purity::Impure => {
            lctx.update_params_impure(|m| ps.iter().fold(m, |m, p| m.erase(p.fvar_id())))
        }
    }
}

/// `LCtx.eraseLetDecl lctx decl`.
pub fn erase_let_decl(lctx: LCtx, pu: Purity, d: &LetDecl) -> LCtx {
    match pu {
        Purity::Pure => lctx.update_let_decls_pure(|m| m.erase(d.fvar_id())),
        Purity::Impure => lctx.update_let_decls_impure(|m| m.erase(d.fvar_id())),
    }
}

/// `LCtx.eraseFunDecl lctx decl recursive`.
pub fn erase_fun_decl(lctx: LCtx, pu: Purity, d: &FunDecl, recursive: bool) -> LCtx {
    let lctx = match pu {
        Purity::Pure => lctx.update_fun_decls_pure(|m| m.erase(d.fvar_id())),
        Purity::Impure => lctx.update_fun_decls_impure(|m| m.erase(d.fvar_id())),
    };
    if recursive {
        erase_code(pu, d.value(), erase_params(lctx, pu, d.params()))
    } else {
        lctx
    }
}

/// `LCtx.eraseAlts alts lctx`.
pub fn erase_alts(
    pu: Purity,
    alts: &LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
    lctx: LCtx,
) -> LCtx {
    alts.iter().fold(lctx, |lctx, alt| match alt.view() {
        AltView::Alt { params, code, .. } => erase_code(pu, code, erase_params(lctx, pu, params)),
        _ => erase_code(pu, alt_code(alt), lctx),
    })
}

/// `LCtx.eraseCode code lctx`.
pub fn erase_code(pu: Purity, code: &Code, lctx: LCtx) -> LCtx {
    match code.view() {
        CodeView::Let { decl, k } => erase_code(pu, k, erase_let_decl(lctx, pu, decl)),
        CodeView::Jp { decl, k } | CodeView::Fun { decl, k, .. } => {
            erase_code(pu, k, erase_fun_decl(lctx, pu, decl, true))
        }
        CodeView::Cases { cases } => erase_alts(pu, cases.alts(), lctx),
        CodeView::Oset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::Del { k, .. }
        | CodeView::SetTag { k, .. } => erase_code(pu, k, lctx),
        _ => lctx,
    }
}

/// `LCtx.toLocalContext lctx pu`: params, then let declarations, then local functions, each map
/// in its iteration order.
pub fn to_local_context(lctx: &LCtx, pu: Purity) -> LocalContext {
    let (params, lets, funs) = match pu {
        Purity::Pure => (
            lctx.params_pure(),
            lctx.let_decls_pure(),
            lctx.fun_decls_pure(),
        ),
        Purity::Impure => (
            lctx.params_impure(),
            lctx.let_decls_impure(),
            lctx.fun_decls_impure(),
        ),
    };
    let default_bi = lean_types::lean::expr::BinderInfo::Default;
    let mut result = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    result = params.fold(result, |r, _, p| {
        let d = LocalDecl::cdecl(
            Nat::small(0),
            p.fvar_id().clone(),
            p.binder_name().clone(),
            p.r#type().clone(),
            default_bi,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        crate::data::vocab::local_context::add_decl(r, d)
    });
    result = lets.fold(result, |r, _, d| {
        let v =
            crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(pu, d.value().clone());
        let ld = LocalDecl::ldecl(
            Nat::small(0),
            d.fvar_id().clone(),
            d.binder_name().clone(),
            d.r#type().clone(),
            v,
            true,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        crate::data::vocab::local_context::add_decl(r, ld)
    });
    funs.fold(result, |r, _, d| {
        let ld = LocalDecl::cdecl(
            Nat::small(0),
            d.fvar_id().clone(),
            d.binder_name().clone(),
            d.r#type().clone(),
            default_bi,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        crate::data::vocab::local_context::add_decl(r, ld)
    })
}

/// Port entries of `Lean.Compiler.LCNF.LCtx`.
pub mod entries {
    use super::*;

    /// `LCtx.toLocalContext`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.toLocalContext", boxed, repr(x1 = u8))]
    pub fn to_local_context(lctx: &LCtx, pu: Purity) -> LocalContext {
        super::to_local_context(lctx, pu)
    }
}
