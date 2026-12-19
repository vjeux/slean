//! Port of `Lean.Compiler.LCNF.LCtx` (`src/Lean/Compiler/LCNF/LCtx.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: erasing declarations from the LCNF local context and its
//! conversion to a Lean `LocalContext`. (Additions are `compiler_m.rs`' `lctx_add_*`.)

use crate::compiler::lcnf::basic::alt_code;
use crate::compiler::lcnf::compiler_m::{lctx_add_fun_decl, lctx_add_let_decl, lctx_add_param};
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
    use lean_types::lean_std::data::hash_map::basic::HashMap;

    /// `LCtx.params lctx pu`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.params", boxed, repr(x1 = u8))]
    pub fn params(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, Param> {
        match pu {
            Purity::Pure => lctx.params_pure().clone(),
            Purity::Impure => lctx.params_impure().clone(),
        }
    }
    /// `LCtx.letDecls lctx pu`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.letDecls", boxed, repr(x1 = u8))]
    pub fn let_decls(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, LetDecl> {
        match pu {
            Purity::Pure => lctx.let_decls_pure().clone(),
            Purity::Impure => lctx.let_decls_impure().clone(),
        }
    }
    /// `LCtx.funDecls lctx pu`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.funDecls", boxed, repr(x1 = u8))]
    pub fn fun_decls(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, FunDecl> {
        match pu {
            Purity::Pure => lctx.fun_decls_pure().clone(),
            Purity::Impure => lctx.fun_decls_impure().clone(),
        }
    }
    /// `LCtx.addParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.addParam", boxed, repr(x0 = u8))]
    pub fn add_param(pu: Purity, lctx: LCtx, p: Param) -> LCtx {
        lctx_add_param(lctx, pu, p)
    }
    /// `LCtx.addLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.addLetDecl", boxed, repr(x0 = u8))]
    pub fn add_let_decl(pu: Purity, lctx: LCtx, d: LetDecl) -> LCtx {
        lctx_add_let_decl(lctx, pu, d)
    }
    /// `LCtx.addFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.addFunDecl", boxed, repr(x0 = u8))]
    pub fn add_fun_decl(pu: Purity, lctx: LCtx, d: FunDecl) -> LCtx {
        lctx_add_fun_decl(lctx, pu, d)
    }
    /// `LCtx.eraseParam`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseParam", boxed, repr(x0 = u8))]
    pub fn erase_param(pu: Purity, lctx: LCtx, p: &Param) -> LCtx {
        super::erase_param(lctx, pu, p)
    }
    /// `LCtx.eraseParams`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseParams", boxed, repr(x0 = u8))]
    pub fn erase_params(pu: Purity, lctx: LCtx, ps: &LArray<Param>) -> LCtx {
        super::erase_params(lctx, pu, ps)
    }
    /// `LCtx.eraseLetDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseLetDecl", boxed, repr(x0 = u8))]
    pub fn erase_let_decl(pu: Purity, lctx: LCtx, d: &LetDecl) -> LCtx {
        super::erase_let_decl(lctx, pu, d)
    }
    /// `LCtx.eraseFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseFunDecl", boxed, repr(x0 = u8))]
    pub fn erase_fun_decl(pu: Purity, lctx: LCtx, d: &FunDecl, recursive: bool) -> LCtx {
        super::erase_fun_decl(lctx, pu, d, recursive)
    }
    /// `LCtx.eraseAlts`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseAlts", boxed, repr(x0 = u8))]
    pub fn erase_alts(
        pu: Purity,
        alts: &LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
        lctx: LCtx,
    ) -> LCtx {
        super::erase_alts(pu, alts, lctx)
    }
    /// `LCtx.eraseCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.eraseCode", boxed, repr(x0 = u8))]
    pub fn erase_code(pu: Purity, code: &Code, lctx: LCtx) -> LCtx {
        super::erase_code(pu, code, lctx)
    }
    /// `LCtx.toLocalContext`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.toLocalContext", boxed, repr(x1 = u8))]
    pub fn to_local_context(lctx: &LCtx, pu: Purity) -> LocalContext {
        super::to_local_context(lctx, pu)
    }
}
