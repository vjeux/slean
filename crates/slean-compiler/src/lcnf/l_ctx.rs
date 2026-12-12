//! Port of `Lean.Compiler.LCNF.LCtx` (`src/Lean/Compiler/LCNF/LCtx.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: erasing declarations from the LCNF local context and its
//! conversion to a Lean `LocalContext`. (Additions are `compiler_m.rs`' `lctx_add_*`.)

use crate::lcnf::basic::alt_code;
use crate::lcnf::compiler_m::{lctx_add_fun_decl, lctx_add_let_decl, lctx_add_param};
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, CasesApi as _, Code, CodeView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _,
    Param, ParamApi as _, Purity,
};
use lean_types::lean::compiler::lcnf::l_ctx::{LCtx, LCtxApi as _};
use lean_types::lean::local_context::{LocalContext, LocalDecl};
use lean_types::prelude::*;

/// `{ owner with field := f owner.field }` with the map taken out of its owner first, so that it is
/// updated in place when the owner was its only holder (as the compiled structure update does).
fn update_field<V: lean_obj::Value>(
    owner: LCtx,
    take: impl Fn(
        &LCtx,
    ) -> &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::lean::expr::FVarId,
        V,
    >,
    put: impl Fn(
        LCtx,
        lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::lean::expr::FVarId, V>,
    ) -> LCtx,
    f: impl FnOnce(
        lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::lean::expr::FVarId, V>,
    ) -> lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::lean::expr::FVarId,
        V,
    >,
) -> LCtx {
    let map = take(&owner).clone();
    let owner = put(
        owner,
        take(lean_calls::lean::compiler::lcnf::l_ctx::DEFAULT.get()).clone(),
    );
    put(owner, f(map))
}

/// `LCtx.eraseParam lctx param`.
pub fn erase_param(lctx: LCtx, pu: Purity, p: &Param) -> LCtx {
    match pu {
        Purity::Pure => update_field(
            lctx,
            |l| l.params_pure(),
            |l, m| l.with_params_pure(m),
            |m| m.erase(p.fvar_id()),
        ),
        Purity::Impure => update_field(
            lctx,
            |l| l.params_impure(),
            |l, m| l.with_params_impure(m),
            |m| m.erase(p.fvar_id()),
        ),
    }
}

/// `LCtx.eraseParams lctx ps`.
pub fn erase_params(lctx: LCtx, pu: Purity, ps: &LArray<Param>) -> LCtx {
    match pu {
        Purity::Pure => update_field(
            lctx,
            |l| l.params_pure(),
            |l, m| l.with_params_pure(m),
            |m| ps.iter().fold(m, |m, p| m.erase(p.fvar_id())),
        ),
        Purity::Impure => update_field(
            lctx,
            |l| l.params_impure(),
            |l, m| l.with_params_impure(m),
            |m| ps.iter().fold(m, |m, p| m.erase(p.fvar_id())),
        ),
    }
}

/// `LCtx.eraseLetDecl lctx decl`.
pub fn erase_let_decl(lctx: LCtx, pu: Purity, d: &LetDecl) -> LCtx {
    match pu {
        Purity::Pure => update_field(
            lctx,
            |l| l.let_decls_pure(),
            |l, m| l.with_let_decls_pure(m),
            |m| m.erase(d.fvar_id()),
        ),
        Purity::Impure => update_field(
            lctx,
            |l| l.let_decls_impure(),
            |l, m| l.with_let_decls_impure(m),
            |m| m.erase(d.fvar_id()),
        ),
    }
}

/// `LCtx.eraseFunDecl lctx decl recursive`.
pub fn erase_fun_decl(lctx: LCtx, pu: Purity, d: &FunDecl, recursive: bool) -> LCtx {
    let lctx = match pu {
        Purity::Pure => update_field(
            lctx,
            |l| l.fun_decls_pure(),
            |l, m| l.with_fun_decls_pure(m),
            |m| m.erase(d.fvar_id()),
        ),
        Purity::Impure => update_field(
            lctx,
            |l| l.fun_decls_impure(),
            |l, m| l.with_fun_decls_impure(m),
            |m| m.erase(d.fvar_id()),
        ),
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
    use lean_calls::lean::local_context as lc;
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
    let mut result = lc::EMPTY.get().clone();
    result = params.fold(result, |r, _, p| {
        let d = LocalDecl::cdecl(
            Nat::small(0),
            p.fvar_id().clone(),
            p.binder_name().clone(),
            p.r#type().clone(),
            default_bi,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        lc::add_decl(r, d)
    });
    result = lets.fold(result, |r, _, d| {
        let v =
            lean_calls::lean::compiler::lcnf::basic::let_value_to_expr(pu as u8, d.value().clone());
        let ld = LocalDecl::ldecl(
            Nat::small(0),
            d.fvar_id().clone(),
            d.binder_name().clone(),
            d.r#type().clone(),
            v,
            true,
            lean_types::lean::local_context::LocalDeclKind::Default,
        );
        lc::add_decl(r, ld)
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
        lc::add_decl(r, ld)
    })
}

/// Port entries of `Lean.Compiler.LCNF.LCtx`.
pub mod entries {
    use super::*;
    use lean_types::lean_std::data::hash_map::basic::HashMap;

    /// `LCtx.params lctx pu`.
    pub fn params(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, Param> {
        match pu {
            Purity::Pure => lctx.params_pure().clone(),
            Purity::Impure => lctx.params_impure().clone(),
        }
    }
    /// `LCtx.letDecls lctx pu`.
    pub fn let_decls(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, LetDecl> {
        match pu {
            Purity::Pure => lctx.let_decls_pure().clone(),
            Purity::Impure => lctx.let_decls_impure().clone(),
        }
    }
    /// `LCtx.funDecls lctx pu`.
    pub fn fun_decls(lctx: &LCtx, pu: Purity) -> HashMap<lean_types::lean::expr::FVarId, FunDecl> {
        match pu {
            Purity::Pure => lctx.fun_decls_pure().clone(),
            Purity::Impure => lctx.fun_decls_impure().clone(),
        }
    }
    /// `LCtx.addParam`.
    pub fn add_param(pu: Purity, lctx: LCtx, p: Param) -> LCtx {
        lctx_add_param(lctx, pu, p)
    }
    /// `LCtx.addLetDecl`.
    pub fn add_let_decl(pu: Purity, lctx: LCtx, d: LetDecl) -> LCtx {
        lctx_add_let_decl(lctx, pu, d)
    }
    /// `LCtx.addFunDecl`.
    pub fn add_fun_decl(pu: Purity, lctx: LCtx, d: FunDecl) -> LCtx {
        lctx_add_fun_decl(lctx, pu, d)
    }
    /// `LCtx.eraseParam`.
    pub fn erase_param(pu: Purity, lctx: LCtx, p: &Param) -> LCtx {
        super::erase_param(lctx, pu, p)
    }
    /// `LCtx.eraseParams`.
    pub fn erase_params(pu: Purity, lctx: LCtx, ps: &LArray<Param>) -> LCtx {
        super::erase_params(lctx, pu, ps)
    }
    /// `LCtx.eraseLetDecl`.
    pub fn erase_let_decl(pu: Purity, lctx: LCtx, d: &LetDecl) -> LCtx {
        super::erase_let_decl(lctx, pu, d)
    }
    /// `LCtx.eraseFunDecl`.
    pub fn erase_fun_decl(pu: Purity, lctx: LCtx, d: &FunDecl, recursive: bool) -> LCtx {
        super::erase_fun_decl(lctx, pu, d, recursive)
    }
    /// `LCtx.eraseAlts`.
    pub fn erase_alts(
        pu: Purity,
        alts: &LArray<lean_types::lean::compiler::lcnf::basic::Alt>,
        lctx: LCtx,
    ) -> LCtx {
        super::erase_alts(pu, alts, lctx)
    }
    /// `LCtx.eraseCode`.
    pub fn erase_code(pu: Purity, code: &Code, lctx: LCtx) -> LCtx {
        super::erase_code(pu, code, lctx)
    }
    /// `LCtx.toLocalContext`.
    pub fn to_local_context(lctx: &LCtx, pu: Purity) -> LocalContext {
        super::to_local_context(lctx, pu)
    }
}
