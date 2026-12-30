//! Port of `Lean.Compiler.LCNF.LCtx` (`src/Lean/Compiler/LCNF/LCtx.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: erasing declarations from the LCNF local context and its
//! conversion to a Lean `LocalContext`. (Additions are `compiler_m.rs`' `lctx_add_*`.)

use crate::compiler::lcnf::basic::alt_code;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Code, CodeView, FunDecl, LetDecl, Param, Purity,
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

/// `LCtx.toLocalContext lctx pu`, for whoever can see in which order its variables are.
#[lean_obj::lean_export("Lean.Compiler.LCNF.LCtx.toLocalContext", boxed, repr(x1 = u8))]
pub fn to_local_context_in_order(lctx: &LCtx, pu: Purity) -> LocalContext {
    let fields = lctx.obj().ctor().expect("an LCtx").fields();
    fields
        .iter()
        .for_each(slean_rt::containers::walked::looked_into);
    to_local_context(lctx, pu)
}

/// The same: params, then let declarations, then local functions, each map in its iteration order.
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
    use crate::core::rt::views::{Expr, FVarId, Name};
    let empty = crate::lean_globals::lean::local_context::EMPTY.get();
    // (an ordinary variable, with its value if it has one)
    let add = |ctx, id: &FVarId, name: &Name, ty: &Expr, value: Option<Expr>| {
        let (at, id, name, ty) = (Nat::small(0), id.clone(), name.clone(), ty.clone());
        let bi = lean_types::lean::expr::BinderInfo::Default;
        let kind = lean_types::lean::local_context::LocalDeclKind::Default;
        let it = match value {
            Some(v) => LocalDecl::ldecl(at, id, name, ty, v, true, kind),
            None => LocalDecl::cdecl(at, id, name, ty, bi, kind),
        };
        crate::data::vocab::local_context::add_decl(ctx, it)
    };
    // order: a message's context, or a term's: each variable is looked up in it by its name
    let ctx = params.fold_in_any_order(empty.clone(), |ctx, _, p| {
        add(ctx, p.fvar_id(), p.binder_name(), p.r#type(), None)
    });
    // order: the same
    let ctx = lets.fold_in_any_order(ctx, |ctx, _, d| {
        use crate::compiler::lcnf::basic_ports::entries::let_value_to_expr;
        let v = Some(let_value_to_expr(pu, d.value().clone()));
        add(ctx, d.fvar_id(), d.binder_name(), d.r#type(), v)
    });
    // order: the same
    funs.fold_in_any_order(ctx, |ctx, _, d| {
        add(ctx, d.fvar_id(), d.binder_name(), d.r#type(), None)
    })
}
