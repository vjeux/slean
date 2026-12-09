//! Port of `Lean.Compiler.LCNF.FVarUtil` (`src/Lean/Compiler/LCNF/FVarUtil.lean`): the free
//! variable traversals (`TraverseFVar.forFVarM`), as visitors with a Rust closure. Compiled
//! callers specialize Lean's generic versions, so these are the ports' own helpers.

use lean_obj::LArray;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, FunDecl, LetDecl, LetValue,
    LetValueView, Param,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;

/// `Expr.forFVarM`: the last call of each case is a tail call. `mvar`, `letE` and `proj` do not
/// occur in LCNF types (`unreachable!`, whose default visits nothing).
pub(crate) fn expr_for_fvar<E>(
    mut e: &Expr,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    loop {
        if !e.has_fvar() {
            return Ok(());
        }
        match e.view() {
            ExprView::App { r#fn, arg } => {
                expr_for_fvar(r#fn, f)?;
                e = arg;
            }
            ExprView::Fvar { fvar_id } => return f(fvar_id),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                expr_for_fvar(binder_type, f)?;
                e = body;
            }
            _ => return Ok(()),
        }
    }
}

/// `Arg.forFVarM`.
pub(crate) fn arg_for_fvar<E>(
    arg: &Arg,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match arg.view() {
        ArgView::Erased => Ok(()),
        ArgView::Type { expr } => expr_for_fvar(expr, f),
        ArgView::Fvar { fvar_id } => f(fvar_id),
    }
}

fn args_for_fvar<E>(
    args: &LArray<Arg>,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    for a in args.iter() {
        arg_for_fvar(a, f)?;
    }
    Ok(())
}

/// `LetValue.forFVarM`.
pub(crate) fn let_value_for_fvar<E>(
    e: &LetValue,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match e.view() {
        LetValueView::Lit { .. } | LetValueView::Erased => Ok(()),
        LetValueView::Proj {
            r#struct: fvar_id, ..
        }
        | LetValueView::Oproj { var: fvar_id, .. }
        | LetValueView::Sproj { var: fvar_id, .. }
        | LetValueView::Uproj { var: fvar_id, .. }
        | LetValueView::Reset { var: fvar_id, .. }
        | LetValueView::Box { fvar_id, .. }
        | LetValueView::Unbox { fvar_id }
        | LetValueView::IsShared { fvar_id } => f(fvar_id),
        LetValueView::Const { args, .. }
        | LetValueView::Pap { args, .. }
        | LetValueView::Fap { args, .. }
        | LetValueView::Ctor { args, .. } => args_for_fvar(args, f),
        LetValueView::Fvar { fvar_id, args }
        | LetValueView::Reuse {
            var: fvar_id, args, ..
        } => {
            f(fvar_id)?;
            args_for_fvar(args, f)
        }
    }
}

/// `LetDecl.forFVarM`.
pub(crate) fn let_decl_for_fvar<E>(
    decl: &LetDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    expr_for_fvar(decl.r#type(), f)?;
    let_value_for_fvar(decl.value(), f)
}

/// `Param.forFVarM`.
pub(crate) fn param_for_fvar<E>(
    p: &Param,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    expr_for_fvar(p.r#type(), f)
}

fn params_for_fvar<E>(
    ps: &LArray<Param>,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    for p in ps.iter() {
        param_for_fvar(p, f)?;
    }
    Ok(())
}

/// `FunDecl.forFVarM`.
pub(crate) fn fun_decl_for_fvar<E>(
    decl: &FunDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    params_for_fvar(decl.params(), f)?;
    expr_for_fvar(decl.r#type(), f)?;
    code_for_fvar(decl.value(), f)
}

/// `Code.forFVarM`: the continuation is the last call of each case, a loop here.
pub(crate) fn code_for_fvar<E>(
    mut c: &Code,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                let_decl_for_fvar(decl, f)?;
                c = k;
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                fun_decl_for_fvar(decl, f)?;
                c = k;
            }
            CodeView::Cases { cases } => {
                expr_for_fvar(cases.result_type(), f)?;
                f(cases.discr())?;
                for alt in cases.alts().iter() {
                    alt_for_fvar(alt, f)?;
                }
                return Ok(());
            }
            CodeView::Jmp { fvar_id, args } => {
                f(fvar_id)?;
                return args_for_fvar(args, f);
            }
            CodeView::Return { fvar_id } => return f(fvar_id),
            CodeView::Unreach { r#type } => return expr_for_fvar(r#type, f),
            CodeView::Sset {
                fvar_id, y, ty, k, ..
            } => {
                f(fvar_id)?;
                f(y)?;
                expr_for_fvar(ty, f)?;
                c = k;
            }
            CodeView::Uset { fvar_id, y, k, .. } => {
                f(fvar_id)?;
                f(y)?;
                c = k;
            }
            CodeView::Oset { fvar_id, y, k, .. } => {
                f(fvar_id)?;
                arg_for_fvar(y, f)?;
                c = k;
            }
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k }
            | CodeView::SetTag { fvar_id, k, .. } => {
                f(fvar_id)?;
                c = k;
            }
        }
    }
}

/// `TraverseFVar (CodeDecl pu)`'s `forFVarM`.
pub(crate) fn code_decl_for_fvar<E>(
    decl: &CodeDecl,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match decl.view() {
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => fun_decl_for_fvar(decl, f),
        CodeDeclView::Let { decl } => let_decl_for_fvar(decl, f),
        CodeDeclView::Uset { fvar_id, y, .. } => {
            f(fvar_id)?;
            f(y)
        }
        CodeDeclView::Oset { fvar_id, y, .. } => {
            f(fvar_id)?;
            arg_for_fvar(y, f)
        }
        CodeDeclView::Sset { fvar_id, y, ty, .. } => {
            f(fvar_id)?;
            f(y)?;
            expr_for_fvar(ty, f)
        }
        CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => f(fvar_id),
    }
}

/// `TraverseFVar (Alt pu)`'s `forFVarM`.
pub(crate) fn alt_for_fvar<E>(
    alt: &Alt,
    f: &mut impl FnMut(&FVarId) -> Result<(), E>,
) -> Result<(), E> {
    match alt.view() {
        AltView::Alt { params, code, .. } => {
            params_for_fvar(params, f)?;
            code_for_fvar(code, f)
        }
        AltView::Default { code } | AltView::CtorAlt { code, .. } => code_for_fvar(code, f),
    }
}
