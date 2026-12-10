//! Port of `Lean.Compiler.LCNF.DependsOn` (`src/Lean/Compiler/LCNF/DependsOn.lean`): whether code
//! uses a variable of a set. The answer is a `Bool`, so the set is a Rust set.

use crate::lcnf::basic::{FKey, alt_code};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, LetValue, LetValueView,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::prelude::*;
use rustc_hash::FxHashSet;

pub(crate) type FVarSet = FxHashSet<FKey>;

fn fvar_dep_on(s: &FVarSet, f: &FVarId) -> bool {
    s.contains(&FKey(f.clone()))
}

/// `typeDepOn`: `e.hasAnyFVar (s.contains ·)`.
fn type_dep_on(s: &FVarSet, e: &Expr) -> bool {
    if !e.has_fvar() {
        return false;
    }
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if !e.has_fvar() {
            continue;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if fvar_dep_on(s, fvar_id) {
                    return true;
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                stack.push(expr.clone())
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn arg_dep_on(s: &FVarSet, a: &Arg) -> bool {
    match a.view() {
        ArgView::Erased => false,
        ArgView::Fvar { fvar_id } => fvar_dep_on(s, fvar_id),
        ArgView::Type { expr } => type_dep_on(s, expr),
    }
}

fn let_value_dep_on(s: &FVarSet, e: &LetValue) -> bool {
    use LetValueView as V;
    match e.view() {
        V::Erased | V::Lit { .. } => false,
        V::Proj { r#struct: f, .. }
        | V::Oproj { var: f, .. }
        | V::Uproj { var: f, .. }
        | V::Sproj { var: f, .. }
        | V::Reset { var: f, .. }
        | V::Box { fvar_id: f, .. }
        | V::Unbox { fvar_id: f }
        | V::IsShared { fvar_id: f } => fvar_dep_on(s, f),
        V::Fvar { fvar_id: f, args } | V::Reuse { var: f, args, .. } => {
            fvar_dep_on(s, f) || args.iter().any(|a| arg_dep_on(s, a))
        }
        V::Const { args, .. }
        | V::Ctor { args, .. }
        | V::Fap { args, .. }
        | V::Pap { args, .. } => args.iter().any(|a| arg_dep_on(s, a)),
    }
}

/// `CodeDecl.dependsOn`.
pub(crate) fn code_decl_depends_on(s: &FVarSet, d: &CodeDecl) -> bool {
    match d.view() {
        CodeDeclView::Let { decl } => {
            type_dep_on(s, decl.r#type()) || let_value_dep_on(s, decl.value())
        }
        CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => {
            type_dep_on(s, decl.r#type()) || code_depends_on(s, decl.value())
        }
        CodeDeclView::Oset { fvar_id, y, .. } => fvar_dep_on(s, fvar_id) || arg_dep_on(s, y),
        CodeDeclView::Uset { fvar_id, y, .. } | CodeDeclView::Sset { fvar_id, y, .. } => {
            fvar_dep_on(s, fvar_id) || fvar_dep_on(s, y)
        }
        CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::Del { fvar_id }
        | CodeDeclView::SetTag { fvar_id, .. } => fvar_dep_on(s, fvar_id),
    }
}

/// `Code.dependsOn`.
pub(crate) fn code_depends_on(s: &FVarSet, mut c: &Code) -> bool {
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                if type_dep_on(s, decl.r#type()) || let_value_dep_on(s, decl.value()) {
                    return true;
                }
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                if type_dep_on(s, decl.r#type()) || code_depends_on(s, decl.value()) {
                    return true;
                }
                c = k;
            }
            CodeView::Cases { cases } => {
                return type_dep_on(s, cases.result_type())
                    || fvar_dep_on(s, cases.discr())
                    || cases
                        .alts()
                        .iter()
                        .any(|alt| code_depends_on(s, alt_code(alt)));
            }
            CodeView::Jmp { fvar_id, args } => {
                return fvar_dep_on(s, fvar_id) || args.iter().any(|a| arg_dep_on(s, a));
            }
            CodeView::Return { fvar_id } => return fvar_dep_on(s, fvar_id),
            CodeView::Unreach { .. } => return false,
            CodeView::Oset { fvar_id, y, k, .. } => {
                if fvar_dep_on(s, fvar_id) || arg_dep_on(s, y) {
                    return true;
                }
                c = k;
            }
            CodeView::Sset { fvar_id, y, k, .. } | CodeView::Uset { fvar_id, y, k, .. } => {
                if fvar_dep_on(s, fvar_id) || fvar_dep_on(s, y) {
                    return true;
                }
                c = k;
            }
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k, .. }
            | CodeView::SetTag { fvar_id, k, .. } => {
                if fvar_dep_on(s, fvar_id) {
                    return true;
                }
                c = k;
            }
        }
    }
}
