//! Port of `Lean.Compiler.LCNF.Simp.Used` (`src/Lean/Compiler/LCNF/Simp/Used.lean`) at Lean's
//! ABI: the used-variable set of Lean's `Simp.State` (the Rust driver keeps its own, `simp.rs`).

use crate::compiler::lcnf::basic::alt_code;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    Arg, ArgView, Code, CodeDecl, CodeDeclView, CodeView, FunDecl, LetDecl, LetValue, LetValueView,
};
use lean_types::lean::compiler::lcnf::simp::simp_m::StateApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{FVarId, FVarIdApi};
use lean_types::monad::LcnfSimpM;
use lean_types::prelude::*;
use slean_rt::containers::tree_set::TreeSetExt;

type Res<T> = Result<T, Exception>;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `markUsedFVar fvarId`.
pub fn mark_used_fvar(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) {
    s.state().update(|st| {
        let used = st.used().clone().insert(fvar_cmp, fvar_id.clone());
        st.with_used(used)
    })
}

/// `markUsedArg arg`.
pub fn mark_used_arg(s: &mut LcnfSimpM<'_>, arg: &Arg) {
    if let ArgView::Fvar { fvar_id } = arg.view() {
        mark_used_fvar(s, fvar_id);
    }
}

/// `markUsedLetValue e`.
pub fn mark_used_let_value(s: &mut LcnfSimpM<'_>, e: &LetValue) {
    match e.view() {
        LetValueView::Proj { r#struct, .. } => mark_used_fvar(s, r#struct),
        LetValueView::Const { args, .. } => {
            for a in args.iter() {
                mark_used_arg(s, a);
            }
        }
        LetValueView::Fvar { fvar_id, args } => {
            mark_used_fvar(s, fvar_id);
            for a in args.iter() {
                mark_used_arg(s, a);
            }
        }
        // `.lit`, `.erased`; the other values are impure.
        _ => {}
    }
}

/// `markUsedLetDecl letDecl`.
pub fn mark_used_let_decl(s: &mut LcnfSimpM<'_>, decl: &LetDecl) {
    mark_used_let_value(s, decl.value())
}

/// `markUsedCode code`.
pub fn mark_used_code(s: &mut LcnfSimpM<'_>, code: &Code) {
    let mut c = code.clone();
    loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                mark_used_let_decl(s, decl);
                k.clone()
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                mark_used_fun_decl(s, decl);
                k.clone()
            }
            CodeView::Return { fvar_id } => return mark_used_fvar(s, fvar_id),
            CodeView::Jmp { fvar_id, args } => {
                mark_used_fvar(s, fvar_id);
                for a in args.iter() {
                    mark_used_arg(s, a);
                }
                return;
            }
            CodeView::Cases { cases } => {
                mark_used_fvar(s, cases.discr());
                for alt in cases.alts().iter() {
                    mark_used_code(s, alt_code(alt));
                }
                return;
            }
            // `.unreach`; the other constructors are impure.
            _ => return,
        };
        c = next;
    }
}

/// `markUsedFunDecl funDecl`.
pub fn mark_used_fun_decl(s: &mut LcnfSimpM<'_>, decl: &FunDecl) {
    mark_used_code(s, decl.value())
}

/// `isUsed fvarId`.
pub fn is_used(s: &LcnfSimpM<'_>, fvar_id: &FVarId) -> bool {
    s.with_state(|st| st.used().contains(fvar_cmp, fvar_id))
}

/// `attachCodeDecls decls code`: the used declarations of `decls` put in front of `code`, the
/// unused ones erased.
pub fn attach_code_decls(s: &mut LcnfSimpM<'_>, decls: &LArray<CodeDecl>, code: Code) -> Res<Code> {
    attach_code_decls_go(s, decls, decls.len(), code)
}

/// `attachCodeDecls.go decls i code`.
pub fn attach_code_decls_go(
    s: &mut LcnfSimpM<'_>,
    decls: &LArray<CodeDecl>,
    i: usize,
    code: Code,
) -> Res<Code> {
    let mut code = code;
    let mut i = i;
    while i > 0 {
        // `decls[i-1]!` (its out-of-bounds panic cannot happen: `attachCodeDecls` starts at
        // `decls.size`).
        let Some(decl) = decls.iter().nth(i - 1).cloned() else {
            i -= 1;
            continue;
        };
        let fvar_id = crate::compiler::lcnf::basic_ports::entries::code_decl_fvar_id(
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            &decl,
        );
        if is_used(s, &fvar_id) {
            code = match decl.view() {
                CodeDeclView::Let { decl } => {
                    mark_used_let_decl(s, decl);
                    Code::r#let(decl.clone(), code)
                }
                CodeDeclView::Fun { decl } => {
                    mark_used_fun_decl(s, decl);
                    Code::fun(decl.clone(), code)
                }
                CodeDeclView::Jp { decl } => {
                    mark_used_fun_decl(s, decl);
                    Code::jp(decl.clone(), code)
                }
                _ => unreachable!("attachCodeDecls: an impure declaration"),
            };
        } else {
            crate::compiler::lcnf::compiler_m_ports::entries::erase_code_decl(
                s.inner_mut().inner_mut(),
                lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                &decl,
            )?;
        }
        i -= 1;
    }
    Ok(code)
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedFVar", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn mark_used_fvar(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::mark_used_fvar(s, &fvar_id);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedArg", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn mark_used_arg(s: &mut LcnfSimpM<'_>, arg: Arg) -> Res<()> {
        super::mark_used_arg(s, &arg);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedLetValue", boxed)]
    pub fn mark_used_let_value(s: &mut LcnfSimpM<'_>, e: LetValue) -> Res<()> {
        super::mark_used_let_value(s, &e);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedLetDecl", boxed)]
    pub fn mark_used_let_decl(s: &mut LcnfSimpM<'_>, decl: LetDecl) -> Res<()> {
        super::mark_used_let_decl(s, &decl);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedCode", boxed)]
    pub fn mark_used_code(s: &mut LcnfSimpM<'_>, code: Code) -> Res<()> {
        super::mark_used_code(s, &code);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markUsedFunDecl", boxed)]
    pub fn mark_used_fun_decl(s: &mut LcnfSimpM<'_>, decl: FunDecl) -> Res<()> {
        super::mark_used_fun_decl(s, &decl);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isUsed", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_used(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) -> Res<bool> {
        Ok(super::is_used(s, fvar_id))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.attachCodeDecls", boxed)]
    pub fn attach_code_decls(
        s: &mut LcnfSimpM<'_>,
        decls: &LArray<CodeDecl>,
        code: Code,
    ) -> Res<Code> {
        super::attach_code_decls(s, decls, code)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.Used.0.Lean.Compiler.LCNF.Simp.attachCodeDecls.go",
        boxed
    )]
    pub fn attach_code_decls_go(
        s: &mut LcnfSimpM<'_>,
        decls: &LArray<CodeDecl>,
        i: Nat,
        code: Code,
    ) -> Res<Code> {
        let i = i.to_u64().map_or(usize::MAX, |v| v as usize);
        super::attach_code_decls_go(s, decls, i, code)
    }
}
