//! Port of `Lean.Compiler.LCNF.Renaming` (`src/Lean/Compiler/LCNF/Renaming.lean`): binder names
//! from a `Renaming` (`FVarIdMap Name`, a `Std.TreeMap` ordered by `Name.quickCmp` on the
//! variables' names) applied to code, the local context updated alongside.

use crate::compiler::lcnf::basic::{
    alt_update_alt, alt_update_code, code_update_alts, code_update_cont, code_update_fun,
    code_update_let, map_mono_m,
};

use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    AltView, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl, LetDecl, Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::TreeMapExt;

type Res<T> = Result<T, Exception>;

/// `Renaming`.
pub(crate) type Renaming = TreeMap<FVarId, Name>;

fn get(r: &Renaming, f: &FVarId) -> Option<Name> {
    r.get(
        |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
        f,
    )
    .cloned()
}

/// `Param.applyRenaming`.
fn param_apply(m: &mut CompilerM<'_>, pu: Purity, p: &Param, r: &Renaming) -> Res<Param> {
    let Some(binder_name) = get(r, p.fvar_id()) else {
        return Ok(p.clone());
    };
    let p = p.clone().with_binder_name(binder_name);
    let p2 = p.clone();
    crate::compiler::lcnf::lctx_store::add_param(m, pu, p2);
    Ok(p)
}

/// `LetDecl.applyRenaming`.
fn let_decl_apply(m: &mut CompilerM<'_>, pu: Purity, d: &LetDecl, r: &Renaming) -> Res<LetDecl> {
    let Some(binder_name) = get(r, d.fvar_id()) else {
        return Ok(d.clone());
    };
    let d = d.clone().with_binder_name(binder_name);
    let d2 = d.clone();
    crate::compiler::lcnf::lctx_store::add_let_decl(m, pu, d2);
    Ok(d)
}

/// `FunDecl.applyRenaming`.
fn fun_decl_apply(m: &mut CompilerM<'_>, pu: Purity, d: &FunDecl, r: &Renaming) -> Res<FunDecl> {
    let d = match get(r, d.fvar_id()) {
        Some(binder_name) => {
            // `decl.updateBinderName`.
            let d = d.clone().with_binder_name(binder_name);
            let d2 = d.clone();
            crate::compiler::lcnf::lctx_store::add_fun_decl(m, pu, d2);
            d
        }
        None => d.clone(),
    };
    let value = code_apply(m, pu, d.value(), r)?;
    let (ty, params) = (d.r#type().clone(), d.params().clone());
    crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
        m,
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu as u8),
        d,
        ty,
        params,
        value,
    )
}

/// `Code.applyRenaming`: a declaration is renamed before its continuation.
pub(crate) fn code_apply(
    m: &mut CompilerM<'_>,
    pu: Purity,
    code: &Code,
    r: &Renaming,
) -> Res<Code> {
    enum Pending {
        Let(Code, LetDecl),
        Fun(Code, FunDecl),
        Cont(Code),
    }
    let mut pending = Vec::new();
    let mut c = code.clone();
    let mut k = loop {
        let next = match c.view() {
            CodeView::Let { decl, k } => {
                pending.push(Pending::Let(c.clone(), let_decl_apply(m, pu, decl, r)?));
                k.clone()
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                pending.push(Pending::Fun(c.clone(), fun_decl_apply(m, pu, decl, r)?));
                k.clone()
            }
            CodeView::Cases { cases } => {
                let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                    AltView::Default { code } | AltView::CtorAlt { code, .. } => {
                        Ok(alt_update_code(alt, code_apply(m, pu, code, r)?))
                    }
                    AltView::Alt { params, code, .. } => {
                        let params = map_mono_m(params, |p| param_apply(m, pu, p, r))?;
                        let code = code_apply(m, pu, code, r)?;
                        Ok(alt_update_alt(alt, params, code))
                    }
                })?;
                break code_update_alts(&c, alts);
            }
            CodeView::Jmp { .. } | CodeView::Unreach { .. } | CodeView::Return { .. } => {
                break c.clone();
            }
            CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::Del { k, .. }
            | CodeView::SetTag { k, .. } => {
                pending.push(Pending::Cont(c.clone()));
                k.clone()
            }
        };
        c = next;
    };
    while let Some(p) = pending.pop() {
        k = match p {
            Pending::Let(node, decl) => code_update_let(&node, decl, k),
            Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            Pending::Cont(node) => code_update_cont(&node, k),
        };
    }
    Ok(k)
}

/// `Lean.Compiler.LCNF.Decl.applyRenaming`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.applyRenaming", boxed, repr(x0 = u8))]
pub fn decl_apply_renaming(m: &mut CompilerM<'_>, pu: Purity, decl: Decl, r: Obj) -> Res<Decl> {
    let r = <Renaming as lean_obj::Value>::cast_ref(&r);
    if r.is_empty() {
        return Ok(decl);
    }
    let params = map_mono_m(decl.to_signature().params(), |p| param_apply(m, pu, p, r))?;
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(code_apply(m, pu, code, r)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    let sig = decl.to_signature().clone().with_params(params);
    Ok(decl.with_to_signature(sig).with_value(value))
}

/// `Lean.Compiler.LCNF.Code.applyRenaming`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.applyRenaming", boxed, repr(x0 = u8))]
pub fn code_apply_renaming(m: &mut CompilerM<'_>, pu: Purity, code: Code, r: &Obj) -> Res<Code> {
    code_apply(m, pu, &code, <Renaming as lean_obj::Value>::cast_ref(r))
}

/// `Lean.Compiler.LCNF.Param.applyRenaming`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Param.applyRenaming", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn param_apply_renaming(m: &mut CompilerM<'_>, pu: Purity, p: Param, r: &Obj) -> Res<Param> {
    param_apply(m, pu, &p, <Renaming as lean_obj::Value>::cast_ref(r))
}

/// `Lean.Compiler.LCNF.LetDecl.applyRenaming`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.LetDecl.applyRenaming", boxed, red_arg(x0, x1, x2 borrowed, x4 borrowed, void), red_arg_boxed, repr(x0 = u8))]
pub fn let_decl_apply_renaming(
    m: &mut CompilerM<'_>,
    pu: Purity,
    d: LetDecl,
    r: &Obj,
) -> Res<LetDecl> {
    let_decl_apply(m, pu, &d, <Renaming as lean_obj::Value>::cast_ref(r))
}

/// `Lean.Compiler.LCNF.FunDecl.applyRenaming`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.applyRenaming", boxed, repr(x0 = u8))]
pub fn fun_decl_apply_renaming(
    m: &mut CompilerM<'_>,
    pu: Purity,
    d: FunDecl,
    r: &Obj,
) -> Res<FunDecl> {
    fun_decl_apply(m, pu, &d, <Renaming as lean_obj::Value>::cast_ref(r))
}
