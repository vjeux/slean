//! Port of `Lean.Compiler.LCNF.EmitUtil` (`src/Lean/Compiler/LCNF/EmitUtil.lean`): the
//! declarations a module's C code needs, local and external.

use crate::compiler_ir::compiler::init_attr::{
    get_builtin_init_fn_name_for_q, get_init_fn_name_for_q,
};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Code, CodeView, Decl, DeclValueView, LetValueView, Signature,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{OptionApi, Prod, ProdApi};
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

/// `Lean.Compiler.LCNF.CollectUsedDeclsState` (Rust side).
struct State {
    visited: TreeSet<Name>,
    local_decls: Vec<Decl>,
    ext_sigs: Vec<Signature>,
}

/// `collectUsedDecls.go`: each name once, depth first: a local declaration, the names its code
/// uses, then its initializer; or an external signature.
fn go(m: &mut CoreM<'_>, s: &mut State, names: &[Name]) -> Result<(), Exception> {
    for name in names {
        if s.visited.contains(quick_cmp, name) {
            continue;
        }
        let v = std::mem::replace(&mut s.visited, TreeSet::empty());
        s.visited = v.insert(quick_cmp, name.clone());
        if let Some(decl) = crate::compiler::lcnf::phase_ext::get_local_impure_decl(m, name)?
            .get()
            .cloned()
        {
            s.local_decls.push(decl.clone());
            if let DeclValueView::Code { code } = decl.view().value.view() {
                visit_code_tree(m, s, code)?;
            }
            let env = m.env();
            let dn = decl.view().to_signature.view().name.clone();
            let init = match get_builtin_init_fn_name_for_q(env.clone(), dn.clone()).get() {
                Some(i) => Some(i.clone()),
                None => get_init_fn_name_for_q(env, dn).get().cloned(),
            };
            if let Some(initializer) = init {
                go(m, s, &[initializer])?;
            }
        } else if let Some(sig) =
            crate::compiler::lcnf::phase_ext::get_impure_signature(m, name.clone())?
                .get()
                .cloned()
        {
            s.ext_sigs.push(sig);
        } else {
            crate::compiler_ir::panic_at(
                Obj::boxed(0),
                "_private.Lean.Compiler.LCNF.EmitUtil.0.Lean.Compiler.LCNF.collectUsedDecls.go",
                "Lean.Compiler.LCNF.EmitUtil",
                42,
                8,
                &format!(
                    "collectUsedDecls: could not find declaration or signature for '{}'",
                    crate::compiler_ir::compiler::old::name_to_string(name)
                ),
            );
        }
    }
    Ok(())
}

/// `decl.value.forCodeM (·.forM visitCode)`: `Code.forM`'s pre-order walk (a function's body
/// before its continuation, alternatives in order), `visitCode` at each node.
fn visit_code_tree(m: &mut CoreM<'_>, s: &mut State, code: &Code) -> Result<(), Exception> {
    let mut code = code;
    loop {
        visit_code(m, s, code)?;
        match code.view() {
            CodeView::Let { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Del { k, .. } => code = k,
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                visit_code_tree(m, s, decl.view().value)?;
                code = k;
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    visit_code_tree(m, s, alt_code(alt))?;
                }
                return Ok(());
            }
            _ => return Ok(()),
        }
    }
}

/// `Alt.getCode`.
pub(crate) fn alt_code(alt: &lean_types::lean::compiler::lcnf::basic::Alt) -> &Code {
    use lean_types::lean::compiler::lcnf::basic::AltView;
    match alt.view() {
        AltView::Alt { code, .. } | AltView::CtorAlt { code, .. } | AltView::Default { code } => {
            code
        }
        AltView::_Phantom(..) => unreachable!(),
    }
}

/// `collectUsedDecls.visitCode`.
fn visit_code(m: &mut CoreM<'_>, s: &mut State, code: &Code) -> Result<(), Exception> {
    if let CodeView::Let { decl, .. } = code.view() {
        match decl.value().view() {
            LetValueView::Const { decl_name, .. } => go(m, s, &[decl_name.clone()])?,
            LetValueView::Fap { r#fn, .. } | LetValueView::Pap { r#fn, .. } => {
                go(m, s, &[r#fn.clone()])?
            }
            _ => {}
        }
    }
    Ok(())
}

/// `Lean.Compiler.LCNF.collectUsedDecls`: the declarations `decls` use transitively, the
/// current module's and the other modules' signatures.
pub fn collect_used_decls_rs(
    m: &mut CoreM<'_>,
    decls: &[Name],
) -> Result<(Vec<Decl>, Vec<Signature>), Exception> {
    let mut s = State {
        visited: TreeSet::empty(),
        local_decls: Vec::new(),
        ext_sigs: Vec::new(),
    };
    go(m, &mut s, decls)?;
    Ok((s.local_decls, s.ext_sigs))
}

/// `Lean.Compiler.LCNF.collectUsedDecls`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.collectUsedDecls", boxed)]
pub fn collect_used_decls(
    m: &mut CoreM<'_>,
    decls: &LArray<Name>,
) -> Result<Prod<LArray<Decl>, LArray<Signature>>, Exception> {
    let names: Vec<Name> = decls.iter().cloned().collect();
    let (l, e) = collect_used_decls_rs(m, &names)?;
    Ok(Prod::new(LArray::from_vec(l), LArray::from_vec(e)))
}

/// `Lean.Compiler.LCNF.usesModuleFrom`: an import (not only at compile time) under
/// `modulePrefix`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.usesModuleFrom", boxed)]
pub fn uses_module_from(env: &LeanEnvironment, module_prefix: &Name) -> bool {
    crate::env::environment::header(env)
        .modules()
        .iter()
        .any(|m| {
            m.ir_phases() != IRPhases::Comptime
                && crate::data::data::name::is_prefix_of(module_prefix, m.to_import().module())
        })
}
