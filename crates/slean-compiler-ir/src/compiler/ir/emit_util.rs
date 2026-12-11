//! Port of `Lean.Compiler.IR.EmitUtil` (`src/Lean/Compiler/IR/EmitUtil.lean`): helpers of the IR
//! backends. `mkVarJPMaps` (its `Std.HashMap`s keyed by `VarId`) stays Lean's.

use crate::compiler::init_attr::get_init_fn_name_for_q;
use crate::compiler::ir::basic::{
    alt_body_ref, decl_name_ref, fn_body_body_ref, fn_body_is_terminal, var_id_beq,
};
use lean_containers::TreeSetExt;
use lean_containers::name::quick_cmp;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::ir::basic::{
    ArgView, Decl, DeclView, ExprView, FnBody, FnBodyView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};

/// `Lean.IR.isTailCallTo`: whether `b` is `let x := g ys; ret x`.
pub fn is_tail_call_to(g: &Name, b: &FnBody) -> bool {
    match b.view() {
        FnBodyView::Vdecl { x, e, b: k, .. } => match (e.view(), k.view()) {
            (ExprView::Fap { c, .. }, FnBodyView::Ret { x: r }) => match r.view() {
                ArgView::Var { id: y } => var_id_beq(x, y) && c == g,
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// `Lean.IR.usesModuleFrom`: an import (not only at compile time) under `modulePrefix`.
pub fn uses_module_from(env: &LeanEnvironment, module_prefix: &Name) -> bool {
    slean_env::environment::header(env)
        .modules()
        .iter()
        .any(|m| {
            m.ir_phases() != IRPhases::Comptime
                && lean_calls::lean::data::name::is_prefix_of(module_prefix, m.to_import().module())
        })
}

/// `Lean.IR.CollectUsedDecls.State`.
struct CollectState {
    set: TreeSet<Name>,
    order: Vec<Name>,
}

/// `Lean.IR.CollectUsedDecls.collect`.
fn collect(s: &mut CollectState, f: &Name) {
    if !s.set.contains(quick_cmp, f) {
        let set = std::mem::replace(&mut s.set, TreeSet::empty());
        s.set = set.insert(quick_cmp, f.clone());
        s.order.push(f.clone());
    }
}

/// `Lean.IR.CollectUsedDecls.collectFnBody`.
fn collect_fn_body(s: &mut CollectState, b: &FnBody) {
    let mut b = b;
    loop {
        match b.view() {
            FnBodyView::Vdecl { e, b: k, .. } => {
                if let ExprView::Fap { c, .. } | ExprView::Pap { c, .. } = e.view() {
                    collect(s, c);
                }
                b = k;
            }
            FnBodyView::Jdecl { v, b: k, .. } => {
                collect_fn_body(s, v);
                b = k;
            }
            FnBodyView::Case { cs, .. } => {
                for alt in cs.iter() {
                    collect_fn_body(s, alt_body_ref(alt));
                }
                return;
            }
            _ => {
                if fn_body_is_terminal(b) {
                    return;
                }
                b = fn_body_body_ref(b);
            }
        }
    }
}

/// `Lean.IR.CollectUsedDecls.collectInitDecl`.
fn collect_init_decl(env: &LeanEnvironment, s: &mut CollectState, f: &Name) {
    if let Some(init_fn) = get_init_fn_name_for_q(env.clone(), f.clone()).get() {
        collect(s, init_fn);
    }
}

/// `Lean.IR.CollectUsedDecls.collectDecl`.
fn collect_decl(env: &LeanEnvironment, s: &mut CollectState, d: &Decl) {
    match d.view() {
        DeclView::Fdecl { f, body, .. } => {
            collect_init_decl(env, s, f);
            collect_fn_body(s, body);
        }
        DeclView::Extern { f, .. } => collect_init_decl(env, s, f),
        DeclView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.collectUsedDecls`: the declarations `decls` use (initializers included) and
/// themselves, in first-use order.
pub fn collect_used_decls(env: &LeanEnvironment, decls: List<Decl>) -> LArray<Name> {
    let mut s = CollectState {
        set: TreeSet::empty(),
        order: Vec::new(),
    };
    for d in decls.iter() {
        collect_decl(env, &mut s, d);
        collect(&mut s, decl_name_ref(d));
    }
    LArray::from_vec(s.order)
}
