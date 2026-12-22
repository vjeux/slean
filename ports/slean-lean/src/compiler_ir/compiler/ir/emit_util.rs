//! Port of `Lean.Compiler.IR.EmitUtil` (`src/Lean/Compiler/IR/EmitUtil.lean`): helpers of the IR
//! backends.

use crate::compiler_ir::compiler::init_attr::get_init_fn_name_for_q;
use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, decl_name_ref, fn_body_body_ref, fn_body_is_terminal, var_id_beq,
};
use lean_obj::LArray;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::ir::basic::{
    ArgView, Decl, DeclView, ExprView, FnBody, FnBodyView, IRType, JoinPointId, Param, VarId,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::name::quick_cmp;

/// `Lean.IR.isTailCallTo`: whether `b` is `let x := g ys; ret x`.
#[lean_obj::lean_export("Lean.IR.isTailCallTo", boxed)]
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
#[lean_obj::lean_export("Lean.IR.usesModuleFrom", boxed)]
pub fn uses_module_from(env: &LeanEnvironment, module_prefix: &Name) -> bool {
    crate::env::environment::header(env)
        .modules()
        .iter()
        .any(|m| {
            m.ir_phases() != IRPhases::Comptime
                && crate::data::data::name::is_prefix_of(module_prefix, m.to_import().module())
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
#[lean_obj::lean_export("Lean.IR.collectUsedDecls", boxed)]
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

/// `Lean.IR.VarTypeMap`: each variable's and parameter's type.
type VarTypeMap = HashMap<VarId, IRType>;
/// `Lean.IR.JPParamsMap`: each join point's parameters.
type JPParamsMap = HashMap<JoinPointId, LArray<Param>>;

/// `Lean.IR.CollectMaps.collectParams ps`: each parameter's type, in order.
fn collect_maps_params(ps: &LArray<Param>, vs: VarTypeMap) -> VarTypeMap {
    ps.iter()
        .fold(vs, |vs, p| vs.insert(p.x().clone(), p.ty().clone()))
}

/// `Lean.IR.CollectMaps.collectFnBody b`. Lean composes each binding's collector after its
/// continuation's (`collectVar x t ∘ collectFnBody b`): the continuation is collected first. The
/// spine is walked once and its bindings applied innermost first, so the maps are built by the
/// same inserts in the same order (and a long body needs no deep recursion).
fn collect_maps_fn_body(
    b: &FnBody,
    mut vs: VarTypeMap,
    mut js: JPParamsMap,
) -> (VarTypeMap, JPParamsMap) {
    enum Pending<'a> {
        Var(&'a VarId, &'a IRType),
        Jp(&'a JoinPointId, &'a LArray<Param>, &'a FnBody),
    }
    let mut pending = Vec::new();
    let mut cur = b;
    loop {
        match cur.view() {
            FnBodyView::Vdecl { x, ty, b: k, .. } => {
                pending.push(Pending::Var(x, ty));
                cur = k;
            }
            FnBodyView::Jdecl { j, xs, v, b: k } => {
                pending.push(Pending::Jp(j, xs, v));
                cur = k;
            }
            FnBodyView::Case { cs, .. } => {
                for alt in cs.iter() {
                    (vs, js) = collect_maps_fn_body(alt_body_ref(alt), vs, js);
                }
                break;
            }
            _ if fn_body_is_terminal(cur) => break,
            _ => cur = fn_body_body_ref(cur),
        }
    }
    while let Some(p) = pending.pop() {
        match p {
            Pending::Var(x, t) => vs = vs.insert(x.clone(), t.clone()),
            // `collectJP j xs ∘ collectParams xs ∘ collectFnBody v`.
            Pending::Jp(j, xs, v) => {
                (vs, js) = collect_maps_fn_body(v, vs, js);
                vs = collect_maps_params(xs, vs);
                js = js.insert(j.clone(), xs.clone());
            }
        }
    }
    (vs, js)
}

/// `Lean.IR.mkVarJPMaps d`: the type of each variable and parameter of `d`, and the parameters of
/// each join point (`CollectMaps.collectDecl d ({}, {})`: the body first, then the parameters).
#[lean_obj::lean_export("Lean.IR.mkVarJPMaps")]
pub fn mk_var_jp_maps(d: Decl) -> Prod<VarTypeMap, JPParamsMap> {
    let (mut vs, mut js) = (VarTypeMap::empty(), JPParamsMap::empty());
    if let DeclView::Fdecl { xs, body, .. } = d.view() {
        (vs, js) = collect_maps_fn_body(body, vs, js);
        vs = collect_maps_params(xs, vs);
    }
    Prod::new(vs, js)
}
