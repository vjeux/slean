//! Port of `Lean.Compiler.IR.EmitUtil` (`src/Lean/Compiler/IR/EmitUtil.lean`): helpers of the IR
//! backends.

use crate::compiler_ir::compiler::init_attr::get_init_fn_name_for_q;
use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, decl_name_ref, fn_body_body_ref, fn_body_is_terminal, var_id_beq,
};
use lean_containers::TreeSetExt;
use lean_containers::hash_map::HashMapExt;
use lean_containers::name::quick_cmp;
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

#[cfg(test)]
mod tests {
    use super::mk_var_jp_maps;
    use lean_containers::hash_map::HashMapExt;
    use lean_obj::{LArray, Nat};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::ir::basic::{
        Alt, AltApi, Arg, ArgApi, CtorInfo, CtorInfoApi, Decl, DeclApi, DeclInfo, DeclInfoApi,
        Expr, ExprApi, FnBody, FnBodyApi, IRType, IRTypeApi, IRTypeView, JoinPointId,
        JoinPointIdApi, Param, ParamApi, VarId, VarIdApi,
    };
    use lean_types::{Option as LOption, OptionApi, ProdApi};

    /// `Name.anonymous` (`lean_box(0)`), built without Init's compiled `Name.anonymous`, which a unit
    /// test binary doesn't link.
    fn anon() -> Name {
        Name::from_obj(lean_obj::Obj::boxed(0))
    }

    fn v(i: u64) -> VarId {
        VarId::mk(Nat::from_u64(i))
    }

    fn call() -> Expr {
        Expr::fap(anon(), LArray::from_vec(vec![]))
    }

    /// spec 019 FR2: `mkVarJPMaps` records the type of every parameter and `let` variable and the
    /// parameters of every join point, inside join point bodies and case alternatives too.
    #[test]
    fn var_jp_maps_collect_every_binding() {
        let j = JoinPointId::mk(Nat::from_u64(1));
        let jp_params = LArray::from_vec(vec![Param::mk(v(2), false, IRType::uint32())]);
        let jp_body = FnBody::vdecl(v(3), IRType::object(), call(), FnBody::ret(Arg::var(v(3))));
        let n = || Nat::from_u64(0);
        let alt = Alt::ctor(
            CtorInfo::mk(anon(), n(), n(), n(), n()),
            FnBody::vdecl(
                v(4),
                IRType::uint64(),
                call(),
                FnBody::jmp(j.clone(), LArray::from_vec(vec![Arg::var(v(4))])),
            ),
        );
        let alts = LArray::from_vec(vec![alt, Alt::default(FnBody::ret(Arg::var(v(1))))]);
        let case = FnBody::case(anon(), v(1), IRType::uint8(), alts);
        let body = FnBody::vdecl(
            v(1),
            IRType::uint8(),
            call(),
            FnBody::jdecl(j.clone(), jp_params, jp_body, case),
        );
        let info = DeclInfo::mk(LOption::none(), Nat::from_u64(1), Nat::from_u64(4));
        let params = LArray::from_vec(vec![Param::mk(v(0), false, IRType::object())]);
        let d = Decl::fdecl(anon(), params, IRType::object(), body, info);
        let maps = mk_var_jp_maps(d);
        let (vs, js) = (maps.fst(), maps.snd());
        assert_eq!(vs.size(), 5);
        let ty = |i| vs.get(&v(i)).map(|t| t.view());
        assert!(matches!(ty(0), Some(IRTypeView::Object)));
        assert!(matches!(ty(1), Some(IRTypeView::Uint8)));
        assert!(matches!(ty(2), Some(IRTypeView::Uint32)));
        assert!(matches!(ty(3), Some(IRTypeView::Object)));
        assert!(matches!(ty(4), Some(IRTypeView::Uint64)));
        assert_eq!(js.size(), 1);
        let xs = js.get(&j).expect("the join point's parameters");
        assert_eq!(xs.len(), 1);
        assert_eq!(xs.get(0).map(|p| p.x().idx()), Some(&Nat::from_u64(2)));
    }
}
