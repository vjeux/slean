//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/InstantiateMVarsS.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): metavariable instantiation with a maximally shared result.

use crate::monad::{SymM, SymResult};
use crate::sym_call;
use lean_abi::lean::meta::basic::State as MetaState;
use lean_abi::lean::metavar_context::MetavarContext;
use lean_abi::{Handle, lean_object};
use slean_rt::lean::*;

type O = *mut lean_object;

const MODULE: &str = "Lean.Meta.Sym.InstantiateMVarsS";

unsafe extern "C" {
    fn l_Lean_instantiateMVarsCore(mctx: O, e: O) -> O;
    fn l_Lean_Meta_Sym_shareCommon(e: O, a: O, b: O, c: O, d: O, e2: O, f: O) -> O;
}

fn has_mvar(e: O) -> bool {
    let e = unsafe { &*(&e as *const O as *const slean_leanobj::obj::Expr) };
    e.has_mvar()
}

/// `instantiateMVars e` in `MetaM` (`e` owned): the metavariable context updated in place.
fn instantiate_mvars(s: &SymM, e: O) -> O {
    if !has_mvar(e) {
        return e;
    }
    unsafe {
        let st = s.meta.st.as_raw();
        let ms = MetaState::from_raw(lean_st_ref_get(st));
        let mctx = ms.mctx().clone();
        drop(ms);
        let pair = l_Lean_instantiateMVarsCore(mctx.into_raw(), e);
        let r = lean_ctor_get(pair, 0);
        let mctx = lean_ctor_get(pair, 1);
        lean_inc(r);
        lean_inc(mctx);
        lean_dec(pair);
        let ms = MetaState::from_raw(lean_st_ref_take(st));
        let ms = ms.with_mctx(MetavarContext::from_raw(mctx));
        lean_dec(lean_st_ref_put(st, ms.into_raw()));
        r
    }
}

/// `instantiateMVarsS e` (`e` owned).
pub fn instantiate_mvars_s(s: &SymM, e: O) -> SymResult<O> {
    if !has_mvar(e) {
        return Ok(e);
    }
    let r = instantiate_mvars(s, e);
    sym_call!(s, l_Lean_Meta_Sym_shareCommon(r)).map(lean_abi::Obj::into_raw)
}

/// The head of `e`'s application spine (`Expr.getAppFn`).
fn get_app_fn(mut e: O) -> O {
    while unsafe { lean_obj_tag(e) } == 5 {
        e = unsafe { lean_ctor_get(e, 0) };
    }
    e
}

/// `instantiateMVarsIfMVarAppS e` (`e` owned).
pub fn instantiate_mvars_if_mvar_app_s(s: &SymM, e: O) -> SymResult<O> {
    // `Expr.mvar` is constructor 2.
    if unsafe { lean_obj_tag(get_app_fn(e)) } == 2 {
        instantiate_mvars_s(s, e)
    } else {
        Ok(e)
    }
}

crate::sym_entry!(MODULE, "Lean.Meta.Sym.instantiateMVarsS",
    fn l_Lean_Meta_Sym_instantiateMVarsS(e), boxed l_Lean_Meta_Sym_instantiateMVarsS___boxed, s,
    owned [e], borrowed [], instantiate_mvars_s(&s, e));
crate::sym_entry!(MODULE, "Lean.Meta.Sym.instantiateMVarsIfMVarAppS",
    fn l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS(e), boxed l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS___boxed, s,
    owned [e], borrowed [], instantiate_mvars_if_mvar_app_s(&s, e));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS, meta_initialize_Lean_Meta_Sym_InstantiateMVarsS, initialize_Lean_Meta_Sym_InstantiateMVarsS;
    imports: [
        Lean_Meta_Sym_SymM: runtime_initialize_Lean_Meta_Sym_SymM, initialize_Lean_Meta_Sym_SymM,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_instantiateMVarsS as *const (),
        l_Lean_Meta_Sym_instantiateMVarsS___boxed as *const (),
        l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS as *const (),
        l_Lean_Meta_Sym_instantiateMVarsIfMVarAppS___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS as *const (),
        meta_initialize_Lean_Meta_Sym_InstantiateMVarsS as *const (),
        initialize_Lean_Meta_Sym_InstantiateMVarsS as *const (),
    ]
}
