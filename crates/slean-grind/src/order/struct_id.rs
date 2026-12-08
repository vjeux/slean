//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Order/StructId.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0).

use crate::monad::GrindM;
use crate::sym_call;
use lean_abi::init::grind::config::Config;
use slean_leanobj::compiled::{self as obj, Got, M, O};
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Tactic.Grind.Order.StructId";

unsafe extern "C" {
    fn l_Lean_Meta_Grind_getConfig___redArg(gctx: O) -> O;
    fn l_Lean_Meta_Sym_Arith_classifyOrder_x3f(ty: O, a: O, b: O, c: O, d: O, e: O, f: O) -> O;
}

/// `Grind.Config.order`.
fn config_order(cfg: &ObjRef) -> bool {
    let cfg = unsafe { &*(cfg as *const ObjRef as *const Config) };
    cfg.order()
}

/// `getStructId? type`: the order structure id of `type` when the `order` option is on
/// (`Sym.Arith.classifyOrder?` classifies and caches).
fn get_struct_id(g: &GrindM, ty: ObjRef) -> M<Got> {
    let cfg =
        obj::io_value(unsafe { ObjRef::from_owned(l_Lean_Meta_Grind_getConfig___redArg(g.ctx)) })?;
    if !config_order(&cfg) {
        return obj::ret(obj::boxed(0));
    }
    sym_call!(
        g.sym,
        l_Lean_Meta_Sym_Arith_classifyOrder_x3f(ty.into_raw())
    )
}

crate::goal_entry!(MODULE, "Lean.Meta.Grind.Order.getStructId?",
    fn l_Lean_Meta_Grind_Order_getStructId_x3f(ty), boxed l_Lean_Meta_Grind_Order_getStructId_x3f___boxed, g,
    owned [ty], borrowed [], get_struct_id(&g.grind, ObjRef::from_owned(ty)));

/// `getStructId?._redArg`: the function without the goal, the methods and the grind state.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_Order_getStructId_x3f___redArg(
    ty: O,
    gctx: O,
    sctx: O,
    sst: O,
    ctx: O,
    st: O,
    cctx: O,
    cst: O,
) -> O {
    static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    type F = unsafe extern "C" fn(O, O, O, O, O, O, O, O) -> O;
    let lean = move || unsafe {
        slean_leanobj::port::original_cached::<F>(
            &ORIGINAL,
            "l_Lean_Meta_Grind_Order_getStructId_x3f___redArg",
        )(ty, gctx, sctx, sst, ctx, st, cctx, cst)
    };
    if !slean_leanobj::port::enabled(MODULE) {
        return lean();
    }
    let g = GrindM {
        methods: std::ptr::null_mut(),
        ctx: gctx,
        st: std::ptr::null_mut(),
        sym: crate::monad::SymM {
            ctx: sctx,
            st: sst,
            meta: slean_leanobj::meta_m::Meta { ctx, st, cctx, cst },
        },
    };
    let rust =
        move || slean_leanobj::meta_m::result(get_struct_id(&g, unsafe { ObjRef::from_owned(ty) }));
    unsafe {
        crate::monad::check(
            MODULE,
            "Lean.Meta.Grind.Order.getStructId?._redArg",
            &[st, cst],
            &[sst],
            &[ty],
            rust,
            lean,
        )
    }
}

#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_Order_getStructId_x3f___redArg___boxed(
    ty: O,
    gctx: O,
    sctx: O,
    sst: O,
    ctx: O,
    st: O,
    cctx: O,
    cst: O,
    _world: O,
) -> O {
    unsafe {
        let r = l_Lean_Meta_Grind_Order_getStructId_x3f___redArg(
            ty, gctx, sctx, sst, ctx, st, cctx, cst,
        );
        for o in [gctx, sctx, sst, ctx, st, cctx, cst] {
            lean_dec(o);
        }
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_Order_StructId, meta_initialize_Lean_Meta_Tactic_Grind_Order_StructId, initialize_Lean_Meta_Tactic_Grind_Order_StructId;
    imports: [
        Lean_Meta_Tactic_Grind_Order_Types: runtime_initialize_Lean_Meta_Tactic_Grind_Order_Types, initialize_Lean_Meta_Tactic_Grind_Order_Types,
        Lean_Meta_Sym_Arith_Classify: runtime_initialize_Lean_Meta_Sym_Arith_Classify, initialize_Lean_Meta_Sym_Arith_Classify,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_Order_getStructId_x3f as *const (),
        l_Lean_Meta_Grind_Order_getStructId_x3f___boxed as *const (),
        l_Lean_Meta_Grind_Order_getStructId_x3f___redArg as *const (),
        l_Lean_Meta_Grind_Order_getStructId_x3f___redArg___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_Order_StructId as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_Order_StructId as *const (),
        initialize_Lean_Meta_Tactic_Grind_Order_StructId as *const (),
    ]
}
