//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/InferType.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `inferType` and `getLevel` cached by address in `Sym.State`, the
//! inferred types maximally shared.

use crate::expr_ptr::EXPR_PTR;
use crate::monad::{SymM, SymResult, eio};
use crate::sym_call;
use lean_abi::lean::meta::sym::sym_m::SymState;
use lean_abi::monad::MetaM;
use lean_abi::{Handle, Obj, lean_object};
use slean_leanobj::containers::phash_map;
use slean_leanobj::obj::{ObjRef, mk_app, mk_const};
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;

type O = *mut lean_object;

const MODULE: &str = "Lean.Meta.Sym.InferType";

unsafe extern "C" {
    fn lean_infer_type(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_getLevel(ty: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_Sym_shareCommonInc(e: O, a: O, b: O, c: O, d: O, e2: O, f: O) -> O;
}

slean_leanobj::static_name!(EQ_REFL = "Eq.refl");

/// `withReader (fun c => { c with cacheInferType := false })`: the context, owned.
fn without_cache(m: &MetaM) -> lean_abi::lean::meta::basic::Context {
    m.ctx.clone().with_cache_infer_type(false)
}

/// `inferTypeWithoutCache e` (`e` owned).
pub fn infer_type_without_cache(m: &MetaM, e: O) -> SymResult<Obj> {
    let ctx = without_cache(m);
    let [_, st, cctx, cst] = m.abi_args();
    unsafe {
        // `lean_infer_type` takes every argument owned.
        for o in [st, cctx, cst] {
            lean_inc(o);
        }
        eio(lean_infer_type(e, ctx.into_raw(), st, cctx, cst))
    }
}

/// `getLevelWithoutCache type` (`type` owned).
pub fn get_level_without_cache(m: &MetaM, ty: O) -> SymResult<Obj> {
    let ctx = without_cache(m);
    let [_, st, cctx, cst] = m.abi_args();
    unsafe { eio(l_Lean_Meta_getLevel(ty, ctx.as_raw(), st, cctx, cst)) }
}

static EMPTY_ENTRIES: ObjOnce = ObjOnce::new();

/// The value of `e` in a `PHashMap ExprPtr _` cache of `Sym.State`, owned.
fn cache_find(s: &SymM, cache: impl Fn(&SymState) -> &Obj, e: O) -> Option<O> {
    unsafe {
        let st = SymState::from_raw(lean_st_ref_get(s.st.as_raw()));
        let r = phash_map::find(&EXPR_PTR, cache(&st).as_raw(), e);
        if lean_is_scalar(r) {
            return None;
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec(r);
        Some(v)
    }
}

/// `modify fun s => { s with cache := s.cache.insert { expr := e } v }` (`e`, `v` borrowed).
fn cache_insert(
    s: &SymM,
    cache: impl Fn(&SymState) -> &Obj,
    set: impl Fn(SymState, Obj) -> SymState,
    e: O,
    v: O,
) {
    unsafe {
        let st = SymState::from_raw(lean_st_ref_take(s.st.as_raw()));
        let m = cache(&st).clone();
        let st = set(st, Obj::boxed(0));
        lean_inc(e);
        lean_inc(v);
        let m = phash_map::insert(
            &EXPR_PTR,
            phash_map::REUSE,
            &EMPTY_ENTRIES,
            m.into_raw(),
            e,
            v,
        );
        let st = set(st, Obj::from_raw(m));
        lean_dec(lean_st_ref_put(s.st.as_raw(), st.into_raw()));
    }
}

/// `inferType e` (`e` borrowed): the cached type, or the maximally shared inferred one.
pub fn infer_type(s: &SymM, e: O) -> SymResult<O> {
    if let Some(t) = cache_find(s, SymState::infer_type, e) {
        return Ok(t);
    }
    unsafe { lean_inc(e) };
    let t = infer_type_without_cache(&s.meta, e)?;
    let t = sym_call!(s, l_Lean_Meta_Sym_shareCommonInc(t.into_raw()))?;
    cache_insert(
        s,
        SymState::infer_type,
        SymState::with_infer_type,
        e,
        t.as_raw(),
    );
    Ok(t.into_raw())
}

/// `getLevel type` (`type` borrowed), cached.
pub fn get_level(s: &SymM, ty: O) -> SymResult<O> {
    if let Some(u) = cache_find(s, SymState::get_level, ty) {
        return Ok(u);
    }
    unsafe { lean_inc(ty) };
    let u = get_level_without_cache(&s.meta, ty)?;
    cache_insert(
        s,
        SymState::get_level,
        SymState::with_get_level,
        ty,
        u.as_raw(),
    );
    Ok(u.into_raw())
}

/// `mkEqRefl e` (`e` borrowed): `@Eq.refl.{u} α e`.
pub fn mk_eq_refl(s: &SymM, e: O) -> SymResult<O> {
    let ty = unsafe { ObjRef::from_owned(infer_type(s, e)?) };
    let u = unsafe { ObjRef::from_owned(get_level(s, ty.raw())?) };
    unsafe {
        let levels = ObjRef::from_owned(lean_alloc_ctor(1, 2, 0));
        lean_ctor_set(levels.raw(), 0, u.into_raw());
        lean_ctor_set(levels.raw(), 1, lean_box(0));
        let c = mk_const(&ObjRef::from_borrowed(EQ_REFL.get()), &levels);
        let ty = slean_leanobj::obj::Expr::from_owned(ty.into_raw());
        let e = slean_leanobj::obj::Expr::from_owned({
            lean_inc(e);
            e
        });
        Ok(mk_app(&mk_app(&c, &ty), &e).into_raw())
    }
}

/// An owned argument consumed after `f` borrowed it.
fn consume(e: O, r: SymResult<O>) -> SymResult<O> {
    unsafe { lean_dec(e) };
    r
}

crate::sym_entry!(MODULE, "Lean.Meta.Sym.inferType",
    fn l_Lean_Meta_Sym_inferType(e), boxed l_Lean_Meta_Sym_inferType___boxed, s,
    owned [e], borrowed [], consume(e, infer_type(&s, e)));
crate::sym_entry!(MODULE, "Lean.Meta.Sym.getLevel",
    fn l_Lean_Meta_Sym_getLevel(ty), boxed l_Lean_Meta_Sym_getLevel___boxed, s,
    owned [ty], borrowed [], consume(ty, get_level(&s, ty)));
crate::sym_entry!(MODULE, "Lean.Meta.Sym.mkEqRefl",
    fn l_Lean_Meta_Sym_mkEqRefl(e), boxed l_Lean_Meta_Sym_mkEqRefl___boxed, s,
    owned [e], borrowed [], consume(e, mk_eq_refl(&s, e)));

/// `getLevel._redArg`: without the sym context, which it does not use.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_getLevel___redArg(
    ty: O,
    sst: O,
    ctx: O,
    st: O,
    cctx: O,
    cst: O,
) -> O {
    static ORIGINAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    type F = unsafe extern "C" fn(O, O, O, O, O, O) -> O;
    let lean = move || unsafe {
        slean_leanobj::port::original_cached::<F>(&ORIGINAL, "l_Lean_Meta_Sym_getLevel___redArg")(
            ty, sst, ctx, st, cctx, cst,
        )
    };
    if !slean_leanobj::port::enabled(MODULE) {
        return lean();
    }
    let unused = lean_box(0);
    let rust = move || {
        let args = [unused, sst, ctx, st, cctx, cst];
        let s = unsafe { crate::monad::sym_m(&args) };
        crate::monad::est_out(consume(ty, get_level(&s, ty)))
    };
    unsafe {
        crate::monad::check(
            MODULE,
            "Lean.Meta.Sym.getLevel._redArg",
            &[st, cst],
            &[sst],
            &[ty],
            rust,
            lean,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_getLevel___redArg___boxed(
    ty: O,
    sst: O,
    ctx: O,
    st: O,
    cctx: O,
    cst: O,
    _world: O,
) -> O {
    unsafe {
        let r = l_Lean_Meta_Sym_getLevel___redArg(ty, sst, ctx, st, cctx, cst);
        for o in [sst, ctx, st, cctx, cst] {
            lean_dec(o);
        }
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_InferType, meta_initialize_Lean_Meta_Sym_InferType, initialize_Lean_Meta_Sym_InferType;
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
        l_Lean_Meta_Sym_inferType as *const (),
        l_Lean_Meta_Sym_inferType___boxed as *const (),
        l_Lean_Meta_Sym_getLevel as *const (),
        l_Lean_Meta_Sym_getLevel___boxed as *const (),
        l_Lean_Meta_Sym_getLevel___redArg as *const (),
        l_Lean_Meta_Sym_getLevel___redArg___boxed as *const (),
        l_Lean_Meta_Sym_mkEqRefl as *const (),
        l_Lean_Meta_Sym_mkEqRefl___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_InferType as *const (),
        meta_initialize_Lean_Meta_Sym_InferType as *const (),
        initialize_Lean_Meta_Sym_InferType as *const (),
    ]
}
