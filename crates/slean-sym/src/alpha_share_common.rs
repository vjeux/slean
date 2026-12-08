//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/AlphaShareCommon.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): hash-consing up to alpha-equivalence, `Sym`'s maximal sharing.
//!
//! The set of shared terms is Lean's `PHashSet AlphaKey` (a `PersistentHashMap` to `Unit`, kept
//! in `Sym.State`), hashed by `alphaHash` and compared by `alphaEq`; the visited-node cache is a
//! `Std.HashMap ExprPtr Expr`. Both stay Lean's layout: compiled callers inline
//! `shareCommonAlpha` and build and take apart these states themselves.

use crate::expr_ptr::hash_ptr_expr;
use lean_abi::Handle;
use lean_abi::lean::meta::sym::alpha_share_common::Context;
use slean_leanobj::compiled::O;
use slean_leanobj::containers::{KeyOps, hash_map, name_hash, phash_map};
use slean_leanobj::obj::{
    Expr, ObjRef, update_app, update_binding, update_let, update_mdata, update_proj,
};
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.AlphaShareCommon";

unsafe extern "C" {
    fn lean_expr_eqv(a: O, b: O) -> u8;
    fn l_Lean_KVMap_eqv(a: O, b: O) -> u8;
    fn l_Lean_getReducibilityStatusCore(env: O, n: O) -> u8;
    fn l_Lean_Environment_isProjectionFn(env: O, n: O) -> u8;
}

slean_leanobj::static_name!(DUMMY = "__dummy__");
slean_leanobj::static_name!(EQ_MATCH = "Lean.Grind.EqMatch");
slean_leanobj::static_name!(MATCH_COND = "Lean.Grind.MatchCond");
slean_leanobj::static_name!(NESTED_DECIDABLE = "Lean.Grind.nestedDecidable");

fn tag(e: O) -> u32 {
    unsafe { lean_obj_tag(e) }
}

fn field(e: O, i: u32) -> O {
    unsafe { lean_ctor_get(e, i) }
}

/// `bvar`, `fvar`, `mvar`, `sort`, `const`, `lit`.
fn is_atom(tag: u32) -> bool {
    matches!(tag, 0..=4 | 9)
}

fn borrow(e: &O) -> &Expr {
    // SAFETY: `Expr` is `#[repr(transparent)]` over one object pointer.
    unsafe { &*(e as *const O as *const Expr) }
}

/// `hash e`: the hash in the expression's data.
fn expr_hash(e: O) -> u64 {
    u64::from(borrow(&e).hash())
}

fn mix(a: u64, b: u64) -> u64 {
    lean_uint64_mix_hash(a, b)
}

/// `hashChild e`: atoms by structure, the rest by address (they are already shared).
fn hash_child(e: O) -> u64 {
    if is_atom(tag(e)) {
        expr_hash(e)
    } else {
        hash_ptr_expr(e)
    }
}

/// `alphaHash e`.
pub fn alpha_hash(e: O) -> u64 {
    match tag(e) {
        5 => mix(hash_child(field(e, 0)), hash_child(field(e, 1))),
        8 => {
            let nondep = borrow(&e).let_nondep();
            mix(
                if nondep { 17 } else { 19 },
                mix(hash_child(field(e, 2)), hash_child(field(e, 3))),
            )
        }
        6 | 7 => mix(hash_child(field(e, 1)), hash_child(field(e, 2))),
        10 => mix(13, hash_child(field(e, 1))),
        11 => unsafe {
            let n = name_hash(field(e, 0));
            let i = lean_uint64_of_nat(field(e, 1));
            mix(mix(n, i), hash_child(field(e, 2)))
        },
        _ => expr_hash(e),
    }
}

/// `alphaEq e₁ e₂`: atoms structurally, the rest by the identity of their (shared) children.
pub fn alpha_eq(e1: O, e2: O) -> bool {
    let same = |i: u32| std::ptr::eq(field(e1, i), field(e2, i));
    let t = tag(e1);
    if is_atom(t) {
        return unsafe { lean_expr_eqv(e1, e2) != 0 };
    }
    if tag(e2) != t {
        return false;
    }
    match t {
        5 => same(0) && same(1),
        8 => borrow(&e1).let_nondep() == borrow(&e2).let_nondep() && same(2) && same(3),
        6 | 7 => same(1) && same(2),
        10 => same(1) && unsafe { l_Lean_KVMap_eqv(field(e1, 0), field(e2, 0)) != 0 },
        _ => unsafe {
            lean_name_eq(field(e1, 0), field(e2, 0)) != 0
                && lean_nat_dec_eq(field(e1, 1), field(e2, 1)) != 0
                && same(2)
        },
    }
}

/// `isGrindGadget declName`.
pub fn is_grind_gadget(decl_name: O) -> bool {
    [EQ_MATCH.get(), MATCH_COND.get(), NESTED_DECIDABLE.get()]
        .iter()
        .any(|&n| unsafe { lean_name_eq(decl_name, n) != 0 })
}

/// `isUnfoldReducibleCandidate env declName`: reducible, not a grind gadget, not a projection.
pub fn is_unfold_reducible_candidate(env: O, decl_name: O) -> bool {
    unsafe {
        lean_inc(env);
        lean_inc(decl_name);
        // `ReducibilityStatus.reducible` is 0.
        l_Lean_getReducibilityStatusCore(env, decl_name) == 0 && !is_grind_gadget(decl_name) && {
            lean_inc(env);
            lean_inc(decl_name);
            l_Lean_Environment_isProjectionFn(env, decl_name) == 0
        }
    }
}

/// `isReducible ctx declName`.
fn is_reducible(ctx: &Context, decl_name: O) -> bool {
    ctx.check_reducible() && is_unfold_reducible_candidate(ctx.env().as_raw(), decl_name)
}

unsafe fn alpha_hash_ops(e: O) -> u64 {
    alpha_hash(e)
}
unsafe fn alpha_eq_ops(a: O, b: O) -> bool {
    alpha_eq(a, b)
}
unsafe fn ptr_hash_ops(e: O) -> u64 {
    hash_ptr_expr(e)
}
unsafe fn ptr_eq_ops(a: O, b: O) -> bool {
    std::ptr::eq(a, b)
}

/// `AlphaKey`'s `Hashable` and `BEq`.
const ALPHA: KeyOps = KeyOps {
    hash: alpha_hash_ops,
    eq: alpha_eq_ops,
};
/// `ExprPtr`'s.
const PTR: KeyOps = KeyOps {
    hash: ptr_hash_ops,
    eq: ptr_eq_ops,
};

static EMPTY_ENTRIES: ObjOnce = ObjOnce::new();

/// The shared representative of `e` in `set`.
fn set_find(set: &ObjRef, e: O) -> Option<O> {
    unsafe {
        phash_map::find_key(&ALPHA, set.raw(), e).map(|r| {
            lean_inc(r);
            r
        })
    }
}

fn set_insert(set: &mut ObjRef, e: O) {
    unsafe {
        lean_inc(e);
        let s = std::mem::replace(set, ObjRef::from_owned(lean_box(0)));
        *set = ObjRef::from_owned(phash_map::insert(
            &ALPHA,
            phash_map::REUSE,
            &EMPTY_ENTRIES,
            s.into_raw(),
            e,
            lean_box(0),
        ));
    }
}

fn map_get(map: &ObjRef, e: O) -> Option<O> {
    unsafe {
        let r = hash_map::get_opt(&PTR, map.raw(), e);
        if lean_is_scalar(r) {
            return None;
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec(r);
        Some(v)
    }
}

fn map_insert(map: &mut ObjRef, k: O, v: O) {
    unsafe {
        lean_inc(k);
        lean_inc(v);
        let m = std::mem::replace(map, ObjRef::from_owned(lean_box(0)));
        *map = ObjRef::from_owned(hash_map::insert(&PTR, m.into_raw(), k, v));
    }
}

/// The private `State` of `shareCommonAlpha`'s traversal.
struct St {
    map: ObjRef,
    set: ObjRef,
}

/// `save e r`: `r`'s representative, recorded as the result of `e` (and of `r` when it is new).
fn save(st: &mut St, e: O, r: ObjRef) -> ObjRef {
    match set_find(&st.set, r.raw()) {
        None => {
            set_insert(&mut st.set, r.raw());
            map_insert(&mut st.map, e, r.raw());
            map_insert(&mut st.map, r.raw(), r.raw());
            r
        }
        Some(prev) => {
            map_insert(&mut st.map, e, prev);
            unsafe { ObjRef::from_owned(prev) }
        }
    }
}

/// `visit e k`: the cached result of `e`, its representative, or `save e (← k)`.
fn visit(st: &mut St, e: O, k: impl FnOnce(&mut St) -> Result<ObjRef, ()>) -> Result<ObjRef, ()> {
    if let Some(r) = map_get(&st.map, e) {
        return Ok(unsafe { ObjRef::from_owned(r) });
    }
    match set_find(&st.set, e) {
        None => {
            let r = k(st)?;
            Ok(save(st, e, r))
        }
        Some(prev) => Ok(unsafe { ObjRef::from_owned(prev) }),
    }
}

fn ex(o: &ObjRef) -> &Expr {
    borrow(unsafe { &*(o as *const ObjRef as *const O) })
}

fn as_ref(e: Expr) -> ObjRef {
    unsafe { ObjRef::from_owned(e.into_raw()) }
}

/// `go e`: `e` maximally shared; `Err` when a check of `ctx` fails.
fn go(ctx: &Context, st: &mut St, e: O) -> Result<ObjRef, ()> {
    let own = |o: O| unsafe {
        lean_inc(o);
        ObjRef::from_owned(o)
    };
    match tag(e) {
        0..=3 | 9 => match set_find(&st.set, e) {
            Some(r) => Ok(unsafe { ObjRef::from_owned(r) }),
            None => {
                set_insert(&mut st.set, e);
                Ok(own(e))
            }
        },
        4 => match set_find(&st.set, e) {
            Some(r) => Ok(unsafe { ObjRef::from_owned(r) }),
            None => {
                if is_reducible(ctx, field(e, 0)) {
                    return Err(());
                }
                set_insert(&mut st.set, e);
                Ok(own(e))
            }
        },
        5 => visit(st, e, |st| {
            let f = go(ctx, st, field(e, 0))?;
            let a = go(ctx, st, field(e, 1))?;
            Ok(as_ref(update_app(borrow(&e), ex(&f), ex(&a))))
        }),
        8 => visit(st, e, |st| {
            let t = go(ctx, st, field(e, 1))?;
            let v = go(ctx, st, field(e, 2))?;
            let b = go(ctx, st, field(e, 3))?;
            Ok(as_ref(update_let(borrow(&e), ex(&t), ex(&v), ex(&b))))
        }),
        6 | 7 => visit(st, e, |st| {
            let d = go(ctx, st, field(e, 1))?;
            let b = go(ctx, st, field(e, 2))?;
            Ok(as_ref(update_binding(borrow(&e), ex(&d), ex(&b))))
        }),
        10 => visit(st, e, |st| {
            let b = go(ctx, st, field(e, 1))?;
            Ok(as_ref(update_mdata(borrow(&e), ex(&b))))
        }),
        _ => visit(st, e, |st| {
            if ctx.check_proj() {
                return Err(());
            }
            let b = go(ctx, st, field(e, 2))?;
            Ok(as_ref(update_proj(borrow(&e), ex(&b))))
        }),
    }
}

/// `saveInc e`.
fn save_inc(set: &mut ObjRef, e: ObjRef) -> ObjRef {
    match set_find(set, e.raw()) {
        None => {
            set_insert(set, e.raw());
            e
        }
        Some(prev) => unsafe { ObjRef::from_owned(prev) },
    }
}

/// `visitInc e k`.
fn visit_inc(
    set: &mut ObjRef,
    e: O,
    k: impl FnOnce(&mut ObjRef) -> Result<ObjRef, ()>,
) -> Result<ObjRef, ()> {
    match set_find(set, e) {
        None => {
            let r = k(set)?;
            Ok(save_inc(set, r))
        }
        Some(prev) => Ok(unsafe { ObjRef::from_owned(prev) }),
    }
}

/// `shareCommonAlphaInc.go e`: `Err` when a check of `ctx` fails.
fn go_inc(ctx: &Context, set: &mut ObjRef, e: O) -> Result<ObjRef, ()> {
    let own = |o: O| unsafe {
        lean_inc(o);
        ObjRef::from_owned(o)
    };
    match tag(e) {
        0..=3 | 9 => Ok(save_inc(set, own(e))),
        4 => match set_find(set, e) {
            None => {
                if is_reducible(ctx, field(e, 0)) {
                    return Err(());
                }
                set_insert(set, e);
                Ok(own(e))
            }
            Some(prev) => Ok(unsafe { ObjRef::from_owned(prev) }),
        },
        5 => visit_inc(set, e, |set| {
            let f = go_inc(ctx, set, field(e, 0))?;
            let a = go_inc(ctx, set, field(e, 1))?;
            Ok(as_ref(update_app(borrow(&e), ex(&f), ex(&a))))
        }),
        8 => visit_inc(set, e, |set| {
            let t = go_inc(ctx, set, field(e, 1))?;
            let v = go_inc(ctx, set, field(e, 2))?;
            let b = go_inc(ctx, set, field(e, 3))?;
            Ok(as_ref(update_let(borrow(&e), ex(&t), ex(&v), ex(&b))))
        }),
        6 | 7 => visit_inc(set, e, |set| {
            let d = go_inc(ctx, set, field(e, 1))?;
            let b = go_inc(ctx, set, field(e, 2))?;
            Ok(as_ref(update_binding(borrow(&e), ex(&d), ex(&b))))
        }),
        10 => visit_inc(set, e, |set| {
            let b = go_inc(ctx, set, field(e, 1))?;
            Ok(as_ref(update_mdata(borrow(&e), ex(&b))))
        }),
        _ => visit_inc(set, e, |set| {
            if ctx.check_proj() {
                return Err(());
            }
            let b = go_inc(ctx, set, field(e, 2))?;
            Ok(as_ref(update_proj(borrow(&e), ex(&b))))
        }),
    }
}

/// `EStateM.Result.ok v s` or `.error v s` (all owned).
fn result(ok: bool, v: O, s: O) -> O {
    unsafe {
        let r = lean_alloc_ctor(if ok { 0 } else { 1 }, 2, 0);
        lean_ctor_set(r, 0, v);
        lean_ctor_set(r, 1, s);
        r
    }
}

/// `{}` : `Std.HashMap ExprPtr Expr` (16 buckets, `emptyWithCapacity 8`).
fn empty_cache() -> O {
    unsafe {
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, lean_box(0));
        lean_ctor_set(r, 1, lean_mk_array(lean_box(16), lean_box(0)));
        r
    }
}

/// The private `State` `{ map, set }` (all owned).
fn state(map: O, set: O) -> O {
    unsafe {
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, map);
        lean_ctor_set(r, 1, set);
        r
    }
}

fn context(ctx: &O) -> &Context {
    // SAFETY: views are `#[repr(transparent)]` over one object pointer.
    unsafe { &*(ctx as *const O as *const Context) }
}

/// `shareCommonAlpha e cache ctx s`.
fn share_common_alpha(e: ObjRef, cache: ObjRef, ctx: &Context, s: ObjRef) -> O {
    if let Some(r) = set_find(&s, e.raw()) {
        return result(true, r, s.into_raw());
    }
    let mut st = St { map: cache, set: s };
    match go(ctx, &mut st, e.raw()) {
        Ok(r) => result(true, r.into_raw(), st.set.into_raw()),
        Err(()) => result(false, st.map.into_raw(), st.set.into_raw()),
    }
}

/// The private `go e ctx { map, set }` (`EStateM Unit State`).
fn go_entry(e: ObjRef, ctx: &Context, s: ObjRef) -> O {
    let mut st = unsafe {
        let map = ObjRef::from_borrowed(lean_ctor_get(s.raw(), 0));
        let set = ObjRef::from_borrowed(lean_ctor_get(s.raw(), 1));
        St { map, set }
    };
    drop(s);
    let r = go(ctx, &mut st, e.raw());
    let s = state(st.map.into_raw(), st.set.into_raw());
    match r {
        Ok(r) => result(true, r.into_raw(), s),
        Err(()) => result(false, lean_box(0), s),
    }
}

/// `shareCommonAlphaInc e ctx s` and its `go`.
fn share_common_alpha_inc(e: ObjRef, ctx: &Context, s: ObjRef) -> O {
    let mut set = s;
    match go_inc(ctx, &mut set, e.raw()) {
        Ok(r) => result(true, r.into_raw(), set.into_raw()),
        Err(()) => result(false, empty_cache(), set.into_raw()),
    }
}

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

/// The check-mode serialization of an `EStateM` result of this module: its constructor and, for
/// `ok`, the shared expression. The states are left out: their `PHashSet` and `ExprPtr` map are
/// laid out by the addresses of the objects each run allocates (crates/slean-grind/ADDRESS-KEYS.md).
fn result_only(r: O, out: &mut Vec<u64>, ids: &mut slean_leanobj::fx::FxHashMap<usize, u64>) {
    unsafe {
        let t = lean_obj_tag(r);
        out.push(u64::from(t));
        if t == 0 {
            slean_leanobj::crosscheck::serialize_diff(
                lean_ctor_get(r, 0),
                std::ptr::null_mut(),
                out,
                ids,
            );
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.alphaHash",
    fn l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(e: O) -> u64, owned [], alpha_hash(e));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.alphaEq",
    fn l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(a: O, b: O) -> u8, owned [], u8::from(alpha_eq(a, b)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isGrindGadget",
    fn l_Lean_Meta_Sym_isGrindGadget(n: O) -> u8, owned [], u8::from(is_grind_gadget(n)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isUnfoldReducibleCandidate",
fn l_Lean_Meta_Sym_isUnfoldReducibleCandidate(env: O, n: O) -> u8, owned [env, n],
{
    let r = is_unfold_reducible_candidate(env, n);
    lean_dec(env);
    lean_dec(n);
    u8::from(r)
});
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.shareCommonAlpha",
    fn l_Lean_Meta_Sym_shareCommonAlpha(e: O, cache: O, ctx: O, s: O) -> O, owned [e, cache, s], shape: slean_leanobj::crosscheck::Shape::Custom(&result_only),
    share_common_alpha(own(e), own(cache), context(&ctx), own(s)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.go",
    fn l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(e: O, ctx: O, s: O) -> O, owned [e, s], shape: slean_leanobj::crosscheck::Shape::Custom(&result_only),
    go_entry(own(e), context(&ctx), own(s)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.shareCommonAlphaInc",
    fn l_Lean_Meta_Sym_shareCommonAlphaInc(e: O, ctx: O, s: O) -> O, owned [e, s], shape: slean_leanobj::crosscheck::Shape::Custom(&result_only),
    share_common_alpha_inc(own(e), context(&ctx), own(s)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.shareCommonAlphaInc.go",
    fn l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(e: O, ctx: O, s: O) -> O, owned [e, s], shape: slean_leanobj::crosscheck::Shape::Custom(&result_only),
    share_common_alpha_inc(own(e), context(&ctx), own(s)));

macro_rules! boxed {
    ($boxed:ident, $name:ident, ($($a:ident),*), dec: [$($d:ident),*], $wrap:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O),*) -> O {
            unsafe {
                let r = $name($($a),*);
                $(lean_dec($d);)*
                $wrap(r)
            }
        }
    };
}
boxed!(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed,
    l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash, (e), dec: [e], |r: u64| lean_box_uint64(r));
boxed!(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed,
    l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq, (a, b), dec: [a, b], |r: u8| lean_box(r as usize));
boxed!(l_Lean_Meta_Sym_isGrindGadget___boxed, l_Lean_Meta_Sym_isGrindGadget, (n), dec: [n], |r: u8| lean_box(r as usize));
boxed!(l_Lean_Meta_Sym_isUnfoldReducibleCandidate___boxed, l_Lean_Meta_Sym_isUnfoldReducibleCandidate, (env, n), dec: [],
    |r: u8| lean_box(r as usize));
boxed!(l_Lean_Meta_Sym_shareCommonAlpha___boxed, l_Lean_Meta_Sym_shareCommonAlpha, (e, cache, ctx, s), dec: [ctx], |r| r);
boxed!(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go___boxed,
    l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go, (e, ctx, s), dec: [ctx], |r| r);
boxed!(l_Lean_Meta_Sym_shareCommonAlphaInc___boxed, l_Lean_Meta_Sym_shareCommonAlphaInc, (e, ctx, s), dec: [ctx], |r| r);
boxed!(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___boxed,
    l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go, (e, ctx, s), dec: [ctx], |r| r);

/// The private `dummy` key (`mkConst `__dummy__`): the original's `findD` default, set here because
/// the original's initializer does not run when the port is on (check mode runs its code).
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy: O =
    std::ptr::null_mut();

/// `instBEqAlphaKey` and `instHashableAlphaKey`: one-method classes, so their closures.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instBEqAlphaKey: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instHashableAlphaKey: O = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_AlphaShareCommon, meta_initialize_Lean_Meta_Sym_AlphaShareCommon, initialize_Lean_Meta_Sym_AlphaShareCommon;
    imports: [
        Lean_Meta_Sym_ExprPtr: runtime_initialize_Lean_Meta_Sym_ExprPtr, initialize_Lean_Meta_Sym_ExprPtr,
        Lean_Environment: runtime_initialize_Lean_Environment, initialize_Lean_Environment,
        Init_Grind_Util: runtime_initialize_Init_Grind_Util, initialize_Init_Grind_Util,
        Lean_ReducibilityAttrs: runtime_initialize_Lean_ReducibilityAttrs, initialize_Lean_ReducibilityAttrs,
        Lean_ProjFns: runtime_initialize_Lean_ProjFns, initialize_Lean_ProjFns,
    ];
    globals: [
        l_Lean_Meta_Sym_instBEqAlphaKey,
        l_Lean_Meta_Sym_instHashableAlphaKey,
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy,
    ];
    aliases: [];
    runtime: |_| {
        unsafe {
            let beq = lean_alloc_closure(
                l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed as *mut _, 2, 0);
            lean_mark_persistent(beq);
            l_Lean_Meta_Sym_instBEqAlphaKey = beq;
            let hash = lean_alloc_closure(
                l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed as *mut _, 1, 0);
            lean_mark_persistent(hash);
            l_Lean_Meta_Sym_instHashableAlphaKey = hash;
            let name = ObjRef::from_borrowed(DUMMY.get());
            let dummy = slean_leanobj::obj::mk_const(&name, &ObjRef::from_owned(lean_box(0))).into_raw();
            lean_mark_persistent(dummy);
            l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy = dummy;
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed as *const (),
        l_Lean_Meta_Sym_isGrindGadget as *const (),
        l_Lean_Meta_Sym_isGrindGadget___boxed as *const (),
        l_Lean_Meta_Sym_isUnfoldReducibleCandidate as *const (),
        l_Lean_Meta_Sym_isUnfoldReducibleCandidate___boxed as *const (),
        l_Lean_Meta_Sym_shareCommonAlpha as *const (),
        l_Lean_Meta_Sym_shareCommonAlpha___boxed as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go___boxed as *const (),
        l_Lean_Meta_Sym_shareCommonAlphaInc as *const (),
        l_Lean_Meta_Sym_shareCommonAlphaInc___boxed as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go
            as *const (),
        l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___boxed
            as *const (),
        runtime_initialize_Lean_Meta_Sym_AlphaShareCommon as *const (),
        meta_initialize_Lean_Meta_Sym_AlphaShareCommon as *const (),
        initialize_Lean_Meta_Sym_AlphaShareCommon as *const (),
    ]
}
