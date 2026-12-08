//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/VarRename.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): collecting the variables (`Nat`s) a solver's terms use
//! into a `Std.HashSet Nat` (`FoundVars`), and renaming them densely (`VarRename`, a
//! `Std.HashMap Nat Nat`), for grind's proof terms.

use slean_leanobj::compiled::{O, build, take};
use slean_leanobj::containers::array::{nat_lt, qsort};
use slean_leanobj::containers::{NAT, hash_map};
use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.VarRename";

unsafe extern "C" {
    // `Init` and `Std` (stay Lean).
    fn l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(
        m: *mut lean_object,
        a: *mut lean_object,
        b: *mut lean_object,
        inst: *mut lean_object,
        as_: *mut lean_object,
        f: *mut lean_object,
        sz: usize,
        i: usize,
        init: *mut lean_object,
    ) -> *mut lean_object;
    fn l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(
        a: *mut lean_object,
        b: *mut lean_object,
        d: *mut lean_object,
        m: *mut lean_object,
        inst: *mut lean_object,
        f: *mut lean_object,
        l: *mut lean_object,
        acc: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(
        beq: *mut lean_object,
        hash: *mut lean_object,
        m: *mut lean_object,
        k: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__0(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__1___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__2___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__3(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__4___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__5___boxed(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Id_instMonad___lam__6(
        a: *mut lean_object,
        b: *mut lean_object,
        c: *mut lean_object,
        d: *mut lean_object,
    ) -> *mut lean_object;
    fn l_UInt64_ofNat___boxed(n: *mut lean_object) -> *mut lean_object;
    fn l_instDecidableEqNat___boxed(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
    fn l_instBEqOfDecidableEq___redArg___lam__0___boxed(
        d: *mut lean_object,
        a: *mut lean_object,
        b: *mut lean_object,
    ) -> *mut lean_object;
}

type FnObj1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
type FnObj2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type FnObj7 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;

/// `collectVar (x : Var) : VarCollector := (·.insert x)`: `x` and `s` owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_collectVar(
    x: *mut lean_object,
    s: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_collectVar";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>(SYM)(x, s) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.collectVar",
        Shape::Full,
        &[x, s],
        || unsafe { hash_map::insert_if_new(&NAT, s, x, lean_box(0)) },
        || unsafe { port::original::<FnObj2>(SYM)(x, s) },
    )
}

/// `instAndThenVarCollector`'s `andThen c₁ c₂ := fun s => c₂ () (c₁ s)`: all owned.
unsafe extern "C" fn and_then(
    c1: *mut lean_object,
    c2: *mut lean_object,
    s: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let s = lean_apply_1(c1, s);
        lean_apply_2(c2, lean_box(0), s)
    }
}

static AND_THEN: StaticClosure = StaticClosure::new(and_then as *const c_void, 3);

/// `instAndThenVarCollector`.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instAndThenVarCollector: SyncPtr = SyncPtr::of(&AND_THEN);

/// `Id`'s `Monad` instance, as the compiled module builds it for `for … in m do`.
static ID_MAP: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__0 as *const c_void, 4);
static ID_MAP_CONST: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__1___boxed as *const c_void, 4);
static ID_PURE: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__2___boxed as *const c_void, 2);
static ID_SEQ: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__3 as *const c_void, 4);
static ID_SEQ_LEFT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__4___boxed as *const c_void, 4);
static ID_SEQ_RIGHT: StaticClosure =
    StaticClosure::new(l_Id_instMonad___lam__5___boxed as *const c_void, 4);
static ID_BIND: StaticClosure = StaticClosure::new(l_Id_instMonad___lam__6 as *const c_void, 4);
static ID_FUNCTOR: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_MAP), SyncPtr::of(&ID_MAP_CONST)], []);
static ID_APPLICATIVE: StaticCtor<5, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&ID_FUNCTOR),
        SyncPtr::of(&ID_PURE),
        SyncPtr::of(&ID_SEQ),
        SyncPtr::of(&ID_SEQ_LEFT),
        SyncPtr::of(&ID_SEQ_RIGHT),
    ],
    [],
);
static ID_MONAD: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ID_APPLICATIVE), SyncPtr::of(&ID_BIND)], []);

/// The loop body `fun (a, _) acc => .yield (k a acc)`: `k` fixed; all owned (the `_boxed`
/// form releases the unused value).
unsafe extern "C" fn collect_map_body(
    k: *mut lean_object,
    a: *mut lean_object,
    b: *mut lean_object,
    acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = lean_apply_2(k, a, acc);
        let step = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(step, 0, r);
        lean_dec(b);
        step
    }
}

/// The bucket loop `fun bucket _ acc => bucket.forInStep acc body`: the instance and the body
/// fixed; all owned.
unsafe extern "C" fn collect_map_bucket(
    inst: *mut lean_object,
    f: *mut lean_object,
    bucket: *mut lean_object,
    _h: *mut lean_object,
    acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(
            lean_box(0),
            lean_box(0),
            lean_box(0),
            lean_box(0),
            inst,
            f,
            bucket,
            acc,
        )
    }
}

/// `collectMapVars m k`: `k a` for every key `a` of `m`, bucket by bucket (`m`, `k`, `s` owned).
fn collect_map_vars(
    m: *mut lean_object,
    k: *mut lean_object,
    s: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let inst = ID_MONAD.get();
        let buckets = lean_ctor_get(m, 1);
        lean_inc_ref(buckets);
        lean_dec_ref(m);
        let body = lean_alloc_closure(collect_map_body as *mut c_void, 4, 1);
        lean_closure_set(body, 0, k);
        let bucket = lean_alloc_closure(collect_map_bucket as *mut c_void, 5, 2);
        lean_closure_set(bucket, 0, inst);
        lean_closure_set(bucket, 1, body);
        let sz = lean_array_size(buckets);
        l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(
            lean_box(0),
            lean_box(0),
            lean_box(0),
            inst,
            buckets,
            bucket,
            sz,
            0,
            s,
        )
    }
}

/// `collectMapVars {α} {_ : BEq α} {_ : Hashable α} (m : Std.HashMap α Expr) (k : α →
/// VarCollector) : VarCollector`: the instances borrowed, `m`, `k`, `s` owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_collectMapVars(
    alpha: *mut lean_object,
    expr: *mut lean_object,
    beq: *mut lean_object,
    hashable: *mut lean_object,
    m: *mut lean_object,
    k: *mut lean_object,
    s: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_collectMapVars";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj7>(SYM)(alpha, expr, beq, hashable, m, k, s) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.collectMapVars",
        Shape::Full,
        &[m, k, s],
        || collect_map_vars(m, k, s),
        || unsafe { port::original::<FnObj7>(SYM)(alpha, expr, beq, hashable, m, k, s) },
    )
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Grind.collectMapVars._redArg",
    fn l_Lean_Meta_Grind_collectMapVars___redArg(m: O, k: O, s: O) -> O, owned [m, k, s], collect_map_vars(m, k, s));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_collectMapVars___boxed(
    alpha: *mut lean_object,
    expr: *mut lean_object,
    beq: *mut lean_object,
    hashable: *mut lean_object,
    m: *mut lean_object,
    k: *mut lean_object,
    s: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_collectMapVars(alpha, expr, beq, hashable, m, k, s);
        lean_dec_ref(hashable);
        lean_dec_ref(beq);
        r
    }
}

/// `FoundVars.toArray (s : FoundVars) : Array Var := s.toArray.qsort`: `s` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_FoundVars_toArray(
    s: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_FoundVars_toArray";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(s) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.FoundVars.toArray",
        Shape::Full,
        &[],
        || unsafe { qsort(nat_lt, hash_map::keys(s)) },
        || unsafe { port::original::<FnObj1>(SYM)(s) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_FoundVars_toArray___boxed(
    s: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_FoundVars_toArray(s);
        lean_dec(s);
        r
    }
}

/// The `BEq Nat` instance `instBEqOfDecidableEq`, built once (`lean_obj_once`).
static NAT_BEQ: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn nat_beq() -> *mut lean_object {
    unsafe {
        let dec_eq = lean_alloc_closure(l_instDecidableEqNat___boxed as *mut c_void, 2, 0);
        let beq = lean_alloc_closure(
            l_instBEqOfDecidableEq___redArg___lam__0___boxed as *mut c_void,
            3,
            1,
        );
        lean_closure_set(beq, 0, dec_eq);
        beq
    }
}

/// `instCoeFunVarRenameForallVar`'s `coe s x := s.map[x]?.getD 0`: the `Hashable Nat` instance
/// fixed (static), `s` borrowed, `x` owned.
unsafe extern "C" fn rename_var(
    hash: *mut lean_object,
    s: *mut lean_object,
    x: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let beq = NAT_BEQ.get(nat_beq);
        let r = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(beq, hash, s, x);
        if lean_is_scalar(r) {
            lean_unsigned_to_nat(0)
        } else {
            let v = lean_ctor_get(r, 0);
            lean_inc(v);
            lean_dec_ref_known(r, 1);
            v
        }
    }
}

unsafe extern "C" fn rename_var_boxed(
    hash: *mut lean_object,
    s: *mut lean_object,
    x: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = rename_var(hash, s, x);
        lean_dec_ref(s);
        r
    }
}

static NAT_HASH: StaticClosure = StaticClosure::new(l_UInt64_ofNat___boxed as *const c_void, 1);
static RENAME: StaticClosure<1> = StaticClosure::with_fixed(
    rename_var_boxed as *const c_void,
    3,
    [SyncPtr::of(&NAT_HASH)],
);

/// `instCoeFunVarRenameForallVar`.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Grind_instCoeFunVarRenameForallVar: SyncPtr = SyncPtr::of(&RENAME);

/// The initial `(old2new, new)` of `mkVarRename`'s loop: an empty map (16 buckets) and 0.
static EMPTY_BUCKETS: ObjOnce = ObjOnce::new();
static EMPTY_MAP: ObjOnce = ObjOnce::new();
static INIT_STATE: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn empty_buckets() -> *mut lean_object {
    unsafe { lean_mk_array(lean_unsigned_to_nat(16), lean_box(0)) }
}

unsafe extern "C-unwind" fn empty_map() -> *mut lean_object {
    unsafe {
        let m = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(m, 0, lean_unsigned_to_nat(0));
        lean_ctor_set(m, 1, EMPTY_BUCKETS.get(empty_buckets));
        m
    }
}

unsafe extern "C-unwind" fn init_state() -> *mut lean_object {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, EMPTY_MAP.get(empty_map));
        lean_ctor_set(p, 1, lean_unsigned_to_nat(0));
        p
    }
}

/// `mkVarRename (new2old : Array Var) : VarRename`: `old2new[new2old[i]] := i` (`new2old`
/// borrowed). The loop state is the pair `(old2new, new)`, reused when exclusive.
fn mk_var_rename(new2old: *mut lean_object) -> *mut lean_object {
    unsafe {
        let mut b = INIT_STATE.get(init_state);
        for i in 0..lean_array_size(new2old) {
            let old2new = lean_ctor_get(b, 0);
            let new = lean_ctor_get(b, 1);
            let cell = if lean_is_exclusive(b) {
                Some(b)
            } else {
                lean_inc(new);
                lean_inc(old2new);
                lean_dec(b);
                None
            };
            let old = lean_array_uget_borrowed(new2old, i);
            lean_inc(new);
            lean_inc(old);
            let old2new = hash_map::insert(&NAT, old2new, old, new);
            let new2 = lean_nat_add(new, lean_box(1));
            lean_dec(new);
            b = cell.unwrap_or_else(|| lean_alloc_ctor(0, 2, 0));
            lean_ctor_set(b, 0, old2new);
            lean_ctor_set(b, 1, new2);
        }
        let r = lean_ctor_get(b, 0);
        lean_inc(r);
        lean_dec_ref(b);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_mkVarRename(
    new2old: *mut lean_object,
) -> *mut lean_object {
    const SYM: &str = "l_Lean_Meta_Grind_mkVarRename";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj1>(SYM)(new2old) };
    }
    port::object(
        MODULE,
        "Lean.Meta.Grind.mkVarRename",
        Shape::Full,
        &[],
        || mk_var_rename(new2old),
        || unsafe { port::original::<FnObj1>(SYM)(new2old) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Grind_mkVarRename___boxed(
    new2old: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_Meta_Grind_mkVarRename(new2old);
        lean_dec_ref(new2old);
        r
    }
}

/// `f x` for `f : VarRename` (`instCoeFunVarRenameForallVar` inlined: `f.map[x]?.getD 0`), as
/// the solvers' `renameVars` compile it: `f` and `x` borrowed.
pub(crate) unsafe fn rename(f: *mut lean_object, x: *mut lean_object) -> *mut lean_object {
    unsafe {
        let r = hash_map::get_opt(&NAT, f, x);
        if lean_is_scalar(r) {
            lean_unsigned_to_nat(0)
        } else {
            let v = lean_ctor_get(r, 0);
            lean_inc(v);
            lean_dec_ref_known(r, 1);
            v
        }
    }
}

/// What a solver's `renameVars` does with a constructor field.
#[derive(Clone, Copy)]
pub(crate) enum Field {
    /// Kept (a coefficient).
    Keep,
    /// A variable, renamed with [`rename`].
    Var,
    /// A subterm, renamed recursively.
    Rec,
}

/// `renameVars` on the constructor `e` (owned) with tag `tag` and the given fields, renamed in
/// field order (subterms with `rec`), rebuilt in `e`'s cell when it is exclusive.
pub(crate) unsafe fn rename_node(
    e: *mut lean_object,
    tag: u32,
    fields: &[Field],
    f: *mut lean_object,
    rec: unsafe fn(*mut lean_object, *mut lean_object) -> *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let mut vals = [std::ptr::null_mut(); 3];
        for (i, v) in vals.iter_mut().enumerate().take(fields.len()) {
            *v = lean_ctor_get(e, i as u32);
        }
        let cell = match fields.len() {
            1 => take::<1>(e).0,
            2 => take::<2>(e).0,
            _ => take::<3>(e).0,
        };
        for (i, field) in fields.iter().enumerate() {
            match field {
                Field::Keep => {}
                Field::Var => {
                    let r = rename(f, vals[i]);
                    lean_dec(vals[i]);
                    vals[i] = r;
                }
                Field::Rec => vals[i] = rec(vals[i], f),
            }
        }
        build(cell, tag, &vals[..fields.len()])
    }
}

/// `renameVars` on `.var x` (owned; constructor `tag`, one field): `.var (f x)`, or the
/// compiled module's static `.var 0` (`zero_var`) when `x` is not renamed, freeing the cell.
pub(crate) unsafe fn rename_var_node(
    e: *mut lean_object,
    tag: u32,
    f: *mut lean_object,
    zero_var: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let x = lean_ctor_get(e, 0);
        let cell = take::<1>(e).0;
        let r = hash_map::get_opt(&NAT, f, x);
        lean_dec(x);
        if lean_is_scalar(r) {
            if let Some(c) = cell {
                lean_del_object(c);
            }
            return zero_var;
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec_ref_known(r, 1);
        build(cell, tag, &[v])
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_VarRename, meta_initialize_Lean_Meta_Tactic_Grind_VarRename, initialize_Lean_Meta_Tactic_Grind_VarRename;
    imports: [
        Init_Data_Array_QSort: runtime_initialize_Init_Data_Array_QSort, initialize_Init_Data_Array_QSort,
        Std_Data_HashSet: runtime_initialize_Std_Data_HashSet, initialize_Std_Data_HashSet,
        Init_Data_Hashable: runtime_initialize_Init_Data_Hashable, initialize_Init_Data_Hashable,
    ];
    globals: [];
    aliases: [l_Lean_Meta_Grind_instAndThenVarCollector, l_Lean_Meta_Grind_instCoeFunVarRenameForallVar];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Grind_collectVar as *const (),
        &raw const l_Lean_Meta_Grind_instAndThenVarCollector as *const (),
        l_Lean_Meta_Grind_collectMapVars as *const (),
        l_Lean_Meta_Grind_collectMapVars___boxed as *const (),
        l_Lean_Meta_Grind_FoundVars_toArray as *const (),
        l_Lean_Meta_Grind_FoundVars_toArray___boxed as *const (),
        &raw const l_Lean_Meta_Grind_instCoeFunVarRenameForallVar as *const (),
        l_Lean_Meta_Grind_mkVarRename as *const (),
        l_Lean_Meta_Grind_mkVarRename___boxed as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_VarRename as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_VarRename as *const (),
        initialize_Lean_Meta_Tactic_Grind_VarRename as *const (),
    ]
}
