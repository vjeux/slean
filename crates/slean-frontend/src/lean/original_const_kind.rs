//! Port of Lean v4.36.0's `src/Lean/OriginalConstKind.lean` (Copyright Lean FRO, Apache 2.0): the
//! kind a declaration was originally declared with (`privateConstKindsExt`, a map declaration
//! extension created by the module's runtime initializer), `getOriginalConstKind?`,
//! `wasOriginallyDefn` and `wasOriginallyTheorem`.

use slean_leanobj::port;
use slean_leanobj::statics::{StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.OriginalConstKind";

type O = *mut lean_object;

unsafe extern "C" {
    // `Lean.Environment` / `Lean.EnvExtension` (not ported yet).
    fn l_Lean_Environment_setExporting(env: O, b: u8) -> O;
    fn l_Lean_Environment_contains(env: O, n: O, skip_realize: u8) -> u8;
    fn l_Lean_Environment_findAsync_x3f(env: O, n: O, skip_realize: u8) -> O;
    fn l_Lean_mkMapDeclarationExtension___redArg(name: O, async_mode: O, b: u8, export: O) -> O;
    fn l_Lean_MapDeclarationExtension_find_x3f___redArg(
        inh: O,
        ext: O,
        env: O,
        n: O,
        async_mode: O,
        b: u8,
    ) -> O;
}

const B0: SyncPtr = SyncPtr::boxed(0);

// `_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt`, the extension's name.
static PRIVATE_S: StaticString<9> = slean_leanobj::static_string!("_private");
static LEAN_S: StaticString<5> = slean_leanobj::static_string!("Lean");
static MODULE_S: StaticString<18> = slean_leanobj::static_string!("OriginalConstKind");
static EXT_S: StaticString<21> = slean_leanobj::static_string!("privateConstKindsExt");
static N1: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&PRIVATE_S)],
    [103, 214, 75, 80, 34, 198, 193, 153],
);
static N2: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&N1), SyncPtr::of(&LEAN_S)],
    [90, 18, 126, 130, 18, 214, 172, 143],
);
static N3: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&N2), SyncPtr::of(&MODULE_S)],
    [38, 35, 30, 26, 3, 124, 68, 19],
);
static N4: StaticCtor<2, 8> = StaticCtor::new(
    2,
    [SyncPtr::of(&N3), B0],
    [47, 229, 144, 138, 87, 216, 24, 80],
);
static N5: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&N4), SyncPtr::of(&LEAN_S)],
    [194, 180, 73, 87, 233, 249, 201, 103],
);
static EXT_NAME: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&N5), SyncPtr::of(&EXT_S)],
    [114, 164, 33, 147, 211, 59, 75, 212],
);

/// The `(name, kind)` pairs of a `NameMap` (borrowed), in order, pushed onto `acc` (owned).
fn fold_entries(mut acc: O, mut t: O) -> O {
    unsafe {
        // `Std.DTreeMap.Internal.Impl.foldl`: inner nodes are `inner size k v l r` (tag 0).
        while lean_obj_tag(t) == 0 {
            let k = lean_ctor_get(t, 1);
            let v = lean_ctor_get(t, 2);
            let l = lean_ctor_get(t, 3);
            let r = lean_ctor_get(t, 4);
            acc = fold_entries(acc, l);
            lean_inc(v);
            lean_inc(k);
            let p = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(p, 0, k);
            lean_ctor_set(p, 1, v);
            acc = lean_array_push(acc, p);
            t = r;
        }
        acc
    }
}

/// The entries of `entries` (borrowed) whose name `env` contains, the environment seen as
/// exporting when `exporting`; `env` and `acc` owned.
fn filter_contained(env: O, entries: O, acc: O, exporting: bool) -> O {
    unsafe {
        let mut acc = acc;
        for i in 0..lean_array_size(entries) {
            let e = lean_array_get_core(entries, i);
            let name = lean_ctor_get(e, 0);
            lean_inc_ref(env);
            let env = if exporting {
                l_Lean_Environment_setExporting(env, 1)
            } else {
                env
            };
            lean_inc(name);
            if l_Lean_Environment_contains(env, name, 0) != 0 {
                lean_inc(e);
                acc = lean_array_push(acc, e);
            }
        }
        lean_dec_ref(env);
        acc
    }
}

/// The extension's `exportEntriesFn`: `zero` (the fixed `0`) and `s` borrowed, `env` owned.
unsafe extern "C" fn export_entries(zero: O, env: O, s: O) -> O {
    unsafe {
        let all = fold_entries(lean_mk_empty_array_with_capacity(zero), s);
        let n = lean_array_get_size(all);
        let empty = lean_mk_empty_array_with_capacity(zero);
        let present = if lean_nat_dec_lt(zero, n) == 0 {
            lean_dec_ref(all);
            empty
        } else {
            lean_inc_ref(env);
            let r = filter_contained(env, all, empty, false);
            lean_dec_ref(all);
            r
        };
        let m = lean_array_get_size(present);
        let empty = lean_mk_empty_array_with_capacity(zero);
        let exported = if lean_nat_dec_lt(zero, m) == 0 {
            lean_dec_ref(env);
            empty
        } else {
            filter_contained(env, present, empty, true)
        };
        lean_inc_ref(exported);
        let r = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(r, 0, exported);
        lean_ctor_set(r, 1, exported);
        lean_ctor_set(r, 2, present);
        r
    }
}

unsafe extern "C" fn export_entries_boxed(zero: O, env: O, s: O) -> O {
    unsafe {
        let r = export_entries(zero, env, s);
        lean_dec(s);
        lean_dec(zero);
        r
    }
}

static EXPORT_ENTRIES: StaticClosure<1> =
    StaticClosure::with_fixed(export_entries_boxed as *const c_void, 3, [B0]);

/// `builtin_initialize privateConstKindsExt ← mkMapDeclarationExtension (asyncMode := .sync)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2_()
-> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            EXT_NAME.get(),
            lean_box(0),
            0,
            EXPORT_ENTRIES.get(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2_()
    }
}

/// `privateConstKindsExt`.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt: O =
    std::ptr::null_mut();

/// `getOriginalConstKind? env declName`: both owned.
fn get_original_const_kind(env: O, name: O) -> O {
    unsafe {
        lean_inc(name);
        lean_inc_ref(env);
        let found = l_Lean_MapDeclarationExtension_find_x3f___redArg(
            lean_box(0),
            l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt,
            env,
            name,
            lean_box(1),
            0,
        );
        if lean_obj_tag(found) != 0 {
            lean_dec(name);
            lean_dec_ref(env);
            return found;
        }
        let info =
            l_Lean_Environment_findAsync_x3f(l_Lean_Environment_setExporting(env, 0), name, 0);
        if lean_obj_tag(info) == 0 {
            return found;
        }
        let val = lean_ctor_get(info, 0);
        let cell = if lean_is_exclusive(info) {
            Some(info)
        } else {
            lean_inc(val);
            lean_dec(info);
            None
        };
        let kind = lean_ctor_get_uint8(val, (size_of::<*const lean_object>() * 3) as u32);
        lean_dec(val);
        let k = lean_box(kind as usize);
        match cell {
            Some(c) => {
                lean_ctor_set(c, 0, k);
                c
            }
            None => {
                let c = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(c, 0, k);
                c
            }
        }
    }
}

type FnObj2 = unsafe extern "C" fn(O, O) -> O;
type FnU8x2 = unsafe extern "C" fn(O, O) -> u8;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getOriginalConstKind_x3f(env: O, name: O) -> O {
    const SYM: &str = "l_Lean_getOriginalConstKind_x3f";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>(SYM)(env, name) };
    }
    port::object(
        MODULE,
        "Lean.getOriginalConstKind?",
        slean_leanobj::crosscheck::Shape::Full,
        &[env, name],
        || get_original_const_kind(env, name),
        || unsafe { port::original::<FnObj2>(SYM)(env, name) },
    )
}

/// Whether the original kind is `kind` (`ConstantKind`: `defn` 0, `thm` 1); both owned.
fn was_originally(env: O, name: O, kind: usize) -> u8 {
    unsafe {
        let k = l_Lean_getOriginalConstKind_x3f(env, name);
        if lean_obj_tag(k) == 0 {
            return 0;
        }
        let v = lean_ctor_get(k, 0);
        lean_inc(v);
        lean_dec_ref(k);
        let r = lean_unbox(v) == kind;
        lean_dec(v);
        r as u8
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_wasOriginallyDefn(env: O, name: O) -> u8 {
    const SYM: &str = "l_Lean_wasOriginallyDefn";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8x2>(SYM)(env, name) };
    }
    port::scalar(
        MODULE,
        "Lean.wasOriginallyDefn",
        &[env, name],
        || was_originally(env, name, 0),
        || unsafe { port::original::<FnU8x2>(SYM)(env, name) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_wasOriginallyDefn___boxed(env: O, name: O) -> O {
    lean_box(unsafe { l_Lean_wasOriginallyDefn(env, name) } as usize)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_wasOriginallyTheorem(env: O, name: O) -> u8 {
    const SYM: &str = "l_Lean_wasOriginallyTheorem";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8x2>(SYM)(env, name) };
    }
    port::scalar(
        MODULE,
        "Lean.wasOriginallyTheorem",
        &[env, name],
        || was_originally(env, name, 1),
        || unsafe { port::original::<FnU8x2>(SYM)(env, name) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_wasOriginallyTheorem___boxed(env: O, name: O) -> O {
    lean_box(unsafe { l_Lean_wasOriginallyTheorem(env, name) } as usize)
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_OriginalConstKind, meta_initialize_Lean_OriginalConstKind, initialize_Lean_OriginalConstKind;
    imports: [
        Lean_Environment: runtime_initialize_Lean_Environment, initialize_Lean_Environment,
        Lean_EnvExtension: runtime_initialize_Lean_EnvExtension, initialize_Lean_EnvExtension,
    ];
    globals: [l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt];
    aliases: [];
    runtime: |_| unsafe {
        let res = l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2_();
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt = lean_io_result_get_value(res);
        lean_mark_persistent(l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt);
        lean_dec_ref(res);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2_ as *const (),
        l___private_Lean_OriginalConstKind_0__Lean_initFn_00___x40_Lean_OriginalConstKind_661381987____hygCtx___hyg_2____boxed as *const (),
        &raw const l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt as *const (),
        l_Lean_getOriginalConstKind_x3f as *const (),
        l_Lean_wasOriginallyDefn as *const (),
        l_Lean_wasOriginallyDefn___boxed as *const (),
        l_Lean_wasOriginallyTheorem as *const (),
        l_Lean_wasOriginallyTheorem___boxed as *const (),
        runtime_initialize_Lean_OriginalConstKind as *const (),
        meta_initialize_Lean_OriginalConstKind as *const (),
        initialize_Lean_OriginalConstKind as *const (),
    ]
}
