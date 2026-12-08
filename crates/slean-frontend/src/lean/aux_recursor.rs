//! Port of Lean v4.36.0's `src/Lean/AuxRecursor.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the names and tags of auxiliary recursors (`casesOn`, `recOn`, `brecOn`, `below`), sparse
//! `casesOn`s, and the no-confusion shape information (`auxRecExt`, `sparseCasesOnExt`,
//! `noConfusionExt`, created by the module's runtime initializer).

use super::map_decl_ext::{Empty, default_export_entries};
use slean_leanobj::compiled::O;
use slean_leanobj::entry;
use slean_leanobj::statics::{
    ObjOnce, StaticArray, StaticClosure, StaticCtor, StaticString, SyncPtr,
};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.AuxRecursor";

unsafe extern "C" {
    // `Lean.EnvExtension`, `Init` (not ported / stays Lean).
    fn l_Lean_Name_str___override(n: O, s: O) -> O;
    fn l_Lean_mkTagDeclarationExtension(name: O, async_mode: O, log_writes: u8) -> O;
    fn l_Lean_TagDeclarationExtension_tag(ext: O, env: O, n: O) -> O;
    fn l_Lean_TagDeclarationExtension_isTagged(ext: O, env: O, n: O, async_mode: O) -> u8;
    fn l_Lean_mkMapDeclarationExtension___redArg(
        name: O,
        async_mode: O,
        log_writes: u8,
        export: O,
    ) -> O;
    fn l_Lean_MapDeclarationExtension_insert___redArg(ext: O, env: O, n: O, v: O, b: u8) -> O;
    fn l_Lean_MapDeclarationExtension_contains___redArg(
        inh: O,
        ext: O,
        env: O,
        n: O,
        async_mode: O,
    ) -> u8;
    fn l_Lean_MapDeclarationExtension_find_x3f___redArg(
        inh: O,
        ext: O,
        env: O,
        n: O,
        async_mode: O,
        b: u8,
    ) -> O;
    fn l_mkPanicMessageWithDecl(module: O, decl: O, line: O, col: O, msg: O) -> O;
}

const B0: SyncPtr = SyncPtr::boxed(0);

macro_rules! suffix {
    ($s:ident, $global:ident, $text:literal) => {
        static $s: StaticString<{ $text.len() + 1 }> = slean_leanobj::static_string!($text);
        #[unsafe(no_mangle)]
        pub static mut $global: SyncPtr = SyncPtr::of(&$s);
    };
}

suffix!(CASES_ON_S, l_Lean_casesOnSuffix, "casesOn");
suffix!(REC_ON_S, l_Lean_recOnSuffix, "recOn");
suffix!(BREC_ON_S, l_Lean_brecOnSuffix, "brecOn");
suffix!(BELOW_S, l_Lean_belowSuffix, "below");

fn global(g: *const SyncPtr) -> O {
    unsafe { (*g).get() }
}

entry!(MODULE, "Lean.mkCasesOnName", fn l_Lean_mkCasesOnName(n: O) -> O, owned [n],
    l_Lean_Name_str___override(n, global(&raw const l_Lean_casesOnSuffix)));
entry!(MODULE, "Lean.mkRecOnName", fn l_Lean_mkRecOnName(n: O) -> O, owned [n],
    l_Lean_Name_str___override(n, global(&raw const l_Lean_recOnSuffix)));
entry!(MODULE, "Lean.mkBRecOnName", fn l_Lean_mkBRecOnName(n: O) -> O, owned [n],
    l_Lean_Name_str___override(n, global(&raw const l_Lean_brecOnSuffix)));
entry!(MODULE, "Lean.mkBelowName", fn l_Lean_mkBelowName(n: O) -> O, owned [n],
    l_Lean_Name_str___override(n, global(&raw const l_Lean_belowSuffix)));

// Names.
static LEAN_S: StaticString<5> = slean_leanobj::static_string!("Lean");
static LEAN_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&LEAN_S)],
    [70, 193, 83, 126, 233, 67, 208, 165],
);
static AUX_REC_EXT_S: StaticString<10> = slean_leanobj::static_string!("auxRecExt");
static AUX_REC_EXT_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&LEAN_N), SyncPtr::of(&AUX_REC_EXT_S)],
    [105, 237, 166, 221, 148, 106, 49, 53],
);
static NO_CONFUSION_EXT_S: StaticString<15> = slean_leanobj::static_string!("noConfusionExt");
static NO_CONFUSION_EXT_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&LEAN_N), SyncPtr::of(&NO_CONFUSION_EXT_S)],
    [42, 4, 193, 241, 26, 143, 160, 211],
);
static PRIVATE_S: StaticString<9> = slean_leanobj::static_string!("_private");
static AUX_RECURSOR_S: StaticString<12> = slean_leanobj::static_string!("AuxRecursor");
static SPARSE_S: StaticString<17> = slean_leanobj::static_string!("sparseCasesOnExt");
static P1: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&PRIVATE_S)],
    [103, 214, 75, 80, 34, 198, 193, 153],
);
static P2: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&P1), SyncPtr::of(&LEAN_S)],
    [90, 18, 126, 130, 18, 214, 172, 143],
);
static P3: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&P2), SyncPtr::of(&AUX_RECURSOR_S)],
    [243, 71, 92, 208, 56, 190, 224, 113],
);
static P4: StaticCtor<2, 8> = StaticCtor::new(
    2,
    [SyncPtr::of(&P3), B0],
    [94, 87, 119, 208, 23, 13, 32, 194],
);
static P5: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&P4), SyncPtr::of(&LEAN_S)],
    [167, 145, 139, 114, 135, 121, 7, 142],
);
static SPARSE_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&P5), SyncPtr::of(&SPARSE_S)],
    [192, 252, 121, 117, 134, 106, 159, 193],
);
static EQ_S: StaticString<3> = slean_leanobj::static_string!("Eq");
static EQ_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&EQ_S)],
    [143, 37, 101, 248, 9, 246, 191, 223],
);
static NDREC_S: StaticString<6> = slean_leanobj::static_string!("ndrec");
static NDREC_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&EQ_N), SyncPtr::of(&NDREC_S)],
    [115, 164, 251, 202, 217, 58, 77, 179],
);
static NDREC_SYMM_S: StaticString<11> = slean_leanobj::static_string!("ndrec_symm");
static NDREC_SYMM_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&EQ_N), SyncPtr::of(&NDREC_SYMM_S)],
    [71, 160, 179, 99, 219, 64, 47, 167],
);
static NDREC_ON_S: StaticString<8> = slean_leanobj::static_string!("ndrecOn");
static NDREC_ON_N: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&EQ_N), SyncPtr::of(&NDREC_ON_S)],
    [74, 212, 24, 249, 139, 157, 15, 213],
);

/// `.async .mainEnv`.
static ASYNC_MAIN_ENV: StaticCtor<0, 8> = StaticCtor::new(3, [], [0; 8]);

/// `builtin_initialize auxRecExt ← mkTagDeclarationExtension (asyncMode := .async .mainEnv) (logWrites := true)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2_()
-> O {
    unsafe { l_Lean_mkTagDeclarationExtension(AUX_REC_EXT_N.get(), ASYNC_MAIN_ENV.get(), 1) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2_()
    }
}

#[unsafe(no_mangle)]
pub static mut l_Lean_auxRecExt: O = std::ptr::null_mut();

/// The `asyncMode` of a declaration extension (`ext.toEnvExtension.asyncMode`), borrowed.
fn async_mode(ext: O) -> O {
    unsafe { lean_ctor_get(lean_ctor_get(ext, 0), 2) }
}

entry!(MODULE, "Lean.markAuxRecursor", fn l_Lean_markAuxRecursor(env: O, n: O) -> O, unchecked,
    l_Lean_TagDeclarationExtension_tag(l_Lean_auxRecExt, env, n));

/// `isAuxRecursor env declName`: both owned.
fn is_aux_recursor(env: O, n: O) -> u8 {
    unsafe {
        let ext = l_Lean_auxRecExt;
        lean_inc(n);
        let r = if l_Lean_TagDeclarationExtension_isTagged(ext, env, n, async_mode(ext)) != 0 {
            1
        } else if lean_name_eq(n, NDREC_N.get()) != 0 {
            1
        } else if lean_name_eq(n, NDREC_SYMM_N.get()) != 0 {
            1
        } else {
            lean_name_eq(n, NDREC_ON_N.get())
        };
        lean_dec(n);
        r
    }
}

entry!(MODULE, "Lean.isAuxRecursor", fn l_Lean_isAuxRecursor(env: O, n: O) -> u8, owned [env, n], is_aux_recursor(env, n));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isAuxRecursor___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isAuxRecursor(env, n) } as usize)
}

static UNDERSCORE: StaticString<2> = slean_leanobj::static_string!("_");

/// `isAuxRecursorWithSuffix env declName suffix`: all owned.
fn is_aux_recursor_with_suffix(env: O, n: O, suffix: O) -> u8 {
    unsafe {
        if lean_obj_tag(n) != 1 {
            lean_dec_ref(suffix);
            lean_dec(n);
            lean_dec_ref(env);
            return 0;
        }
        let s = lean_ctor_get(n, 1);
        if lean_string_dec_eq(s, suffix) != 0 {
            lean_dec_ref(suffix);
            return l_Lean_isAuxRecursor(env, n);
        }
        // `s.startsWith s!"{suffix}_"`.
        let prefix = lean_string_append(suffix, UNDERSCORE.get());
        let s_size = lean_string_utf8_byte_size(s);
        let p_size = lean_string_utf8_byte_size(prefix);
        if lean_nat_dec_le(p_size, s_size) == 0 {
            lean_dec_ref(prefix);
            lean_dec_ref(n);
            lean_dec_ref(env);
            return 0;
        }
        let zero = lean_unsigned_to_nat(0);
        let starts = lean_string_memcmp(s, prefix, zero, zero, p_size);
        lean_dec_ref(prefix);
        if starts == 0 {
            lean_dec_ref(n);
            lean_dec_ref(env);
            return 0;
        }
        l_Lean_isAuxRecursor(env, n)
    }
}

entry!(MODULE, "Lean.isAuxRecursorWithSuffix",
    fn l_Lean_isAuxRecursorWithSuffix(env: O, n: O, suffix: O) -> u8, owned [env, n, suffix],
    is_aux_recursor_with_suffix(env, n, suffix));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isAuxRecursorWithSuffix___boxed(env: O, n: O, suffix: O) -> O {
    lean_box(unsafe { l_Lean_isAuxRecursorWithSuffix(env, n, suffix) } as usize)
}

entry!(MODULE, "Lean.isCasesOnRecursor", fn l_Lean_isCasesOnRecursor(env: O, n: O) -> u8, owned [env, n],
    l_Lean_isAuxRecursorWithSuffix(env, n, global(&raw const l_Lean_casesOnSuffix)));
entry!(MODULE, "Lean.isRecOnRecursor", fn l_Lean_isRecOnRecursor(env: O, n: O) -> u8, owned [env, n],
    l_Lean_isAuxRecursorWithSuffix(env, n, global(&raw const l_Lean_recOnSuffix)));
entry!(MODULE, "Lean.isBRecOnRecursor", fn l_Lean_isBRecOnRecursor(env: O, n: O) -> u8, owned [env, n],
    l_Lean_isAuxRecursorWithSuffix(env, n, global(&raw const l_Lean_brecOnSuffix)));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isCasesOnRecursor___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isCasesOnRecursor(env, n) } as usize)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isRecOnRecursor___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isRecOnRecursor(env, n) } as usize)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isBRecOnRecursor___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isBRecOnRecursor(env, n) } as usize)
}

/// `private builtin_initialize sparseCasesOnExt ← mkTagDeclarationExtension (asyncMode := .async .mainEnv) (logWrites := true)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2_()
-> O {
    unsafe { l_Lean_mkTagDeclarationExtension(SPARSE_N.get(), ASYNC_MAIN_ENV.get(), 1) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2_()
    }
}

#[unsafe(no_mangle)]
pub static mut l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt: O = std::ptr::null_mut();

entry!(MODULE, "Lean.markSparseCasesOn", fn l_Lean_markSparseCasesOn(env: O, n: O) -> O, unchecked,
    l_Lean_TagDeclarationExtension_tag(l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt, env, n));

/// `isSparseCasesOn env declName`: both owned.
fn is_sparse_cases_on(env: O, n: O) -> u8 {
    unsafe {
        let ext = l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt;
        l_Lean_TagDeclarationExtension_isTagged(ext, env, n, async_mode(ext))
    }
}

entry!(MODULE, "Lean.isSparseCasesOn", fn l_Lean_isSparseCasesOn(env: O, n: O) -> u8, owned [env, n],
    is_sparse_cases_on(env, n));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isSparseCasesOn___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isSparseCasesOn(env, n) } as usize)
}

/// `isCasesOnLike env declName`: both owned.
fn is_cases_on_like(env: O, n: O) -> u8 {
    unsafe {
        lean_inc(n);
        lean_inc_ref(env);
        if l_Lean_isCasesOnRecursor(env, n) != 0 {
            lean_dec(n);
            lean_dec_ref(env);
            1
        } else {
            l_Lean_isSparseCasesOn(env, n)
        }
    }
}

entry!(MODULE, "Lean.isCasesOnLike", fn l_Lean_isCasesOnLike(env: O, n: O) -> u8, owned [env, n], is_cases_on_like(env, n));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isCasesOnLike___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isCasesOnLike(env, n) } as usize)
}

// `NoConfusionInfo`: regular (arity, lhs, rhs) 0, perCtor (arity, fields) 1.

slean_leanobj::ctor_elims! {
    fields: [3, 2];
    ctor_idx: l_Lean_NoConfusionInfo_ctorIdx___impl, l_Lean_NoConfusionInfo_ctorIdx___impl___boxed;
    ctor_elim: l_Lean_NoConfusionInfo_ctorElim___redArg, l_Lean_NoConfusionInfo_ctorElim, l_Lean_NoConfusionInfo_ctorElim___boxed;
    elims: [
        l_Lean_NoConfusionInfo_regular_elim___redArg, l_Lean_NoConfusionInfo_regular_elim;
        l_Lean_NoConfusionInfo_perCtor_elim___redArg, l_Lean_NoConfusionInfo_perCtor_elim;
    ];
}

/// `default : NoConfusionInfo` (`.regular 0 0 0`).
static NO_CONFUSION_DEFAULT: StaticCtor<3, 0> = StaticCtor::new(0, [B0, B0, B0], []);

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedNoConfusionInfo_default: SyncPtr =
    SyncPtr::of(&NO_CONFUSION_DEFAULT);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedNoConfusionInfo: SyncPtr = SyncPtr::of(&NO_CONFUSION_DEFAULT);

fn no_confusion_default() -> O {
    global(&raw const l_Lean_instInhabitedNoConfusionInfo_default)
}

entry!(MODULE, "Lean.NoConfusionInfo.arity", fn l_Lean_NoConfusionInfo_arity(x: O) -> O, owned [], {
    let a = lean_ctor_get(x, 0);
    lean_inc(a);
    a
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_NoConfusionInfo_arity___boxed(x: O) -> O {
    unsafe {
        let r = l_Lean_NoConfusionInfo_arity(x);
        lean_dec_ref(x);
        r
    }
}

static EMPTY_ENTRIES: StaticArray<0> = StaticArray::new([]);
static EMPTY_FILTERED: StaticArray<0> = StaticArray::new([]);

/// `noConfusionExt`'s `exportEntriesFn` (the default one, inlined): `env` owned, `s` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_(
    env: O,
    s: O,
) -> O {
    default_export_entries(
        env,
        s,
        Empty::Static {
            entries: EMPTY_ENTRIES.get(),
            filtered: EMPTY_FILTERED.get(),
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed(
    env: O,
    s: O,
) -> O {
    unsafe {
        let r = l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_(env, s);
        lean_dec(s);
        r
    }
}

static EXPORT_ENTRIES: StaticClosure = StaticClosure::new(
    l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed as *const c_void,
    2,
);

/// `builtin_initialize noConfusionExt ← mkMapDeclarationExtension (asyncMode := .mainOnly) (logWrites := true)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_()
-> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            NO_CONFUSION_EXT_N.get(),
            lean_box(2),
            1,
            EXPORT_ENTRIES.get(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_()
    }
}

#[unsafe(no_mangle)]
pub static mut l_Lean_noConfusionExt: O = std::ptr::null_mut();

// The specializations the compiled module exports for its export function's loops.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0_spec__0(
    init: O,
    t: O,
) -> O {
    super::map_decl_ext::fold_entries(init, t)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0_spec__0___boxed(
    init: O,
    t: O,
) -> O {
    unsafe {
        let r = super::map_decl_ext::fold_entries(init, t);
        lean_dec(t);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0(
    init: O,
    t: O,
) -> O {
    super::map_decl_ext::fold_entries(init, t)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0___boxed(
    init: O,
    t: O,
) -> O {
    unsafe {
        let r = super::map_decl_ext::fold_entries(init, t);
        lean_dec(t);
        r
    }
}

/// `as[i:stop]` filtered by `env.contains` (through the exporting view when `exporting`) onto
/// `b`: `env` and `b` owned, `as` borrowed (the compiled loop starts at `i`).
fn filter_from(env: O, as_: O, i: usize, stop: usize, mut b: O, exporting: bool) -> O {
    unsafe {
        for k in i..stop {
            let e = lean_array_get_core(as_, k);
            let name = lean_ctor_get(e, 0);
            lean_inc_ref(env);
            let view = if exporting {
                l_Lean_Environment_setExporting(env, 1)
            } else {
                env
            };
            lean_inc(name);
            if l_Lean_Environment_contains(view, name, 0) != 0 {
                lean_inc(e);
                b = lean_array_push(b, e);
            }
        }
        lean_dec_ref(env);
        b
    }
}

unsafe extern "C" {
    fn l_Lean_Environment_setExporting(env: O, b: u8) -> O;
    fn l_Lean_Environment_contains(env: O, n: O, skip_realize: u8) -> u8;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__1(
    env: O,
    as_: O,
    i: usize,
    stop: usize,
    b: O,
) -> O {
    filter_from(env, as_, i, stop, b, true)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__1___boxed(
    env: O,
    as_: O,
    i: O,
    stop: O,
    b: O,
) -> O {
    unsafe {
        let i_ = lean_unbox_usize(i);
        lean_dec(i);
        let stop_ = lean_unbox_usize(stop);
        lean_dec(stop);
        let r = filter_from(env, as_, i_, stop_, b, true);
        lean_dec_ref(as_);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__2(
    env: O,
    as_: O,
    i: usize,
    stop: usize,
    b: O,
) -> O {
    filter_from(env, as_, i, stop, b, false)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__2___boxed(
    env: O,
    as_: O,
    i: O,
    stop: O,
    b: O,
) -> O {
    unsafe {
        let i_ = lean_unbox_usize(i);
        lean_dec(i);
        let stop_ = lean_unbox_usize(stop);
        lean_dec(stop);
        let r = filter_from(env, as_, i_, stop_, b, false);
        lean_dec_ref(as_);
        r
    }
}

entry!(MODULE, "Lean.markNoConfusion", fn l_Lean_markNoConfusion(env: O, n: O, info: O) -> O, unchecked,
    l_Lean_MapDeclarationExtension_insert___redArg(l_Lean_noConfusionExt, env, n, info, 0));

entry!(MODULE, "Lean.isNoConfusion", fn l_Lean_isNoConfusion(env: O, n: O) -> u8, owned [env, n], {
    let ext = l_Lean_noConfusionExt;
    l_Lean_MapDeclarationExtension_contains___redArg(no_confusion_default(), ext, env, n, async_mode(ext))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isNoConfusion___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_isNoConfusion(env, n) } as usize)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_panic___at___00Lean_getNoConfusionInfo_spec__0(msg: O) -> O {
    unsafe { lean_panic_fn_borrowed(no_confusion_default(), msg) }
}

static OPTION_MODULE: StaticString<26> = slean_leanobj::static_string!("Init.Data.Option.BasicAux");
static OPTION_GET: StaticString<12> = slean_leanobj::static_string!("Option.get!");
static VALUE_IS_NONE: StaticString<14> = slean_leanobj::static_string!("value is none");
static GET_PANIC_MSG: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn get_panic_msg() -> O {
    unsafe {
        l_mkPanicMessageWithDecl(
            OPTION_MODULE.get(),
            OPTION_GET.get(),
            lean_unsigned_to_nat(22),
            lean_unsigned_to_nat(14),
            VALUE_IS_NONE.get(),
        )
    }
}

/// `getNoConfusionInfo env n` (`(noConfusionExt.find? env n).get!`): both owned.
fn get_no_confusion_info(env: O, n: O) -> O {
    unsafe {
        let ext = l_Lean_noConfusionExt;
        let r = l_Lean_MapDeclarationExtension_find_x3f___redArg(
            no_confusion_default(),
            ext,
            env,
            n,
            async_mode(ext),
            0,
        );
        if lean_obj_tag(r) == 0 {
            return l_panic___at___00Lean_getNoConfusionInfo_spec__0(
                GET_PANIC_MSG.get(get_panic_msg),
            );
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec_ref(r);
        v
    }
}

entry!(MODULE, "Lean.getNoConfusionInfo", fn l_Lean_getNoConfusionInfo(env: O, n: O) -> O, owned [env, n],
    get_no_confusion_info(env, n));

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_AuxRecursor, meta_initialize_Lean_AuxRecursor, initialize_Lean_AuxRecursor;
    imports: [
        Lean_EnvExtension: runtime_initialize_Lean_EnvExtension, initialize_Lean_EnvExtension,
        Init_Data_String_TakeDrop: runtime_initialize_Init_Data_String_TakeDrop, initialize_Init_Data_String_TakeDrop,
    ];
    globals: [l_Lean_auxRecExt, l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt, l_Lean_noConfusionExt];
    aliases: [
        l_Lean_casesOnSuffix,
        l_Lean_recOnSuffix,
        l_Lean_brecOnSuffix,
        l_Lean_belowSuffix,
        l_Lean_instInhabitedNoConfusionInfo_default,
        l_Lean_instInhabitedNoConfusionInfo,
    ];
    runtime: |_| unsafe {
        type Init = unsafe extern "C" fn() -> O;
        let steps: [(Init, *mut O); 3] = [
            (
                l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2_,
                &raw mut l_Lean_auxRecExt,
            ),
            (
                l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2_,
                &raw mut l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt,
            ),
            (
                l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_,
                &raw mut l_Lean_noConfusionExt,
            ),
        ];
        for (init, global) in steps {
            let res = init();
            if lean_io_result_is_error(res) {
                return Some(res);
            }
            *global = lean_io_result_get_value(res);
            lean_mark_persistent(*global);
            lean_dec_ref(res);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        &raw const l_Lean_casesOnSuffix as *const (),
        &raw const l_Lean_recOnSuffix as *const (),
        &raw const l_Lean_brecOnSuffix as *const (),
        &raw const l_Lean_belowSuffix as *const (),
        l_Lean_mkCasesOnName as *const (),
        l_Lean_mkRecOnName as *const (),
        l_Lean_mkBRecOnName as *const (),
        l_Lean_mkBelowName as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2_ as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_4193738739____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_auxRecExt as *const (),
        l_Lean_markAuxRecursor as *const (),
        l_Lean_isAuxRecursor as *const (),
        l_Lean_isAuxRecursor___boxed as *const (),
        l_Lean_isAuxRecursorWithSuffix as *const (),
        l_Lean_isAuxRecursorWithSuffix___boxed as *const (),
        l_Lean_isCasesOnRecursor as *const (),
        l_Lean_isCasesOnRecursor___boxed as *const (),
        l_Lean_isRecOnRecursor as *const (),
        l_Lean_isRecOnRecursor___boxed as *const (),
        l_Lean_isBRecOnRecursor as *const (),
        l_Lean_isBRecOnRecursor___boxed as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2_ as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_163548097____hygCtx___hyg_2____boxed as *const (),
        &raw const l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt as *const (),
        l_Lean_markSparseCasesOn as *const (),
        l_Lean_isSparseCasesOn as *const (),
        l_Lean_isSparseCasesOn___boxed as *const (),
        l_Lean_isCasesOnLike as *const (),
        l_Lean_isCasesOnLike___boxed as *const (),
        l_Lean_NoConfusionInfo_ctorIdx___impl as *const (),
        l_Lean_NoConfusionInfo_ctorIdx___impl___boxed as *const (),
        l_Lean_NoConfusionInfo_ctorElim___redArg as *const (),
        l_Lean_NoConfusionInfo_ctorElim as *const (),
        l_Lean_NoConfusionInfo_ctorElim___boxed as *const (),
        l_Lean_NoConfusionInfo_regular_elim___redArg as *const (),
        l_Lean_NoConfusionInfo_regular_elim as *const (),
        l_Lean_NoConfusionInfo_perCtor_elim___redArg as *const (),
        l_Lean_NoConfusionInfo_perCtor_elim as *const (),
        &raw const l_Lean_instInhabitedNoConfusionInfo_default as *const (),
        &raw const l_Lean_instInhabitedNoConfusionInfo as *const (),
        l_Lean_NoConfusionInfo_arity as *const (),
        l_Lean_NoConfusionInfo_arity___boxed as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_ as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn___lam__0_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2_ as *const (),
        l___private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_noConfusionExt as *const (),
        l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0_spec__0 as *const (),
        l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0_spec__0___boxed as *const (),
        l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0 as *const (),
        l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__0___boxed as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__1 as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__1___boxed as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__2 as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_AuxRecursor_0__Lean_initFn_00___x40_Lean_AuxRecursor_3873369295____hygCtx___hyg_2__spec__2___boxed as *const (),
        l_Lean_markNoConfusion as *const (),
        l_Lean_isNoConfusion as *const (),
        l_Lean_isNoConfusion___boxed as *const (),
        l_panic___at___00Lean_getNoConfusionInfo_spec__0 as *const (),
        l_Lean_getNoConfusionInfo as *const (),
        runtime_initialize_Lean_AuxRecursor as *const (),
        meta_initialize_Lean_AuxRecursor as *const (),
        initialize_Lean_AuxRecursor as *const (),
    ]
}
