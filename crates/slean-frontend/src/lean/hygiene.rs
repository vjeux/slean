//! Port of Lean v4.36.0's `src/Lean/Hygiene.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the `Unhygienic` quotation monad, inaccessible user names (`x✝`, `x✝¹`, `x._inaccessible_1`),
//! the `pp.sanitizeNames` option, and the name sanitizer the pretty printer runs.
//!
//! The sanitizer runs while messages are pretty-printed inside `MetaM`, so it allocates where the
//! compiled module does, reusing the state and pair cells it is given when they are exclusive.

use slean_leanobj::port;
use slean_leanobj::statics::{ObjOnce, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Hygiene";

type O = *mut lean_object;

unsafe extern "C" {
    // `Init` (stays Lean): the `Id` and `StateT`/`ReaderT` monad instances `Unhygienic` is built from.
    fn l_Id_instMonad___lam__0(a: O, b: O, c: O, d: O) -> O;
    fn l_Id_instMonad___lam__1___boxed(a: O, b: O, c: O, d: O) -> O;
    fn l_Id_instMonad___lam__2___boxed(a: O, b: O) -> O;
    fn l_Id_instMonad___lam__3(a: O, b: O, c: O, d: O) -> O;
    fn l_Id_instMonad___lam__4___boxed(a: O, b: O, c: O, d: O) -> O;
    fn l_Id_instMonad___lam__5___boxed(a: O, b: O, c: O, d: O) -> O;
    fn l_Id_instMonad___lam__6(a: O, b: O, c: O, d: O) -> O;
    fn l_StateT_instMonad___redArg___lam__1(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_StateT_instMonad___redArg___lam__4(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_StateT_instMonad___redArg___lam__7(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_StateT_instMonad___redArg___lam__9(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_StateT_map(a: O, b: O, c: O, d: O, e: O, f: O, g: O, h: O) -> O;
    fn l_StateT_pure(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_StateT_bind(a: O, b: O, c: O, d: O, e: O, f: O, g: O, h: O) -> O;
    fn l_ReaderT_read___boxed(a: O, b: O, c: O, d: O) -> O;
    fn l_ReaderT_pure___boxed(a: O, b: O, c: O, d: O, e: O, f: O) -> O;
    fn l_ReaderT_bind___boxed(a: O, b: O, c: O, d: O, e: O, f: O, g: O, h: O) -> O;
    static l_Lean_firstFrontendMacroScope: O;
    fn l_Lean_Name_num___override(p: O, i: O) -> O;
    fn l_Lean_Name_append(a: O, b: O) -> O;
    fn l_Nat_toSuperscriptString(n: O) -> O;
    fn lean_name_append_after(n: O, s: O) -> O;
    fn l_Lean_Name_eraseMacroScopes(n: O) -> O;
    fn l_Lean_Name_hasMacroScopes(n: O) -> u8;
    fn l_Lean_mkIdentFrom(stx: O, n: O, canonical: u8) -> O;
    // Compiled Lean (not ported yet).
    fn l_Lean_Std_Format_getUnicode(o: O) -> u8;
    fn l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(
        m: O,
        k: O,
    ) -> O;
    fn l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(
        k: O,
        m: O,
    ) -> u8;
    fn l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(
        k: O,
        v: O,
        m: O,
    ) -> O;
    fn lean_register_option(name: O, decl: O) -> O;
}

// ---------------------------------------------------------------------------------------------
// Small helpers for the compiled code's cell reuse.

/// A pair `(a, b)` (`Prod.mk`, also `StateM` results).
unsafe fn pair(a: O, b: O) -> O {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, a);
        lean_ctor_set(p, 1, b);
        p
    }
}

/// `NameSanitizerState.mk options nameStem2Idx userName2Sanitized`.
unsafe fn state(options: O, stem2idx: O, user2san: O) -> O {
    unsafe {
        let s = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(s, 0, options);
        lean_ctor_set(s, 1, stem2idx);
        lean_ctor_set(s, 2, user2san);
        s
    }
}

/// A one-field IO result with tag `tag`, in `reuse` when there is one.
unsafe fn io_result(reuse: Option<O>, tag: u8, v: O) -> O {
    unsafe {
        match reuse {
            Some(r) => {
                lean_ctor_set_tag(r, tag);
                lean_ctor_set(r, 0, v);
                r
            }
            None => {
                let r = lean_alloc_ctor(tag as u32, 1, 0);
                lean_ctor_set(r, 0, v);
                r
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `Unhygienic` and its `MonadQuotation` instance.

/// `getRef`'s continuation `fun ctx => pure ctx.ref`: `ctx` owned (its cell becomes the result
/// pair when exclusive), the reader argument borrowed, `s` owned.
unsafe extern "C" fn get_ref_k(ctx: O, _r: O, s: O) -> O {
    unsafe {
        let r = lean_ctor_get(ctx, 0);
        if lean_is_exclusive(ctx) {
            lean_dec(lean_ctor_get(ctx, 1));
            lean_ctor_set(ctx, 1, s);
            ctx
        } else {
            lean_inc(r);
            lean_dec(ctx);
            pair(r, s)
        }
    }
}

unsafe extern "C" fn get_ref_k_boxed(ctx: O, r: O, s: O) -> O {
    unsafe {
        let res = get_ref_k(ctx, r, s);
        lean_dec_ref(r);
        res
    }
}

/// `withRef ref x := withReader ({ · with ref }) x`: `ctx` borrowed.
unsafe extern "C" fn with_ref(_alpha: O, r: O, x: O, ctx: O, s: O) -> O {
    unsafe {
        let scope = lean_ctor_get(ctx, 1);
        lean_inc(scope);
        lean_apply_2(x, pair(r, scope), s)
    }
}

unsafe extern "C" fn with_ref_boxed(alpha: O, r: O, x: O, ctx: O, s: O) -> O {
    unsafe {
        let res = with_ref(alpha, r, x, ctx, s);
        lean_dec_ref(ctx);
        res
    }
}

/// `getCurrMacroScope`'s continuation `fun ctx => pure ctx.scope`.
unsafe extern "C" fn get_scope_k(ctx: O, _r: O, s: O) -> O {
    unsafe {
        let scope = lean_ctor_get(ctx, 1);
        if lean_is_exclusive(ctx) {
            lean_dec(lean_ctor_get(ctx, 0));
            lean_ctor_set(ctx, 1, s);
            lean_ctor_set(ctx, 0, scope);
            ctx
        } else {
            lean_inc(scope);
            lean_dec(ctx);
            pair(scope, s)
        }
    }
}

unsafe extern "C" fn get_scope_k_boxed(ctx: O, r: O, s: O) -> O {
    unsafe {
        let res = get_scope_k(ctx, r, s);
        lean_dec_ref(r);
        res
    }
}

/// `withFreshMacroScope x`: the state is the next scope; `ctx` borrowed.
unsafe extern "C" fn with_fresh_macro_scope(_alpha: O, x: O, ctx: O, s: O) -> O {
    unsafe {
        let r = lean_ctor_get(ctx, 0);
        let next = lean_nat_add(s, lean_unsigned_to_nat(1));
        lean_inc(r);
        lean_apply_2(x, pair(r, s), next)
    }
}

unsafe extern "C" fn with_fresh_macro_scope_boxed(alpha: O, x: O, ctx: O, s: O) -> O {
    unsafe {
        let res = with_fresh_macro_scope(alpha, x, ctx, s);
        lean_dec_ref(ctx);
        res
    }
}

const B0: SyncPtr = SyncPtr::boxed(0);

const fn f(p: *const c_void) -> *const c_void {
    p
}

// `Id.instMonad`.
static ID_MAP: StaticClosure = StaticClosure::new(f(l_Id_instMonad___lam__0 as *const c_void), 4);
static ID_MAP_CONST: StaticClosure =
    StaticClosure::new(f(l_Id_instMonad___lam__1___boxed as *const c_void), 4);
static ID_PURE: StaticClosure =
    StaticClosure::new(f(l_Id_instMonad___lam__2___boxed as *const c_void), 2);
static ID_SEQ: StaticClosure = StaticClosure::new(f(l_Id_instMonad___lam__3 as *const c_void), 4);
static ID_SEQ_LEFT: StaticClosure =
    StaticClosure::new(f(l_Id_instMonad___lam__4___boxed as *const c_void), 4);
static ID_SEQ_RIGHT: StaticClosure =
    StaticClosure::new(f(l_Id_instMonad___lam__5___boxed as *const c_void), 4);
static ID_BIND: StaticClosure = StaticClosure::new(f(l_Id_instMonad___lam__6 as *const c_void), 4);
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

// `StateT MacroScope Id`'s `Monad`.
static ST_MAP_CONST: StaticClosure<1> = StaticClosure::with_fixed(
    f(l_StateT_instMonad___redArg___lam__1 as *const c_void),
    6,
    [SyncPtr::of(&ID_MONAD)],
);
static ST_SEQ: StaticClosure<1> = StaticClosure::with_fixed(
    f(l_StateT_instMonad___redArg___lam__4 as *const c_void),
    6,
    [SyncPtr::of(&ID_MONAD)],
);
static ST_SEQ_LEFT: StaticClosure<1> = StaticClosure::with_fixed(
    f(l_StateT_instMonad___redArg___lam__7 as *const c_void),
    6,
    [SyncPtr::of(&ID_MONAD)],
);
static ST_SEQ_RIGHT: StaticClosure<1> = StaticClosure::with_fixed(
    f(l_StateT_instMonad___redArg___lam__9 as *const c_void),
    6,
    [SyncPtr::of(&ID_MONAD)],
);
static ST_MAP: StaticClosure<3> = StaticClosure::with_fixed(
    f(l_StateT_map as *const c_void),
    8,
    [B0, B0, SyncPtr::of(&ID_MONAD)],
);
static ST_FUNCTOR: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ST_MAP), SyncPtr::of(&ST_MAP_CONST)], []);
static ST_PURE: StaticClosure<3> = StaticClosure::with_fixed(
    f(l_StateT_pure as *const c_void),
    6,
    [B0, B0, SyncPtr::of(&ID_MONAD)],
);
static ST_APPLICATIVE: StaticCtor<5, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&ST_FUNCTOR),
        SyncPtr::of(&ST_PURE),
        SyncPtr::of(&ST_SEQ),
        SyncPtr::of(&ST_SEQ_LEFT),
        SyncPtr::of(&ST_SEQ_RIGHT),
    ],
    [],
);
static ST_BIND: StaticClosure<3> = StaticClosure::with_fixed(
    f(l_StateT_bind as *const c_void),
    8,
    [B0, B0, SyncPtr::of(&ID_MONAD)],
);
static ST_MONAD: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&ST_APPLICATIVE), SyncPtr::of(&ST_BIND)], []);

// The instance's fields.
static READ: StaticClosure<3> = StaticClosure::with_fixed(
    f(l_ReaderT_read___boxed as *const c_void),
    4,
    [B0, B0, SyncPtr::of(&ST_MONAD)],
);
static GET_REF_K: StaticClosure = StaticClosure::new(f(get_ref_k_boxed as *const c_void), 3);
static GET_REF: StaticClosure<7> = StaticClosure::with_fixed(
    f(l_ReaderT_bind___boxed as *const c_void),
    8,
    [
        B0,
        B0,
        SyncPtr::of(&ST_MONAD),
        B0,
        B0,
        SyncPtr::of(&READ),
        SyncPtr::of(&GET_REF_K),
    ],
);
static WITH_REF: StaticClosure = StaticClosure::new(f(with_ref_boxed as *const c_void), 5);
static MONAD_REF: StaticCtor<2, 0> =
    StaticCtor::new(0, [SyncPtr::of(&GET_REF), SyncPtr::of(&WITH_REF)], []);
static GET_SCOPE_K: StaticClosure = StaticClosure::new(f(get_scope_k_boxed as *const c_void), 3);
static GET_SCOPE: StaticClosure<7> = StaticClosure::with_fixed(
    f(l_ReaderT_bind___boxed as *const c_void),
    8,
    [
        B0,
        B0,
        SyncPtr::of(&ST_MONAD),
        B0,
        B0,
        SyncPtr::of(&READ),
        SyncPtr::of(&GET_SCOPE_K),
    ],
);
static UNHYGIENIC_MAIN_STR: StaticString<15> = slean_leanobj::static_string!("UnhygienicMain");
static UNHYGIENIC_MAIN: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&UNHYGIENIC_MAIN_STR)],
    [124, 169, 242, 144, 140, 56, 85, 78],
);
static GET_CONTEXT: StaticClosure<5> = StaticClosure::with_fixed(
    f(l_ReaderT_pure___boxed as *const c_void),
    6,
    [
        B0,
        B0,
        SyncPtr::of(&ST_MONAD),
        B0,
        SyncPtr::of(&UNHYGIENIC_MAIN),
    ],
);
static WITH_FRESH: StaticClosure =
    StaticClosure::new(f(with_fresh_macro_scope_boxed as *const c_void), 4);
static INST: StaticCtor<4, 0> = StaticCtor::new(
    0,
    [
        SyncPtr::of(&MONAD_REF),
        SyncPtr::of(&GET_SCOPE),
        SyncPtr::of(&GET_CONTEXT),
        SyncPtr::of(&WITH_FRESH),
    ],
    [],
);

/// `Unhygienic.instMonadQuotation`.
#[unsafe(no_mangle)]
pub static l_Lean_Unhygienic_instMonadQuotation: SyncPtr = SyncPtr::of(&INST);

static RUN_CONTEXT: ObjOnce = ObjOnce::new();
static RUN_STATE: ObjOnce = ObjOnce::new();

/// `⟨Syntax.missing, firstFrontendMacroScope⟩`.
unsafe extern "C-unwind" fn run_context() -> O {
    unsafe { pair(lean_box(0), l_Lean_firstFrontendMacroScope) }
}

/// `firstFrontendMacroScope + 1`.
unsafe extern "C-unwind" fn run_state() -> O {
    unsafe { lean_nat_add(l_Lean_firstFrontendMacroScope, lean_unsigned_to_nat(1)) }
}

/// `Unhygienic.run x`: `x` owned.
fn run(x: O) -> O {
    unsafe {
        let r = lean_apply_2(x, RUN_CONTEXT.get(run_context), RUN_STATE.get(run_state));
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec_ref(r);
        v
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Unhygienic_run___redArg(x: O) -> O {
    run(x)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Unhygienic_run(_alpha: O, x: O) -> O {
    run(x)
}

// ---------------------------------------------------------------------------------------------
// Inaccessible user names.

static INACCESSIBLE_STR: StaticString<14> = slean_leanobj::static_string!("_inaccessible");
static INACCESSIBLE: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&INACCESSIBLE_STR)],
    [18, 29, 104, 7, 111, 207, 123, 40],
);
static TOMBSTONE: StaticString<4> = slean_leanobj::static_string!("✝");
static SUPERSCRIPT_MINUS: StaticString<4> = slean_leanobj::static_string!("⁻");

/// `mkInaccessibleUserNameAux unicode name idx`: `name` and `idx` owned.
fn mk_inaccessible_user_name_aux(unicode: bool, name: O, idx: O) -> O {
    unsafe {
        if !unicode {
            let suffix = l_Lean_Name_num___override(INACCESSIBLE.get(), idx);
            l_Lean_Name_append(name, suffix)
        } else if lean_nat_dec_eq(idx, lean_unsigned_to_nat(0)) == 0 {
            let sup = l_Nat_toSuperscriptString(idx);
            let suffix = lean_string_append(TOMBSTONE.get(), sup);
            lean_dec_ref(sup);
            lean_name_append_after(name, suffix)
        } else {
            lean_dec(idx);
            lean_name_append_after(name, TOMBSTONE.get())
        }
    }
}

/// `mkInaccessibleUserName unicode n`: `n` owned.
fn mk_inaccessible_user_name(unicode: bool, n: O) -> O {
    unsafe {
        if lean_obj_tag(n) != 2 {
            return n;
        }
        let pre = lean_ctor_get(n, 0);
        lean_inc(pre);
        let i = lean_ctor_get(n, 1);
        lean_inc(i);
        lean_dec_ref(n);
        match lean_obj_tag(pre) {
            0 | 1 => mk_inaccessible_user_name_aux(unicode, pre, i),
            _ => {
                let p = mk_inaccessible_user_name(unicode, pre);
                if !unicode {
                    l_Lean_Name_num___override(p, i)
                } else {
                    let sup = l_Nat_toSuperscriptString(i);
                    let suffix = lean_string_append(SUPERSCRIPT_MINUS.get(), sup);
                    lean_dec_ref(sup);
                    lean_name_append_after(p, suffix)
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `register_builtin_option pp.sanitizeNames : Bool`.

static PP_STR: StaticString<3> = slean_leanobj::static_string!("pp");
static SANITIZE_NAMES_STR: StaticString<14> = slean_leanobj::static_string!("sanitizeNames");
static PP: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&PP_STR)],
    [249, 51, 192, 169, 230, 180, 160, 93],
);
static PP_SANITIZE_NAMES: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&PP), SyncPtr::of(&SANITIZE_NAMES_STR)],
    [147, 143, 157, 1, 169, 13, 114, 103],
);
static DESCR: StaticString<67> = slean_leanobj::static_string!(
    "add suffix to shadowed/inaccessible variables when pretty printing"
);
/// The option's declaration: `{ defValue := true, descr, deprecation? := none }`.
static DECL: StaticCtor<3, 0> =
    StaticCtor::new(0, [SyncPtr::boxed(1), SyncPtr::of(&DESCR), B0], []);
static LEAN_STR: StaticString<5> = slean_leanobj::static_string!("Lean");
static LEAN: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [B0, SyncPtr::of(&LEAN_STR)],
    [70, 193, 83, 126, 233, 67, 208, 165],
);
static LEAN_PP: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&LEAN), SyncPtr::of(&PP_STR)],
    [72, 7, 204, 203, 213, 214, 129, 229],
);
/// The declaration name (`Lean.pp.sanitizeNames`), the option's `declName`.
static LEAN_PP_SANITIZE_NAMES: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [SyncPtr::of(&LEAN_PP), SyncPtr::of(&SANITIZE_NAMES_STR)],
    [110, 75, 30, 190, 199, 100, 219, 176],
);

/// `Option.register name decl ref : IO (Option Bool)` for `pp.sanitizeNames`.
unsafe fn register_option() -> O {
    unsafe {
        let name = PP_SANITIZE_NAMES.get();
        let decl = DECL.get();
        let def = lean_ctor_get(decl, 0);
        let descr = lean_ctor_get(decl, 1);
        let deprecation = lean_ctor_get(decl, 2);
        // `DataValue.ofBool defValue`.
        let value = lean_alloc_ctor(1, 0, 1);
        lean_ctor_set_uint8(value, 0, lean_unbox(def) as u8);
        lean_inc(deprecation);
        lean_inc_ref(descr);
        lean_inc_n(name, 2);
        let od = lean_alloc_ctor(0, 5, 0);
        lean_ctor_set(od, 0, name);
        lean_ctor_set(od, 1, LEAN_PP_SANITIZE_NAMES.get());
        lean_ctor_set(od, 2, value);
        lean_ctor_set(od, 3, descr);
        lean_ctor_set(od, 4, deprecation);
        let r = lean_register_option(name, od);
        if lean_obj_tag(r) == 0 {
            let reuse = if lean_is_exclusive(r) {
                lean_dec(lean_ctor_get(r, 0));
                Some(r)
            } else {
                lean_dec(r);
                None
            };
            lean_inc(def);
            io_result(reuse, 0, pair(name, def))
        } else {
            lean_dec(name);
            let e = lean_ctor_get(r, 0);
            if lean_is_exclusive(r) {
                r
            } else {
                lean_inc(e);
                lean_dec(r);
                io_result(None, 1, e)
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Hygiene_0__Lean_initFn_00___x40_Lean_Hygiene_3990390237____hygCtx___hyg_4_()
-> O {
    unsafe { register_option() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Hygiene_0__Lean_initFn_00___x40_Lean_Hygiene_3990390237____hygCtx___hyg_4____boxed(
    _world: O,
) -> O {
    unsafe { register_option() }
}

/// `pp.sanitizeNames : Lean.Option Bool`.
#[unsafe(no_mangle)]
pub static mut l_Lean_pp_sanitizeNames: O = std::ptr::null_mut();

/// `getSanitizeNames (o : Options) : Bool`: `o` borrowed.
fn get_sanitize_names(o: O) -> u8 {
    unsafe {
        let opt = l_Lean_pp_sanitizeNames;
        let name = lean_ctor_get(opt, 0);
        let def = lean_ctor_get(opt, 1);
        let x = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(
            lean_ctor_get(o, 0),
            name,
        );
        if lean_obj_tag(x) == 0 {
            return lean_unbox(def) as u8;
        }
        let v = lean_ctor_get(x, 0);
        lean_inc(v);
        lean_dec_ref(x);
        if lean_obj_tag(v) == 1 {
            let b = lean_ctor_get_uint8(v, 0);
            lean_dec_ref(v);
            b
        } else {
            lean_dec(v);
            lean_unbox(def) as u8
        }
    }
}

type FnU8 = unsafe extern "C" fn(O) -> u8;
type FnObj2 = unsafe extern "C" fn(O, O) -> O;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getSanitizeNames(o: O) -> u8 {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnU8>("l_Lean_getSanitizeNames")(o) };
    }
    port::scalar(
        MODULE,
        "Lean.getSanitizeNames",
        &[],
        || get_sanitize_names(o),
        || unsafe { port::original::<FnU8>("l_Lean_getSanitizeNames")(o) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getSanitizeNames___boxed(o: O) -> O {
    unsafe {
        let r = l_Lean_getSanitizeNames(o);
        lean_dec_ref(o);
        lean_box(r as usize)
    }
}

// ---------------------------------------------------------------------------------------------
// The sanitizer (`StateM NameSanitizerState`: functions take the state and return a pair).

/// `mkFreshInaccessibleUserName userName idx`: all owned.
fn mk_fresh_inaccessible_user_name(user_name: O, mut idx: O, s: O) -> O {
    unsafe {
        loop {
            // As compiled: each attempt reads the state and `getUnicode` again.
            let options = lean_ctor_get(s, 0);
            let stem2idx = lean_ctor_get(s, 1);
            let user2san = lean_ctor_get(s, 2);
            let unicode = l_Lean_Std_Format_getUnicode(options) != 0;
            lean_inc(idx);
            lean_inc(user_name);
            let candidate =
                mk_inaccessible_user_name(unicode, l_Lean_Name_num___override(user_name, idx));
            if l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(
                candidate, stem2idx,
            ) == 0
            {
                lean_inc(user2san);
                lean_inc(stem2idx);
                lean_inc_ref(options);
                let reuse = if lean_is_exclusive(s) {
                    lean_dec(lean_ctor_get(s, 2));
                    lean_dec(lean_ctor_get(s, 1));
                    lean_dec(lean_ctor_get(s, 0));
                    Some(s)
                } else {
                    lean_dec(s);
                    None
                };
                let next = lean_nat_add(idx, lean_unsigned_to_nat(1));
                lean_dec(idx);
                let m = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(
                    user_name, next, stem2idx,
                );
                let st = match reuse {
                    Some(c) => {
                        lean_ctor_set(c, 1, m);
                        c
                    }
                    None => state(options, m, user2san),
                };
                return pair(candidate, st);
            }
            lean_dec(candidate);
            let next = lean_nat_add(idx, lean_unsigned_to_nat(1));
            lean_dec(idx);
            idx = next;
        }
    }
}

/// `sanitizeName (userName : Name) : StateM NameSanitizerState Name`: both owned.
fn sanitize_name(user_name: O, s: O) -> O {
    unsafe {
        let stem = l_Lean_Name_eraseMacroScopes(user_name);
        let found = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(
            lean_ctor_get(s, 1),
            stem,
        );
        let idx = if lean_obj_tag(found) == 0 {
            lean_unsigned_to_nat(0)
        } else {
            let v = lean_ctor_get(found, 0);
            lean_inc(v);
            lean_dec_ref(found);
            v
        };
        let p = mk_fresh_inaccessible_user_name(stem, idx, s);
        let san = lean_ctor_get(p, 0);
        let st = lean_ctor_get(p, 1);
        let p_cell = if lean_is_exclusive(p) {
            Some(p)
        } else {
            lean_inc(st);
            lean_inc(san);
            lean_dec(p);
            None
        };
        let options = lean_ctor_get(st, 0);
        let stem2idx = lean_ctor_get(st, 1);
        let user2san = lean_ctor_get(st, 2);
        let st_cell = if lean_is_exclusive(st) {
            Some(st)
        } else {
            lean_inc(user2san);
            lean_inc(stem2idx);
            lean_inc(options);
            lean_dec(st);
            None
        };
        lean_inc(san);
        let m = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(
            user_name, san, user2san,
        );
        let st = match st_cell {
            Some(c) => {
                lean_ctor_set(c, 2, m);
                c
            }
            None => state(options, stem2idx, m),
        };
        match p_cell {
            Some(c) => {
                lean_ctor_set(c, 1, st);
                c
            }
            None => pair(san, st),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_sanitizeName(user_name: O, s: O) -> O {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("l_Lean_sanitizeName")(user_name, s) };
    }
    port::object(
        MODULE,
        "Lean.sanitizeName",
        slean_leanobj::crosscheck::Shape::Full,
        &[user_name, s],
        || sanitize_name(user_name, s),
        || unsafe { port::original::<FnObj2>("l_Lean_sanitizeName")(user_name, s) },
    )
}

/// `sanitizeSyntaxAux`: both owned.
fn sanitize_syntax_aux(stx: O, s: O) -> O {
    unsafe {
        match lean_obj_tag(stx) {
            // `Syntax.ident info rawVal val preresolved`.
            3 => {
                let val = lean_ctor_get(stx, 2);
                let found = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(
                    lean_ctor_get(s, 2),
                    val,
                );
                let (n, s) = if lean_obj_tag(found) == 0 {
                    if l_Lean_Name_hasMacroScopes(val) == 0 {
                        lean_inc(val);
                        (val, s)
                    } else {
                        lean_inc(val);
                        let p = sanitize_name(val, s);
                        let n = lean_ctor_get(p, 0);
                        lean_inc(n);
                        let s = lean_ctor_get(p, 1);
                        lean_inc(s);
                        lean_dec_ref(p);
                        (n, s)
                    }
                } else {
                    let n = lean_ctor_get(found, 0);
                    lean_inc(n);
                    lean_dec_ref(found);
                    (n, s)
                };
                let id = l_Lean_mkIdentFrom(stx, n, 0);
                lean_dec(stx);
                pair(id, s)
            }
            // `Syntax.node info kind args`.
            1 => {
                let info = lean_ctor_get(stx, 0);
                let kind = lean_ctor_get(stx, 1);
                let args = lean_ctor_get(stx, 2);
                let node_cell = if lean_is_exclusive(stx) {
                    Some(stx)
                } else {
                    lean_inc(args);
                    lean_inc(kind);
                    lean_inc(info);
                    lean_dec(stx);
                    None
                };
                let p = map_args(lean_array_size(args), 0, args, s);
                let args = lean_ctor_get(p, 0);
                let s = lean_ctor_get(p, 1);
                let p_cell = if lean_is_exclusive(p) {
                    Some(p)
                } else {
                    lean_inc(s);
                    lean_inc(args);
                    lean_dec(p);
                    None
                };
                let node = match node_cell {
                    Some(c) => {
                        lean_ctor_set(c, 2, args);
                        c
                    }
                    None => {
                        let c = lean_alloc_ctor(1, 3, 0);
                        lean_ctor_set(c, 0, info);
                        lean_ctor_set(c, 1, kind);
                        lean_ctor_set(c, 2, args);
                        c
                    }
                };
                match p_cell {
                    Some(c) => {
                        lean_ctor_set(c, 0, node);
                        c
                    }
                    None => pair(node, s),
                }
            }
            _ => pair(stx, s),
        }
    }
}

/// `Array.mapM sanitizeSyntaxAux` (`mapMUnsafe`): `args` and `s` owned.
fn map_args(size: usize, mut i: usize, mut args: O, mut s: O) -> O {
    unsafe {
        while i < size {
            let v = lean_array_uget_borrowed(args, i);
            lean_inc(v);
            let p = sanitize_syntax_aux(v, s);
            let v = lean_ctor_get(p, 0);
            lean_inc(v);
            s = lean_ctor_get(p, 1);
            lean_inc(s);
            lean_dec_ref(p);
            args = lean_array_uset(args, i, lean_unsigned_to_nat(0));
            args = lean_array_uset(args, i, v);
            i += 1;
        }
        pair(args, s)
    }
}

/// `sanitizeSyntax (stx : Syntax) : StateM NameSanitizerState Syntax`: both owned.
fn sanitize_syntax(stx: O, s: O) -> O {
    unsafe {
        if get_sanitize_names(lean_ctor_get(s, 0)) == 0 {
            pair(stx, s)
        } else {
            sanitize_syntax_aux(stx, s)
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_sanitizeSyntax(stx: O, s: O) -> O {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("l_Lean_sanitizeSyntax")(stx, s) };
    }
    port::object(
        MODULE,
        "Lean.sanitizeSyntax",
        slean_leanobj::crosscheck::Shape::Full,
        &[stx, s],
        || sanitize_syntax(stx, s),
        || unsafe { port::original::<FnObj2>("l_Lean_sanitizeSyntax")(stx, s) },
    )
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Hygiene, meta_initialize_Lean_Hygiene, initialize_Lean_Hygiene;
    imports: [Lean_Data_Format: runtime_initialize_Lean_Data_Format, initialize_Lean_Data_Format];
    globals: [l_Lean_pp_sanitizeNames];
    aliases: [];
    runtime: |_| unsafe {
        let res = register_option();
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        l_Lean_pp_sanitizeNames = lean_io_result_get_value(res);
        lean_mark_persistent(l_Lean_pp_sanitizeNames);
        lean_dec_ref(res);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 13] {
    [
        &raw const l_Lean_Unhygienic_instMonadQuotation as *const (),
        l_Lean_Unhygienic_run___redArg as *const (),
        l_Lean_Unhygienic_run as *const (),
        l___private_Lean_Hygiene_0__Lean_initFn_00___x40_Lean_Hygiene_3990390237____hygCtx___hyg_4_ as *const (),
        l___private_Lean_Hygiene_0__Lean_initFn_00___x40_Lean_Hygiene_3990390237____hygCtx___hyg_4____boxed as *const (),
        &raw const l_Lean_pp_sanitizeNames as *const (),
        l_Lean_getSanitizeNames as *const (),
        l_Lean_getSanitizeNames___boxed as *const (),
        l_Lean_sanitizeName as *const (),
        l_Lean_sanitizeSyntax as *const (),
        runtime_initialize_Lean_Hygiene as *const (),
        meta_initialize_Lean_Hygiene as *const (),
        initialize_Lean_Hygiene as *const (),
    ]
}
