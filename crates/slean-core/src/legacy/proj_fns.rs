//! Port of Lean v4.36.0's `src/Lean/ProjFns.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! projection function and auxiliary parent projection information (`projectionFnInfoExt`,
//! `auxParentProjInfoExt`, map declaration extensions created by the runtime initializer), with
//! the structures' derived `Inhabited` and `Repr` instances.

use super::format::{append, group, group_in, line, nest, text};
use super::map_decl_ext::{Empty, default_export_entries};
use slean_leanobj::compiled::{O, apply, build, closure, field, free, take};
use slean_leanobj::entry;
use slean_leanobj::statics::{
    ObjOnce, StaticArray, StaticClosure, StaticCtor, StaticString, SyncPtr,
};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.ProjFns";

unsafe extern "C" {
    // `Lean.EnvExtension`, `Lean.Environment`, `Init` (not ported / stays Lean).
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
    fn l_Lean_Environment_find_x3f(env: O, n: O, skip_realize: u8) -> O;
    fn l_Lean_Name_reprPrec(n: O, prec: O) -> O;
    fn l_Nat_reprFast(n: O) -> O;
    fn l_Bool_repr___redArg(b: u8) -> O;
}

const B0: SyncPtr = SyncPtr::boxed(0);

/// `default : ProjectionFunctionInfo`.
static PROJ_DEFAULT: StaticCtor<3, 8> = StaticCtor::new(0, [B0, B0, B0], [0; 8]);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedProjectionFunctionInfo_default: SyncPtr =
    SyncPtr::of(&PROJ_DEFAULT);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedProjectionFunctionInfo: SyncPtr = SyncPtr::of(&PROJ_DEFAULT);

/// `default : AuxParentProjectionInfo`.
static AUX_DEFAULT: StaticCtor<1, 8> = StaticCtor::new(0, [B0], [0; 8]);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedAuxParentProjectionInfo_default: SyncPtr =
    SyncPtr::of(&AUX_DEFAULT);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedAuxParentProjectionInfo: SyncPtr = SyncPtr::of(&AUX_DEFAULT);

fn global(g: *const SyncPtr) -> O {
    unsafe { (*g).get() }
}

// The derived `Repr` of a structure: `{ f₁ := v₁,⏎f₂ := v₂ }`, each value grouped and nested by
// the width of `fᵢ := `, the whole nested by the width of `{ `.

static OPEN_S: StaticString<3> = slean_leanobj::static_string!("{ ");
static CTOR_NAME_S: StaticString<9> = slean_leanobj::static_string!("ctorName");
static CTOR_NAME_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&CTOR_NAME_S)], []);
static CTOR_NAME_A: StaticCtor<2, 0> = StaticCtor::new(5, [B0, SyncPtr::of(&CTOR_NAME_T)], []);
static ASSIGN_S: StaticString<5> = slean_leanobj::static_string!(" := ");
static ASSIGN_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&ASSIGN_S)], []);
/// `text "ctorName" ++ text " := "` (after `nil`).
static CTOR_NAME_ASSIGN: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&CTOR_NAME_A), SyncPtr::of(&ASSIGN_T)], []);
static COMMA_S: StaticString<2> = slean_leanobj::static_string!(",");
static COMMA_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&COMMA_S)], []);
static NUM_PARAMS_S: StaticString<10> = slean_leanobj::static_string!("numParams");
static NUM_PARAMS_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&NUM_PARAMS_S)], []);
static I_S: StaticString<2> = slean_leanobj::static_string!("i");
static I_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&I_S)], []);
static FROM_CLASS_S: StaticString<10> = slean_leanobj::static_string!("fromClass");
static FROM_CLASS_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&FROM_CLASS_S)], []);
static CLOSE_S: StaticString<3> = slean_leanobj::static_string!(" }");
static OPEN_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&OPEN_S)], []);
static CLOSE_T: StaticCtor<1, 0> = StaticCtor::new(3, [SyncPtr::of(&CLOSE_S)], []);
/// `text "numParams" ++ text " := "` (after `nil`), the first field of `AuxParentProjectionInfo`.
static NUM_PARAMS_A: StaticCtor<2, 0> = StaticCtor::new(5, [B0, SyncPtr::of(&NUM_PARAMS_T)], []);
static NUM_PARAMS_ASSIGN: StaticCtor<2, 0> =
    StaticCtor::new(5, [SyncPtr::of(&NUM_PARAMS_A), SyncPtr::of(&ASSIGN_T)], []);

static INDENT_12: ObjOnce = ObjOnce::new();
static INDENT_13: ObjOnce = ObjOnce::new();
static INDENT_5: ObjOnce = ObjOnce::new();
static OPEN_LEN: ObjOnce = ObjOnce::new();
static INDENT_OPEN: ObjOnce = ObjOnce::new();

unsafe extern "C-unwind" fn int_12() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(12)) }
}
unsafe extern "C-unwind" fn int_13() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(13)) }
}
unsafe extern "C-unwind" fn int_5() -> O {
    unsafe { lean_nat_to_int(lean_unsigned_to_nat(5)) }
}
unsafe extern "C-unwind" fn open_len() -> O {
    unsafe { lean_string_length(OPEN_S.get()) }
}
unsafe extern "C-unwind" fn int_open() -> O {
    unsafe { lean_nat_to_int(OPEN_LEN.get(open_len)) }
}

/// `{ ` ++ body ++ ` }`, nested by the width of `{ ` and grouped.
unsafe fn braces(body: O) -> O {
    unsafe {
        let indent = INDENT_OPEN.get(int_open);
        let r = append(OPEN_T.get(), body);
        let r = append(r, CLOSE_T.get());
        group(nest(indent, r))
    }
}

/// `s ++ "," ++ line ++ text field ++ " := "`.
unsafe fn next_field(s: O, field: O) -> O {
    unsafe {
        let s = append(s, COMMA_T.get());
        let s = append(s, line());
        let s = append(s, field);
        append(s, ASSIGN_T.get())
    }
}

/// `reprPrec (info : ProjectionFunctionInfo)` (the precedence is unused): owned.
fn proj_repr(x: O) -> O {
    unsafe {
        let ctor_name = lean_ctor_get(x, 0);
        lean_inc(ctor_name);
        let num_params = lean_ctor_get(x, 1);
        lean_inc(num_params);
        let i = lean_ctor_get(x, 2);
        lean_inc(i);
        let from_class = lean_ctor_get_uint8(x, (size_of::<*const lean_object>() * 3) as u32);
        lean_dec_ref(x);
        let i12 = INDENT_12.get(int_12);
        let v = l_Lean_Name_reprPrec(ctor_name, lean_unsigned_to_nat(0));
        let s = append(CTOR_NAME_ASSIGN.get(), group(nest(i12, v)));
        let s = next_field(s, NUM_PARAMS_T.get());
        let i13 = INDENT_13.get(int_13);
        let v = text(l_Nat_reprFast(num_params));
        let s = append(s, group(nest(i13, v)));
        let s = next_field(s, I_T.get());
        let i5 = INDENT_5.get(int_5);
        let v = text(l_Nat_reprFast(i));
        let s = append(s, group(nest(i5, v)));
        let s = next_field(s, FROM_CLASS_T.get());
        let v = l_Bool_repr___redArg(from_class);
        let s = append(s, group(nest(i13, v)));
        braces(s)
    }
}

entry!(MODULE, "Lean.instReprProjectionFunctionInfo.repr",
    fn l_Lean_instReprProjectionFunctionInfo_repr___redArg(x: O) -> O, owned [x], proj_repr(x));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprProjectionFunctionInfo_repr(x: O, _prec: O) -> O {
    unsafe { l_Lean_instReprProjectionFunctionInfo_repr___redArg(x) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprProjectionFunctionInfo_repr___boxed(x: O, prec: O) -> O {
    unsafe {
        let r = l_Lean_instReprProjectionFunctionInfo_repr(x, prec);
        lean_dec(prec);
        r
    }
}

static PROJ_REPR: StaticClosure = StaticClosure::new(
    l_Lean_instReprProjectionFunctionInfo_repr___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static mut l_Lean_instReprProjectionFunctionInfo: SyncPtr = SyncPtr::of(&PROJ_REPR);

/// `Nat.cast : Nat → Int` as specialized here.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Nat_cast___at___00Lean_instReprProjectionFunctionInfo_repr_spec__0(
    a: O,
) -> O {
    unsafe { lean_nat_to_int(a) }
}

/// `reprPrec (info : AuxParentProjectionInfo)`: owned; its cell becomes the first group.
fn aux_repr(x: O) -> O {
    unsafe {
        let from_class = lean_ctor_get_uint8(x, size_of::<*const lean_object>() as u32);
        let (cell, [num_params]) = take::<1>(x);
        let i13 = INDENT_13.get(int_13);
        let v = text(l_Nat_reprFast(num_params));
        let g = group_in(cell, nest(i13, v));
        let s = append(NUM_PARAMS_ASSIGN.get(), g);
        let s = next_field(s, FROM_CLASS_T.get());
        let v = l_Bool_repr___redArg(from_class);
        let s = append(s, group(nest(i13, v)));
        braces(s)
    }
}

entry!(MODULE, "Lean.instReprAuxParentProjectionInfo.repr",
    fn l_Lean_instReprAuxParentProjectionInfo_repr___redArg(x: O) -> O, owned [x], aux_repr(x));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprAuxParentProjectionInfo_repr(x: O, _prec: O) -> O {
    unsafe { l_Lean_instReprAuxParentProjectionInfo_repr___redArg(x) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instReprAuxParentProjectionInfo_repr___boxed(x: O, prec: O) -> O {
    unsafe {
        let r = l_Lean_instReprAuxParentProjectionInfo_repr(x, prec);
        lean_dec(prec);
        r
    }
}

static AUX_REPR: StaticClosure = StaticClosure::new(
    l_Lean_instReprAuxParentProjectionInfo_repr___boxed as *const c_void,
    2,
);
#[unsafe(no_mangle)]
pub static mut l_Lean_instReprAuxParentProjectionInfo: SyncPtr = SyncPtr::of(&AUX_REPR);

// The extensions: `mkMapDeclarationExtension (logWrites := true)`, default `asyncMode`
// (`.async .mainEnv`) and default `exportEntriesFn` (inlined, with static empty arrays).

/// `.async .mainEnv`.
static ASYNC_MAIN_ENV: StaticCtor<0, 8> = StaticCtor::new(3, [], [0; 8]);
static PROJ_EMPTY_ENTRIES: StaticArray<0> = StaticArray::new([]);
static PROJ_EMPTY_FILTERED: StaticArray<0> = StaticArray::new([]);
static AUX_EMPTY_ENTRIES: StaticArray<0> = StaticArray::new([]);
static AUX_EMPTY_FILTERED: StaticArray<0> = StaticArray::new([]);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_(
    env: O,
    s: O,
) -> O {
    default_export_entries(
        env,
        s,
        Empty::Static {
            entries: PROJ_EMPTY_ENTRIES.get(),
            filtered: PROJ_EMPTY_FILTERED.get(),
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed(
    env: O,
    s: O,
) -> O {
    unsafe {
        let r = l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_(env, s);
        lean_dec(s);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_(
    env: O,
    s: O,
) -> O {
    default_export_entries(
        env,
        s,
        Empty::Static {
            entries: AUX_EMPTY_ENTRIES.get(),
            filtered: AUX_EMPTY_FILTERED.get(),
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed(
    env: O,
    s: O,
) -> O {
    unsafe {
        let r = l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_(env, s);
        lean_dec(s);
        r
    }
}

static PROJ_EXPORT: StaticClosure = StaticClosure::new(
    l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed as *const c_void,
    2,
);
static AUX_EXPORT: StaticClosure = StaticClosure::new(
    l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed as *const c_void,
    2,
);
slean_leanobj::static_name!(PROJ_EXT_NAME = "Lean.projectionFnInfoExt");
slean_leanobj::static_name!(AUX_EXT_NAME = "Lean.auxParentProjInfoExt");

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_()
-> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            PROJ_EXT_NAME.get(),
            ASYNC_MAIN_ENV.get(),
            1,
            PROJ_EXPORT.get(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_(
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_()
-> O {
    unsafe {
        l_Lean_mkMapDeclarationExtension___redArg(
            AUX_EXT_NAME.get(),
            ASYNC_MAIN_ENV.get(),
            1,
            AUX_EXPORT.get(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_(
        )
    }
}

#[unsafe(no_mangle)]
pub static mut l_Lean_projectionFnInfoExt: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_auxParentProjInfoExt: O = std::ptr::null_mut();

/// The `asyncMode` of a declaration extension (`ext.toEnvExtension.asyncMode`), borrowed.
fn async_mode(ext: O) -> O {
    unsafe { lean_ctor_get(lean_ctor_get(ext, 0), 2) }
}

// Extension writes log to `declChangeLog` (`logWrites := true`): not run twice in check mode.

entry!(MODULE, "Lean.addProjectionFnInfo",
    fn l_Lean_addProjectionFnInfo(env: O, proj: O, ctor_name: O, num_params: O, i: O, from_class: u8) -> O, unchecked, {
    let info = lean_alloc_ctor(0, 3, 1);
    lean_ctor_set(info, 0, ctor_name);
    lean_ctor_set(info, 1, num_params);
    lean_ctor_set(info, 2, i);
    lean_ctor_set_uint8(info, (size_of::<*const lean_object>() * 3) as u32, from_class);
    l_Lean_MapDeclarationExtension_insert___redArg(l_Lean_projectionFnInfoExt, env, proj, info, 0)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_addProjectionFnInfo___boxed(
    env: O,
    proj: O,
    ctor_name: O,
    num_params: O,
    i: O,
    from_class: O,
) -> O {
    unsafe {
        l_Lean_addProjectionFnInfo(
            env,
            proj,
            ctor_name,
            num_params,
            i,
            lean_unbox(from_class) as u8,
        )
    }
}

entry!(MODULE, "Lean.addAuxParentProjectionInfo",
    fn l_Lean_addAuxParentProjectionInfo(env: O, proj: O, num_params: O, from_class: u8) -> O, unchecked, {
    let info = lean_alloc_ctor(0, 1, 1);
    lean_ctor_set(info, 0, num_params);
    lean_ctor_set_uint8(info, size_of::<*const lean_object>() as u32, from_class);
    l_Lean_MapDeclarationExtension_insert___redArg(l_Lean_auxParentProjInfoExt, env, proj, info, 0)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_addAuxParentProjectionInfo___boxed(
    env: O,
    proj: O,
    num_params: O,
    from_class: O,
) -> O {
    unsafe {
        l_Lean_addAuxParentProjectionInfo(env, proj, num_params, lean_unbox(from_class) as u8)
    }
}

entry!(MODULE, "Lean.Environment.getProjectionFnInfo?",
    fn l_Lean_Environment_getProjectionFnInfo_x3f(env: O, proj: O) -> O, owned [env, proj], {
    let ext = l_Lean_projectionFnInfoExt;
    l_Lean_MapDeclarationExtension_find_x3f___redArg(
        global(&raw const l_Lean_instInhabitedProjectionFunctionInfo_default), ext, env, proj, async_mode(ext), 0)
});

entry!(MODULE, "Lean.Environment.isProjectionFn",
    fn l_Lean_Environment_isProjectionFn(env: O, n: O) -> u8, owned [env, n], {
    let ext = l_Lean_projectionFnInfoExt;
    l_Lean_MapDeclarationExtension_contains___redArg(
        global(&raw const l_Lean_instInhabitedProjectionFunctionInfo_default), ext, env, n, async_mode(ext))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_isProjectionFn___boxed(env: O, n: O) -> O {
    lean_box(unsafe { l_Lean_Environment_isProjectionFn(env, n) } as usize)
}

entry!(MODULE, "Lean.Environment.getAuxParentProjectionInfo?",
    fn l_Lean_Environment_getAuxParentProjectionInfo_x3f(env: O, proj: O) -> O, owned [env, proj], {
    let ext = l_Lean_auxParentProjInfoExt;
    l_Lean_MapDeclarationExtension_find_x3f___redArg(
        global(&raw const l_Lean_instInhabitedAuxParentProjectionInfo_default), ext, env, proj, async_mode(ext), 0)
});

/// `env.getProjectionStructureName? projName`: both owned.
fn get_projection_structure_name(env: O, proj: O) -> O {
    unsafe {
        lean_inc_ref(env);
        let info = l_Lean_Environment_getProjectionFnInfo_x3f(env, proj);
        if lean_obj_tag(info) == 0 {
            lean_dec_ref(env);
            return lean_box(0);
        }
        let val = lean_ctor_get(info, 0);
        lean_inc(val);
        lean_dec_ref(info);
        let ctor_name = lean_ctor_get(val, 0);
        lean_inc(ctor_name);
        lean_dec(val);
        let c = l_Lean_Environment_find_x3f(env, ctor_name, 0);
        if lean_obj_tag(c) != 1 {
            lean_dec(c);
            return lean_box(0);
        }
        let (cell, [ci]) = take::<1>(c);
        // `ConstantInfo.ctorInfo val` (tag 6): `val.induct`.
        if lean_obj_tag(ci) == 6 {
            let v = lean_ctor_get(ci, 0);
            lean_inc_ref(v);
            lean_dec_ref(ci);
            let induct = lean_ctor_get(v, 1);
            lean_inc(induct);
            lean_dec_ref(v);
            build(cell, 1, &[induct])
        } else {
            free(cell);
            lean_dec(ci);
            lean_box(0)
        }
    }
}

entry!(MODULE, "Lean.Environment.getProjectionStructureName?",
    fn l_Lean_Environment_getProjectionStructureName_x3f(env: O, proj: O) -> O, owned [env, proj],
    get_projection_structure_name(env, proj));

// `return (← getEnv).f declName` in any `[MonadEnv m] [Monad m]`: `bind getEnv fun env =>
// pure (env.f declName)`.

/// `f___redArg instMonadEnv instMonad declName` (all owned), with `lam` the continuation
/// `(declName, toPure, env)`.
unsafe fn bind_get_env(inst_env: O, inst_monad: O, decl_name: O, lam: *const c_void) -> O {
    unsafe {
        let to_applicative = field(inst_monad, 0);
        let to_bind = field(inst_monad, 1);
        lean_dec_ref(inst_monad);
        let get_env = field(inst_env, 0);
        lean_dec_ref(inst_env);
        let to_pure = field(to_applicative, 1);
        lean_dec_ref(to_applicative);
        let f = closure(lam, 3, &[decl_name, to_pure]);
        apply(to_bind, &[lean_box(0), lean_box(0), get_env, f])
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isProjectionFn___redArg___lam__0(
    decl_name: O,
    to_pure: O,
    env: O,
) -> O {
    unsafe {
        let b = l_Lean_Environment_isProjectionFn(env, decl_name);
        apply(to_pure, &[lean_box(0), lean_box(b as usize)])
    }
}

entry!(MODULE, "Lean.isProjectionFn",
    fn l_Lean_isProjectionFn___redArg(inst_env: O, inst_monad: O, decl_name: O) -> O, owned [inst_env, inst_monad, decl_name],
    bind_get_env(inst_env, inst_monad, decl_name, l_Lean_isProjectionFn___redArg___lam__0 as *const c_void));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isProjectionFn(
    _m: O,
    inst_env: O,
    inst_monad: O,
    decl_name: O,
) -> O {
    unsafe { l_Lean_isProjectionFn___redArg(inst_env, inst_monad, decl_name) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getProjectionFnInfo_x3f___redArg___lam__0(
    decl_name: O,
    to_pure: O,
    env: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_getProjectionFnInfo_x3f(env, decl_name);
        apply(to_pure, &[lean_box(0), r])
    }
}

entry!(MODULE, "Lean.getProjectionFnInfo?",
    fn l_Lean_getProjectionFnInfo_x3f___redArg(inst_env: O, inst_monad: O, decl_name: O) -> O, owned [inst_env, inst_monad, decl_name],
    bind_get_env(inst_env, inst_monad, decl_name, l_Lean_getProjectionFnInfo_x3f___redArg___lam__0 as *const c_void));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getProjectionFnInfo_x3f(
    _m: O,
    inst_env: O,
    inst_monad: O,
    decl_name: O,
) -> O {
    unsafe { l_Lean_getProjectionFnInfo_x3f___redArg(inst_env, inst_monad, decl_name) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getAuxParentProjectionInfo_x3f___redArg___lam__0(
    decl_name: O,
    to_pure: O,
    env: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_getAuxParentProjectionInfo_x3f(env, decl_name);
        apply(to_pure, &[lean_box(0), r])
    }
}

entry!(MODULE, "Lean.getAuxParentProjectionInfo?",
    fn l_Lean_getAuxParentProjectionInfo_x3f___redArg(inst_env: O, inst_monad: O, decl_name: O) -> O, owned [inst_env, inst_monad, decl_name],
    bind_get_env(inst_env, inst_monad, decl_name, l_Lean_getAuxParentProjectionInfo_x3f___redArg___lam__0 as *const c_void));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getAuxParentProjectionInfo_x3f(
    _m: O,
    inst_env: O,
    inst_monad: O,
    decl_name: O,
) -> O {
    unsafe { l_Lean_getAuxParentProjectionInfo_x3f___redArg(inst_env, inst_monad, decl_name) }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_ProjFns, meta_initialize_Lean_ProjFns, initialize_Lean_ProjFns;
    imports: [Lean_EnvExtension: runtime_initialize_Lean_EnvExtension, initialize_Lean_EnvExtension];
    globals: [l_Lean_projectionFnInfoExt, l_Lean_auxParentProjInfoExt];
    aliases: [
        l_Lean_instInhabitedProjectionFunctionInfo_default,
        l_Lean_instInhabitedProjectionFunctionInfo,
        l_Lean_instInhabitedAuxParentProjectionInfo_default,
        l_Lean_instInhabitedAuxParentProjectionInfo,
        l_Lean_instReprProjectionFunctionInfo,
        l_Lean_instReprAuxParentProjectionInfo,
    ];
    runtime: |_| unsafe {
        type Init = unsafe extern "C" fn() -> O;
        let steps: [(Init, *mut O); 2] = [
            (
                l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_,
                &raw mut l_Lean_projectionFnInfoExt,
            ),
            (
                l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_,
                &raw mut l_Lean_auxParentProjInfoExt,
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
        &raw const l_Lean_instInhabitedProjectionFunctionInfo_default as *const (),
        &raw const l_Lean_instInhabitedProjectionFunctionInfo as *const (),
        &raw const l_Lean_instInhabitedAuxParentProjectionInfo_default as *const (),
        &raw const l_Lean_instInhabitedAuxParentProjectionInfo as *const (),
        l_Lean_instReprProjectionFunctionInfo_repr___redArg as *const (),
        l_Lean_instReprProjectionFunctionInfo_repr as *const (),
        l_Lean_instReprProjectionFunctionInfo_repr___boxed as *const (),
        &raw const l_Lean_instReprProjectionFunctionInfo as *const (),
        l_Nat_cast___at___00Lean_instReprProjectionFunctionInfo_repr_spec__0 as *const (),
        l_Lean_instReprAuxParentProjectionInfo_repr___redArg as *const (),
        l_Lean_instReprAuxParentProjectionInfo_repr as *const (),
        l_Lean_instReprAuxParentProjectionInfo_repr___boxed as *const (),
        &raw const l_Lean_instReprAuxParentProjectionInfo as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_ as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_ as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn___lam__0_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2_ as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2949225815____hygCtx___hyg_2____boxed as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2_ as *const (),
        l___private_Lean_ProjFns_0__Lean_initFn_00___x40_Lean_ProjFns_2425873161____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_projectionFnInfoExt as *const (),
        &raw const l_Lean_auxParentProjInfoExt as *const (),
        l_Lean_addProjectionFnInfo as *const (),
        l_Lean_addProjectionFnInfo___boxed as *const (),
        l_Lean_addAuxParentProjectionInfo as *const (),
        l_Lean_addAuxParentProjectionInfo___boxed as *const (),
        l_Lean_Environment_getProjectionFnInfo_x3f as *const (),
        l_Lean_Environment_isProjectionFn as *const (),
        l_Lean_Environment_isProjectionFn___boxed as *const (),
        l_Lean_Environment_getAuxParentProjectionInfo_x3f as *const (),
        l_Lean_Environment_getProjectionStructureName_x3f as *const (),
        l_Lean_isProjectionFn___redArg___lam__0 as *const (),
        l_Lean_isProjectionFn___redArg as *const (),
        l_Lean_isProjectionFn as *const (),
        l_Lean_getProjectionFnInfo_x3f___redArg___lam__0 as *const (),
        l_Lean_getProjectionFnInfo_x3f___redArg as *const (),
        l_Lean_getProjectionFnInfo_x3f as *const (),
        l_Lean_getAuxParentProjectionInfo_x3f___redArg___lam__0 as *const (),
        l_Lean_getAuxParentProjectionInfo_x3f___redArg as *const (),
        l_Lean_getAuxParentProjectionInfo_x3f as *const (),
        runtime_initialize_Lean_ProjFns as *const (),
        meta_initialize_Lean_ProjFns as *const (),
        initialize_Lean_ProjFns as *const (),
    ]
}
