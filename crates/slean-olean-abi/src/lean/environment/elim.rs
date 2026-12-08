//! `casesOn`-style eliminators of `Lean.Environment`'s inductive types (`T.ctorElim`,
//! `T.c_elim`), as the compiler emits them: for an enumeration the alternative is returned;
//! otherwise the matching alternative is applied to the constructor's fields.

use super::MODULE;
use slean_rt::lean::*;

type Obj = *mut lean_object;

// Enumerations (`ConstantKind`, `AsyncBranch`, `Environment.Visibility`, `OLeanLevel`): the
// value is a scalar and the alternative is returned.

macro_rules! enum_elims {
    ($decl:literal, $ctor_elim:ident, $ctor_elim_boxed:ident; $($elim_decl:literal, $elim:ident, $elim_boxed:ident;)*) => {
        entry!(obj $decl; fn $ctor_elim(_motive: Obj, _ctor_idx: Obj, _t: u8, _h: Obj, k: Obj) owned [] {
            lean_inc(k);
            k
        });

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $ctor_elim_boxed(motive: Obj, ctor_idx: Obj, t: Obj, h: Obj, k: Obj) -> Obj {
            unsafe {
                let r = $ctor_elim(motive, ctor_idx, lean_unbox(t) as u8, h, k);
                lean_dec(k);
                lean_dec(ctor_idx);
                r
            }
        }

        $(
            entry!(obj $elim_decl; fn $elim(_motive: Obj, _t: u8, _h: Obj, c: Obj) owned [] {
                lean_inc(c);
                c
            });

            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $elim_boxed(motive: Obj, t: Obj, h: Obj, c: Obj) -> Obj {
                unsafe {
                    let r = $elim(motive, lean_unbox(t) as u8, h, c);
                    lean_dec(c);
                    r
                }
            }
        )*
    };
}

enum_elims! {
    "Lean.ConstantKind.ctorElim", l_Lean_ConstantKind_ctorElim, l_Lean_ConstantKind_ctorElim___boxed;
    "Lean.ConstantKind.defn.elim", l_Lean_ConstantKind_defn_elim, l_Lean_ConstantKind_defn_elim___boxed;
    "Lean.ConstantKind.thm.elim", l_Lean_ConstantKind_thm_elim, l_Lean_ConstantKind_thm_elim___boxed;
    "Lean.ConstantKind.axiom.elim", l_Lean_ConstantKind_axiom_elim, l_Lean_ConstantKind_axiom_elim___boxed;
    "Lean.ConstantKind.opaque.elim", l_Lean_ConstantKind_opaque_elim, l_Lean_ConstantKind_opaque_elim___boxed;
    "Lean.ConstantKind.quot.elim", l_Lean_ConstantKind_quot_elim, l_Lean_ConstantKind_quot_elim___boxed;
    "Lean.ConstantKind.induct.elim", l_Lean_ConstantKind_induct_elim, l_Lean_ConstantKind_induct_elim___boxed;
    "Lean.ConstantKind.ctor.elim", l_Lean_ConstantKind_ctor_elim, l_Lean_ConstantKind_ctor_elim___boxed;
    "Lean.ConstantKind.recursor.elim", l_Lean_ConstantKind_recursor_elim, l_Lean_ConstantKind_recursor_elim___boxed;
}

enum_elims! {
    "Lean.AsyncBranch.ctorElim", l_Lean_AsyncBranch_ctorElim, l_Lean_AsyncBranch_ctorElim___boxed;
    "Lean.AsyncBranch.mainEnv.elim", l_Lean_AsyncBranch_mainEnv_elim, l_Lean_AsyncBranch_mainEnv_elim___boxed;
    "Lean.AsyncBranch.asyncEnv.elim", l_Lean_AsyncBranch_asyncEnv_elim, l_Lean_AsyncBranch_asyncEnv_elim___boxed;
}

enum_elims! {
    "Lean.Environment.Visibility.ctorElim", l_Lean_Environment_Visibility_ctorElim, l_Lean_Environment_Visibility_ctorElim___boxed;
    "Lean.Environment.Visibility.private.elim", l_Lean_Environment_Visibility_private_elim, l_Lean_Environment_Visibility_private_elim___boxed;
    "Lean.Environment.Visibility.public.elim", l_Lean_Environment_Visibility_public_elim, l_Lean_Environment_Visibility_public_elim___boxed;
}

enum_elims! {
    "Lean.OLeanLevel.ctorElim", l_Lean_OLeanLevel_ctorElim, l_Lean_OLeanLevel_ctorElim___boxed;
    "Lean.OLeanLevel.exported.elim", l_Lean_OLeanLevel_exported_elim, l_Lean_OLeanLevel_exported_elim___boxed;
    "Lean.OLeanLevel.server.elim", l_Lean_OLeanLevel_server_elim, l_Lean_OLeanLevel_server_elim___boxed;
    "Lean.OLeanLevel.private.elim", l_Lean_OLeanLevel_private_elim, l_Lean_OLeanLevel_private_elim___boxed;
}

/// `T.ctorElim._redArg (t k)` of a type whose constructors hold only object fields: the fields
/// (fresh references) of `t` (owned) are applied to `k` (owned); a constructor without fields is
/// a scalar and `k` itself is the result.
unsafe fn apply_fields(t: Obj, k: Obj) -> Obj {
    unsafe {
        if lean_is_scalar(t) {
            return k;
        }
        let n = lean_ctor_num_objs(t) as usize;
        let mut fields = [std::ptr::null_mut(); 5];
        for (i, f) in fields.iter_mut().enumerate().take(n) {
            *f = lean_ctor_get(t, i as u32);
            lean_inc(*f);
        }
        lean_dec_ref(t);
        match n {
            0 => k,
            1 => lean_apply_1(k, fields[0]),
            2 => lean_apply_2(k, fields[0], fields[1]),
            3 => lean_apply_3(k, fields[0], fields[1], fields[2]),
            4 => lean_apply_4(k, fields[0], fields[1], fields[2], fields[3]),
            _ => lean_apply_5(k, fields[0], fields[1], fields[2], fields[3], fields[4]),
        }
    }
}

// `Kernel.Exception` and `EnvExtension.WriteLog`: object fields only; the eliminated value and
// the alternative are owned.

macro_rules! object_elims {
    ($decl:literal, $ctor_elim:ident, $ctor_elim_boxed:ident; $($elim_decl:literal, $elim:ident;)*) => {
        entry!(obj $decl; fn $ctor_elim(_motive: Obj, _ctor_idx: Obj, t: Obj, _h: Obj, k: Obj) owned [t, k] {
            apply_fields(t, k)
        });

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $ctor_elim_boxed(motive: Obj, ctor_idx: Obj, t: Obj, h: Obj, k: Obj) -> Obj {
            unsafe {
                let r = $ctor_elim(motive, ctor_idx, t, h, k);
                lean_dec(ctor_idx);
                r
            }
        }

        $(
            entry!(obj $elim_decl; fn $elim(_motive: Obj, t: Obj, _h: Obj, k: Obj) owned [t, k] {
                apply_fields(t, k)
            });
        )*
    };
}

object_elims! {
    "Lean.Kernel.Exception.ctorElim", l_Lean_Kernel_Exception_ctorElim, l_Lean_Kernel_Exception_ctorElim___boxed;
    "Lean.Kernel.Exception.unknownConstant.elim", l_Lean_Kernel_Exception_unknownConstant_elim;
    "Lean.Kernel.Exception.alreadyDeclared.elim", l_Lean_Kernel_Exception_alreadyDeclared_elim;
    "Lean.Kernel.Exception.declTypeMismatch.elim", l_Lean_Kernel_Exception_declTypeMismatch_elim;
    "Lean.Kernel.Exception.declHasMVars.elim", l_Lean_Kernel_Exception_declHasMVars_elim;
    "Lean.Kernel.Exception.declHasFVars.elim", l_Lean_Kernel_Exception_declHasFVars_elim;
    "Lean.Kernel.Exception.funExpected.elim", l_Lean_Kernel_Exception_funExpected_elim;
    "Lean.Kernel.Exception.typeExpected.elim", l_Lean_Kernel_Exception_typeExpected_elim;
    "Lean.Kernel.Exception.letTypeMismatch.elim", l_Lean_Kernel_Exception_letTypeMismatch_elim;
    "Lean.Kernel.Exception.exprTypeMismatch.elim", l_Lean_Kernel_Exception_exprTypeMismatch_elim;
    "Lean.Kernel.Exception.appTypeMismatch.elim", l_Lean_Kernel_Exception_appTypeMismatch_elim;
    "Lean.Kernel.Exception.invalidProj.elim", l_Lean_Kernel_Exception_invalidProj_elim;
    "Lean.Kernel.Exception.thmTypeIsNotProp.elim", l_Lean_Kernel_Exception_thmTypeIsNotProp_elim;
    "Lean.Kernel.Exception.other.elim", l_Lean_Kernel_Exception_other_elim;
    "Lean.Kernel.Exception.deterministicTimeout.elim", l_Lean_Kernel_Exception_deterministicTimeout_elim;
    "Lean.Kernel.Exception.excessiveMemory.elim", l_Lean_Kernel_Exception_excessiveMemory_elim;
    "Lean.Kernel.Exception.deepRecursion.elim", l_Lean_Kernel_Exception_deepRecursion_elim;
    "Lean.Kernel.Exception.interrupted.elim", l_Lean_Kernel_Exception_interrupted_elim;
}

object_elims! {
    "Lean.EnvExtension.WriteLog.ctorElim", l_Lean_EnvExtension_WriteLog_ctorElim, l_Lean_EnvExtension_WriteLog_ctorElim___boxed;
    "Lean.EnvExtension.WriteLog.decl.elim", l_Lean_EnvExtension_WriteLog_decl_elim;
    "Lean.EnvExtension.WriteLog.missing.elim", l_Lean_EnvExtension_WriteLog_missing_elim;
    "Lean.EnvExtension.WriteLog.unlogged.elim", l_Lean_EnvExtension_WriteLog_unlogged_elim;
}

/// `EnvExtension.AsyncMode.ctorElim._redArg (t k)`: `t` borrowed, `k` owned; only `async` has a
/// field, the scalar `branch`, which is boxed for `k`.
unsafe fn async_mode_elim(t: Obj, k: Obj) -> Obj {
    unsafe {
        if lean_obj_tag(t) == 3 {
            let branch = *lean_ctor_scalar_cptr(t);
            lean_apply_1(k, lean_box(branch as usize))
        } else {
            k
        }
    }
}

entry!(obj "Lean.EnvExtension.AsyncMode.ctorElim"; fn l_Lean_EnvExtension_AsyncMode_ctorElim(_motive: Obj, _ctor_idx: Obj, t: Obj, _h: Obj, k: Obj) owned [k] {
    async_mode_elim(t, k)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_AsyncMode_ctorElim___boxed(
    motive: Obj,
    ctor_idx: Obj,
    t: Obj,
    h: Obj,
    k: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_AsyncMode_ctorElim(motive, ctor_idx, t, h, k);
        lean_dec(t);
        lean_dec(ctor_idx);
        r
    }
}

macro_rules! async_mode_elims {
    ($($decl:literal, $elim:ident, $elim_boxed:ident;)*) => {
        $(
            entry!(obj $decl; fn $elim(_motive: Obj, t: Obj, _h: Obj, c: Obj) owned [c] {
                async_mode_elim(t, c)
            });

            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $elim_boxed(motive: Obj, t: Obj, h: Obj, c: Obj) -> Obj {
                unsafe {
                    let r = $elim(motive, t, h, c);
                    lean_dec(t);
                    r
                }
            }
        )*
    };
}

async_mode_elims! {
    "Lean.EnvExtension.AsyncMode.sync.elim", l_Lean_EnvExtension_AsyncMode_sync_elim, l_Lean_EnvExtension_AsyncMode_sync_elim___boxed;
    "Lean.EnvExtension.AsyncMode.local.elim", l_Lean_EnvExtension_AsyncMode_local_elim, l_Lean_EnvExtension_AsyncMode_local_elim___boxed;
    "Lean.EnvExtension.AsyncMode.mainOnly.elim", l_Lean_EnvExtension_AsyncMode_mainOnly_elim, l_Lean_EnvExtension_AsyncMode_mainOnly_elim___boxed;
    "Lean.EnvExtension.AsyncMode.async.elim", l_Lean_EnvExtension_AsyncMode_async_elim, l_Lean_EnvExtension_AsyncMode_async_elim___boxed;
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_ConstantKind_ctorElim as *const (),
        l_Lean_Kernel_Exception_ctorElim as *const (),
        l_Lean_EnvExtension_WriteLog_ctorElim as *const (),
        l_Lean_EnvExtension_AsyncMode_ctorElim as *const (),
    ]
}
