//! `Lean.Kernel.Environment` (the kernel's environment: constants, diagnostics, `const2ModIdx`,
//! extension states, IR base extensions, extension generations, the tracked generation, the
//! header; `quotInit` scalar) and its exports to the C++ kernel.

use super::MODULE;
use crate::lean::data::{Obj, phashmap_find, phashmap_insert, smap_find, smap_insert, some};
use slean_rt::lean::*;

/// `Kernel.Environment` has 8 object fields, then the `quotInit` byte; `Kernel.Diagnostics` has
/// `unfoldCounter`, then the `enabled` byte.
const ENV_OBJS: u32 = 8;

/// Takes a new reference to every object field of `env` but `skip`, and releases `env`: the
/// compiled code's way of taking a shared structure apart before rebuilding it.
unsafe fn copy_fields(env: Obj, skip: Option<u32>) -> [Obj; ENV_OBJS as usize] {
    unsafe {
        let mut fields = [std::ptr::null_mut(); ENV_OBJS as usize];
        for (i, f) in fields.iter_mut().enumerate() {
            *f = lean_ctor_get(env, i as u32);
        }
        for i in (0..ENV_OBJS as usize).rev() {
            if Some(i as u32) != skip {
                lean_inc(fields[i]);
            }
        }
        lean_dec(env);
        fields
    }
}

/// A new `Kernel.Environment` cell of `fields` and `quot_init`.
unsafe fn alloc_env(fields: &[Obj; ENV_OBJS as usize], quot_init: u8) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(0, ENV_OBJS, 1);
        for (i, &f) in fields.iter().enumerate() {
            lean_ctor_set(r, i as u32, f);
        }
        *lean_ctor_scalar_cptr(r) = quot_init;
        r
    }
}

// `Kernel.Diagnostics`.

entry!(scalar "Lean.Kernel.Diagnostics.isEnabled"; fn lean_kernel_diag_is_enabled(d: Obj) -> u8; owned [d] {
    let enabled = *lean_ctor_scalar_cptr(d);
    lean_dec_ref(d);
    enabled
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_Environment_Diagnostics_isEnabled___boxed(d: Obj) -> Obj {
    unsafe { lean_box(lean_kernel_diag_is_enabled(d) as usize) }
}

entry!(addr "Lean.Kernel.Environment.getDiagnostics"; fn lean_kernel_get_diag(env: Obj) owned [env] {
    let d = lean_ctor_get(env, 1);
    lean_inc_ref(d);
    lean_dec_ref(env);
    d
});

entry!(diff "Lean.Kernel.Environment.setDiagnostics", env; fn lean_kernel_set_diag(env: Obj, diag: Obj) owned [env, diag] {
    if lean_is_exclusive(env) {
        lean_dec(lean_ctor_get(env, 1));
        lean_ctor_set(env, 1, diag);
        env
    } else {
        let quot_init = *lean_ctor_scalar_cptr(env);
        let mut fields = copy_fields(env, Some(1));
        fields[1] = diag;
        alloc_env(&fields, quot_init)
    }
});

entry!(scalar "Lean.Kernel.Environment.isDiagnosticsEnabled"; fn l_Lean_Kernel_Environment_isDiagnosticsEnabled(env: Obj) -> u8; owned [] {
    let d = lean_ctor_get(env, 1);
    *lean_ctor_scalar_cptr(d)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_Environment_isDiagnosticsEnabled___boxed(env: Obj) -> Obj {
    unsafe {
        let r = l_Lean_Kernel_Environment_isDiagnosticsEnabled(env);
        lean_dec_ref(env);
        lean_box(r as usize)
    }
}

entry!(diff "Lean.Kernel.Environment.enableDiag", env; fn l_Lean_Kernel_Environment_enableDiag(env: Obj, flag: u8) owned [env] {
    // `{ env with diagnostics.enabled := flag }`, reusing both cells when exclusive.
    let diag = lean_ctor_get(env, 1);
    let quot_init = *lean_ctor_scalar_cptr(env);
    let (env_cell, fields) = if lean_is_exclusive(env) {
        (Some(env), None)
    } else {
        (None, Some(copy_fields(env, None)))
    };
    let counter = lean_ctor_get(diag, 0);
    let diag1 = if lean_is_exclusive(diag) {
        diag
    } else {
        lean_inc(counter);
        lean_dec(diag);
        let d = lean_alloc_ctor(0, 1, 1);
        lean_ctor_set(d, 0, counter);
        d
    };
    *lean_ctor_scalar_cptr(diag1) = flag;
    match (env_cell, fields) {
        (Some(e), _) => {
            lean_ctor_set(e, 1, diag1);
            e
        }
        (None, Some(mut fields)) => {
            fields[1] = diag1;
            alloc_env(&fields, quot_init)
        }
        (None, None) => unreachable!(),
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_Environment_enableDiag___boxed(env: Obj, flag: Obj) -> Obj {
    unsafe { l_Lean_Kernel_Environment_enableDiag(env, lean_unbox(flag) as u8) }
}

// Exports to the C++ kernel.

entry!(opt_addr "Lean.Kernel.Environment.find?"; fn lean_environment_find(env: Obj, n: Obj) owned [env, n] {
    let constants = lean_ctor_get(env, 0);
    lean_inc_ref(constants);
    lean_dec_ref(env);
    let r = match smap_find(constants, n) {
        Some(c) => some(c),
        None => lean_box(0),
    };
    lean_dec(n);
    lean_dec_ref(constants);
    r
});

entry!(scalar "Lean.Kernel.Environment.quotInit"; fn lean_environment_quot_init(env: Obj) -> u8; owned [env] {
    let q = *lean_ctor_scalar_cptr(env);
    lean_dec_ref(env);
    q
});

entry!(diff "Lean.Kernel.Environment.markQuotInit", env; fn lean_environment_mark_quot_init(env: Obj) owned [env] {
    let r = if lean_is_exclusive(env) {
        env
    } else {
        let fields = copy_fields(env, None);
        alloc_env(&fields, 0)
    };
    *lean_ctor_scalar_cptr(r) = 1;
    r
});

// `Lean.Kernel` operations on the elaborator's `Environment` (`base.private` is the kernel
// environment of private declarations; `checked` is its task once checked).

entry!(scalar "Lean.Kernel.isDiagnosticsEnabled"; fn l_Lean_Kernel_isDiagnosticsEnabled(env: Obj) -> u8; owned [] {
    let base = lean_ctor_get(env, 0);
    l_Lean_Kernel_Environment_isDiagnosticsEnabled(lean_ctor_get(base, 0))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_isDiagnosticsEnabled___boxed(env: Obj) -> Obj {
    unsafe {
        let r = l_Lean_Kernel_isDiagnosticsEnabled(env);
        lean_dec_ref(env);
        lean_box(r as usize)
    }
}

entry!(addr "Lean.Kernel.getDiagnostics"; fn l_Lean_Kernel_getDiagnostics(env: Obj) owned [env] {
    let checked = lean_ctor_get(env, 2);
    lean_inc_ref(checked);
    lean_dec_ref(env);
    let k = lean_task_get_own(checked);
    let d = lean_ctor_get(k, 1);
    lean_inc_ref(d);
    lean_dec(k);
    d
});

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        lean_kernel_diag_is_enabled as *const (),
        lean_kernel_get_diag as *const (),
        lean_kernel_set_diag as *const (),
        lean_environment_find as *const (),
        lean_environment_quot_init as *const (),
        lean_environment_mark_quot_init as *const (),
        l_Lean_Kernel_Environment_enableDiag as *const (),
        l_Lean_Kernel_getDiagnostics as *const (),
        lean_environment_add as *const (),
        lean_kernel_record_unfold as *const (),
    ]
}

unsafe extern "C" {
    // `Lean.Declaration`.
    fn l_Lean_ConstantInfo_name(c: Obj) -> Obj;
}

entry!(diff_if "Lean.Kernel.Environment.add", env, {
    // Stage 1 (the imported constants' hash map) inserts with Lean's code.
    *lean_ctor_scalar_cptr(lean_ctor_get(env, 0)) == 0
}; fn lean_environment_add(env: Obj, cinfo: Obj) owned [env, cinfo] {
    // `{ env with constants := env.constants.insert cinfo.name cinfo }`
    let (cell, fields, quot_init) = if lean_is_exclusive(env) {
        (Some(env), None, 0)
    } else {
        let q = *lean_ctor_scalar_cptr(env);
        (None, Some(copy_fields(env, None)), q)
    };
    let constants = match &fields {
        Some(f) => f[0],
        None => lean_ctor_get(env, 0),
    };
    let name = l_Lean_ConstantInfo_name(cinfo);
    let Some(constants) = smap_insert(constants, name, cinfo) else {
        unreachable!("stage 1 is Lean's");
    };
    match (cell, fields) {
        (Some(e), _) => {
            lean_ctor_set(e, 0, constants);
            e
        }
        (None, Some(mut f)) => {
            f[0] = constants;
            alloc_env(&f, quot_init)
        }
        (None, None) => unreachable!(),
    }
});

entry!(obj "Lean.Kernel.Diagnostics.recordUnfold"; fn lean_kernel_record_unfold(d: Obj, decl_name: Obj) owned [d, decl_name] {
    // `if d.enabled then { d with unfoldCounter := d.unfoldCounter.insert declName (count + 1) }`
    let enabled = *lean_ctor_scalar_cptr(d);
    if enabled == 0 {
        lean_dec(decl_name);
        return d;
    }
    let counter = lean_ctor_get(d, 0);
    lean_inc_ref(counter);
    lean_dec_ref(d);
    let n = match phashmap_find(counter, decl_name) {
        Some(c) => {
            // The lookup's `some`, built and dropped by Lean.
            slean_leanobj::abi::add_heartbeats(1);
            lean_nat_add(c, lean_unsigned_to_nat(1))
        }
        None => lean_unsigned_to_nat(1),
    };
    let counter = phashmap_insert(counter, decl_name, n);
    let r = lean_alloc_ctor(0, 1, 1);
    lean_ctor_set(r, 0, counter);
    *lean_ctor_scalar_cptr(r) = enabled;
    r
});
