//! Scope switches and the kernel environment of `Lean.Environment` (Lean.Environment:
//! `setExporting`, `unlockAsync`, `toKernelEnv`, `updateBaseAfterKernelAdd`).

use super::MODULE;
use super::recording::{ENV_OBJS, with_field};
use crate::lean::data::Obj;
use slean_rt::lean::*;

entry!(diff "Lean.Environment.setExporting", env; fn l_Lean_Environment_setExporting(env: Obj, is_exporting: u8) owned [env] {
    // Only modules have a public scope: `if !env.header.isModule || env.isExporting == isExporting
    // then env else { env with isExporting }`.
    let header = lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 7);
    let is_module = *lean_ctor_scalar_cptr(header).add(4) != 0;
    let flag = lean_ctor_scalar_cptr(env);
    if !is_module || (*flag != 0) == (is_exporting != 0) {
        return env;
    }
    let r = if lean_is_exclusive(env) {
        env
    } else {
        let r = lean_alloc_ctor(0, ENV_OBJS, 2);
        for j in 0..ENV_OBJS {
            let f = lean_ctor_get(env, j);
            lean_inc(f);
            lean_ctor_set(r, j, f);
        }
        *lean_ctor_scalar_cptr(r).add(1) = *flag.add(1);
        lean_dec(env);
        r
    };
    *lean_ctor_scalar_cptr(r) = is_exporting;
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_setExporting___boxed(
    env: Obj,
    is_exporting: Obj,
) -> Obj {
    unsafe { l_Lean_Environment_setExporting(env, lean_unbox(is_exporting) as u8) }
}

entry!(diff "Lean.Environment.unlockAsync", env; fn l_Lean_Environment_unlockAsync(env: Obj) owned [env] {
    // `{ env with asyncCtx? := none }`
    with_field(env, 4, lean_box(0))
});

// The kernel environment (`checked`: the task of the environment the kernel checked) and its
// update after the kernel added declarations (C++ exports).

entry!(addr "Lean.Environment.toKernelEnv"; fn lean_elab_environment_to_kernel_env(env: Obj) owned [env] {
    let checked = lean_ctor_get(env, 2);
    lean_inc_ref(checked);
    lean_dec_ref(env);
    lean_task_get_own(checked)
});

entry!(diff "Lean.Environment.updateBaseAfterKernelAdd", env; fn lean_elab_environment_update_base_after_kernel_add(env: Obj, kenv: Obj) owned [env, kenv] {
    // `{ env with checked := .pure kenv }`
    with_field(env, 2, lean_task_pure(kenv))
});

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_setExporting___boxed as *const (),
        l_Lean_Environment_unlockAsync as *const (),
        lean_elab_environment_to_kernel_env as *const (),
        lean_elab_environment_update_base_after_kernel_add as *const (),
    ]
}
