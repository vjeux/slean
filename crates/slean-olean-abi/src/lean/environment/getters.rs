//! Getters of `Lean.Environment` (header, kernel views, the asynchronous context).
//!
//! `Environment` fields: base (`VisibilityMap Kernel.Environment`: private, public),
//! serverBaseExts, checked, asyncConstsMap, asyncCtx?, importRealizationCtx?,
//! localRealizationCtxMap, allRealizations, synthCacheRaw?, declChangeLog, recordingConstGen,
//! constAddedGens, constGen; then the bytes isExporting, isRecordingDeps.
//! `AsyncContext`: declPrefix, realizingStack. `EnvironmentHeader`: mainModule, imports, ...,
//! moduleNames (4).

use super::MODULE;
use crate::lean::data::Obj;
use slean_rt::lean::*;

unsafe extern "C" {
    // `Lean.Environment.toKernelEnv` (`@[export]`, in this module).
    fn lean_elab_environment_to_kernel_env(env: Obj) -> Obj;
}

/// Field 4: `asyncCtx? : Option AsyncContext`.
const ASYNC_CTX: u32 = 4;

/// A getter and its boxed variant: `env` borrowed by the getter, released by the boxed one.
macro_rules! getter {
    ($decl:literal, $name:ident, $boxed:ident, |$env:ident| $body:block) => {
        entry!(addr $decl; fn $name($env: Obj) owned [] $body);

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(env: Obj) -> Obj {
            unsafe {
                let r = $name(env);
                lean_dec_ref(env);
                r
            }
        }
    };
}

getter!(
    "Lean.Environment.header",
    l_Lean_Environment_header,
    l_Lean_Environment_header___boxed,
    |env| {
        let private = lean_ctor_get(lean_ctor_get(env, 0), 0);
        let header = lean_ctor_get(private, 7);
        lean_inc_ref(header);
        header
    }
);

/// Field `i` of the environment's header (a new reference).
unsafe fn header_field(env: Obj, i: u32) -> Obj {
    unsafe {
        let h = l_Lean_Environment_header(env);
        let f = lean_ctor_get(h, i);
        lean_inc(f);
        lean_dec_ref(h);
        f
    }
}

getter!(
    "Lean.Environment.imports",
    l_Lean_Environment_imports,
    l_Lean_Environment_imports___boxed,
    |env| { header_field(env, 1) }
);

getter!(
    "Lean.Environment.mainModule",
    l_Lean_Environment_mainModule,
    l_Lean_Environment_mainModule___boxed,
    |env| { header_field(env, 0) }
);

getter!(
    "Lean.Environment.allImportedModuleNames",
    l_Lean_Environment_allImportedModuleNames,
    l_Lean_Environment_allImportedModuleNames___boxed,
    |env| { header_field(env, 4) }
);

getter!(
    "Lean.Environment.trackedGen",
    l_Lean_Environment_trackedGen,
    l_Lean_Environment_trackedGen___boxed,
    |env| {
        let private = lean_ctor_get(lean_ctor_get(env, 0), 0);
        let g = lean_ctor_get(private, 6);
        lean_inc(g);
        g
    }
);

getter!(
    "Lean.Environment.realizingStack",
    l_Lean_Environment_realizingStack,
    l_Lean_Environment_realizingStack___boxed,
    |env| {
        let ctx = lean_ctor_get(env, ASYNC_CTX);
        if lean_is_scalar(ctx) {
            lean_box(0)
        } else {
            let stack = lean_ctor_get(lean_ctor_get(ctx, 0), 1);
            lean_inc(stack);
            stack
        }
    }
);

entry!(scalar "Lean.Environment.isRealizing"; fn l_Lean_Environment_isRealizing(env: Obj) -> u8; owned [] {
    let ctx = lean_ctor_get(env, ASYNC_CTX);
    if lean_is_scalar(ctx) {
        0
    } else {
        // `!realizingStack.isEmpty`
        u8::from(!lean_is_scalar(lean_ctor_get(lean_ctor_get(ctx, 0), 1)))
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_isRealizing___boxed(env: Obj) -> Obj {
    unsafe {
        let r = l_Lean_Environment_isRealizing(env);
        lean_dec_ref(env);
        lean_box(r as usize)
    }
}

/// A field of the kernel environment `toKernelEnv env` (`env` owned).
unsafe fn kernel_field(env: Obj, i: u32) -> Obj {
    unsafe {
        let k = lean_elab_environment_to_kernel_env(env);
        let f = lean_ctor_get(k, i);
        lean_inc_ref(f);
        lean_dec_ref(k);
        f
    }
}

entry!(addr "Lean.Environment.constants"; fn l_Lean_Environment_constants(env: Obj) owned [env] {
    kernel_field(env, 0)
});

entry!(addr "Lean.Environment.const2ModIdx"; fn l_Lean_Environment_const2ModIdx(env: Obj) owned [env] {
    kernel_field(env, 2)
});

entry!(obj "Lean.Environment.asyncPrefix?"; fn l_Lean_Environment_asyncPrefix_x3f(env: Obj) owned [env] {
    let ctx = lean_ctor_get(env, ASYNC_CTX);
    lean_inc(ctx);
    lean_dec_ref(env);
    if lean_is_scalar(ctx) {
        return lean_box(0);
    }
    // `ctx.map (·.declPrefix)`, reusing the `some` cell when exclusive.
    let val = lean_ctor_get(ctx, 0);
    let reuse = lean_is_exclusive(ctx);
    if !reuse {
        lean_inc(val);
        lean_dec(ctx);
    }
    let prefix = lean_ctor_get(val, 0);
    lean_inc(prefix);
    lean_dec(val);
    if reuse {
        lean_ctor_set(ctx, 0, prefix);
        ctx
    } else {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, prefix);
        r
    }
});

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_header as *const (),
        l_Lean_Environment_imports as *const (),
        l_Lean_Environment_mainModule as *const (),
        l_Lean_Environment_constants as *const (),
        l_Lean_Environment_const2ModIdx as *const (),
        l_Lean_Environment_asyncPrefix_x3f as *const (),
        l_Lean_Environment_isRealizing as *const (),
        l_Lean_Environment_realizingStack as *const (),
        l_Lean_Environment_trackedGen as *const (),
        l_Lean_Environment_allImportedModuleNames as *const (),
    ]
}
