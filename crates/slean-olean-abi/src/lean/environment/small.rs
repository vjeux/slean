//! Small definitions of `Lean.Environment` (Lean.Environment): `useDefaultIfOtherFieldGiven`,
//! `OLeanEntries`, the `Inhabited` instances of `OLeanEntries` and `VisibilityMap`, and
//! `OLeanLevel.adjustFileName`.

use super::MODULE;
use crate::lean::data::Obj;
use slean_leanobj::statics::StaticString;
use slean_rt::lean::*;

unsafe extern "C" {
    // `Init`.
    fn l_System_FilePath_addExtension(p: Obj, ext: Obj) -> Obj;
}

entry!(obj "Lean.useDefaultIfOtherFieldGiven"; fn l_Lean_useDefaultIfOtherFieldGiven(_alpha: Obj, _beta: Obj, default: Obj, _other: Obj) owned [] {
    lean_inc(default);
    default
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_useDefaultIfOtherFieldGiven___boxed(
    alpha: Obj,
    beta: Obj,
    default: Obj,
    other: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_useDefaultIfOtherFieldGiven(alpha, beta, default, other);
        lean_dec(other);
        lean_dec(default);
        r
    }
}

/// `⟨a, a, a⟩` (`a` owned): `OLeanEntries` (exported, server, private), or `VisibilityMap`
/// (private, public) with `n = 2`.
unsafe fn replicate(a: Obj, n: u32) -> Obj {
    unsafe {
        for _ in 1..n {
            lean_inc(a);
        }
        let r = lean_alloc_ctor(0, n, 0);
        for i in 0..n {
            lean_ctor_set(r, i, a);
        }
        r
    }
}

entry!(obj "Lean.OLeanEntries.uniform"; fn l_Lean_OLeanEntries_uniform(_alpha: Obj, a: Obj) owned [a] {
    replicate(a, 3)
});

entry!(obj "Lean.instInhabitedOLeanEntries"; fn l_Lean_instInhabitedOLeanEntries(_alpha: Obj, inst: Obj) owned [inst] {
    replicate(inst, 3)
});

entry!(obj "Lean.instInhabitedOLeanEntries.default"; fn l_Lean_instInhabitedOLeanEntries_default(_alpha: Obj, inst: Obj) owned [inst] {
    replicate(inst, 3)
});

entry!(obj "Lean.instInhabitedVisibilityMap.default"; fn l_Lean_instInhabitedVisibilityMap_default(_alpha: Obj, inst: Obj) owned [inst] {
    replicate(inst, 2)
});

entry!(addr "Lean.OLeanEntries.get"; fn l_Lean_OLeanEntries_get(_alpha: Obj, e: Obj, level: u8) owned [] {
    // `OLeanLevel`: exported (0), server (1), private (2).
    let v = lean_ctor_get(e, u32::from(level.min(2)));
    lean_inc(v);
    v
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_OLeanEntries_get___boxed(alpha: Obj, e: Obj, level: Obj) -> Obj {
    unsafe {
        let r = l_Lean_OLeanEntries_get(alpha, e, lean_unbox(level) as u8);
        lean_dec_ref(e);
        r
    }
}

static SERVER: StaticString<7> = slean_leanobj::static_string!("server");
static PRIVATE: StaticString<8> = slean_leanobj::static_string!("private");

entry!(obj "Lean.OLeanLevel.adjustFileName"; fn l_Lean_OLeanLevel_adjustFileName(base: Obj, level: u8) owned [base] {
    match level {
        0 => base,
        1 => l_System_FilePath_addExtension(base, SERVER.get()),
        _ => l_System_FilePath_addExtension(base, PRIVATE.get()),
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_OLeanLevel_adjustFileName___boxed(base: Obj, level: Obj) -> Obj {
    unsafe { l_Lean_OLeanLevel_adjustFileName(base, lean_unbox(level) as u8) }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_useDefaultIfOtherFieldGiven___boxed as *const (),
        l_Lean_OLeanEntries_uniform as *const (),
        l_Lean_instInhabitedOLeanEntries as *const (),
        l_Lean_instInhabitedOLeanEntries_default as *const (),
        l_Lean_instInhabitedVisibilityMap_default as *const (),
        l_Lean_OLeanEntries_get___boxed as *const (),
        l_Lean_OLeanLevel_adjustFileName___boxed as *const (),
    ]
}
