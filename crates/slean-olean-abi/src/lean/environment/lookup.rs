//! Constant lookups of `Lean.Environment` (Lean.Environment: `find?`, `contains`,
//! `findAsync?`, `findConstVal?`, `getModuleIdxFor?`, `isImportedConst`, `isConstructor`,
//! `isSafeDefinition`, `getModuleIdx?`).
//!
//! The imported constants are in the `map₁` hash map of the current scope's kernel environment
//! (`env.base.get env`: the public one while exporting). Other constants (this module's, added
//! asynchronously or realized) are found by `findAsyncCore?`, which is still Lean's.

use super::MODULE;
use super::basic::{
    l_Lean_AsyncConstantInfo_ofConstantInfo, l_Lean_AsyncConstantInfo_toConstantInfo,
};
use crate::lean::data::{Obj, hashmap_get, some};
use slean_record::ConstPart;
use slean_rt::lean::*;

/// Records a read of the constant `n` (borrowed) that the file being elaborated may have added
/// (INCREMENTAL.md 11). Called on the local paths only: an imported constant cannot change while
/// a file elaborates, so imported lookups pay nothing.
#[inline]
unsafe fn record_local(n: Obj, part: ConstPart) {
    if slean_record::active() {
        slean_record::record_local(unsafe { slean_leanobj::fingerprint::name_fp(n) }, part);
    }
}

unsafe extern "C" {
    // Still Lean's: `Environment.findAsyncCore? env n skipRealize` (owned `env` and `n`).
    fn l___private_Lean_Environment_0__Lean_Environment_findAsyncCore_x3f(
        env: Obj,
        n: Obj,
        skip_realize: u8,
    ) -> Obj;
    // `Lean.Declaration`.
    fn l_Lean_ConstantInfo_toConstantVal(c: Obj) -> Obj;
}

/// `env.base.get env` (borrowed): the private kernel environment, or the public one while
/// exporting.
unsafe fn base_get(env: Obj) -> Obj {
    unsafe {
        let exporting = *lean_ctor_scalar_cptr(env) != 0;
        lean_ctor_get(lean_ctor_get(env, 0), if exporting { 1 } else { 0 })
    }
}

/// `(env.base.get env).constants.map₁[n]?`, borrowed.
unsafe fn find_imported(env: Obj, n: Obj) -> Option<Obj> {
    unsafe { hashmap_get(lean_ctor_get(lean_ctor_get(base_get(env), 0), 0), n) }
}

/// `findAsyncCore? env n skipRealize` (owned arguments).
unsafe fn find_async_core(env: Obj, n: Obj, skip_realize: u8) -> Obj {
    unsafe {
        l___private_Lean_Environment_0__Lean_Environment_findAsyncCore_x3f(env, n, skip_realize)
    }
}

/// `o.map f` on an owned `Option`, reusing its cell when exclusive (as Lean's compiled code
/// does, so allocations match); `f` consumes the value.
unsafe fn option_map(o: Obj, f: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        if lean_is_scalar(o) {
            return o;
        }
        let v = lean_ctor_get(o, 0);
        if lean_is_exclusive(o) {
            lean_ctor_set(o, 0, f(v));
            o
        } else {
            lean_inc(v);
            lean_dec(o);
            let r = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(r, 0, f(v));
            r
        }
    }
}

entry!(opt_addr "Lean.Environment.find?"; fn l_Lean_Environment_find_x3f(env: Obj, n: Obj, skip_realize: u8) owned [env, n] {
    match find_imported(env, n) {
        Some(c) => {
            let r = some(c);
            lean_dec(n);
            lean_dec_ref(env);
            r
        }
        None => {
            record_local(n, ConstPart::Body);
            option_map(find_async_core(env, n, skip_realize), |c| l_Lean_AsyncConstantInfo_toConstantInfo(c))
        }
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_find_x3f___boxed(
    env: Obj,
    n: Obj,
    skip_realize: Obj,
) -> Obj {
    unsafe { l_Lean_Environment_find_x3f(env, n, lean_unbox(skip_realize) as u8) }
}

entry!(scalar "Lean.Environment.contains"; fn l_Lean_Environment_contains(env: Obj, n: Obj, skip_realize: u8) -> u8; owned [env, n] {
    // `(env.findAsync? n skipRealize).isSome`
    let r = l_Lean_Environment_findAsync_x3f(env, n, skip_realize);
    let found = !lean_is_scalar(r);
    lean_dec(r);
    u8::from(found)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_contains___boxed(
    env: Obj,
    n: Obj,
    skip_realize: Obj,
) -> Obj {
    unsafe {
        lean_box(l_Lean_Environment_contains(env, n, lean_unbox(skip_realize) as u8) as usize)
    }
}

entry!(obj "Lean.Environment.findAsync?"; fn l_Lean_Environment_findAsync_x3f(env: Obj, n: Obj, skip_realize: u8) owned [env, n] {
    match find_imported(env, n) {
        Some(c) => {
            lean_inc(c);
            lean_dec(n);
            lean_dec_ref(env);
            let a = l_Lean_AsyncConstantInfo_ofConstantInfo(c);
            let r = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(r, 0, a);
            r
        }
        None => {
            record_local(n, ConstPart::Kind);
            find_async_core(env, n, skip_realize)
        }
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_findAsync_x3f___boxed(
    env: Obj,
    n: Obj,
    skip_realize: Obj,
) -> Obj {
    unsafe { l_Lean_Environment_findAsync_x3f(env, n, lean_unbox(skip_realize) as u8) }
}

entry!(obj "Lean.Environment.findConstVal?"; fn l_Lean_Environment_findConstVal_x3f(env: Obj, n: Obj, skip_realize: u8) owned [env, n] {
    match find_imported(env, n) {
        Some(c) => {
            let val = l_Lean_ConstantInfo_toConstantVal(c);
            lean_dec(n);
            lean_dec_ref(env);
            let r = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(r, 0, val);
            r
        }
        None => {
            record_local(n, ConstPart::Interface);
            option_map(find_async_core(env, n, skip_realize), |c| {
                super::basic::l_Lean_AsyncConstantInfo_toConstantVal(c)
            })
        }
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_findConstVal_x3f___boxed(
    env: Obj,
    n: Obj,
    skip_realize: Obj,
) -> Obj {
    unsafe { l_Lean_Environment_findConstVal_x3f(env, n, lean_unbox(skip_realize) as u8) }
}

entry!(opt_addr "Lean.Environment.getModuleIdxFor?"; fn l_Lean_Environment_getModuleIdxFor_x3f(env: Obj, decl_name: Obj) owned [] {
    match hashmap_get(lean_ctor_get(base_get(env), 2), decl_name) {
        Some(idx) => some(idx),
        None => lean_box(0),
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_getModuleIdxFor_x3f___boxed(
    env: Obj,
    decl_name: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_Environment_getModuleIdxFor_x3f(env, decl_name);
        lean_dec(decl_name);
        lean_dec_ref(env);
        r
    }
}

entry!(scalar "Lean.Environment.isImportedConst"; fn l_Lean_Environment_isImportedConst(env: Obj, decl_name: Obj) -> u8; owned [] {
    let found = hashmap_get(lean_ctor_get(base_get(env), 2), decl_name).is_some();
    if found {
        // The `some` of `getModuleIdxFor?`.
        slean_leanobj::abi::add_heartbeats(1);
    }
    u8::from(found)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_isImportedConst___boxed(
    env: Obj,
    decl_name: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_Environment_isImportedConst(env, decl_name);
        lean_dec(decl_name);
        lean_dec_ref(env);
        lean_box(r as usize)
    }
}

/// `env.findAsync? declName` (owned arguments) as a borrowed-free `Option<AsyncConstantInfo>`
/// result, owned.
unsafe fn find_async(env: Obj, decl_name: Obj) -> Obj {
    unsafe { l_Lean_Environment_findAsync_x3f(env, decl_name, 0) }
}

entry!(scalar "Lean.Environment.isConstructor"; fn l_Lean_Environment_isConstructor(env: Obj, decl_name: Obj) -> u8; owned [env, decl_name] {
    let r = find_async(env, decl_name);
    if lean_is_scalar(r) {
        return 0;
    }
    // `kind == .ctor` (6)
    let kind = *lean_ctor_scalar_cptr(lean_ctor_get(r, 0));
    lean_dec(r);
    u8::from(kind == 6)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_isConstructor___boxed(env: Obj, decl_name: Obj) -> Obj {
    unsafe { lean_box(l_Lean_Environment_isConstructor(env, decl_name) as usize) }
}

entry!(scalar "Lean.Environment.isSafeDefinition"; fn l_Lean_Environment_isSafeDefinition(env: Obj, decl_name: Obj) -> u8; owned [env, decl_name] {
    let r = find_async(env, decl_name);
    if lean_is_scalar(r) {
        return 0;
    }
    let a = lean_ctor_get(r, 0);
    // `kind == .defn` (0), then `constInfo.get matches .defnInfo { safety := .safe, .. }`.
    let safe = if *lean_ctor_scalar_cptr(a) == 0 {
        let info = lean_task_get(lean_ctor_get(a, 2));
        if lean_obj_tag(info) == 1 {
            // `DefinitionVal`: toConstantVal, value, hints, all; then `safety` (safe = 1).
            let val = lean_ctor_get(info, 0);
            *lean_ctor_scalar_cptr(val) == 1
        } else {
            false
        }
    } else {
        false
    };
    lean_dec(r);
    u8::from(safe)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_isSafeDefinition___boxed(
    env: Obj,
    decl_name: Obj,
) -> Obj {
    unsafe { lean_box(l_Lean_Environment_isSafeDefinition(env, decl_name) as usize) }
}

entry!(opt_addr "Lean.Environment.getModuleIdx?"; fn l_Lean_Environment_getModuleIdx_x3f(env: Obj, module_name: Obj) owned [] {
    // `env.header.moduleName2Idx[moduleName]?`
    let header = lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 7);
    match hashmap_get(lean_ctor_get(header, 5), module_name) {
        Some(idx) => some(idx),
        None => lean_box(0),
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_getModuleIdx_x3f___boxed(
    env: Obj,
    module_name: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_Environment_getModuleIdx_x3f(env, module_name);
        lean_dec(module_name);
        lean_dec_ref(env);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_find_x3f as *const (),
        l_Lean_Environment_contains as *const (),
        l_Lean_Environment_findAsync_x3f as *const (),
        l_Lean_Environment_findConstVal_x3f as *const (),
        l_Lean_Environment_getModuleIdxFor_x3f as *const (),
        l_Lean_Environment_isImportedConst as *const (),
        l_Lean_Environment_isConstructor as *const (),
        l_Lean_Environment_isSafeDefinition as *const (),
        l_Lean_Environment_getModuleIdx_x3f as *const (),
        l_Lean_Environment_hasExposedBody___boxed as *const (),
    ]
}

unsafe extern "C" {
    // `Lean.Declaration` (`c` borrowed).
    fn l_Lean_ConstantInfo_hasValue(c: Obj, allow_opaque: u8) -> u8;
}

entry!(scalar "Lean.Environment.hasExposedBody"; fn l_Lean_Environment_hasExposedBody(env: Obj, n: Obj) -> u8; owned [env, n] {
    // `env.setExporting true |>.find? n |>.any (·.hasValue)`
    let env = super::scope::l_Lean_Environment_setExporting(env, 1);
    let r = l_Lean_Environment_find_x3f(env, n, 0);
    if lean_is_scalar(r) {
        return 0;
    }
    let c = lean_ctor_get(r, 0);
    lean_inc(c);
    lean_dec_ref(r);
    let b = l_Lean_ConstantInfo_hasValue(c, 0);
    lean_dec(c);
    b
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_hasExposedBody___boxed(env: Obj, n: Obj) -> Obj {
    unsafe { lean_box(l_Lean_Environment_hasExposedBody(env, n) as usize) }
}
