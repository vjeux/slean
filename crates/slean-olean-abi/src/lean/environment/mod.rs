//! Port of Lean v4.36.0's `Lean.Environment` (forwarding skeleton from `cargo xtask port-skeleton`): 392 required symbols.

use slean_rt::lean::*;

mod basic;
mod consts;
mod elim;
mod ext;
mod getstate;
mod getters;
mod imports;
mod instantiate;
mod io;
mod kernel;
mod lookup;
mod modify;
mod persistent;
mod recording;
mod register;
mod scope;
mod small;
mod wrappers;

pub(crate) const MODULE: &str = "Lean.Environment";

/// The symbols this port must define.
pub const REQUIRED: usize = 392;

slean_leanobj::forward! {
    fn l_Lean_Environment_hasUnsafe(a0: *mut lean_object, a1: *mut lean_object) -> u8;
    fn l_Lean_Environment_hasUnsafe___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_getMaxHeight(a0: *mut lean_object, a1: *mut lean_object) -> u32;
    fn l_Lean_getMaxHeight___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitCheckEnv(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitCheckEnv___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitSignature(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_AddConstAsyncResult_commitSignature___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_PromiseCheckedResult_commitChecked(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_PromiseCheckedResult_commitChecked___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_addConstAsync(a0: *mut lean_object, a1: *mut lean_object, a2: u8, a3: *mut lean_object, a4: u8, a5: u8) -> *mut lean_object;
    fn l_Lean_Environment_addConstAsync___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_addDeclCore(a0: *mut lean_object, a1: usize, a2: usize, a3: *mut lean_object, a4: *mut lean_object, a5: u8) -> *mut lean_object;
    fn l_Lean_Environment_addDeclCore___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatAsyncState(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatAsyncState___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatCheckedSyncState(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatCheckedSyncState___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_displayStats(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_displayStats___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_enableRealizationsForConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_enableRealizationsForConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_findTask(a0: *mut lean_object, a1: *mut lean_object, a2: u8) -> *mut lean_object;
    fn l_Lean_Environment_findTask___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_getLocalConstantInfos(a0: *mut lean_object, a1: u8) -> *mut lean_object;
    fn l_Lean_Environment_getLocalConstantInfos___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_promiseChecked(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_promiseChecked___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object, a8: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_replayConsts(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: u8) -> *mut lean_object;
    fn l_Lean_Environment_replayConsts___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instGetElemArrayModuleIdxLtNatToNatSize(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instGetElem_x3fArrayModuleIdxLtNatToNatSize(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension_default(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension_default___redArg() -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension___redArg() -> *mut lean_object;
    fn l_Lean_instReprConstantKind_repr(a0: u8, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprConstantKind_repr___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprOLeanLevel_repr(a0: u8, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprOLeanLevel_repr___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___redArg(a0: *mut lean_object) -> *mut lean_object;
    fn lake_environment_add(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
}

#[unsafe(no_mangle)]
pub static mut l_Lean_EnvExtensionEntrySpec: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_EnvExtensionStateSpec: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_EnvExtension_instInhabitedAsyncMode: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_EnvExtension_instInhabitedAsyncMode_default: *mut lean_object =
    std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_Environment_instBEqVisibility: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_Environment_instInhabitedVisibility: u8 = 0;

#[unsafe(no_mangle)]
pub static mut l_Lean_Environment_instInhabitedVisibility_default: u8 = 0;

#[unsafe(no_mangle)]
pub static mut l_Lean_Kernel_instInhabitedDiagnostics: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_Kernel_instInhabitedDiagnostics_default: *mut lean_object =
    std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_debug_skipKernelTC: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_defHeightOverrideExt: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instBEqAsyncBranch: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instBEqConstantKind: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instBEqModuleIdx: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instHashableModuleIdx: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedAsyncConstantInfo: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedAsyncConstantInfo_default: *mut lean_object =
    std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedAsyncConsts_default: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedConstantKind: u8 = 0;

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedConstantKind_default: u8 = 0;

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedDeclChangeLog: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedDeclChangeLog_default: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedEffectiveImport: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedEffectiveImport_default: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedEnvExtensionState: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedImportState: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedImportState_default: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedModuleData: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedModuleData_default: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedModuleIdx: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instLEOLeanLevel: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instLTOLeanLevel: *mut lean_object = std::ptr::null_mut();

#[unsafe(no_mangle)]
pub static mut l_Lean_instOrdOLeanLevel: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instReprConstantKind: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instReprOLeanLevel: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_instToStringModuleIdx: *const lean_object = std::ptr::null();

#[unsafe(no_mangle)]
pub static mut l_Lean_persistentEnvExtensionsRef: *mut lean_object = std::ptr::null_mut();

// The rest of the globals the original's initializers set (spec 017 FR7), copied like the above.
#[unsafe(no_mangle)]
pub static mut l_Lean_Kernel_Environment___private__1: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_PersistentEnvExtensionDescrCore_name___autoParam: *mut lean_object =
    std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_getMaxHeight___boxed__const__1: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_registerEnvExtension___auto__1: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef:
    *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef:
    *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts: *mut lean_object =
    std::ptr::null_mut();

/// Copies the original's exported globals after its initializers ran, into the statics still unset:
/// a zero-initialized global's original is weak (spec 002 DEC-8), so the original's initializer
/// sets the static itself and its alias stays zero.
unsafe fn copy_globals() {
    unsafe {
        if l_Lean_EnvExtensionEntrySpec as usize == 0 {
            l_Lean_EnvExtensionEntrySpec = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_EnvExtensionEntrySpec");
        }
        if l_Lean_EnvExtensionStateSpec as usize == 0 {
            l_Lean_EnvExtensionStateSpec = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_EnvExtensionStateSpec");
        }
        if l_Lean_EnvExtension_instInhabitedAsyncMode as usize == 0 {
            l_Lean_EnvExtension_instInhabitedAsyncMode =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_EnvExtension_instInhabitedAsyncMode",
                );
        }
        if l_Lean_EnvExtension_instInhabitedAsyncMode_default as usize == 0 {
            l_Lean_EnvExtension_instInhabitedAsyncMode_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_EnvExtension_instInhabitedAsyncMode_default",
                );
        }
        if l_Lean_Environment_instBEqVisibility as usize == 0 {
            l_Lean_Environment_instBEqVisibility =
                slean_leanobj::port::original_global_value::<*const lean_object>(
                    "l_Lean_Environment_instBEqVisibility",
                );
        }
        if l_Lean_Environment_instInhabitedVisibility as usize == 0 {
            l_Lean_Environment_instInhabitedVisibility =
                slean_leanobj::port::original_global_value::<u8>(
                    "l_Lean_Environment_instInhabitedVisibility",
                );
        }
        if l_Lean_Environment_instInhabitedVisibility_default as usize == 0 {
            l_Lean_Environment_instInhabitedVisibility_default =
                slean_leanobj::port::original_global_value::<u8>(
                    "l_Lean_Environment_instInhabitedVisibility_default",
                );
        }
        if l_Lean_Kernel_instInhabitedDiagnostics as usize == 0 {
            l_Lean_Kernel_instInhabitedDiagnostics =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_Kernel_instInhabitedDiagnostics",
                );
        }
        if l_Lean_Kernel_instInhabitedDiagnostics_default as usize == 0 {
            l_Lean_Kernel_instInhabitedDiagnostics_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_Kernel_instInhabitedDiagnostics_default",
                );
        }
        if l_Lean_debug_skipKernelTC as usize == 0 {
            l_Lean_debug_skipKernelTC = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_debug_skipKernelTC");
        }
        if l_Lean_defHeightOverrideExt as usize == 0 {
            l_Lean_defHeightOverrideExt = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_defHeightOverrideExt");
        }
        if l_Lean_instBEqAsyncBranch as usize == 0 {
            l_Lean_instBEqAsyncBranch = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instBEqAsyncBranch");
        }
        if l_Lean_instBEqConstantKind as usize == 0 {
            l_Lean_instBEqConstantKind = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instBEqConstantKind");
        }
        if l_Lean_instBEqModuleIdx as usize == 0 {
            l_Lean_instBEqModuleIdx = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instBEqModuleIdx");
        }
        if l_Lean_instHashableModuleIdx as usize == 0 {
            l_Lean_instHashableModuleIdx = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instHashableModuleIdx");
        }
        if l_Lean_instInhabitedAsyncConstantInfo as usize == 0 {
            l_Lean_instInhabitedAsyncConstantInfo =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedAsyncConstantInfo",
                );
        }
        if l_Lean_instInhabitedAsyncConstantInfo_default as usize == 0 {
            l_Lean_instInhabitedAsyncConstantInfo_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedAsyncConstantInfo_default",
                );
        }
        if l_Lean_instInhabitedAsyncConsts_default as usize == 0 {
            l_Lean_instInhabitedAsyncConsts_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedAsyncConsts_default",
                );
        }
        if l_Lean_instInhabitedConstantKind as usize == 0 {
            l_Lean_instInhabitedConstantKind = slean_leanobj::port::original_global_value::<u8>(
                "l_Lean_instInhabitedConstantKind",
            );
        }
        if l_Lean_instInhabitedConstantKind_default as usize == 0 {
            l_Lean_instInhabitedConstantKind_default =
                slean_leanobj::port::original_global_value::<u8>(
                    "l_Lean_instInhabitedConstantKind_default",
                );
        }
        if l_Lean_instInhabitedDeclChangeLog as usize == 0 {
            l_Lean_instInhabitedDeclChangeLog = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instInhabitedDeclChangeLog");
        }
        if l_Lean_instInhabitedDeclChangeLog_default as usize == 0 {
            l_Lean_instInhabitedDeclChangeLog_default =
                slean_leanobj::port::original_global_value::<*const lean_object>(
                    "l_Lean_instInhabitedDeclChangeLog_default",
                );
        }
        if l_Lean_instInhabitedEffectiveImport as usize == 0 {
            l_Lean_instInhabitedEffectiveImport =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedEffectiveImport",
                );
        }
        if l_Lean_instInhabitedEffectiveImport_default as usize == 0 {
            l_Lean_instInhabitedEffectiveImport_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedEffectiveImport_default",
                );
        }
        if l_Lean_instInhabitedEnvExtensionState as usize == 0 {
            l_Lean_instInhabitedEnvExtensionState =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedEnvExtensionState",
                );
        }
        if l_Lean_instInhabitedImportState as usize == 0 {
            l_Lean_instInhabitedImportState = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_instInhabitedImportState");
        }
        if l_Lean_instInhabitedImportState_default as usize == 0 {
            l_Lean_instInhabitedImportState_default =
                slean_leanobj::port::original_global_value::<*mut lean_object>(
                    "l_Lean_instInhabitedImportState_default",
                );
        }
        if l_Lean_instInhabitedModuleData as usize == 0 {
            l_Lean_instInhabitedModuleData = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instInhabitedModuleData");
        }
        if l_Lean_instInhabitedModuleData_default as usize == 0 {
            l_Lean_instInhabitedModuleData_default =
                slean_leanobj::port::original_global_value::<*const lean_object>(
                    "l_Lean_instInhabitedModuleData_default",
                );
        }
        if l_Lean_instInhabitedModuleIdx as usize == 0 {
            l_Lean_instInhabitedModuleIdx = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_instInhabitedModuleIdx");
        }
        if l_Lean_instLEOLeanLevel as usize == 0 {
            l_Lean_instLEOLeanLevel = slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instLEOLeanLevel",
            );
        }
        if l_Lean_instLTOLeanLevel as usize == 0 {
            l_Lean_instLTOLeanLevel = slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instLTOLeanLevel",
            );
        }
        if l_Lean_instOrdOLeanLevel as usize == 0 {
            l_Lean_instOrdOLeanLevel = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instOrdOLeanLevel");
        }
        if l_Lean_instReprConstantKind as usize == 0 {
            l_Lean_instReprConstantKind = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instReprConstantKind");
        }
        if l_Lean_instReprOLeanLevel as usize == 0 {
            l_Lean_instReprOLeanLevel = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instReprOLeanLevel");
        }
        if l_Lean_instToStringModuleIdx as usize == 0 {
            l_Lean_instToStringModuleIdx = slean_leanobj::port::original_global_value::<
                *const lean_object,
            >("l_Lean_instToStringModuleIdx");
        }
        if l_Lean_persistentEnvExtensionsRef as usize == 0 {
            l_Lean_persistentEnvExtensionsRef = slean_leanobj::port::original_global_value::<
                *mut lean_object,
            >("l_Lean_persistentEnvExtensionsRef");
        }
        if l_Lean_Kernel_Environment___private__1 as usize == 0 {
            l_Lean_Kernel_Environment___private__1 = slean_leanobj::port::original_global_value(
                "l_Lean_Kernel_Environment___private__1",
            );
        }
        if l_Lean_PersistentEnvExtensionDescrCore_name___autoParam as usize == 0 {
            l_Lean_PersistentEnvExtensionDescrCore_name___autoParam =
                slean_leanobj::port::original_global_value(
                    "l_Lean_PersistentEnvExtensionDescrCore_name___autoParam",
                );
        }
        if l_Lean_getMaxHeight___boxed__const__1 as usize == 0 {
            l_Lean_getMaxHeight___boxed__const__1 =
                slean_leanobj::port::original_global_value("l_Lean_getMaxHeight___boxed__const__1");
        }
        if l_Lean_registerEnvExtension___auto__1 as usize == 0 {
            l_Lean_registerEnvExtension___auto__1 =
                slean_leanobj::port::original_global_value("l_Lean_registerEnvExtension___auto__1");
        }
        if l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef as usize == 0 {
            l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef =
                slean_leanobj::port::original_global_value(
                    "l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef",
                );
        }
        if l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef as usize == 0 {
            l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef =
                slean_leanobj::port::original_global_value(
                    "l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef",
                );
        }
        if l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts as usize == 0 {
            l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts =
                slean_leanobj::port::original_global_value(
                    "l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts",
                );
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn initialize_Lean_Environment(builtin: u8) -> *mut lean_object {
    type F = unsafe extern "C" fn(u8) -> *mut lean_object;
    let r = unsafe { slean_leanobj::original!(F, "initialize_Lean_Environment")(builtin) };
    unsafe { copy_globals() };
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn meta_initialize_Lean_Environment(builtin: u8) -> *mut lean_object {
    type F = unsafe extern "C" fn(u8) -> *mut lean_object;
    let r = unsafe { slean_leanobj::original!(F, "meta_initialize_Lean_Environment")(builtin) };
    unsafe { copy_globals() };
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn runtime_initialize_Lean_Environment(builtin: u8) -> *mut lean_object {
    type F = unsafe extern "C" fn(u8) -> *mut lean_object;
    let r = unsafe { slean_leanobj::original!(F, "runtime_initialize_Lean_Environment")(builtin) };
    unsafe { copy_globals() };
    r
}

/// Initializers and globals still taken from the original.
pub const FROM_ORIGINAL: usize = 47;

/// Real Rust entry points over required ones, for `slean --slean-ported`.
pub fn status() -> (&'static str, usize, usize) {
    (MODULE, REQUIRED - FORWARDED - FROM_ORIGINAL, REQUIRED)
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = forwarders();
    v.extend(basic::entry_points());
    v.extend(consts::entry_points());
    v.extend(elim::entry_points());
    v.extend(ext::entry_points());
    v.extend(getstate::entry_points());
    v.extend(getters::entry_points());
    v.extend(imports::entry_points());
    v.extend(instantiate::entry_points());
    v.extend(io::entry_points());
    v.extend(kernel::entry_points());
    v.extend(lookup::entry_points());
    v.extend(modify::entry_points());
    v.extend(persistent::entry_points());
    v.extend(recording::entry_points());
    v.extend(register::entry_points());
    v.extend(scope::entry_points());
    v.extend(small::entry_points());
    v.extend(wrappers::entry_points());
    v.extend([
        &raw const l_Lean_EnvExtensionEntrySpec as *const (),
        &raw const l_Lean_EnvExtensionStateSpec as *const (),
        &raw const l_Lean_EnvExtension_instInhabitedAsyncMode as *const (),
        &raw const l_Lean_EnvExtension_instInhabitedAsyncMode_default as *const (),
        &raw const l_Lean_Environment_instBEqVisibility as *const (),
        &raw const l_Lean_Environment_instInhabitedVisibility as *const (),
        &raw const l_Lean_Environment_instInhabitedVisibility_default as *const (),
        &raw const l_Lean_Kernel_instInhabitedDiagnostics as *const (),
        &raw const l_Lean_Kernel_instInhabitedDiagnostics_default as *const (),
        &raw const l_Lean_debug_skipKernelTC as *const (),
        &raw const l_Lean_defHeightOverrideExt as *const (),
        &raw const l_Lean_instBEqAsyncBranch as *const (),
        &raw const l_Lean_instBEqConstantKind as *const (),
        &raw const l_Lean_instBEqModuleIdx as *const (),
        &raw const l_Lean_instHashableModuleIdx as *const (),
        &raw const l_Lean_instInhabitedAsyncConstantInfo as *const (),
        &raw const l_Lean_instInhabitedAsyncConstantInfo_default as *const (),
        &raw const l_Lean_instInhabitedAsyncConsts_default as *const (),
        &raw const l_Lean_instInhabitedConstantKind as *const (),
        &raw const l_Lean_instInhabitedConstantKind_default as *const (),
        &raw const l_Lean_instInhabitedDeclChangeLog as *const (),
        &raw const l_Lean_instInhabitedDeclChangeLog_default as *const (),
        &raw const l_Lean_instInhabitedEffectiveImport as *const (),
        &raw const l_Lean_instInhabitedEffectiveImport_default as *const (),
        &raw const l_Lean_instInhabitedEnvExtensionState as *const (),
        &raw const l_Lean_instInhabitedImportState as *const (),
        &raw const l_Lean_instInhabitedImportState_default as *const (),
        &raw const l_Lean_instInhabitedModuleData as *const (),
        &raw const l_Lean_instInhabitedModuleData_default as *const (),
        &raw const l_Lean_instInhabitedModuleIdx as *const (),
        &raw const l_Lean_instLEOLeanLevel as *const (),
        &raw const l_Lean_instLTOLeanLevel as *const (),
        &raw const l_Lean_instOrdOLeanLevel as *const (),
        &raw const l_Lean_instReprConstantKind as *const (),
        &raw const l_Lean_instReprOLeanLevel as *const (),
        &raw const l_Lean_instToStringModuleIdx as *const (),
        &raw const l_Lean_persistentEnvExtensionsRef as *const (),
        &raw const l_Lean_Kernel_Environment___private__1 as *const (),
        &raw const l_Lean_PersistentEnvExtensionDescrCore_name___autoParam as *const (),
        &raw const l_Lean_getMaxHeight___boxed__const__1 as *const (),
        &raw const l_Lean_registerEnvExtension___auto__1 as *const (),
        &raw const l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef as *const (),
        &raw const l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef as *const (),
        &raw const l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts as *const (),
        initialize_Lean_Environment as *const (),
        meta_initialize_Lean_Environment as *const (),
        runtime_initialize_Lean_Environment as *const (),
    ]);
    v
}
