//! Port of Lean v4.36.0's `Lean.Environment` (forwarding skeleton from `cargo xtask port-skeleton`): 392 required symbols.

use slean_rt::lean::*;

mod basic;
mod elim;
mod ext;
mod getstate;
mod getters;
mod kernel;
mod lookup;
mod modify;
mod persistent;
mod recording;

pub(crate) const MODULE: &str = "Lean.Environment";

/// The symbols this port must define.
pub const REQUIRED: usize = 392;

slean_leanobj::forward! {
    fn l_Lean_ConstantInfo_instantiateTypeLevelParams(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ConstantInfo_instantiateTypeLevelParams___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ConstantInfo_instantiateValueLevelParams_x21(a0: *mut lean_object, a1: *mut lean_object, a2: u8) -> *mut lean_object;
    fn l_Lean_ConstantInfo_instantiateValueLevelParams_x21___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ConstantVal_instantiateTypeLevelParams(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_EnvExtension_asyncMayModify(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> u8;
    fn l_Lean_EnvExtension_asyncMayModify___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_EnvExtension_asyncMayModify___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> u8;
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
    fn l_Lean_Environment_areRealizationsEnabledForConst(a0: *mut lean_object, a1: *mut lean_object) -> u8;
    fn l_Lean_Environment_areRealizationsEnabledForConst___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_containsOnBranch(a0: *mut lean_object, a1: *mut lean_object) -> u8;
    fn l_Lean_Environment_containsOnBranch___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatAsyncState(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatAsyncState___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatCheckedSyncState(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_dbgFormatCheckedSyncState___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_displayStats(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_displayStats___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_enableRealizationsForConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_enableRealizationsForConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_evalConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: u8) -> *mut lean_object;
    fn l_Lean_Environment_evalConstCheck(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_evalConstCheck___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_evalConstCheck___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_evalConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_evalConst___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: u8) -> *mut lean_object;
    fn l_Lean_Environment_findTask(a0: *mut lean_object, a1: *mut lean_object, a2: u8) -> *mut lean_object;
    fn l_Lean_Environment_findTask___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_freeRegions___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_getLocalConstantInfos(a0: *mut lean_object, a1: u8) -> *mut lean_object;
    fn l_Lean_Environment_getLocalConstantInfos___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_hasExposedBody(a0: *mut lean_object, a1: *mut lean_object) -> u8;
    fn l_Lean_Environment_hasExposedBody___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_hasUnsafe(a0: *mut lean_object, a1: *mut lean_object) -> u8;
    fn l_Lean_Environment_hasUnsafe___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_importEnv_x3f(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_ofKernelEnv(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_promiseChecked(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_promiseChecked___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizationEnvContains(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> u8;
    fn l_Lean_Environment_realizationEnvContains___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeConst(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeConst___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object, a8: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_realizeValue___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_registerConstAdded(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_replayConsts(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: u8) -> *mut lean_object;
    fn l_Lean_Environment_replayConsts___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_setExporting(a0: *mut lean_object, a1: u8) -> *mut lean_object;
    fn l_Lean_Environment_setExporting___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_setMainModule(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Environment_unlockAsync(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ImportStateM_run(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ImportStateM_run___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ImportState_imageKey(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ImportState_imageKey___boxed(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_ImportState_markAllExported(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_Environment_addDeclCore___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_Environment_addDeclWithoutChecking___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_Environment_resetDiag(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_check___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_enableDiag(a0: *mut lean_object, a1: u8) -> *mut lean_object;
    fn l_Lean_Kernel_enableDiag___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_isDefEqGuarded(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> u8;
    fn l_Lean_Kernel_isDefEqGuarded___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_isDefEq___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_resetDiag(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_setDiagnostics(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Kernel_whnf___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_OLeanEntries_get(a0: *mut lean_object, a1: *mut lean_object, a2: u8) -> *mut lean_object;
    fn l_Lean_OLeanEntries_get___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_OLeanEntries_uniform(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_OLeanLevel_adjustFileName(a0: *mut lean_object, a1: u8) -> *mut lean_object;
    fn l_Lean_OLeanLevel_adjustFileName___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_finalizeImport(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: u32, a4: u8, a5: u8, a6: u8, a7: u8, a8: u8) -> *mut lean_object;
    fn l_Lean_finalizeImport___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object, a8: *mut lean_object, a9: *mut lean_object) -> *mut lean_object;
    fn l_Lean_getMainModule(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_getMainModule___redArg(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_getMaxHeight(a0: *mut lean_object, a1: *mut lean_object) -> u32;
    fn l_Lean_getMaxHeight___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_getNumBuiltinAttributes___boxed(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importConstMaps___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importImageLoad___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importImageSave___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importModules(a0: *mut lean_object, a1: *mut lean_object, a2: u32, a3: *mut lean_object, a4: u8, a5: u8, a6: u8, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importModulesCore(a0: *mut lean_object, a1: u8, a2: *mut lean_object, a3: u8, a4: u8, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importModulesCore___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object) -> *mut lean_object;
    fn l_Lean_importModules___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object, a8: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instGetElemArrayModuleIdxLtNatToNatSize(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instGetElem_x3fArrayModuleIdxLtNatToNatSize(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension_default(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedEnvExtension_default___redArg() -> *mut lean_object;
    fn l_Lean_instInhabitedOLeanEntries(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedOLeanEntries_default(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instInhabitedPersistentEnvExtension___redArg() -> *mut lean_object;
    fn l_Lean_instInhabitedVisibilityMap_default(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instMonadEnvOfMonadLift(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprConstantKind_repr(a0: u8, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprConstantKind_repr___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprOLeanLevel_repr(a0: u8, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_instReprOLeanLevel_repr___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkDefinitionValInferringUnsafe(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkEmptyEnvironment(a0: u32) -> *mut lean_object;
    fn l_Lean_mkEmptyEnvironment___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkExtNameMap(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkExtNameMap___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkModuleData(a0: *mut lean_object, a1: u8, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkModuleData___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkThmOrUnsafeDef(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_readModuleData(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_readModuleDataParts(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_readModuleDataParts___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_readModuleData___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerEnvExtension(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: u8, a6: u8) -> *mut lean_object;
    fn l_Lean_registerEnvExtension___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerEnvExtension___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: u8, a5: u8) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_registerPersistentEnvExtensionUnsafe___redArg(a0: *mut lean_object) -> *mut lean_object;
    fn l_Lean_saveModuleData(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_saveModuleDataParts(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_saveModuleDataParts___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_saveModuleData___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_setDefHeightOverride(a0: *mut lean_object, a1: *mut lean_object, a2: u32) -> *mut lean_object;
    fn l_Lean_setDefHeightOverride___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_takeNewEntries(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_takeNewEntries___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l_Lean_takeNewEntries___redArg(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_throwAlreadyImported(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object) -> *mut lean_object;
    fn l_Lean_throwAlreadyImported___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_updateEnvAttributes___boxed(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn l_Lean_useDefaultIfOtherFieldGiven(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_useDefaultIfOtherFieldGiven___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l_Lean_withExporting(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: u8) -> *mut lean_object;
    fn l_Lean_withExporting___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_withImportModules(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: u32) -> *mut lean_object;
    fn l_Lean_withImportModules___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object) -> *mut lean_object;
    fn l_Lean_withoutExporting(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: u8) -> *mut lean_object;
    fn l_Lean_withoutExporting___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: *mut lean_object, a5: *mut lean_object, a6: *mut lean_object, a7: *mut lean_object) -> *mut lean_object;
    fn l_Lean_withoutExporting___redArg(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object, a4: u8) -> *mut lean_object;
    fn l_Lean_writeModule(a0: *mut lean_object, a1: *mut lean_object, a2: u8) -> *mut lean_object;
    fn l_Lean_writeModule___boxed(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object, a3: *mut lean_object) -> *mut lean_object;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(a0: *mut lean_object, a1: *mut lean_object, a2: *mut lean_object) -> *mut lean_object;
    fn l___private_Lean_Environment_0__Lean_takeNewEntriesRevUnsafe___redArg(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn lake_environment_add(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn lean_elab_environment_to_kernel_env(a0: *mut lean_object) -> *mut lean_object;
    fn lean_elab_environment_update_base_after_kernel_add(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn lean_environment_add(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
    fn lean_kernel_record_unfold(a0: *mut lean_object, a1: *mut lean_object) -> *mut lean_object;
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

/// Copies the original's exported globals after its initializers ran.
unsafe fn copy_globals() {
    unsafe {
        l_Lean_EnvExtensionEntrySpec = slean_leanobj::port::original_global_value::<*mut lean_object>(
            "l_Lean_EnvExtensionEntrySpec",
        );
        l_Lean_EnvExtensionStateSpec = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_EnvExtensionStateSpec");
        l_Lean_EnvExtension_instInhabitedAsyncMode =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_EnvExtension_instInhabitedAsyncMode",
            );
        l_Lean_EnvExtension_instInhabitedAsyncMode_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_EnvExtension_instInhabitedAsyncMode_default",
            );
        l_Lean_Environment_instBEqVisibility = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_Environment_instBEqVisibility");
        l_Lean_Environment_instInhabitedVisibility = slean_leanobj::port::original_global_value::<u8>(
            "l_Lean_Environment_instInhabitedVisibility",
        );
        l_Lean_Environment_instInhabitedVisibility_default =
            slean_leanobj::port::original_global_value::<u8>(
                "l_Lean_Environment_instInhabitedVisibility_default",
            );
        l_Lean_Kernel_instInhabitedDiagnostics = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_Kernel_instInhabitedDiagnostics");
        l_Lean_Kernel_instInhabitedDiagnostics_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_Kernel_instInhabitedDiagnostics_default",
            );
        l_Lean_debug_skipKernelTC = slean_leanobj::port::original_global_value::<*mut lean_object>(
            "l_Lean_debug_skipKernelTC",
        );
        l_Lean_defHeightOverrideExt = slean_leanobj::port::original_global_value::<*mut lean_object>(
            "l_Lean_defHeightOverrideExt",
        );
        l_Lean_instBEqAsyncBranch = slean_leanobj::port::original_global_value::<*const lean_object>(
            "l_Lean_instBEqAsyncBranch",
        );
        l_Lean_instBEqConstantKind = slean_leanobj::port::original_global_value::<*const lean_object>(
            "l_Lean_instBEqConstantKind",
        );
        l_Lean_instBEqModuleIdx = slean_leanobj::port::original_global_value::<*const lean_object>(
            "l_Lean_instBEqModuleIdx",
        );
        l_Lean_instHashableModuleIdx = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instHashableModuleIdx");
        l_Lean_instInhabitedAsyncConstantInfo = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_instInhabitedAsyncConstantInfo");
        l_Lean_instInhabitedAsyncConstantInfo_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instInhabitedAsyncConstantInfo_default",
            );
        l_Lean_instInhabitedAsyncConsts_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instInhabitedAsyncConsts_default",
            );
        l_Lean_instInhabitedConstantKind =
            slean_leanobj::port::original_global_value::<u8>("l_Lean_instInhabitedConstantKind");
        l_Lean_instInhabitedConstantKind_default = slean_leanobj::port::original_global_value::<u8>(
            "l_Lean_instInhabitedConstantKind_default",
        );
        l_Lean_instInhabitedDeclChangeLog = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instInhabitedDeclChangeLog");
        l_Lean_instInhabitedDeclChangeLog_default =
            slean_leanobj::port::original_global_value::<*const lean_object>(
                "l_Lean_instInhabitedDeclChangeLog_default",
            );
        l_Lean_instInhabitedEffectiveImport = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_instInhabitedEffectiveImport");
        l_Lean_instInhabitedEffectiveImport_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instInhabitedEffectiveImport_default",
            );
        l_Lean_instInhabitedEnvExtensionState = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_instInhabitedEnvExtensionState");
        l_Lean_instInhabitedImportState = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_instInhabitedImportState");
        l_Lean_instInhabitedImportState_default =
            slean_leanobj::port::original_global_value::<*mut lean_object>(
                "l_Lean_instInhabitedImportState_default",
            );
        l_Lean_instInhabitedModuleData = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instInhabitedModuleData");
        l_Lean_instInhabitedModuleData_default = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instInhabitedModuleData_default");
        l_Lean_instInhabitedModuleIdx = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_instInhabitedModuleIdx");
        l_Lean_instLEOLeanLevel = slean_leanobj::port::original_global_value::<*mut lean_object>(
            "l_Lean_instLEOLeanLevel",
        );
        l_Lean_instLTOLeanLevel = slean_leanobj::port::original_global_value::<*mut lean_object>(
            "l_Lean_instLTOLeanLevel",
        );
        l_Lean_instOrdOLeanLevel = slean_leanobj::port::original_global_value::<*const lean_object>(
            "l_Lean_instOrdOLeanLevel",
        );
        l_Lean_instReprConstantKind = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instReprConstantKind");
        l_Lean_instReprOLeanLevel = slean_leanobj::port::original_global_value::<*const lean_object>(
            "l_Lean_instReprOLeanLevel",
        );
        l_Lean_instToStringModuleIdx = slean_leanobj::port::original_global_value::<
            *const lean_object,
        >("l_Lean_instToStringModuleIdx");
        l_Lean_persistentEnvExtensionsRef = slean_leanobj::port::original_global_value::<
            *mut lean_object,
        >("l_Lean_persistentEnvExtensionsRef");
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
pub const FROM_ORIGINAL: usize = 40;

/// Real Rust entry points over required ones, for `slean --slean-ported`.
pub fn status() -> (&'static str, usize, usize) {
    (MODULE, REQUIRED - FORWARDED - FROM_ORIGINAL, REQUIRED)
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = forwarders();
    v.extend(basic::entry_points());
    v.extend(elim::entry_points());
    v.extend(ext::entry_points());
    v.extend(getstate::entry_points());
    v.extend(getters::entry_points());
    v.extend(kernel::entry_points());
    v.extend(lookup::entry_points());
    v.extend(modify::entry_points());
    v.extend(persistent::entry_points());
    v.extend(recording::entry_points());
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
        initialize_Lean_Environment as *const (),
        meta_initialize_Lean_Environment as *const (),
        runtime_initialize_Lean_Environment as *const (),
    ]);
    v
}
