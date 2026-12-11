//! The modules' closed constants as global ports (spec 002 FR16: built once and shared), from
//! `Lean.Attributes`, `Lean.CoreM` and `Lean.Environment` (src/Lean/Attributes.lean,
//! src/Lean/CoreM.lean, src/Lean/Environment.lean): instances and defaults. A scalar default is
//! its value; an instance that is one function is a pap of that function's exported symbol.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

lean_obj::import! {
    pap fn inst_beq_attribute_application_time_pap() -> Closure = "l_Lean_instBEqAttributeApplicationTime_beq___boxed" / 2;
}
/// `Lean.instBEqAttributeApplicationTime`: `Lean.instBEqAttributeApplicationTime.beq._boxed` as a closure.
pub fn inst_beq_attribute_application_time() -> Obj {
    inst_beq_attribute_application_time_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_beq_attribute_kind_pap() -> Closure = "l_Lean_instBEqAttributeKind_beq___boxed" / 2;
}
/// `Lean.instBEqAttributeKind`: `Lean.instBEqAttributeKind.beq._boxed` as a closure.
pub fn inst_beq_attribute_kind() -> Obj {
    inst_beq_attribute_kind_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_monad_lift_import_m_attr_m_pap() -> Closure = "l_Lean_instMonadLiftImportMAttrM___lam__0___boxed" / 5;
}
/// `Lean.instMonadLiftImportMAttrM`: `Lean.instMonadLiftImportMAttrM._lam_0._boxed` as a closure.
pub fn inst_monad_lift_import_m_attr_m() -> Obj {
    inst_monad_lift_import_m_attr_m_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_to_string_attribute_kind_pap() -> Closure = "l_Lean_instToStringAttributeKind___lam__0___boxed" / 1;
}
/// `Lean.instToStringAttributeKind`: `Lean.instToStringAttributeKind._lam_0._boxed` as a closure.
pub fn inst_to_string_attribute_kind() -> Obj {
    inst_to_string_attribute_kind_pap().into_obj()
}
/// `Lean.instInhabitedAttributeApplicationTime`.
pub fn inst_inhabited_attribute_application_time() -> u8 {
    0
}
/// `Lean.instInhabitedAttributeApplicationTime.default`.
pub fn inst_inhabited_attribute_application_time_default() -> u8 {
    0
}
/// `Lean.instInhabitedAttributeKind`.
pub fn inst_inhabited_attribute_kind() -> u8 {
    0
}
/// `Lean.instInhabitedAttributeKind.default`.
pub fn inst_inhabited_attribute_kind_default() -> u8 {
    0
}
lean_obj::import! {
    pap fn core_inst_monad_lift_io_core_m_pap() -> Closure = "l_Lean_Core_liftIOCore___boxed" / 5;
}
/// `Lean.Core.instMonadLiftIOCoreM`: `Lean.Core.liftIOCore._boxed` as a closure.
pub fn core_inst_monad_lift_io_core_m() -> Obj {
    core_inst_monad_lift_io_core_m_pap().into_obj()
}
lean_obj::import! {
    pap fn core_inst_monad_with_options_core_m_pap() -> Closure = "l_Lean_Core_instMonadWithOptionsCoreM___lam__0___boxed" / 6;
}
/// `Lean.Core.instMonadWithOptionsCoreM`: `Lean.Core.instMonadWithOptionsCoreM._lam_0._boxed` as a closure.
pub fn core_inst_monad_with_options_core_m() -> Obj {
    core_inst_monad_with_options_core_m_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_beq_option_flags_pap() -> Closure = "l_Lean_instBEqOptionFlags_beq___boxed" / 2;
}
/// `Lean.instBEqOptionFlags`: `Lean.instBEqOptionFlags.beq._boxed` as a closure.
pub fn inst_beq_option_flags() -> Obj {
    inst_beq_option_flags_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_hashable_option_flags_pap() -> Closure = "l_Lean_instHashableOptionFlags_hash___boxed" / 1;
}
/// `Lean.instHashableOptionFlags`: `Lean.instHashableOptionFlags.hash._boxed` as a closure.
pub fn inst_hashable_option_flags() -> Obj {
    inst_hashable_option_flags_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_monad_runtime_exception_core_m_pap() -> Closure = "l_Lean_Core_tryCatchRuntimeEx___boxed" / 6;
}
/// `Lean.instMonadRuntimeExceptionCoreM`: `Lean.Core.tryCatchRuntimeEx._boxed` as a closure.
pub fn inst_monad_runtime_exception_core_m() -> Obj {
    inst_monad_runtime_exception_core_m_pap().into_obj()
}
/// `Lean.instInhabitedOptionFlags`.
pub fn inst_inhabited_option_flags() -> u16 {
    0
}
/// `Lean.instInhabitedOptionFlags.default`.
pub fn inst_inhabited_option_flags_default() -> u16 {
    0
}
lean_obj::import! {
    pap fn environment_inst_beq_visibility_pap() -> Closure = "l_Lean_Environment_instBEqVisibility_beq___boxed" / 2;
}
/// `Lean.Environment.instBEqVisibility`: `Lean.Environment.instBEqVisibility.beq._boxed` as a closure.
pub fn environment_inst_beq_visibility() -> Obj {
    environment_inst_beq_visibility_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_beq_async_branch_pap() -> Closure = "l_Lean_instBEqAsyncBranch_beq___boxed" / 2;
}
/// `Lean.instBEqAsyncBranch`: `Lean.instBEqAsyncBranch.beq._boxed` as a closure.
pub fn inst_beq_async_branch() -> Obj {
    inst_beq_async_branch_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_beq_constant_kind_pap() -> Closure = "l_Lean_instBEqConstantKind_beq___boxed" / 2;
}
/// `Lean.instBEqConstantKind`: `Lean.instBEqConstantKind.beq._boxed` as a closure.
pub fn inst_beq_constant_kind() -> Obj {
    inst_beq_constant_kind_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_beq_module_idx_pap() -> Closure = "l_Nat_decEq___boxed" / 2;
}
/// `Lean.instBEqModuleIdx`: `Nat.decEq._boxed` as a closure.
pub fn inst_beq_module_idx() -> Obj {
    inst_beq_module_idx_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_hashable_module_idx_pap() -> Closure = "l_UInt64_ofNat___boxed" / 1;
}
/// `Lean.instHashableModuleIdx`: `UInt64.ofNat._boxed` as a closure.
pub fn inst_hashable_module_idx() -> Obj {
    inst_hashable_module_idx_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_ord_olean_level_pap() -> Closure = "l_Lean_instOrdOLeanLevel_ord___boxed" / 2;
}
/// `Lean.instOrdOLeanLevel`: `Lean.instOrdOLeanLevel.ord._boxed` as a closure.
pub fn inst_ord_olean_level() -> Obj {
    inst_ord_olean_level_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_repr_constant_kind_pap() -> Closure = "l_Lean_instReprConstantKind_repr___boxed" / 2;
}
/// `Lean.instReprConstantKind`: `Lean.instReprConstantKind.repr._boxed` as a closure.
pub fn inst_repr_constant_kind() -> Obj {
    inst_repr_constant_kind_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_repr_olean_level_pap() -> Closure = "l_Lean_instReprOLeanLevel_repr___boxed" / 2;
}
/// `Lean.instReprOLeanLevel`: `Lean.instReprOLeanLevel.repr._boxed` as a closure.
pub fn inst_repr_olean_level() -> Obj {
    inst_repr_olean_level_pap().into_obj()
}
lean_obj::import! {
    pap fn inst_to_string_module_idx_pap() -> Closure = "l_Nat_reprFast" / 1;
}
/// `Lean.instToStringModuleIdx`: `Nat.reprFast` as a closure.
pub fn inst_to_string_module_idx() -> Obj {
    inst_to_string_module_idx_pap().into_obj()
}
/// `Lean.EnvExtensionEntrySpec`: `an erased value` (a scalar object).
pub fn env_extension_entry_spec() -> Obj {
    Obj::boxed(0)
}
/// `Lean.EnvExtension.instInhabitedAsyncMode`: `ctor_0[Lean.EnvExtension.AsyncMode.sync]` (a scalar object).
pub fn env_extension_inst_inhabited_async_mode() -> Obj {
    Obj::boxed(0)
}
/// `Lean.EnvExtension.instInhabitedAsyncMode.default`: `ctor_0[Lean.EnvExtension.AsyncMode.sync]` (a scalar object).
pub fn env_extension_inst_inhabited_async_mode_default() -> Obj {
    Obj::boxed(0)
}
/// `Lean.instInhabitedModuleIdx`.
pub fn inst_inhabited_module_idx() -> Obj {
    Obj::boxed(0)
}
/// `Lean.instLEOLeanLevel`: `ctor_0[LE.mk]` (a scalar object).
pub fn inst_le_olean_level() -> Obj {
    Obj::boxed(0)
}
/// `Lean.instLTOLeanLevel`: `ctor_0[LT.mk]` (a scalar object).
pub fn inst_lt_olean_level() -> Obj {
    Obj::boxed(0)
}
/// `Lean.Environment.instInhabitedVisibility`.
pub fn environment_inst_inhabited_visibility() -> u8 {
    0
}
/// `Lean.Environment.instInhabitedVisibility.default`.
pub fn environment_inst_inhabited_visibility_default() -> u8 {
    0
}
/// `Lean.instInhabitedConstantKind`.
pub fn inst_inhabited_constant_kind() -> u8 {
    0
}
/// `Lean.instInhabitedConstantKind.default`.
pub fn inst_inhabited_constant_kind_default() -> u8 {
    0
}
