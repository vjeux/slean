//! The modules' closed constants as global ports (spec 002 FR16: built once and shared, one
//! static per distinct closed term as Lean's closed-term cache has), from `Lean.Attributes`,
//! `Lean.CoreM`, `Lean.Environment`, `Lean.EnvExtension`, `Lean.DeprecatedModule`,
//! `Lean.Exception`, `Lean.KeyedDeclsAttribute` and `Lean.ScopedEnvExtension` (src/Lean/*.lean):
//! instances, defaults and `autoParam` syntax. A scalar default is its value; every closure is a
//! pap of its function's exported symbol; other modules' constants are read from their globals.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, SourceInfo, SourceInfoApi, Syntax, SyntaxApi};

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

// ----- Structured constants, built as their closed terms are -----

lean_obj::import! {
    pap fn pap_1(a0: Obj) -> Closure = "l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed" / 5;
    pap fn pap_2() -> Closure = "l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed" / 6;
    pap fn pap_3() -> Closure = "l_Lean_instInhabitedTagAttribute_default___lam__3___boxed" / 1;
    pap fn pap_4() -> Closure = "l_Lean_instInhabitedTagAttribute_default___lam__2___boxed" / 2;
    pap fn pap_5() -> Closure = "l_Lean_instInhabitedTagAttribute_default___lam__1___boxed" / 2;
    pap fn pap_6() -> Closure = "l_Lean_instInhabitedTagAttribute_default___lam__0___boxed" / 3;
    fn call_7(a0: Obj) -> Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
    pap fn pap_8() -> Closure = "l_Lean_Core_instMonadDeclNameGeneratorCoreM___lam__1___boxed" / 4;
    pap fn pap_9() -> Closure = "l_Lean_Core_instMonadDeclNameGeneratorCoreM___lam__0___boxed" / 3;
    pap fn pap_10() -> Closure = "l_Lean_Core_instMonadEnvCoreM___lam__1___boxed" / 4;
    pap fn pap_11() -> Closure = "l_Lean_Core_instMonadEnvCoreM___lam__0___boxed" / 3;
    pap fn pap_12() -> Closure = "l_Lean_Core_instMonadInfoTreeCoreM___lam__1___boxed" / 4;
    pap fn pap_13() -> Closure = "l_Lean_Core_instMonadInfoTreeCoreM___lam__0___boxed" / 3;
    pap fn pap_14() -> Closure = "l_Lean_Core_instMonadLogCoreM___lam__4___boxed" / 4;
    pap fn pap_15() -> Closure = "l_Lean_Core_instMonadLogCoreM___lam__1___boxed" / 3;
    pap fn pap_16() -> Closure = "l_Lean_Core_instMonadLogCoreM___lam__2___boxed" / 3;
    pap fn pap_17() -> Closure = "l_Lean_Core_instMonadRefCoreM___lam__0___boxed" / 3;
    pap fn pap_18() -> Closure = "l_Lean_Core_instMonadLogCoreM___lam__0___boxed" / 3;
    pap fn pap_19() -> Closure = "l_Lean_Core_instMonadNameGeneratorCoreM___lam__1___boxed" / 4;
    pap fn pap_20() -> Closure = "l_Lean_Core_instMonadNameGeneratorCoreM___lam__0___boxed" / 3;
    pap fn pap_21() -> Closure = "l_Lean_Core_instMonadOptionsCoreM___lam__1___boxed" / 3;
    pap fn pap_22() -> Closure = "l_Lean_Core_instMonadOptionsCoreM___lam__0___boxed" / 3;
    pap fn pap_23() -> Closure = "l_Lean_Core_withFreshMacroScope___boxed" / 5;
    pap fn pap_24() -> Closure = "l_Lean_Core_instMonadQuotationCoreM___lam__1___boxed" / 3;
    pap fn pap_25() -> Closure = "l_Lean_Core_instMonadQuotationCoreM___lam__0___boxed" / 3;
    pap fn pap_26() -> Closure = "l_Lean_Core_instMonadRefCoreM___lam__1___boxed" / 6;
    pap fn pap_27() -> Closure = "l_Lean_Core_instMonadRecDepthCoreM___lam__2___boxed" / 3;
    pap fn pap_28() -> Closure = "l_Lean_Core_instMonadRecDepthCoreM___lam__1___boxed" / 3;
    pap fn pap_29() -> Closure = "l_Lean_Core_instMonadRecDepthCoreM___lam__0___boxed" / 6;
    pap fn pap_30() -> Closure = "l_Lean_Core_instMonadResolveNameCoreM___lam__1___boxed" / 3;
    pap fn pap_31() -> Closure = "l_Lean_Core_instMonadResolveNameCoreM___lam__0___boxed" / 3;
    pap fn pap_32() -> Closure = "l_Lean_Core_instMonadTraceCoreM___lam__2___boxed" / 3;
    pap fn pap_33() -> Closure = "l_Lean_Core_instMonadTraceCoreM___lam__1___boxed" / 3;
    pap fn pap_34() -> Closure = "l_Lean_Core_instMonadTraceCoreM___lam__0___boxed" / 4;
    pap fn pap_35() -> Closure = "l_Lean_Core_tryCatch___boxed" / 6;
    pap fn pap_36() -> Closure = "l_Lean_instMonadExceptOfExceptionCoreM___lam__0___boxed" / 5;
    fn call_37(a0: Obj) -> Obj = "l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg";
    pap fn pap_39() -> Closure = "l_Lean_useDiagnosticMsg___lam__0___boxed" / 2;
    pap fn pap_40() -> Closure = "l_Lean_useDiagnosticMsg___lam__1___boxed" / 1;
    pap fn pap_41() -> Closure = "l_Lean_useDiagnosticMsg___lam__2___boxed" / 2;
    fn call_42(a0: Obj, a1: Obj, a2: Obj) -> Obj = "l_Lean_MessageData_lazy";
    pap fn pap_43() -> Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__3___boxed" / 1;
    pap fn pap_44() -> Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__2___boxed" / 2;
    pap fn pap_45() -> Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__1___boxed" / 2;
    pap fn pap_46() -> Closure = "l_Lean_TagDeclarationExtension_instInhabited___aux__1___lam__0___boxed" / 3;
    fn call_47(a0: Obj) -> Obj = "l_Lean_instInhabitedEnvExtension_default___redArg";
    fn call_48(a0: Obj) -> Obj = "l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg";
    fn call_50(a0: Obj) -> Obj = "lean_task_pure";
    fn call_52(a0: Obj) -> Obj = "lean_task_pure";
    fn call_53(a0: Obj) -> Obj = "l_Lean_PrefixTreeNode_empty___redArg";
    fn call_56(a0: Obj) -> Obj = "l_Lean_kindOfErrorName";
}
lean_obj::global! {
    pub static R_38: Obj = "l_Lean_Options_empty";
    pub static R_49: Obj = "l_Lean_instInhabitedConstantInfo_default";
    pub static R_51: Obj = "l_Lean_instInhabitedConstantVal_default";
    pub static R_54: Obj = "l_Lean_instInhabitedImport_default";
    pub static R_55: Obj = "l_Lean_instInhabitedMessageData_default";
}
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("").into_obj());
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("default").into_obj());
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("instInhabitedAttributeImplCore").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::anonymous(),
                    lean_obj::LString::from_obj(
                        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_0
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_2
                    .get()
                    .clone(),
                Obj::boxed(0),
                G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_3
                    .get()
                    .clone(),
            ],
            1,
        )
        .u8(0, 0)
        .finish()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT_CLOSED_4
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        pap_1(G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT.get().clone()).into_obj()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_2().into_obj());
static G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT.get().clone(),
                G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEIMPL: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone());
static G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT.get().clone());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_17
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_18
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_14
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_15
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_16
                    .get()
                    .clone(),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_19
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_12
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_13
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_20
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_11
                    .get()
                    .clone(),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_21
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_22
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_8
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_9
                    .get()
                    .clone(),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_23
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_24
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_6
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_7
                    .get()
                    .clone(),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_25
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_26
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_3
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_28: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_4
                    .get()
                    .clone(),
                G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_27
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_PRIVATE_LEAN_ATTRIBUTES_0_LEAN_INITFN_CLOSED_0_LEAN_ATTRIBUTES_285812513_HYGCTX_HYG_2:
    lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    LArray::<Obj>::from_vec(vec![
        Obj::boxed(0);
        Nat::from_obj(Obj::boxed(16))
            .to_u64()
            .expect("a small size") as usize
    ])
    .into_obj()
});
static G_PRIVATE_LEAN_ATTRIBUTES_0_LEAN_INITFN_CLOSED_1_LEAN_ATTRIBUTES_285812513_HYGCTX_HYG_2:
    lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Obj::new_ctor(
        0,
        [
            Obj::boxed(0),
            G_PRIVATE_LEAN_ATTRIBUTES_0_LEAN_INITFN_CLOSED_0_LEAN_ATTRIBUTES_285812513_HYGCTX_HYG_2
                .get()
                .clone(),
        ],
        0,
    )
    .finish()
});
static G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(0, [Obj::boxed(0), G_PRIVATE_LEAN_ATTRIBUTES_0_LEAN_INITFN_CLOSED_1_LEAN_ATTRIBUTES_285812513_HYGCTX_HYG_2.get().clone()], 0).finish()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE_DEFAULT
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_3().into_obj());
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_4().into_obj());
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_5().into_obj());
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_6().into_obj());
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_7(Obj::boxed(0)));
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_4
                    .get()
                    .clone(),
                Obj::boxed(0),
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_2
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_3
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone(),
                G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_5
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT_CLOSED_6
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDTAGATTRIBUTE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT.get().clone());
static G_LEAN_REGISTERENUMATTRIBUTES_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_REGISTERTAGATTRIBUTE_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_8().into_obj());
static G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_9().into_obj());
static G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_1
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_10().into_obj());
static G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_11().into_obj());
static G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_1.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADENVCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADENVCOREM_CLOSED_2.get().clone());
static G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_12().into_obj());
static G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_13().into_obj());
static G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_1.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADINFOTREECOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADINFOTREECOREM_CLOSED_2.get().clone());
static G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_14().into_obj());
static G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_15().into_obj());
static G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_16().into_obj());
static G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_17().into_obj());
static G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_18().into_obj());
static G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_1.get().clone(),
                G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_2.get().clone(),
                G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_3.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADLOGCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADLOGCOREM_CLOSED_4.get().clone());
static G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_19().into_obj());
static G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_20().into_obj());
static G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_1
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_21().into_obj());
static G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_22().into_obj());
static G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_1.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADOPTIONSCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADOPTIONSCOREM_CLOSED_2.get().clone());
static G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_23().into_obj());
static G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_24().into_obj());
static G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_25().into_obj());
static G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_26().into_obj());
static G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_1.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADREFCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADREFCOREM_CLOSED_2.get().clone());
static G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADREFCOREM.get().clone(),
                G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_1.get().clone(),
                G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_2.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADQUOTATIONCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADQUOTATIONCOREM_CLOSED_3.get().clone());
static G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_27().into_obj());
static G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_28().into_obj());
static G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_29().into_obj());
static G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_1.get().clone(),
                G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_2.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADRECDEPTHCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADRECDEPTHCOREM_CLOSED_3.get().clone());
static G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_30().into_obj());
static G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_31().into_obj());
static G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_1.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADRESOLVENAMECOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADRESOLVENAMECOREM_CLOSED_2.get().clone());
static G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_32().into_obj());
static G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_33().into_obj());
static G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_34().into_obj());
static G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_0.get().clone(),
                G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_1.get().clone(),
                G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_2.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTMONADTRACECOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTMONADTRACECOREM_CLOSED_3.get().clone());
static G_LEAN_INSTINHABITEDDECLNAMEGENERATOR_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(1), Obj::boxed(0)], 0).finish()
    });
static G_LEAN_INSTINHABITEDDECLNAMEGENERATOR_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDDECLNAMEGENERATOR_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDDECLNAMEGENERATOR: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDDECLNAMEGENERATOR_DEFAULT.get().clone());
static G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_35().into_obj());
static G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_36().into_obj());
static G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_1
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("rfl").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_11
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_12
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticRfl").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4:
    lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_1.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_9.get().clone())).into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_13
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_14
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_7
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_8
                    .get()
                    .clone(),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_15
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_16
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_1.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_5.get().clone())).into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_6
                    .get()
                    .clone(),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_17
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_18
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_1.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_2.get().clone())).into_obj()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_3
                    .get()
                    .clone(),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_19
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_20
            .get()
            .clone()
    });
static G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_37(Obj::boxed(0)));
static G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_0
                .get()
                .clone()],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
                G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_CORE_INSTINHABITEDCACHE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT.get().clone());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("toString").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_17.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_17.get().clone(),
                Obj::boxed(0),
                Obj::boxed(8),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            3,
            [
                Obj::boxed(2),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_18.get().clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_19.get().clone(),
                Obj::boxed(0),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new(".").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_14.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_9.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_10.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_8: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(
    || {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_7.get().clone())).into_obj()
    },
);
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_8.get().clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_11.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_12.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_13.get().clone())
            .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_15.get().clone())
            .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_16.get().clone())
            .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_20.get().clone())
            .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("proj").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_6: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(
    || {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_5.get().clone())).into_obj()
    },
);
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_6.get().clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_21.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_0.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_2.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_3.get().clone())
            .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_22.get().clone())
            .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_1: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(
    || {
        Name::str(Name::str(Name::str(Name::str(Name::anonymous(), lean_obj::LString::from_obj(G_PRIVATE_LEAN_COREM_0_LEAN_INITFN_CLOSED_4_LEAN_COREM_3719377344_HYGCTX_HYG_4.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_0.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_1.get().clone())), lean_obj::LString::from_obj(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_0.get().clone())).into_obj()
    },
);
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_1.get().clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_23.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_24.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_8
                    .get()
                    .clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_25.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_26.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_28: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_6
                    .get()
                    .clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_27.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_29: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_4
                .get()
                .clone(),
        )
        .push(G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_28.get().clone())
        .into_obj()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_30: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM_CLOSED_3
                    .get()
                    .clone(),
                G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_29.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_CORE_MKSNAPSHOT_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_30.get().clone());
static G_LEAN_CORE_WRAPASYNCASSNAPSHOT_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_CORE_MKSNAPSHOT_AUTO_1_CLOSED_30.get().clone());
static G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                R_38.get().clone(),
                G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(0),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT_CLOSED_1
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDRECORDEDDEPS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT.get().clone());
static G_LEAN_USEDIAGNOSTICMSG_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_39().into_obj());
static G_LEAN_USEDIAGNOSTICMSG_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_40().into_obj());
static G_LEAN_USEDIAGNOSTICMSG_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_41().into_obj());
static G_LEAN_USEDIAGNOSTICMSG_CLOSED_3: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    call_42(
        G_LEAN_USEDIAGNOSTICMSG_CLOSED_2.get().clone(),
        G_LEAN_USEDIAGNOSTICMSG_CLOSED_1.get().clone(),
        G_LEAN_USEDIAGNOSTICMSG_CLOSED_0.get().clone(),
    )
});
static G_LEAN_USEDIAGNOSTICMSG: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_USEDIAGNOSTICMSG_CLOSED_3.get().clone());
static G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());
static G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY_DEFAULT
            .get()
            .clone()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_17
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_18
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_14
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_15
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_16
                    .get()
                    .clone(),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_19
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_12
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_13
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_20
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_11
                    .get()
                    .clone(),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_21
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_22
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_8
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_9
                    .get()
                    .clone(),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_23
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_24
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_6
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_7
                    .get()
                    .clone(),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_25
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_26
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_3
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_28: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_4
                    .get()
                    .clone(),
                G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_27
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_43().into_obj());
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_44().into_obj());
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_45().into_obj());
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| pap_46().into_obj());
static G_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED_AUX_1_REDARG_CLOSED_4: lean_obj::LeanLazy<
    Obj,
> = lean_obj::LeanLazy::new(|| call_47(Obj::boxed(0)));
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_SIMPLEPERSISTENTENVEXTENSION_INSTINHABITED_AUX_1_REDARG_CLOSED_4
                    .get()
                    .clone(),
                Obj::boxed(0),
                G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_1
                    .get()
                    .clone(),
                G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_2
                    .get()
                    .clone(),
                G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_3
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_4
            .get()
            .clone()
    });
static G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1_CLOSED_4
            .get()
            .clone()
    });
static G_LEAN_MKMAPDECLARATIONEXTENSION_AUTO_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_MKTAGDECLARATIONEXTENSION_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_ENVEXTENSIONSTATESPEC_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());
static G_LEAN_ENVEXTENSIONSTATESPEC: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_ENVEXTENSIONSTATESPEC_CLOSED_0.get().clone());
static G_LEAN_INSTINHABITEDDECLCHANGELOG_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());
static G_LEAN_INSTINHABITEDDECLCHANGELOG_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDDECLCHANGELOG_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDDECLCHANGELOG: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDDECLCHANGELOG_DEFAULT.get().clone());
static G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
            ],
            1,
        )
        .u8(0, 0)
        .finish()
    });
static G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT_CLOSED_1
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDMODULEDATA: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT.get().clone());
static G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_48(Obj::boxed(0)));
static G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_0
                .get()
                .clone()],
            0,
        )
        .finish()
    });
static G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_1
                .get()
                .clone()],
            1,
        )
        .u8(0, 0)
        .finish()
    });
static G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT.get().clone());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_16.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_17.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_LEAN_INITFN_CLOSED_5_LEAN_ENVIRONMENT_811641457_HYGCTX_HYG_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_INITFN_CLOSED_5_LEAN_ENVIRONMENT_811641457_HYGCTX_HYG_4
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_0.get().clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_13.get().clone(),
                ),
            ),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_14.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_15.get().clone(),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_18.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_9.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_11.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_12.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_19.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_INITFN_CLOSED_5_LEAN_ENVIRONMENT_811641457_HYGCTX_HYG_4
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_0.get().clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_1.get().clone(),
                ),
            ),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_9.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_10.get().clone(),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_20.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_21.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_7.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_8.get().clone(),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_22.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_23.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_INITFN_CLOSED_5_LEAN_ENVIRONMENT_811641457_HYGCTX_HYG_4
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_0.get().clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_1.get().clone(),
                ),
            ),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_5.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_6.get().clone(),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_24.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_4.get().clone())
            .push(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_25.get().clone())
            .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_INITFN_CLOSED_5_LEAN_ENVIRONMENT_811641457_HYGCTX_HYG_4
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_0.get().clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_1.get().clone(),
                ),
            ),
            lean_obj::LString::from_obj(G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_2.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_3.get().clone(),
                G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_26.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_PERSISTENTENVEXTENSIONDESCRCORE_NAME_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_27.get().clone());
static G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_50(R_49.get().clone()));
static G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_52(R_51.get().clone()));
static G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                Obj::boxed(0),
                G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
                G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_1
                    .get()
                    .clone(),
            ],
            1,
        )
        .u8(0, 0)
        .finish()
    });
static G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT_CLOSED_2
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDASYNCCONSTANTINFO: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT.get().clone());
static G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_53(Obj::boxed(0)));
static G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                Obj::boxed(0),
                Obj::boxed(0),
                Obj::boxed(1),
                G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT_CLOSED_0
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT_CLOSED_1
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDEFFECTIVEIMPORT_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(0, [R_54.get().clone()], 2)
            .u8(0, 0)
            .u8(1, 0)
            .finish()
    });
static G_LEAN_INSTINHABITEDEFFECTIVEIMPORT_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDEFFECTIVEIMPORT_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDEFFECTIVEIMPORT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDEFFECTIVEIMPORT_DEFAULT.get().clone());
static G_LEAN_INSTINHABITEDENVEXTENSIONSTATE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_ENVEXTENSIONSTATESPEC
            .get()
            .clone()
            .ctor()
            .expect("a structure")
            .field(1)
            .clone()
    });
static G_LEAN_MKMODULEDATA_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_KERNEL_ENVIRONMENT_PRIVATE_1_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_vec(vec![
            Obj::boxed(0);
            Nat::from_obj(Obj::boxed(16))
                .to_u64()
                .expect("a small size") as usize
        ])
        .into_obj()
    });
static G_LEAN_KERNEL_ENVIRONMENT_PRIVATE_1_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                Obj::boxed(0),
                G_LEAN_KERNEL_ENVIRONMENT_PRIVATE_1_CLOSED_17.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDIMPORTSTATE_DEFAULT_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            0,
            [
                G_LEAN_KERNEL_ENVIRONMENT_PRIVATE_1_CLOSED_18.get().clone(),
                G_LEAN_MKMODULEDATA_CLOSED_2.get().clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_INSTINHABITEDIMPORTSTATE_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_INSTINHABITEDIMPORTSTATE_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_INSTINHABITEDIMPORTSTATE: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDIMPORTSTATE_DEFAULT.get().clone());
static G_LEAN_REGISTERENVEXTENSION_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_REGISTERENVEXTENSION_AUTO_1_CLOSED_27.get().clone());
static G_LEAN_INSTINHABITEDASYNCCONSTS: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT.get().clone());
static G_LEAN_INSTINHABITEDEXCEPTION_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), R_55.get().clone()], 0).finish());
static G_LEAN_INSTINHABITEDEXCEPTION: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_INSTINHABITEDEXCEPTION_CLOSED_0.get().clone());
static G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("unknownIdentifier").into_obj());
static G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("lean").into_obj());
static G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::anonymous(),
                lean_obj::LString::from_obj(
                    G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_0.get().clone(),
                ),
            ),
            lean_obj::LString::from_obj(G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_1.get().clone()),
        )
        .into_obj()
    });
static G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| call_56(G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_2.get().clone()));
static G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG_CLOSED_3.get().clone());
static G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY_DEFAULT_CLOSED_0: lean_obj::LeanLazy<
    Obj,
> = lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());
static G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY_DEFAULT_CLOSED_0
            .get()
            .clone()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY_DEFAULT
            .get()
            .clone()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_17
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_18
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_14
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_15
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_16
                    .get()
                    .clone(),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_19
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_12
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_13
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_20
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_11
                    .get()
                    .clone(),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_21
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_22
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_8
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_9
                    .get()
                    .clone(),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_23
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_24
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_6
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_7
                    .get()
                    .clone(),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_25
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_26
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_3
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_28: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_4
                    .get()
                    .clone(),
                G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_27
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_17: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("decl_name%").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_18: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_17
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| LArray::<Obj>::new().into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_19: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_18
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_15: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("declName").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_14: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Term").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_1: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Parser").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_0: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Lean").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_16: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_14
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_15
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_20: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_16
                    .get()
                    .clone(),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_19
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_10: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("exact").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_12: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Syntax::atom(
            SourceInfo::none(),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_13: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_12
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_21: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_13
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_20
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_2: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("Tactic").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_11: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_10
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_22: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_11
                    .get()
                    .clone(),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_21
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_23: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_22
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_8: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("null").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_9: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::anonymous(),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_8
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_24: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_9
                    .get()
                    .clone(),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_23
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_25: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_24
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_6: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq1Indented").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_7: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_6
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_26: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_7
                    .get()
                    .clone(),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_25
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_27: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        LArray::<Obj>::from_obj(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_5
                .get()
                .clone(),
        )
        .push(
            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_26
                .get()
                .clone(),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_3: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::LString::new("tacticSeq").into_obj());
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_4: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Name::str(
            Name::str(
                Name::str(
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::from_obj(
                            G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_0
                                .get()
                                .clone(),
                        ),
                    ),
                    lean_obj::LString::from_obj(
                        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_1
                            .get()
                            .clone(),
                    ),
                ),
                lean_obj::LString::from_obj(
                    G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_2
                        .get()
                        .clone(),
                ),
            ),
            lean_obj::LString::from_obj(
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_3
                    .get()
                    .clone(),
            ),
        )
        .into_obj()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_28: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        Obj::new_ctor(
            1,
            [
                Obj::boxed(2),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_4
                    .get()
                    .clone(),
                G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_27
                    .get()
                    .clone(),
            ],
            0,
        )
        .finish()
    });
static G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
static G_LEAN_SIMPLESCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM_CLOSED_28
            .get()
            .clone()
    });
/// `Lean.instInhabitedAttributeImpl`.
pub fn inst_inhabited_attribute_impl() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEIMPL.get().clone()
}
/// `Lean.instInhabitedAttributeImplCore`.
pub fn inst_inhabited_attribute_impl_core() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE.get().clone()
}
/// `Lean.instInhabitedAttributeImplCore.default`.
pub fn inst_inhabited_attribute_impl_core_default() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEIMPLCORE_DEFAULT.get().clone()
}
/// `Lean.instInhabitedAttributeImpl.default`.
pub fn inst_inhabited_attribute_impl_default() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEIMPL_DEFAULT.get().clone()
}
/// `Lean.AttributeImplCore.ref._autoParam`.
pub fn attribute_impl_core_ref_auto_param() -> Obj {
    G_LEAN_ATTRIBUTEIMPLCORE_REF_AUTOPARAM.get().clone()
}
/// `Lean.instInhabitedAttributeExtensionState`.
pub fn inst_inhabited_attribute_extension_state() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE.get().clone()
}
/// `Lean.instInhabitedAttributeExtensionState.default`.
pub fn inst_inhabited_attribute_extension_state_default() -> Obj {
    G_LEAN_INSTINHABITEDATTRIBUTEEXTENSIONSTATE_DEFAULT
        .get()
        .clone()
}
/// `Lean.instInhabitedTagAttribute`.
pub fn inst_inhabited_tag_attribute() -> Obj {
    G_LEAN_INSTINHABITEDTAGATTRIBUTE.get().clone()
}
/// `Lean.instInhabitedTagAttribute.default`.
pub fn inst_inhabited_tag_attribute_default() -> Obj {
    G_LEAN_INSTINHABITEDTAGATTRIBUTE_DEFAULT.get().clone()
}
/// `Lean.registerEnumAttributes._auto_1`.
pub fn register_enum_attributes_auto_1() -> Obj {
    G_LEAN_REGISTERENUMATTRIBUTES_AUTO_1.get().clone()
}
/// `Lean.registerTagAttribute._auto_1`.
pub fn register_tag_attribute_auto_1() -> Obj {
    G_LEAN_REGISTERTAGATTRIBUTE_AUTO_1.get().clone()
}
/// `Lean.Core.instMonadDeclNameGeneratorCoreM`.
pub fn core_inst_monad_decl_name_generator_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADDECLNAMEGENERATORCOREM.get().clone()
}
/// `Lean.Core.instMonadEnvCoreM`.
pub fn core_inst_monad_env_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADENVCOREM.get().clone()
}
/// `Lean.Core.instMonadInfoTreeCoreM`.
pub fn core_inst_monad_info_tree_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADINFOTREECOREM.get().clone()
}
/// `Lean.Core.instMonadLogCoreM`.
pub fn core_inst_monad_log_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADLOGCOREM.get().clone()
}
/// `Lean.Core.instMonadNameGeneratorCoreM`.
pub fn core_inst_monad_name_generator_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADNAMEGENERATORCOREM.get().clone()
}
/// `Lean.Core.instMonadOptionsCoreM`.
pub fn core_inst_monad_options_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADOPTIONSCOREM.get().clone()
}
/// `Lean.Core.instMonadQuotationCoreM`.
pub fn core_inst_monad_quotation_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADQUOTATIONCOREM.get().clone()
}
/// `Lean.Core.instMonadRecDepthCoreM`.
pub fn core_inst_monad_rec_depth_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADRECDEPTHCOREM.get().clone()
}
/// `Lean.Core.instMonadRefCoreM`.
pub fn core_inst_monad_ref_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADREFCOREM.get().clone()
}
/// `Lean.Core.instMonadResolveNameCoreM`.
pub fn core_inst_monad_resolve_name_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADRESOLVENAMECOREM.get().clone()
}
/// `Lean.Core.instMonadTraceCoreM`.
pub fn core_inst_monad_trace_core_m() -> Obj {
    G_LEAN_CORE_INSTMONADTRACECOREM.get().clone()
}
/// `Lean.instInhabitedDeclNameGenerator`.
pub fn inst_inhabited_decl_name_generator() -> Obj {
    G_LEAN_INSTINHABITEDDECLNAMEGENERATOR.get().clone()
}
/// `Lean.instInhabitedDeclNameGenerator.default`.
pub fn inst_inhabited_decl_name_generator_default() -> Obj {
    G_LEAN_INSTINHABITEDDECLNAMEGENERATOR_DEFAULT.get().clone()
}
/// `Lean.instMonadExceptOfExceptionCoreM`.
pub fn inst_monad_except_of_exception_core_m() -> Obj {
    G_LEAN_INSTMONADEXCEPTOFEXCEPTIONCOREM.get().clone()
}
/// `Lean.Core.Context.optionFlags_eq._autoParam`.
pub fn core_context_option_flags_eq_auto_param() -> Obj {
    G_LEAN_CORE_CONTEXT_OPTIONFLAGS_EQ_AUTOPARAM.get().clone()
}
/// `Lean.Core.instInhabitedCache`.
pub fn core_inst_inhabited_cache() -> Obj {
    G_LEAN_CORE_INSTINHABITEDCACHE.get().clone()
}
/// `Lean.Core.instInhabitedCache.default`.
pub fn core_inst_inhabited_cache_default() -> Obj {
    G_LEAN_CORE_INSTINHABITEDCACHE_DEFAULT.get().clone()
}
/// `Lean.Core.mkSnapshot?._auto_1`.
pub fn core_mk_snapshot_auto_1() -> Obj {
    G_LEAN_CORE_MKSNAPSHOT_AUTO_1.get().clone()
}
/// `Lean.Core.wrapAsyncAsSnapshot._auto_1`.
pub fn core_wrap_async_as_snapshot_auto_1() -> Obj {
    G_LEAN_CORE_WRAPASYNCASSNAPSHOT_AUTO_1.get().clone()
}
/// `Lean.instInhabitedRecordedDeps`.
pub fn inst_inhabited_recorded_deps() -> Obj {
    G_LEAN_INSTINHABITEDRECORDEDDEPS.get().clone()
}
/// `Lean.instInhabitedRecordedDeps.default`.
pub fn inst_inhabited_recorded_deps_default() -> Obj {
    G_LEAN_INSTINHABITEDRECORDEDDEPS_DEFAULT.get().clone()
}
/// `Lean.useDiagnosticMsg`.
pub fn use_diagnostic_msg() -> Obj {
    G_LEAN_USEDIAGNOSTICMSG.get().clone()
}
/// `Lean.instInhabitedDeprecatedModuleEntry`.
pub fn inst_inhabited_deprecated_module_entry() -> Obj {
    G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY.get().clone()
}
/// `Lean.instInhabitedDeprecatedModuleEntry.default`.
pub fn inst_inhabited_deprecated_module_entry_default() -> Obj {
    G_LEAN_INSTINHABITEDDEPRECATEDMODULEENTRY_DEFAULT
        .get()
        .clone()
}
/// `Lean.SimplePersistentEnvExtensionDescr.name._autoParam`.
pub fn simple_persistent_env_extension_descr_name_auto_param() -> Obj {
    G_LEAN_SIMPLEPERSISTENTENVEXTENSIONDESCR_NAME_AUTOPARAM
        .get()
        .clone()
}
/// `Lean.TagDeclarationExtension.instInhabited`.
pub fn tag_declaration_extension_inst_inhabited() -> Obj {
    G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED.get().clone()
}
/// `Lean.TagDeclarationExtension.instInhabited._aux_1`.
pub fn tag_declaration_extension_inst_inhabited_aux_1() -> Obj {
    G_LEAN_TAGDECLARATIONEXTENSION_INSTINHABITED_AUX_1
        .get()
        .clone()
}
/// `Lean.mkMapDeclarationExtension._auto_3`.
pub fn mk_map_declaration_extension_auto_3() -> Obj {
    G_LEAN_MKMAPDECLARATIONEXTENSION_AUTO_3.get().clone()
}
/// `Lean.mkTagDeclarationExtension._auto_1`.
pub fn mk_tag_declaration_extension_auto_1() -> Obj {
    G_LEAN_MKTAGDECLARATIONEXTENSION_AUTO_1.get().clone()
}
/// `Lean.EnvExtensionStateSpec`.
pub fn env_extension_state_spec() -> Obj {
    G_LEAN_ENVEXTENSIONSTATESPEC.get().clone()
}
/// `Lean.instInhabitedDeclChangeLog`.
pub fn inst_inhabited_decl_change_log() -> Obj {
    G_LEAN_INSTINHABITEDDECLCHANGELOG.get().clone()
}
/// `Lean.instInhabitedDeclChangeLog.default`.
pub fn inst_inhabited_decl_change_log_default() -> Obj {
    G_LEAN_INSTINHABITEDDECLCHANGELOG_DEFAULT.get().clone()
}
/// `Lean.instInhabitedModuleData`.
pub fn inst_inhabited_module_data() -> Obj {
    G_LEAN_INSTINHABITEDMODULEDATA.get().clone()
}
/// `Lean.instInhabitedModuleData.default`.
pub fn inst_inhabited_module_data_default() -> Obj {
    G_LEAN_INSTINHABITEDMODULEDATA_DEFAULT.get().clone()
}
/// `Lean.Kernel.instInhabitedDiagnostics`.
pub fn kernel_inst_inhabited_diagnostics() -> Obj {
    G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS.get().clone()
}
/// `Lean.Kernel.instInhabitedDiagnostics.default`.
pub fn kernel_inst_inhabited_diagnostics_default() -> Obj {
    G_LEAN_KERNEL_INSTINHABITEDDIAGNOSTICS_DEFAULT.get().clone()
}
/// `Lean.PersistentEnvExtensionDescrCore.name._autoParam`.
pub fn persistent_env_extension_descr_core_name_auto_param() -> Obj {
    G_LEAN_PERSISTENTENVEXTENSIONDESCRCORE_NAME_AUTOPARAM
        .get()
        .clone()
}
/// `Lean.instInhabitedAsyncConstantInfo`.
pub fn inst_inhabited_async_constant_info() -> Obj {
    G_LEAN_INSTINHABITEDASYNCCONSTANTINFO.get().clone()
}
/// `Lean.instInhabitedAsyncConstantInfo.default`.
pub fn inst_inhabited_async_constant_info_default() -> Obj {
    G_LEAN_INSTINHABITEDASYNCCONSTANTINFO_DEFAULT.get().clone()
}
/// `Lean.instInhabitedAsyncConsts.default`.
pub fn inst_inhabited_async_consts_default() -> Obj {
    G_LEAN_INSTINHABITEDASYNCCONSTS_DEFAULT.get().clone()
}
/// `Lean.instInhabitedEffectiveImport`.
pub fn inst_inhabited_effective_import() -> Obj {
    G_LEAN_INSTINHABITEDEFFECTIVEIMPORT.get().clone()
}
/// `Lean.instInhabitedEffectiveImport.default`.
pub fn inst_inhabited_effective_import_default() -> Obj {
    G_LEAN_INSTINHABITEDEFFECTIVEIMPORT_DEFAULT.get().clone()
}
/// `Lean.instInhabitedEnvExtensionState`.
pub fn inst_inhabited_env_extension_state() -> Obj {
    G_LEAN_INSTINHABITEDENVEXTENSIONSTATE.get().clone()
}
/// `Lean.instInhabitedImportState`.
pub fn inst_inhabited_import_state() -> Obj {
    G_LEAN_INSTINHABITEDIMPORTSTATE.get().clone()
}
/// `Lean.instInhabitedImportState.default`.
pub fn inst_inhabited_import_state_default() -> Obj {
    G_LEAN_INSTINHABITEDIMPORTSTATE_DEFAULT.get().clone()
}
/// `Lean.registerEnvExtension._auto_1`.
pub fn register_env_extension_auto_1() -> Obj {
    G_LEAN_REGISTERENVEXTENSION_AUTO_1.get().clone()
}
/// `_private.Lean.Environment.0.Lean.instInhabitedAsyncConsts`.
pub fn inst_inhabited_async_consts() -> Obj {
    G_LEAN_INSTINHABITEDASYNCCONSTS.get().clone()
}
/// `Lean.instInhabitedException`.
pub fn inst_inhabited_exception() -> Obj {
    G_LEAN_INSTINHABITEDEXCEPTION.get().clone()
}
/// `Lean.unknownIdentifierMessageTag`.
pub fn unknown_identifier_message_tag() -> Obj {
    G_LEAN_UNKNOWNIDENTIFIERMESSAGETAG.get().clone()
}
/// `Lean.KeyedDeclsAttribute.instInhabitedOLeanEntry`.
pub fn keyed_decls_attribute_inst_inhabited_olean_entry() -> Obj {
    G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY
        .get()
        .clone()
}
/// `Lean.KeyedDeclsAttribute.instInhabitedOLeanEntry.default`.
pub fn keyed_decls_attribute_inst_inhabited_olean_entry_default() -> Obj {
    G_LEAN_KEYEDDECLSATTRIBUTE_INSTINHABITEDOLEANENTRY_DEFAULT
        .get()
        .clone()
}
/// `Lean.KeyedDeclsAttribute.init._auto_1`.
pub fn keyed_decls_attribute_init_auto_1() -> Obj {
    G_LEAN_KEYEDDECLSATTRIBUTE_INIT_AUTO_1.get().clone()
}
/// `Lean.ScopedEnvExtension.Descr.name._autoParam`.
pub fn scoped_env_extension_descr_name_auto_param() -> Obj {
    G_LEAN_SCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM.get().clone()
}
/// `Lean.SimpleScopedEnvExtension.Descr.name._autoParam`.
pub fn simple_scoped_env_extension_descr_name_auto_param() -> Obj {
    G_LEAN_SIMPLESCOPEDENVEXTENSION_DESCR_NAME_AUTOPARAM
        .get()
        .clone()
}
