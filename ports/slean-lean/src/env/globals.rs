//! The closed constants that the sources of `Lean.Attributes`, `Lean.CoreM`, `Lean.Environment`,
//! `Lean.EnvExtension`, `Lean.Exception`, `Lean.KeyedDeclsAttribute` and
//! `Lean.ScopedEnvExtension` write out (src/Lean/*.lean) — hand-written instances, opaque specs,
//! named constants and the `autoParam` syntax of `:= by …` defaults — as global ports, each built
//! once and shared (spec 002 FR16). Derived instances are lean-derive's (spec 002 FR17).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SubstringRaw, SubstringRawApi, Syntax, SyntaxApi,
};
use lean_types::lean::data::options::MonadOptionsApi as _;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::prelude::*;

// ----- Hand-written single-method instances: a one-field class is its method -----

lean_obj::import! {
    pap fn monad_lift_import_m_attr_m_pap() -> Closure =
        "l_Lean_instMonadLiftImportMAttrM___lam__0___boxed" / 5;
    pap fn to_string_attribute_kind_pap() -> Closure =
        "l_Lean_instToStringAttributeKind___lam__0___boxed" / 1;
    pap fn lift_io_core_pap() -> Closure = "l_Lean_Core_liftIOCore___boxed" / 5;
    pap fn with_options_core_m_pap() -> Closure =
        "l_Lean_Core_instMonadWithOptionsCoreM___lam__0___boxed" / 6;
    pap fn try_catch_runtime_ex_pap() -> Closure = "l_Lean_Core_tryCatchRuntimeEx___boxed" / 6;
}

/// `instance : MonadLift ImportM AttrM where monadLift x := do liftM (m := IO) (x { env := ← getEnv,
/// opts := ← getOptions })` (src/Lean/Attributes.lean).
#[lean_obj::lean_export("Lean.instMonadLiftImportMAttrM", module = "Lean.Attributes")]
pub fn inst_monad_lift_import_m_attr_m() -> Obj {
    monad_lift_import_m_attr_m_pap().into_obj()
}

/// `instance : ToString AttributeKind where toString | .global => "global" | .local => "local" |
/// .scoped => "scoped"` (src/Lean/Attributes.lean).
#[lean_obj::lean_export("Lean.instToStringAttributeKind", module = "Lean.Attributes")]
pub fn inst_to_string_attribute_kind() -> Obj {
    to_string_attribute_kind_pap().into_obj()
}

/// That instance's `toString` (its `_lam_0`).
#[lean_obj::lean_export("Lean.instToStringAttributeKind._lam_0", boxed)]
pub fn attribute_kind_to_string(k: u8) -> LString {
    LString::new(match k {
        0 => "global",
        1 => "local",
        _ => "scoped",
    })
}

/// `instance : MonadLift IO CoreM where monadLift := liftIOCore` (src/Lean/CoreM.lean).
#[lean_obj::lean_export("Lean.Core.instMonadLiftIOCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_lift_io_core_m() -> Obj {
    lift_io_core_pap().into_obj()
}

/// `instance : MonadWithOptions CoreM where withOptions f x := …` (src/Lean/CoreM.lean).
#[lean_obj::lean_export("Lean.Core.instMonadWithOptionsCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_with_options_core_m() -> Obj {
    with_options_core_m_pap().into_obj()
}

/// `instance : MonadRuntimeException CoreM where tryCatchRuntimeEx := Core.tryCatchRuntimeEx`
/// (src/Lean/CoreM.lean).
#[lean_obj::lean_export("Lean.instMonadRuntimeExceptionCoreM", module = "Lean.CoreM")]
pub fn inst_monad_runtime_exception_core_m() -> Obj {
    try_catch_runtime_ex_pap().into_obj()
}

// ----- Written-out values (src/Lean/Environment.lean, src/Lean/EnvExtension.lean) -----

/// `opaque EnvExtensionEntrySpec : NonemptyType.{0}`: a type, erased.
#[lean_obj::lean_export("Lean.EnvExtensionEntrySpec", module = "Lean.Environment")]
pub fn env_extension_entry_spec() -> Obj {
    Obj::boxed(0)
}

/// `opaque EnvExtensionStateSpec : (α : Type) × Inhabited α := ⟨Unit, ⟨()⟩⟩`: the type erased,
/// `Inhabited Unit` its default `()`.
#[lean_obj::lean_export("Lean.EnvExtensionStateSpec", module = "Lean.Environment")]
pub fn env_extension_state_spec() -> Obj {
    G_ENV_EXTENSION_STATE_SPEC.get().clone()
}

static G_ENV_EXTENSION_STATE_SPEC: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());

/// `instance : Inhabited EnvExtensionState := EnvExtensionStateSpec.snd`.
#[lean_obj::lean_export("Lean.instInhabitedEnvExtensionState", module = "Lean.Environment")]
pub fn inst_inhabited_env_extension_state() -> Obj {
    use lean_types::init::core::{Sigma, SigmaApi};
    Sigma::<Obj, Obj>::cast_ref(G_ENV_EXTENSION_STATE_SPEC.get())
        .snd()
        .clone()
}

/// `instance : Inhabited ModuleIdx where default := (0 : Nat)`.
#[lean_obj::lean_export("Lean.instInhabitedModuleIdx", module = "Lean.Environment")]
pub fn inst_inhabited_module_idx() -> Obj {
    Nat::small(0).into_obj()
}

/// `instance : LE OLeanLevel := leOfOrd`: `LE`'s one field is a `Prop`, erased.
#[lean_obj::lean_export("Lean.instLEOLeanLevel", module = "Lean.Environment")]
pub fn inst_le_olean_level() -> Obj {
    Obj::boxed(0)
}

/// `instance : LT OLeanLevel := ltOfOrd`: `LT`'s one field is a `Prop`, erased.
#[lean_obj::lean_export("Lean.instLTOLeanLevel", module = "Lean.Environment")]
pub fn inst_lt_olean_level() -> Obj {
    Obj::boxed(0)
}

/// `instance : Inhabited TagDeclarationExtension := inferInstanceAs (Inhabited
/// (SimplePersistentEnvExtension Name NameSet))` (src/Lean/EnvExtension.lean): the persistent
/// extensions' default.
#[lean_obj::lean_export(
    "Lean.TagDeclarationExtension.instInhabited",
    module = "Lean.EnvExtension"
)]
pub fn tag_declaration_extension_inst_inhabited() -> Obj {
    G_TAG_DECLARATION_EXTENSION_DEFAULT.get().clone()
}

static G_TAG_DECLARATION_EXTENSION_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        // the instance ignores the state's `Inhabited`
        let state = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
        crate::env::environment::inst_inhabited_persistent_env_extension(&state).into_obj()
    });

// ----- src/Lean/Exception.lean -----

/// `instance : Inhabited Exception := ⟨Exception.error default default⟩`.
#[lean_obj::lean_export("Lean.instInhabitedException", module = "Lean.Exception")]
pub fn inst_inhabited_exception() -> Obj {
    G_INHABITED_EXCEPTION.get().clone()
}

static G_INHABITED_EXCEPTION: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Exception::error(
        Syntax::missing(),
        crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
            .get()
            .clone(),
    )
    .into_obj()
});

/// `def unknownIdentifierMessageTag : Name := kindOfErrorName `lean.unknownIdentifier`.
#[lean_obj::lean_export("Lean.unknownIdentifierMessageTag", module = "Lean.Exception")]
pub fn unknown_identifier_message_tag() -> Obj {
    G_UNKNOWN_IDENTIFIER_MESSAGE_TAG.get().clone()
}

static G_UNKNOWN_IDENTIFIER_MESSAGE_TAG: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    crate::data::vocab::message::kind_of_error_name(name(&["lean", "unknownIdentifier"])).into_obj()
});

// ----- The `autoParam` syntax of the sources' `:= by …` defaults -----

use crate::core::rt::names::name;

fn node(kind: &[&str], args: Vec<Syntax>) -> Syntax {
    Syntax::node(SourceInfo::none(), name(kind), LArray::from_vec(args))
}

fn atom(s: &str) -> Syntax {
    Syntax::atom(SourceInfo::none(), LString::new(s))
}

/// `by tac`'s tactic block as a default argument holds it: `tacticSeq [tacticSeq1Indented [[tac]]]`.
fn tactic_block(tac: Syntax) -> Syntax {
    node(
        &["Lean", "Parser", "Tactic", "tacticSeq"],
        vec![node(
            &["Lean", "Parser", "Tactic", "tacticSeq1Indented"],
            vec![node(&["null"], vec![tac])],
        )],
    )
}

/// `decl_name%`.
fn decl_name_term() -> Syntax {
    node(
        &["Lean", "Parser", "Term", "declName"],
        vec![atom("decl_name%")],
    )
}

/// `exact e`.
fn exact(e: Syntax) -> Syntax {
    node(
        &["Lean", "Parser", "Tactic", "exact"],
        vec![atom("exact"), e],
    )
}

/// `by exact decl_name%`.
static G_BY_EXACT_DECL_NAME: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| tactic_block(exact(decl_name_term())).into_obj());

/// `by exact decl_name%.toString`.
static G_BY_EXACT_DECL_NAME_TO_STRING: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let to_string = Syntax::ident(
        SourceInfo::none(),
        SubstringRaw::mk(
            LString::new("toString"),
            PosRaw::mk(Nat::small(0)),
            PosRaw::mk(Nat::small(8)),
        ),
        name(&["toString"]),
        lean_types::List::<lean_types::init::prelude::Preresolved>::nil(),
    );
    let proj = node(
        &["Lean", "Parser", "Term", "proj"],
        vec![decl_name_term(), atom("."), to_string],
    );
    tactic_block(exact(proj)).into_obj()
});

/// `by rfl`.
static G_BY_RFL: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    tactic_block(node(
        &["Lean", "Parser", "Tactic", "tacticRfl"],
        vec![atom("rfl")],
    ))
    .into_obj()
});

/// `by exact decl_name%`: the `(ref : Name := by exact decl_name%)` default of a registration
/// function, for the other crates' `_auto_N` constants (one shared closed `Syntax`).
pub fn by_exact_decl_name() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}

/// `AttributeImplCore.ref`'s `:= by exact decl_name%` (src/Lean/Attributes.lean).
#[lean_obj::lean_export("Lean.AttributeImplCore.ref._autoParam", module = "Lean.Attributes")]
pub fn attribute_impl_core_ref_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerTagAttribute`'s `ref`.
#[lean_obj::lean_export("Lean.registerTagAttribute._auto_1", module = "Lean.Attributes")]
pub fn register_tag_attribute_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerEnumAttributes`'s `ref`.
#[lean_obj::lean_export("Lean.registerEnumAttributes._auto_1", module = "Lean.Attributes")]
pub fn register_enum_attributes_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `Core.Context.optionFlags_eq`'s `:= by rfl` (src/Lean/CoreM.lean).
#[lean_obj::lean_export("Lean.Core.Context.optionFlags_eq._autoParam", module = "Lean.CoreM")]
pub fn core_context_option_flags_eq_auto_param() -> Obj {
    G_BY_RFL.get().clone()
}
/// `Core.mkSnapshot?`'s `desc := by exact decl_name%.toString`.
#[lean_obj::lean_export("Lean.Core.mkSnapshot?._auto_1", module = "Lean.CoreM")]
pub fn core_mk_snapshot_q_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME_TO_STRING.get().clone()
}
/// `Core.wrapAsyncAsSnapshot`'s `desc := by exact decl_name%.toString`.
#[lean_obj::lean_export("Lean.Core.wrapAsyncAsSnapshot._auto_1", module = "Lean.CoreM")]
pub fn core_wrap_async_as_snapshot_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME_TO_STRING.get().clone()
}
/// `SimplePersistentEnvExtensionDescr.name`'s `:= by exact decl_name%` (src/Lean/EnvExtension.lean).
#[lean_obj::lean_export(
    "Lean.SimplePersistentEnvExtensionDescr.name._autoParam",
    module = "Lean.EnvExtension"
)]
pub fn simple_persistent_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `mkTagDeclarationExtension`'s `name`.
#[lean_obj::lean_export("Lean.mkTagDeclarationExtension._auto_1", module = "Lean.EnvExtension")]
pub fn mk_tag_declaration_extension_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `mkMapDeclarationExtension`'s `name`.
#[lean_obj::lean_export("Lean.mkMapDeclarationExtension._auto_3", module = "Lean.EnvExtension")]
pub fn mk_map_declaration_extension_auto_3() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `PersistentEnvExtensionDescrCore.name`'s `:= by exact decl_name%` (src/Lean/Environment.lean).
#[lean_obj::lean_export(
    "Lean.PersistentEnvExtensionDescrCore.name._autoParam",
    module = "Lean.Environment"
)]
pub fn persistent_env_extension_descr_core_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerEnvExtension`'s `name`.
#[lean_obj::lean_export("Lean.registerEnvExtension._auto_1", module = "Lean.Environment")]
pub fn register_env_extension_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `KeyedDeclsAttribute.init`'s `attrDeclName` (src/Lean/KeyedDeclsAttribute.lean).
#[lean_obj::lean_export(
    "Lean.KeyedDeclsAttribute.init._auto_1",
    module = "Lean.KeyedDeclsAttribute"
)]
pub fn keyed_decls_attribute_init_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `ScopedEnvExtension.Descr.name`'s `:= by exact decl_name%` (src/Lean/ScopedEnvExtension.lean).
#[lean_obj::lean_export(
    "Lean.ScopedEnvExtension.Descr.name._autoParam",
    module = "Lean.ScopedEnvExtension"
)]
pub fn scoped_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `SimpleScopedEnvExtension.Descr.name`'s `:= by exact decl_name%`.
#[lean_obj::lean_export(
    "Lean.SimpleScopedEnvExtension.Descr.name._autoParam",
    module = "Lean.ScopedEnvExtension"
)]
pub fn simple_scoped_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}

// ----- `CoreM`'s hand-written class instances (src/Lean/CoreM.lean): each method a pap of the
// instance's exported lambda for it, or of the named function the source gives -----

lean_obj::import! {
    pap fn core_ref_get_ref_pap() -> Closure =
        "l_Lean_Core_instMonadRefCoreM___lam__0___boxed" / 3;
    pap fn core_ref_with_ref_pap() -> Closure =
        "l_Lean_Core_instMonadRefCoreM___lam__1___boxed" / 6;
    pap fn core_env_get_env_pap() -> Closure =
        "l_Lean_Core_instMonadEnvCoreM___lam__0___boxed" / 3;
    pap fn core_env_modify_env_pap() -> Closure =
        "l_Lean_Core_instMonadEnvCoreM___lam__1___boxed" / 4;
    pap fn core_options_get_options_pap() -> Closure =
        "l_Lean_Core_instMonadOptionsCoreM___lam__0___boxed" / 3;
    pap fn core_options_get_options_unrestricted_pap() -> Closure =
        "l_Lean_Core_instMonadOptionsCoreM___lam__1___boxed" / 3;
    pap fn core_ngen_get_pap() -> Closure =
        "l_Lean_Core_instMonadNameGeneratorCoreM___lam__0___boxed" / 3;
    pap fn core_ngen_set_pap() -> Closure =
        "l_Lean_Core_instMonadNameGeneratorCoreM___lam__1___boxed" / 4;
    pap fn core_decl_ngen_get_pap() -> Closure =
        "l_Lean_Core_instMonadDeclNameGeneratorCoreM___lam__0___boxed" / 3;
    pap fn core_decl_ngen_set_pap() -> Closure =
        "l_Lean_Core_instMonadDeclNameGeneratorCoreM___lam__1___boxed" / 4;
    pap fn core_rec_depth_with_pap() -> Closure =
        "l_Lean_Core_instMonadRecDepthCoreM___lam__0___boxed" / 6;
    pap fn core_rec_depth_get_pap() -> Closure =
        "l_Lean_Core_instMonadRecDepthCoreM___lam__1___boxed" / 3;
    pap fn core_rec_depth_get_max_pap() -> Closure =
        "l_Lean_Core_instMonadRecDepthCoreM___lam__2___boxed" / 3;
    pap fn core_resolve_get_curr_namespace_pap() -> Closure =
        "l_Lean_Core_instMonadResolveNameCoreM___lam__0___boxed" / 3;
    pap fn core_resolve_get_open_decls_pap() -> Closure =
        "l_Lean_Core_instMonadResolveNameCoreM___lam__1___boxed" / 3;
    pap fn core_quot_get_curr_macro_scope_pap() -> Closure =
        "l_Lean_Core_instMonadQuotationCoreM___lam__0___boxed" / 3;
    pap fn core_quot_get_context_pap() -> Closure =
        "l_Lean_Core_instMonadQuotationCoreM___lam__1___boxed" / 3;
    pap fn core_with_fresh_macro_scope_pap() -> Closure =
        "l_Lean_Core_withFreshMacroScope___boxed" / 5;
    pap fn core_info_get_info_state_pap() -> Closure =
        "l_Lean_Core_instMonadInfoTreeCoreM___lam__0___boxed" / 3;
    pap fn core_info_modify_info_state_pap() -> Closure =
        "l_Lean_Core_instMonadInfoTreeCoreM___lam__1___boxed" / 4;
    pap fn core_trace_modify_pap() -> Closure =
        "l_Lean_Core_instMonadTraceCoreM___lam__0___boxed" / 4;
    pap fn core_trace_get_pap() -> Closure =
        "l_Lean_Core_instMonadTraceCoreM___lam__1___boxed" / 3;
    pap fn core_trace_get_inherited_pap() -> Closure =
        "l_Lean_Core_instMonadTraceCoreM___lam__2___boxed" / 3;
    pap fn core_log_get_file_map_pap() -> Closure =
        "l_Lean_Core_instMonadLogCoreM___lam__0___boxed" / 3;
    pap fn core_log_has_errors_pap() -> Closure =
        "l_Lean_Core_instMonadLogCoreM___lam__1___boxed" / 3;
    pap fn core_log_get_file_name_pap() -> Closure =
        "l_Lean_Core_instMonadLogCoreM___lam__2___boxed" / 3;
    pap fn core_log_log_message_pap() -> Closure =
        "l_Lean_Core_instMonadLogCoreM___lam__4___boxed" / 4;
    pap fn core_except_throw_pap() -> Closure =
        "l_Lean_instMonadExceptOfExceptionCoreM___lam__0___boxed" / 5;
    pap fn core_try_catch_pap() -> Closure = "l_Lean_Core_tryCatch___boxed" / 6;
}

/// `instance : MonadRef CoreM where getRef := return (← read).ref; withRef ref x := withReader …`.
#[lean_obj::lean_export("Lean.Core.instMonadRefCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_ref_core_m() -> Obj {
    G_CORE_MONAD_REF.get().clone()
}
static G_CORE_MONAD_REF: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::{MonadRef, MonadRefApi};
    MonadRef::<Obj>::mk(
        core_ref_get_ref_pap().into_obj(),
        core_ref_with_ref_pap().into_obj(),
    )
    .into_obj()
});

/// `instance : MonadEnv CoreM where getEnv := return (← get).env; modifyEnv f := modify fun s =>
/// { s with env := f s.env, cache := {} }`.
#[lean_obj::lean_export("Lean.Core.instMonadEnvCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_env_core_m() -> Obj {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};
    MonadEnv::<Obj>::mk(
        core_env_get_env_pap().into_obj(),
        core_env_modify_env_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadOptions CoreM where getOptions := return checkedOptions (← read);
/// getOptionsUnrestricted := return (← read).options`.
#[lean_obj::lean_export("Lean.Core.instMonadOptionsCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_options_core_m() -> Obj {
    lean_types::lean::data::options::MonadOptions::<lean_obj::Obj>::mk(
        core_options_get_options_pap().into_obj(),
        core_options_get_options_unrestricted_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadNameGenerator CoreM where getNGen := return (← get).ngen; setNGen ngen :=
/// modify fun s => { s with ngen := ngen }`.
#[lean_obj::lean_export("Lean.Core.instMonadNameGeneratorCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_name_generator_core_m() -> Obj {
    use lean_types::init::meta::defs::{MonadNameGenerator, MonadNameGeneratorApi};
    MonadNameGenerator::<Obj>::mk(
        core_ngen_get_pap().into_obj(),
        core_ngen_set_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadDeclNameGenerator CoreM where getDeclNGen := return (← get).auxDeclNGen;
/// setDeclNGen ngen := modify fun s => { s with auxDeclNGen := ngen }`.
#[lean_obj::lean_export("Lean.Core.instMonadDeclNameGeneratorCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_decl_name_generator_core_m() -> Obj {
    use lean_types::lean::core_m::{MonadDeclNameGenerator, MonadDeclNameGeneratorApi};
    MonadDeclNameGenerator::<Obj>::mk(
        core_decl_ngen_get_pap().into_obj(),
        core_decl_ngen_set_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadRecDepth CoreM where withRecDepth d x := withReader …; getRecDepth := return
/// (← read).currRecDepth; getMaxRecDepth := return (← read).maxRecDepth`.
#[lean_obj::lean_export("Lean.Core.instMonadRecDepthCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_rec_depth_core_m() -> Obj {
    use lean_types::lean::exception::{MonadRecDepth, MonadRecDepthApi};
    MonadRecDepth::<Obj>::mk(
        core_rec_depth_with_pap().into_obj(),
        core_rec_depth_get_pap().into_obj(),
        core_rec_depth_get_max_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadResolveName CoreM where getCurrNamespace := return (← read).currNamespace;
/// getOpenDecls := return (← read).openDecls`.
#[lean_obj::lean_export("Lean.Core.instMonadResolveNameCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_resolve_name_core_m() -> Obj {
    use lean_types::lean::resolve_name::{MonadResolveName, MonadResolveNameApi};
    MonadResolveName::<Obj>::mk(
        core_resolve_get_curr_namespace_pap().into_obj(),
        core_resolve_get_open_decls_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadQuotation CoreM where getCurrMacroScope := return (← read).currMacroScope;
/// getContext := return (← read).quotContext; withFreshMacroScope := Core.withFreshMacroScope`
/// (its `MonadRef` the instance above).
#[lean_obj::lean_export("Lean.Core.instMonadQuotationCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_quotation_core_m() -> Obj {
    use lean_types::init::prelude::{MonadQuotation, MonadQuotationApi, MonadRef};
    MonadQuotation::<Obj>::mk(
        MonadRef::from_obj(G_CORE_MONAD_REF.get().clone()),
        core_quot_get_curr_macro_scope_pap().into_obj(),
        core_quot_get_context_pap().into_obj(),
        core_with_fresh_macro_scope_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : Elab.MonadInfoTree CoreM where getInfoState := return (← get).infoState;
/// modifyInfoState f := modify fun s => { s with infoState := f s.infoState }`.
#[lean_obj::lean_export("Lean.Core.instMonadInfoTreeCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_info_tree_core_m() -> Obj {
    use lean_types::lean::elab::info_tree::types::{MonadInfoTree, MonadInfoTreeApi};
    MonadInfoTree::<Obj>::mk(
        core_info_get_info_state_pap().into_obj(),
        core_info_modify_info_state_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadTrace CoreM where getTraceState := return (← get).traceState;
/// modifyTraceState f := modify …; getInheritedTraceOptions := return (← read).inheritedTraceOptions`.
#[lean_obj::lean_export("Lean.Core.instMonadTraceCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_trace_core_m() -> Obj {
    use lean_types::lean::util::trace::{MonadTrace, MonadTraceApi};
    MonadTrace::<Obj>::mk(
        core_trace_modify_pap().into_obj(),
        core_trace_get_pap().into_obj(),
        core_trace_get_inherited_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadLog CoreM where getRef := getRef; getFileMap := return (← read).fileMap;
/// getFileName := return (← read).fileName; hasErrors := return (← get).messages.hasErrors;
/// logMessage msg := …` (its `getRef` the `MonadRef` instance's).
#[lean_obj::lean_export("Lean.Core.instMonadLogCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_log_core_m() -> Obj {
    use lean_types::lean::data::position::MonadFileMap;
    use lean_types::lean::log::{MonadLog, MonadLogApi};
    MonadLog::<Obj>::mk(
        // `MonadFileMap` is its one method
        MonadFileMap::from_obj(core_log_get_file_map_pap().into_obj()),
        core_ref_get_ref_pap().into_obj(),
        core_log_get_file_name_pap().into_obj(),
        core_log_has_errors_pap().into_obj(),
        core_log_log_message_pap().into_obj(),
    )
    .into_obj()
}

/// `instance : MonadExceptOf Exception CoreM where throw := throw; tryCatch := Core.tryCatch`.
#[lean_obj::lean_export("Lean.instMonadExceptOfExceptionCoreM", module = "Lean.CoreM")]
pub fn inst_monad_except_of_exception_core_m() -> Obj {
    use lean_types::init::prelude::{MonadExceptOf, MonadExceptOfApi};
    MonadExceptOf::<Obj>::mk(
        core_except_throw_pap().into_obj(),
        core_try_catch_pap().into_obj(),
    )
    .into_obj()
}

lean_obj::import! {
    pap fn use_diagnostic_msg_f_pap() -> Closure = "l_Lean_useDiagnosticMsg___lam__2___boxed" / 2;
    pap fn use_diagnostic_msg_has_synthetic_sorry_pap() -> Closure =
        "l_Lean_useDiagnosticMsg___lam__1___boxed" / 1;
    pap fn use_diagnostic_msg_on_missing_context_pap() -> Closure =
        "l_Lean_useDiagnosticMsg___lam__0___boxed" / 2;
}

/// `def useDiagnosticMsg : MessageData := MessageData.lazy fun ctx => if diagnostics.get ctx.opts
/// then pure "" else pure <| .hint' …` (src/Lean/CoreM.lean), `lazy`'s other two arguments its
/// defaults.
#[lean_obj::lean_export("Lean.useDiagnosticMsg", module = "Lean.CoreM")]
pub fn use_diagnostic_msg() -> Obj {
    crate::data::vocab::message_format::message_lazy(
        use_diagnostic_msg_f_pap().into_obj(),
        use_diagnostic_msg_has_synthetic_sorry_pap().into_obj(),
        use_diagnostic_msg_on_missing_context_pap().into_obj(),
    )
    .into_obj()
}

/// `useDiagnosticMsg`'s message (`_lam_2`, a `BaseIO` action given the context): empty when
/// `diagnostics` is set, otherwise the hint to set it.
#[lean_obj::lean_export("Lean.useDiagnosticMsg._lam_2", world, boxed)]
pub fn use_diagnostic_msg_lam_2(ctx: &Obj) -> Obj {
    use lean_types::lean::data::pp_context::{PPContext, PPContextApi};
    let opts = PPContext::cast_ref(ctx).opts();
    let msg = if crate::env::core_m::get_diag(opts) {
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(""))
    } else {
        crate::data::vocab::message::message_hint_prime(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Additional diagnostic information may be available using the \
                 `set_option diagnostics true` command.",
            )),
        )
    };
    msg.into_obj()
}
/// `MessageData.lazy`'s default `hasSyntheticSorry` there (`_lam_1`): `fun _ => false`.
#[lean_obj::lean_export("Lean.useDiagnosticMsg._lam_1", boxed)]
pub fn use_diagnostic_msg_lam_1(_mctx: &Obj) -> u8 {
    0
}
/// `MessageData.lazy`'s default `onMissingContext` there (`_lam_0`): `fun _ => pure (.ofFormat
/// "(invalid MessageData.lazy, missing context)")`.
#[lean_obj::lean_export("Lean.useDiagnosticMsg._lam_0", world, boxed)]
pub fn use_diagnostic_msg_lam_0(_u: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(
        "(invalid MessageData.lazy, missing context)",
    )))
    .into_obj()
}

// ----- The methods of `CoreM`'s instances above (src/Lean/CoreM.lean), each an exported lambda
// over `CoreM`'s context and state reference -----

type CoreCtx = lean_types::lean::core_m::Context;
type CoreState = lean_types::lean::core_m::State;

fn core_ctx(ctx: &Obj) -> &CoreCtx {
    CoreCtx::cast_ref(ctx)
}
fn core_cold(ctx: &Obj) -> &lean_types::lean::core_m::Cold {
    use lean_types::lean::core_m::ContextApi;
    core_ctx(ctx).to_cold()
}
pub(crate) fn core_state(st: &Obj) -> lean_obj::monad::LeanRef<CoreState> {
    lean_obj::monad::LeanRef::new(st.clone()).expect("CoreM's state: an ST.Ref")
}
/// `pure v` in `CoreM`.
pub(crate) fn core_ok(v: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(v))
}
/// `x` under the context `ctx`, on the same state.
fn core_run_with(x: &Obj, ctx: Obj, st: &Obj) -> Obj {
    Closure::cast_ref(x).apply3(ctx, st.clone(), Obj::boxed(0))
}

/// `getRef := return (← read).ref`.
#[lean_obj::lean_export("Lean.Core.instMonadRefCoreM._lam_0", world, boxed)]
pub fn core_ref_get_ref_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ContextApi;
    core_ok(core_ctx(ctx).r#ref().clone().into_obj())
}
/// `withRef ref x := withReader (fun ctx => { ctx with ref := ref }) x`.
#[lean_obj::lean_export("Lean.Core.instMonadRefCoreM._lam_1", erased = [0], world, boxed)]
pub fn core_ref_with_ref_l(r: Obj, x: Obj, ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::ContextApi;
    let ctx = core_ctx(ctx).clone().with_ref(Syntax::from_obj(r));
    core_run_with(&x, ctx.into_obj(), st)
}
/// `getEnv := return (← get).env`.
#[lean_obj::lean_export("Lean.Core.instMonadEnvCoreM._lam_0", world, boxed)]
pub fn core_env_get_env(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_ok(core_state(st).get().env().clone().into_obj())
}
/// `modifyEnv f := modify fun s => { s with env := f s.env, cache := {} }`.
#[lean_obj::lean_export("Lean.Core.instMonadEnvCoreM._lam_1", world, boxed)]
pub fn core_env_modify_env(f: Obj, _ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_state(st).modify(|s| {
        // in place (spec 016): `f` updates the environment when nothing else holds it
        s.update_env(|env| {
            lean_types::lean::environment::LeanEnvironment::from_obj(
                Closure::cast_ref(&f).apply1(env.into_obj()),
            )
        })
        .with_cache(crate::core::rt::imports::core_cache_default())
    });
    core_ok(Obj::boxed(0))
}
/// `getOptions := return checkedOptions (← read)`.
#[lean_obj::lean_export("Lean.Core.instMonadOptionsCoreM._lam_0", world, boxed)]
pub fn core_options_get_options_l(ctx: &Obj, _st: &Obj) -> Obj {
    core_ok(crate::env::core_m_ops::checked_options(core_ctx(ctx)).into_obj())
}
/// `getOptionsUnrestricted := return (← read).options`.
#[lean_obj::lean_export("Lean.Core.instMonadOptionsCoreM._lam_1", world, boxed)]
pub fn core_options_get_options_unrestricted_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).options().clone().into_obj())
}
/// `getNGen := return (← get).ngen`.
#[lean_obj::lean_export("Lean.Core.instMonadNameGeneratorCoreM._lam_0", world, boxed)]
pub fn core_ngen_get_l(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_ok(core_state(st).get().ngen().clone().into_obj())
}
/// `setNGen ngen := modify fun s => { s with ngen := ngen }`.
#[lean_obj::lean_export("Lean.Core.instMonadNameGeneratorCoreM._lam_1", world, boxed)]
pub fn core_ngen_set_l(ngen: Obj, _ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_state(st)
        .modify(|s| s.with_ngen(lean_types::init::meta_types::NameGenerator::from_obj(ngen)));
    core_ok(Obj::boxed(0))
}
/// `getDeclNGen := return (← get).auxDeclNGen`.
#[lean_obj::lean_export("Lean.Core.instMonadDeclNameGeneratorCoreM._lam_0", world, boxed)]
pub fn core_decl_ngen_get_l(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_ok(core_state(st).get().aux_decl_n_gen().clone().into_obj())
}
/// `setDeclNGen ngen := modify fun s => { s with auxDeclNGen := ngen }`.
#[lean_obj::lean_export("Lean.Core.instMonadDeclNameGeneratorCoreM._lam_1", world, boxed)]
pub fn core_decl_ngen_set_l(ngen: Obj, _ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_state(st).modify(|s| {
        s.with_aux_decl_n_gen(lean_types::lean::core_m::DeclNameGenerator::from_obj(ngen))
    });
    core_ok(Obj::boxed(0))
}
/// `withRecDepth d x := withReader (fun ctx => { ctx with currRecDepth := d }) x`.
#[lean_obj::lean_export("Lean.Core.instMonadRecDepthCoreM._lam_0", erased = [0], world, boxed)]
pub fn core_rec_depth_with_l(d: Obj, x: Obj, ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::ContextApi;
    let ctx = core_ctx(ctx).clone().with_curr_rec_depth(Nat::from_obj(d));
    core_run_with(&x, ctx.into_obj(), st)
}
/// `getRecDepth := return (← read).currRecDepth`.
#[lean_obj::lean_export("Lean.Core.instMonadRecDepthCoreM._lam_1", world, boxed)]
pub fn core_rec_depth_get_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ContextApi;
    core_ok(core_ctx(ctx).curr_rec_depth().clone().into_obj())
}
/// `getMaxRecDepth := return (← read).maxRecDepth`.
#[lean_obj::lean_export("Lean.Core.instMonadRecDepthCoreM._lam_2", world, boxed)]
pub fn core_rec_depth_get_max_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).max_rec_depth().clone().into_obj())
}
/// `getCurrNamespace := return (← read).currNamespace`.
#[lean_obj::lean_export("Lean.Core.instMonadResolveNameCoreM._lam_0", world, boxed)]
pub fn core_resolve_get_curr_namespace_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).curr_namespace().clone().into_obj())
}
/// `getOpenDecls := return (← read).openDecls`.
#[lean_obj::lean_export("Lean.Core.instMonadResolveNameCoreM._lam_1", world, boxed)]
pub fn core_resolve_get_open_decls_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).open_decls().clone().into_obj())
}
/// `getCurrMacroScope := return (← read).currMacroScope`.
#[lean_obj::lean_export("Lean.Core.instMonadQuotationCoreM._lam_0", world, boxed)]
pub fn core_quot_get_curr_macro_scope_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).curr_macro_scope().clone().into_obj())
}
/// `getContext := return (← read).quotContext`.
#[lean_obj::lean_export("Lean.Core.instMonadQuotationCoreM._lam_1", world, boxed)]
pub fn core_quot_get_context_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).quot_context().clone().into_obj())
}
/// `getInfoState := return (← get).infoState`.
#[lean_obj::lean_export("Lean.Core.instMonadInfoTreeCoreM._lam_0", world, boxed)]
pub fn core_info_get_info_state_l(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_ok(core_state(st).get().info_state().clone().into_obj())
}
/// `modifyInfoState f := modify fun s => { s with infoState := f s.infoState }`.
#[lean_obj::lean_export("Lean.Core.instMonadInfoTreeCoreM._lam_1", world, boxed)]
pub fn core_info_modify_info_state_l(f: Obj, _ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_state(st).modify(|s| {
        s.update_info_state(|i| {
            lean_obj::Lean::from_obj(Closure::cast_ref(&f).apply1(i.into_obj()))
        })
    });
    core_ok(Obj::boxed(0))
}
/// `modifyTraceState f := modify fun s => { s with traceState := f s.traceState }`.
#[lean_obj::lean_export("Lean.Core.instMonadTraceCoreM._lam_0", world, boxed)]
pub fn core_trace_modify_l(f: Obj, _ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_state(st).modify(|s| {
        s.update_trace_state(|t| {
            lean_obj::Lean::from_obj(Closure::cast_ref(&f).apply1(t.into_obj()))
        })
    });
    core_ok(Obj::boxed(0))
}
/// `getTraceState := return (← get).traceState`.
#[lean_obj::lean_export("Lean.Core.instMonadTraceCoreM._lam_1", world, boxed)]
pub fn core_trace_get_l(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    core_ok(core_state(st).get().trace_state().clone().into_obj())
}
/// `getInheritedTraceOptions := return (← read).inheritedTraceOptions`.
#[lean_obj::lean_export("Lean.Core.instMonadTraceCoreM._lam_2", world, boxed)]
pub fn core_trace_get_inherited_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).inherited_trace_options().clone().into_obj())
}
/// `getFileMap := return (← read).fileMap`.
#[lean_obj::lean_export("Lean.Core.instMonadLogCoreM._lam_0", world, boxed)]
pub fn core_log_get_file_map_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).file_map().clone().into_obj())
}
/// `hasErrors := return (← get).messages.hasErrors`.
#[lean_obj::lean_export("Lean.Core.instMonadLogCoreM._lam_1", world, boxed)]
pub fn core_log_has_errors_l(_ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::StateApi;
    let b = crate::data::vocab::message::has_errors(core_state(st).get().messages());
    core_ok(Obj::boxed(b as usize))
}
/// `getFileName := return (← read).fileName`.
#[lean_obj::lean_export("Lean.Core.instMonadLogCoreM._lam_2", world, boxed)]
pub fn core_log_get_file_name_l(ctx: &Obj, _st: &Obj) -> Obj {
    use lean_types::lean::core_m::ColdApi;
    core_ok(core_cold(ctx).file_name().clone().into_obj())
}
/// `MonadExceptOf Exception CoreM`'s `throw` (`_lam_0`): the exception, thrown.
#[lean_obj::lean_export("Lean.instMonadExceptOfExceptionCoreM._lam_0", erased = [0], world, boxed)]
pub fn core_except_throw_l(ex: Obj, _ctx: &Obj, _st: &Obj) -> Obj {
    lean_obj::closure::est_out(Err(ex))
}

lean_obj::import! {
    pap fn report_violation_pap() -> Closure =
        "l_Lean_Core_instMonadWithOptionsCoreM_reportViolation" / 1;
}

/// `reportViolation` as a function value (a closed term).
static REPORT_VIOLATION: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| report_violation_pap().into_obj());

/// `withOptionsUnrestricted f x` (src/Lean/CoreM.lean) on `CoreM`'s context and state reference:
/// `x` under the options `f` makes of the context's (their flags and `maxRecDepth` re-read), the
/// kernel's diagnostics switched to match first (`modifyEnv`, which also clears the cache).
pub(crate) fn with_options_unrestricted_raw(f: &Obj, x: &Obj, ctx: &Obj, st: &Obj) -> Obj {
    use lean_types::lean::core_m::{ColdApi, ContextApi, StateApi};
    let ctx = core_ctx(ctx);
    let options = lean_types::lean::data::options::Options::from_obj(
        Closure::cast_ref(f).apply1(ctx.to_cold().options().clone().into_obj()),
    );
    let flags = crate::env::core_m::option_flags_of_options(&options);
    let diag = flags & 0x200 != 0;
    let state = core_state(st);
    if crate::env::environment::kernel_is_diagnostics_enabled(state.get().env()) != diag {
        state.modify(|s| {
            s.update_env(|env| crate::env::environment::kernel_enable_diag(env, diag))
                .with_cache(crate::core::rt::imports::core_cache_default())
        });
    }
    let rec_decl = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
    let max_rec = crate::data::data::options::get_nat(
        &options,
        rec_decl.name(),
        rec_decl.def_value().to_u64().unwrap_or(512),
    );
    let cold = ctx
        .to_cold()
        .clone()
        .with_options(options)
        .with_max_rec_depth(max_rec);
    let ctx = lean_types::lean::core_m::ContextApi::with_option_flags(
        ctx.clone().with_to_cold(cold),
        flags,
    );
    core_run_with(x, ctx.into_obj(), st)
}

/// `withOptions f x` (`_lam_0`): inside a computation recording its dependencies `f` is
/// `reportViolation`; then `withOptionsUnrestricted f x`.
#[lean_obj::lean_export("Lean.Core.instMonadWithOptionsCoreM._lam_0", erased = [0], world, boxed)]
pub fn core_with_options_l(f: Obj, x: Obj, ctx: &Obj, st: &Obj) -> Obj {
    let f = if lean_types::lean::core_m::ContextApi::is_recording_deps(core_ctx(ctx)) {
        REPORT_VIOLATION.get().clone()
    } else {
        f
    };
    with_options_unrestricted_raw(&f, &x, ctx, st)
}

/// `logMessage msg` (`_lam_4`): `crate::core::rt::log`'s `logMessage` of `CoreM`, on the context and
/// state reference.
#[lean_obj::lean_export("Lean.Core.instMonadLogCoreM._lam_4", world, boxed)]
pub fn core_log_log_message_l(msg: Obj, ctx: &Obj, st: &Obj) -> Obj {
    crate::core::rt::log::core_log_message_at(
        core_ctx(ctx),
        &core_state(st),
        lean_types::lean::message::BaseMessage::from_obj(msg),
    );
    core_ok(Obj::boxed(0))
}

// ----- `instance : Monad CoreM`, `instance : Inhabited (CoreM α)` (src/Lean/CoreM.lean) -----

/// `Monad CoreM`'s `pure` (`_lam_0`, `i.pure` of `ReaderT Context (StateRefT State (EIO
/// Exception))`): `a`, the context and state untouched.
#[lean_obj::lean_export("Lean.Core.instMonadCoreM._lam_0", erased = [0], world, boxed)]
pub fn core_monad_pure_l(a: Obj, _ctx: &Obj, _st: &Obj) -> Obj {
    core_ok(a)
}

/// `Monad CoreM`'s `bind` (`_lam_1`, `i.bind`): `x` run under the context and state, then `f` of
/// its value; an exception passes through.
#[lean_obj::lean_export("Lean.Core.instMonadCoreM._lam_1", erased = [0, 1], world, boxed)]
pub fn core_monad_bind_l(x: Obj, f: Obj, ctx: &Obj, st: &Obj) -> Obj {
    let r = core_run_with(&x, ctx.clone(), st);
    match lean_obj::closure::decode_est_out(r) {
        Ok(a) => Closure::cast_ref(&f).apply4(a, ctx.clone(), st.clone(), Obj::boxed(0)),
        Err(e) => lean_obj::closure::est_out(Err(e)),
    }
}

lean_obj::import! {
    pap fn core_monad_pure_pap() -> Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
    pap fn core_monad_bind_pap() -> Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
    pap fn core_inhabited_default_pap() -> Closure =
        "l_Lean_Core_instInhabitedCoreM___redArg___lam__0___boxed" / 3;
}

/// `instance : Monad CoreM := let i : Monad CoreM := inferInstance; { pure := i.pure, bind :=
/// i.bind }`: `pure` and `bind` the inferred `ReaderT`/`StateRefT`/`EIO` instance's (the two
/// lambdas above), the other fields synthesized, as the structure instance does: `ReaderT`'s
/// `Functor` and `Applicative` over `StateRefT'.instMonad instMonadEIO`.
#[lean_obj::lean_export("Lean.Core.instMonadCoreM", module = "Lean.CoreM")]
pub fn core_inst_monad_core_m() -> Obj {
    G_MONAD_CORE_M.get().clone()
}

static G_MONAD_CORE_M: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    use lean_types::init::prelude::{Applicative, ApplicativeApi, Monad, MonadApi};
    let inner = slean_init::system::init::control::state_ref::inst_monad(
        slean_init::system::init::system::io::inst_monad_eio(),
    );
    let functor =
        slean_init::core_data::init::prelude::reader_t_inst_functor_of_monad(inner.clone());
    let app = slean_init::core_data::init::prelude::reader_t_inst_applicative_of_monad(inner);
    let applicative = Applicative::<Obj>::mk(
        functor,
        lean_obj::Lean::from_obj(core_monad_pure_pap().into_obj()),
        app.to_seq().clone(),
        app.to_seq_left().clone(),
        app.to_seq_right().clone(),
    );
    Monad::<Obj>::mk(
        applicative,
        lean_obj::Lean::from_obj(core_monad_bind_pap().into_obj()),
    )
    .into_obj()
});

/// `Inhabited (CoreM α)`'s `default` (`_lam_0`): `throw default`, the default exception.
#[lean_obj::lean_export("Lean.Core.instInhabitedCoreM._redArg._lam_0", world, boxed)]
pub fn core_inhabited_default_l(_ctx: &Obj, _st: &Obj) -> Obj {
    lean_obj::closure::est_out(Err(inst_inhabited_exception()))
}

/// `instance : Inhabited (CoreM α) where default := fun _ _ => throw default` (a closed term).
#[lean_obj::lean_export("Lean.Core.instInhabitedCoreM", erased = [0], red_arg(void), red_arg_boxed)]
pub fn core_inst_inhabited_core_m() -> lean_types::init::prelude::Inhabited<Obj> {
    static G: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| core_inhabited_default_pap().into_obj());
    // a single-field class is its field
    lean_types::init::prelude::Inhabited::<Obj>::from_obj(G.get().clone())
}

/// `instMonadWithOptionsCoreM.reportViolation opts`: the panic about a `withOptions` inside a
/// recording computation, then `opts` unchanged (`id`, the `Inhabited (Options → Options)`
/// default).
#[lean_obj::lean_export("Lean.Core.instMonadWithOptionsCoreM.reportViolation")]
pub fn core_report_violation(
    opts: lean_types::lean::data::options::Options,
) -> lean_types::lean::data::options::Options {
    const MSG: &str = "PANIC at Lean.Core.instMonadWithOptionsCoreM.reportViolation \
        Lean.CoreM:445:4: `withOptions` called inside a computation recording its dependencies; \
        a transformer may derive a recorded option's value from the ambient options, which the \
        dependency log does not capture. Use `Lean.withSetOption` for a value independent of the \
        ambient options";
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        crate::env::core_m_ops::id_fn().clone(),
    );
    let f = lean_types::externs::init::prelude::panic_core(&inh, LString::new(MSG));
    lean_types::lean::data::options::Options::from_obj(
        Closure::cast_ref(&f).apply1(opts.into_obj()),
    )
}

lean_obj::import! {
    pap fn add_message_context_partial_pap(erased: Obj, monad: Obj, menv: Obj, mopts: Obj) -> Closure =
        "l_Lean_addMessageContextPartial" / 5;
}

/// `instance : AddMessageContext CoreM where addMessageContext := addMessageContextPartial`: the
/// single method, `addMessageContextPartial` at `CoreM`'s `Monad`, `MonadEnv` and `MonadOptions`
/// (a closed term).
#[lean_obj::lean_export("Lean.Core.instAddMessageContextCoreM", module = "Lean.CoreM")]
pub fn core_inst_add_message_context_core_m() -> Obj {
    static G: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        add_message_context_partial_pap(
            Obj::boxed(0),
            core_inst_monad_core_m(),
            core_inst_monad_env_core_m(),
            core_inst_monad_options_core_m(),
        )
        .into_obj()
    });
    G.get().clone()
}

/// `private def invalidExtMsg := "invalid environment extension has been accessed"` (Lean.Environment;
/// a closed term).
#[lean_obj::lean_export(
    "_private.Lean.Environment.0.Lean.EnvExtension.invalidExtMsg",
    module = "Lean.Environment"
)]
pub fn invalid_ext_msg() -> Obj {
    static G: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        LString::new("invalid environment extension has been accessed").into_obj()
    });
    G.get().clone()
}
