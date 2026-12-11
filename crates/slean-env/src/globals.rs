//! The closed constants that the sources of `Lean.Attributes`, `Lean.CoreM`, `Lean.Environment`,
//! `Lean.EnvExtension`, `Lean.Exception`, `Lean.KeyedDeclsAttribute` and
//! `Lean.ScopedEnvExtension` write out (src/Lean/*.lean) — hand-written instances, opaque specs,
//! named constants and the `autoParam` syntax of `:= by …` defaults — as global ports, each built
//! once and shared (spec 002 FR16). Derived instances are lean-derive's (spec 002 FR17).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{
    Name, NameApi, PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SubstringRaw, SubstringRawApi,
    Syntax, SyntaxApi,
};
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
pub fn inst_monad_lift_import_m_attr_m() -> Obj {
    monad_lift_import_m_attr_m_pap().into_obj()
}

/// `instance : ToString AttributeKind where toString | .global => "global" | .local => "local" |
/// .scoped => "scoped"` (src/Lean/Attributes.lean).
pub fn inst_to_string_attribute_kind() -> Obj {
    to_string_attribute_kind_pap().into_obj()
}

/// That instance's `toString` (its `_lam_0`).
pub fn attribute_kind_to_string(k: u8) -> LString {
    LString::new(match k {
        0 => "global",
        1 => "local",
        _ => "scoped",
    })
}

/// `instance : MonadLift IO CoreM where monadLift := liftIOCore` (src/Lean/CoreM.lean).
pub fn core_inst_monad_lift_io_core_m() -> Obj {
    lift_io_core_pap().into_obj()
}

/// `instance : MonadWithOptions CoreM where withOptions f x := …` (src/Lean/CoreM.lean).
pub fn core_inst_monad_with_options_core_m() -> Obj {
    with_options_core_m_pap().into_obj()
}

/// `instance : MonadRuntimeException CoreM where tryCatchRuntimeEx := Core.tryCatchRuntimeEx`
/// (src/Lean/CoreM.lean).
pub fn inst_monad_runtime_exception_core_m() -> Obj {
    try_catch_runtime_ex_pap().into_obj()
}

// ----- Written-out values (src/Lean/Environment.lean, src/Lean/EnvExtension.lean) -----

/// `opaque EnvExtensionEntrySpec : NonemptyType.{0}`: a type, erased.
pub fn env_extension_entry_spec() -> Obj {
    Obj::boxed(0)
}

/// `opaque EnvExtensionStateSpec : (α : Type) × Inhabited α := ⟨Unit, ⟨()⟩⟩`: the type erased,
/// `Inhabited Unit` its default `()`.
pub fn env_extension_state_spec() -> Obj {
    G_ENV_EXTENSION_STATE_SPEC.get().clone()
}

static G_ENV_EXTENSION_STATE_SPEC: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish());

/// `instance : Inhabited EnvExtensionState := EnvExtensionStateSpec.snd`.
pub fn inst_inhabited_env_extension_state() -> Obj {
    G_ENV_EXTENSION_STATE_SPEC
        .get()
        .ctor()
        .expect("a Sigma")
        .field(1)
        .clone()
}

/// `instance : Inhabited ModuleIdx where default := (0 : Nat)`.
pub fn inst_inhabited_module_idx() -> Obj {
    Nat::small(0).into_obj()
}

/// `instance : LE OLeanLevel := leOfOrd`: `LE`'s one field is a `Prop`, erased.
pub fn inst_le_olean_level() -> Obj {
    Obj::boxed(0)
}

/// `instance : LT OLeanLevel := ltOfOrd`: `LT`'s one field is a `Prop`, erased.
pub fn inst_lt_olean_level() -> Obj {
    Obj::boxed(0)
}

/// `instance : Inhabited TagDeclarationExtension := inferInstanceAs (Inhabited
/// (SimplePersistentEnvExtension Name NameSet))` (src/Lean/EnvExtension.lean): the persistent
/// extensions' default.
pub fn tag_declaration_extension_inst_inhabited() -> Obj {
    G_TAG_DECLARATION_EXTENSION_DEFAULT.get().clone()
}

static G_TAG_DECLARATION_EXTENSION_DEFAULT: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| {
        // the instance ignores the state's `Inhabited`
        let state = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(0));
        crate::environment::inst_inhabited_persistent_env_extension(&state).into_obj()
    });

// ----- src/Lean/Exception.lean -----

/// `instance : Inhabited Exception := ⟨Exception.error default default⟩`.
pub fn inst_inhabited_exception() -> Obj {
    G_INHABITED_EXCEPTION.get().clone()
}

static G_INHABITED_EXCEPTION: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    Exception::error(
        Syntax::missing(),
        lean_calls::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
            .get()
            .clone(),
    )
    .into_obj()
});

/// `def unknownIdentifierMessageTag : Name := kindOfErrorName `lean.unknownIdentifier`.
pub fn unknown_identifier_message_tag() -> Obj {
    G_UNKNOWN_IDENTIFIER_MESSAGE_TAG.get().clone()
}

static G_UNKNOWN_IDENTIFIER_MESSAGE_TAG: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    lean_calls::lean::message::kind_of_error_name(name(&["lean", "unknownIdentifier"])).into_obj()
});

// ----- The `autoParam` syntax of the sources' `:= by …` defaults -----

/// The name with components `cs`.
fn name(cs: &[&str]) -> Name {
    cs.iter()
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)))
}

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

/// `AttributeImplCore.ref`'s `:= by exact decl_name%` (src/Lean/Attributes.lean).
pub fn attribute_impl_core_ref_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerTagAttribute`'s `ref`.
pub fn register_tag_attribute_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerEnumAttributes`'s `ref`.
pub fn register_enum_attributes_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `Core.Context.optionFlags_eq`'s `:= by rfl` (src/Lean/CoreM.lean).
pub fn core_context_option_flags_eq_auto_param() -> Obj {
    G_BY_RFL.get().clone()
}
/// `Core.mkSnapshot?`'s `desc := by exact decl_name%.toString`.
pub fn core_mk_snapshot_q_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME_TO_STRING.get().clone()
}
/// `Core.wrapAsyncAsSnapshot`'s `desc := by exact decl_name%.toString`.
pub fn core_wrap_async_as_snapshot_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME_TO_STRING.get().clone()
}
/// `SimplePersistentEnvExtensionDescr.name`'s `:= by exact decl_name%` (src/Lean/EnvExtension.lean).
pub fn simple_persistent_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `mkTagDeclarationExtension`'s `name`.
pub fn mk_tag_declaration_extension_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `mkMapDeclarationExtension`'s `name`.
pub fn mk_map_declaration_extension_auto_3() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `PersistentEnvExtensionDescrCore.name`'s `:= by exact decl_name%` (src/Lean/Environment.lean).
pub fn persistent_env_extension_descr_core_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `registerEnvExtension`'s `name`.
pub fn register_env_extension_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `KeyedDeclsAttribute.init`'s `attrDeclName` (src/Lean/KeyedDeclsAttribute.lean).
pub fn keyed_decls_attribute_init_auto_1() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `ScopedEnvExtension.Descr.name`'s `:= by exact decl_name%` (src/Lean/ScopedEnvExtension.lean).
pub fn scoped_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
/// `SimpleScopedEnvExtension.Descr.name`'s `:= by exact decl_name%`.
pub fn simple_scoped_env_extension_descr_name_auto_param() -> Obj {
    G_BY_EXACT_DECL_NAME.get().clone()
}
