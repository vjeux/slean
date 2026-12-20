//! Startup code of `Lean.Server.CodeActions.Basic` (Lean v4.37.0's
//! `src/Lean/Server/CodeActions/Basic.lean`, Copyright Lean FRO, Apache 2.0):
//! `codeActionProviderExt`, the `builtin_code_action_provider` and `code_action_provider`
//! attributes and the `textDocument/codeAction` and `codeAction/resolve` request handlers, as
//! their `initFn`s and lambdas.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt as _;
use slean_rt::containers::name::quick_cmp;

type CoreResult<T> = Result<T, Exception>;
type NameSet = TreeSet<Name>;

fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

fn name(parts: &[&str]) -> Name {
    shared(crate::core::rt::names::name(parts))
}

lean_obj::import! {
    pap fn name_set_insert_pap() -> Closure = "l_Lean_NameSet_insert" / 2;
    pap fn provider_ext_add_imported_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Basic_0__Lean_Server_initFn___lam__0_00___x40_Lean_Server_CodeActions_Basic_454587247____hygCtx___hyg_2____boxed" / 1;
    pap fn provider_ext_to_array_pap() -> Closure =
        "l___private_Lean_Server_CodeActions_Basic_0__Lean_Server_initFn___lam__1_00___x40_Lean_Server_CodeActions_Basic_454587247____hygCtx___hyg_2_" / 1;
    pap fn provider_attr_erase_pap(attr: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Basic_0__Lean_Server_initFn___lam__1_00___x40_Lean_Server_CodeActions_Basic_1656927832____hygCtx___hyg_2____boxed" / 5;
    pap fn provider_attr_add_pap(builtin: Obj, async_decl: Obj, lean: Obj, server: Obj, attr: Obj) -> Closure =
        "l___private_Lean_Server_CodeActions_Basic_0__Lean_Server_initFn___lam__3_00___x40_Lean_Server_CodeActions_Basic_1656927832____hygCtx___hyg_2____boxed" / 11;
    pap fn handle_code_action_pap() -> Closure = "l_Lean_Server_handleCodeAction___boxed" / 3;
    pap fn handle_code_action_resolve_pap() -> Closure =
        "l_Lean_Server_handleCodeActionResolve___boxed" / 3;
}

// ----- `codeActionProviderExt` -----

/// `builtin_initialize codeActionProviderExt : SimplePersistentEnvExtension Name NameSet ←
/// registerSimplePersistentEnvExtension { addImportedFn := fun nss => nss.foldl (fun acc ns =>
/// ns.foldl NameSet.insert acc) ∅, addEntryFn := fun s n => s.insert n, toArrayFn := fun es =>
/// es.toArray.qsort Name.quickLt }`: its `initFn` (`name := decl_name%`; no
/// `exportEntriesFnEx?` or `replay?`, `asyncMode := .mainOnly`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._@.Lean.Server.CodeActions.Basic.454587247._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_action_provider_ext() -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        name(&["Lean", "Server", "codeActionProviderExt"]),
        name_set_insert_pap().into_obj(),
        provider_ext_add_imported_pap().into_obj(),
        provider_ext_to_array_pap().into_obj(),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inh = lean_types::init::prelude::Inhabited::<Obj>::from_obj(NameSet::empty().into_obj());
    crate::env::env_extension::register_simple_persistent_env_extension(&inh, shared(descr))
        .map(Value::into_obj)
}

/// `addImportedFn` (`_lam_0`): every module's names in one set.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._lam_0._@.Lean.Server.CodeActions.Basic.454587247._hygCtx._hyg.2",
    boxed
)]
pub fn provider_ext_add_imported_l(nss: &Obj) -> Obj {
    let s = LArray::<LArray<Name>>::cast_ref(nss)
        .iter()
        .fold(NameSet::empty(), |acc, ns| {
            ns.iter()
                .fold(acc, |acc, n| acc.insert(quick_cmp, n.clone()))
        });
    s.into_obj()
}

/// `toArrayFn := fun es => es.toArray.qsort Name.quickLt` (`_lam_1`; any sort gives Lean's order,
/// equal names being identical).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._lam_1._@.Lean.Server.CodeActions.Basic.454587247._hygCtx._hyg.2"
)]
pub fn provider_ext_to_array_l(es: Obj) -> Obj {
    let mut v: Vec<Name> = lean_types::List::<Name>::from_obj(es)
        .iter()
        .cloned()
        .collect();
    v.sort_by(quick_cmp);
    LArray::from_vec(v).into_obj()
}

// ----- `builtin_code_action_provider` and `code_action_provider` -----

/// `builtin_initialize let mkAttr (builtin : Bool) (name : Name) := registerBuiltinAttribute {…};
/// mkAttr true `builtin_code_action_provider; mkAttr false `code_action_provider`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._@.Lean.Server.CodeActions.Basic.1656927832._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_action_provider_attrs() -> Result<(), IoError> {
    mk_provider_attr(true, name(&["builtin_code_action_provider"]))?;
    mk_provider_attr(false, name(&["code_action_provider"]))
}

/// `mkAttr builtin name` (`_lam_3`): `ref := decl_name%`, `applicationTime := .afterCompilation`.
fn mk_provider_attr(builtin: bool, attr: Name) -> Result<(), IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let descr = format!(
        "{}Use to decorate methods for suggesting code actions. This is a low-level interface for making code actions.",
        if builtin { "(builtin) " } else { "" }
    );
    let r#ref = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Server", "CodeActions", "Basic"],
        &["Lean", "Server", "initFn"],
        1656927832,
        2,
    );
    let core = AttributeImplCore::mk(
        shared(r#ref),
        attr.clone(),
        LString::new(&descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let add = provider_attr_add_pap(
        Obj::boxed(builtin as usize),
        Name::anonymous().into_obj(),
        shared(LString::new("Lean")).into_obj(),
        shared(LString::new("Server")).into_obj(),
        attr.clone().into_obj(),
    );
    let erase = provider_attr_erase_pap(attr.into_obj());
    let r#impl = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(shared(r#impl)).map(drop)
}

/// The attributes' default `erase` (`_lam_0`, given the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._lam_1._@.Lean.Server.CodeActions.Basic.1656927832._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn provider_attr_erase_l(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> CoreResult<Obj> {
    crate::env::attributes::throw_cannot_be_erased(m, &Name::from_obj(attr))
}

/// `mkAttr`'s `add decl stx kind` (`_lam_2`, given `builtin`, `.anonymous`, the `Lean.Server`
/// namespace's parts and the attribute's name): a non-builtin attribute's declaration must be
/// `meta` (checked under the attribute name `` `name ``, as the source writes it); no arguments, a
/// global attribute on a `CodeActionProvider`; the builtin attribute declares the registration
/// (`addBuiltinCodeActionProvider decl provider`), the other adds the name to
/// `codeActionProviderExt`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._lam_3._@.Lean.Server.CodeActions.Basic.1656927832._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn provider_attr_add_l(
    m: &mut CoreM<'_>,
    builtin: u8,
    _async_decl: Obj,
    lean: Obj,
    server: Obj,
    attr: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> CoreResult<Obj> {
    let builtin = builtin != 0;
    let attr = Name::from_obj(attr);
    let decl = Name::from_obj(decl);
    if !builtin {
        crate::env::attributes::ensure_attr_decl_is_meta(
            m,
            name(&["name"]),
            decl.clone(),
            AttributeKind::from_repr(kind),
        )?;
    }
    crate::env::attributes::ensure_no_args(m, Syntax::from_obj(stx))?;
    if AttributeKind::from_repr(kind) != AttributeKind::Global {
        return crate::env::attributes::throw_attr_must_be_global(m, &attr, kind);
    }
    let ns = |last: &str| {
        Name::str(
            Name::str(
                Name::str(Name::anonymous(), LString::cast_ref(&lean).clone()),
                LString::cast_ref(&server).clone(),
            ),
            LString::new(last),
        )
    };
    let info = crate::core::rt::monad_env::get_const_info(m, decl.clone())?;
    let decl_type = crate::data::vocab::declaration::ci_type(&info);
    let provider = ns("CodeActionProvider");
    if !crate::data::vocab::expr::is_const_of(&decl_type, &provider) {
        let expected = crate::data::vocab::expr::mk_const(provider, lean_types::List::nil());
        let msg = crate::m!(
            "Cannot add attribute `[",
            crate::data::vocab::message::message_of_name(attr.clone()),
            "]`: Declaration `",
            crate::data::vocab::message_format::of_const_name_port(decl.clone(), false),
            "` has type",
            crate::data::vocab::message_format::indent_expr_port(decl_type),
            "\nbut `[",
            crate::data::vocab::message::message_of_name(attr),
            "]` can only be added to declarations of type",
            crate::data::vocab::message_format::indent_expr_port(expected)
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    }
    if builtin {
        use crate::data::vocab::expr::{mk_app2, mk_const};
        let h = mk_const(decl.clone(), lean_types::List::nil());
        let val = mk_app2(
            mk_const(ns("addBuiltinCodeActionProvider"), lean_types::List::nil()),
            crate::data::vocab::to_expr::name_to_expr_aux(decl.clone()),
            h,
        );
        crate::compiler_ir::compiler::init_attr::declare_builtin(m, decl, val)?;
    } else {
        use lean_types::lean::core_m::StateApi as _;
        use lean_types::lean::environment::{
            EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
            crate::lean_globals::lean::server::code_actions::basic::CODE_ACTION_PROVIDER_EXT
                .get()
                .clone()
                .into_obj(),
        );
        let mode = ext.to_env_extension().async_mode().clone();
        let env = m.with_state(|s| s.env().clone());
        let env = crate::env::environment::add_entry(
            ext,
            env,
            decl.into_obj(),
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        );
        crate::core::rt::core_m::CoreOps::modify_env(m, |_| env);
    }
    Ok(Obj::boxed(0))
}

// ----- The request handlers -----

/// `builtin_initialize registerLspRequestHandler "textDocument/codeAction" CodeActionParams (Array
/// CodeAction) handleCodeAction`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._@.Lean.Server.CodeActions.Basic.275661449._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_action_handler() -> Result<(), IoError> {
    crate::server::server::requests::register_lsp_request_handler(
        LString::new("textDocument/codeAction"),
        Value::from_obj(
            crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION_PARAMS
                .get()
                .clone()
                .into_obj(),
        ),
        Value::from_obj(
            crate::server::server::file_source::inst_file_source_code_action_params().into_obj(),
        ),
        Value::from_obj(
            crate::data::data::json_from_to::inst_to_json_array(Value::from_obj(
                crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION
                    .get()
                    .clone()
                    .into_obj(),
            ))
            .into_obj(),
        ),
        handle_code_action_pap().into_obj(),
        lean_types::Option::from_option(None),
    )
    .map(drop)
}

/// `builtin_initialize registerLspRequestHandler "codeAction/resolve" CodeAction CodeAction
/// handleCodeActionResolve`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Basic.0.Lean.Server.initFn._@.Lean.Server.CodeActions.Basic.1161087171._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_code_action_resolve_handler() -> Result<(), IoError> {
    crate::server::server::requests::register_lsp_request_handler(
        LString::new("codeAction/resolve"),
        Value::from_obj(
            crate::lean_globals::lean::data::lsp::code_actions::INST_FROM_JSON_CODE_ACTION
                .get()
                .clone()
                .into_obj(),
        ),
        Value::from_obj(super::basic::inst_file_source_code_action().into_obj()),
        Value::from_obj(
            crate::lean_globals::lean::data::lsp::code_actions::INST_TO_JSON_CODE_ACTION
                .get()
                .clone()
                .into_obj(),
        ),
        handle_code_action_resolve_pap().into_obj(),
        lean_types::Option::from_option(None),
    )
    .map(drop)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic_startup/derived.rs"]
pub mod derived;
