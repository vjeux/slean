//! Port of `Lean.Server.CodeActions.Basic` (`src/Lean/Server/CodeActions/Basic.lean`): code
//! action providers. The request handlers (they evaluate providers through the monad-generic
//! `evalCodeActionProvider`), and the attribute registration stay compiled; the instances are built here.

use lean_calls::lean::server::code_actions::basic as ca_calls;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{ExceptView, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::code_actions::CodeAction;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;

/// `Lean.Server.CodeAction.getFileSource! ca`: the document of the code action's resolve data;
/// panics without one.
pub fn code_action_get_file_source_bang(ca: CodeAction) -> LString {
    let r: Result<LString, LString> = match ca.data_q().get() {
        None => Err(LString::new(&format!(
            "no data param on code action {}",
            ca.title().as_str()
        ))),
        Some(data) => match ca_calls::from_json(data.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.params().text_document().uri().clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        },
    };
    match r {
        Ok(uri) => uri,
        Err(e) => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.CodeActions.Basic"),
                &LString::new("Lean.Server.CodeAction.getFileSource!"),
                Nat::small(47),
                Nat::small(22),
                &e,
            );
            lean_calls::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

/// `Lean.Server.addBuiltinCodeActionProvider decl provider` (IO).
pub fn add_builtin_code_action_provider(decl: Name, provider: Obj) -> Result<Obj, IoError> {
    let r =
        LeanRef::<TreeMap<Name, Obj>>::new(ca_calls::BUILTIN_CODE_ACTION_PROVIDERS.get().clone())
            .expect("builtinCodeActionProviders is an IO.Ref");
    r.modify(|m| {
        use lean_containers::tree_map::TreeMapExt;
        m.insert(lean_containers::name::quick_cmp, decl, provider)
    });
    Ok(Obj::boxed(0))
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn inst_coe_code_action_lazy_code_action_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instCoeCodeActionLazyCodeAction___lam__0" / 1;
    pap fn code_action_get_file_source_bang_pap() -> lean_obj::closure::Closure = "l_Lean_Server_CodeAction_getFileSource_x21" / 1;
    pap fn inst_from_json_code_action_resolve_data_from_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instFromJsonCodeActionResolveData_fromJson" / 1;
    pap fn inst_to_json_code_action_resolve_data_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instToJsonCodeActionResolveData_toJson" / 1;
    pap fn inst_inhabited_code_action_provider_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Server_instInhabitedCodeActionProvider___lam__0___boxed" / 4;
}

/// `Lean.Server.instCoeCodeActionLazyCodeAction`: `⟨fun c => { eager := c }⟩`.
pub fn inst_coe_code_action_lazy_code_action()
-> lean_types::init::coe::Coe<lean_types::lean::server::code_actions::basic::LazyCodeAction> {
    lean_types::init::coe::Coe::from_obj(
        inst_coe_code_action_lazy_code_action_lam_0_pap().into_obj(),
    )
}

/// `Lean.Server.instFileSourceCodeAction`: `CodeAction.getFileSource!`.
pub fn inst_file_source_code_action() -> lean_types::lean::server::file_source::FileSource<
    lean_types::lean::data::lsp::code_actions::CodeAction,
> {
    lean_types::lean::server::file_source::FileSource::from_obj(
        code_action_get_file_source_bang_pap().into_obj(),
    )
}

/// `Lean.Server.instFromJsonCodeActionResolveData` (`deriving FromJson`).
pub fn inst_from_json_code_action_resolve_data()
-> lean_types::lean::data::json::from_to_json::basic::FromJson<
    lean_types::lean::server::code_actions::basic::CodeActionResolveData,
> {
    lean_types::lean::data::json::from_to_json::basic::FromJson::from_obj(
        inst_from_json_code_action_resolve_data_from_json_pap().into_obj(),
    )
}

/// `Lean.Server.instToJsonCodeActionResolveData` (`deriving ToJson`).
pub fn inst_to_json_code_action_resolve_data()
-> lean_types::lean::data::json::from_to_json::basic::ToJson<
    lean_types::lean::server::code_actions::basic::CodeActionResolveData,
> {
    lean_types::lean::data::json::from_to_json::basic::ToJson::from_obj(
        inst_to_json_code_action_resolve_data_to_json_pap().into_obj(),
    )
}

/// `Lean.Server.instInhabitedCodeActionProvider`: a provider returning no actions.
pub fn inst_inhabited_code_action_provider()
-> lean_types::init::prelude::Inhabited<lean_obj::closure::Closure> {
    lean_types::init::prelude::Inhabited::from_obj(
        inst_inhabited_code_action_provider_lam_0_pap().into_obj(),
    )
}
