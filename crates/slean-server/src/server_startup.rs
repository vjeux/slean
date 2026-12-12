//! Startup code of the server and widget modules (spec 002 FR24): `builtin_initialize`/`initialize`
//! blocks the oracle's all-Rust finish line lists as init steps. Ported by compiler-ir (the
//! coordinator's reassignment of runtime's remaining init steps, Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Server/Rpc/Deriving.lean`'s `initialize registerDerivingHandler ``RpcEncodable
/// deriveInstance; registerTraceClass `Elab.Deriving.RpcEncodable`: its `initFn` (the handler the
/// pap of the ported `deriveInstance`'s boxed entry, `ref` the initFn's own name), FR25/FR26.
pub fn init_fn_rpc_encodable_deriving() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |p: &[&str]| lean_obj::Shared::new(slean_core::rt::names::name(p)).into_inner();
    lean_calls::lean::elab::deriving::basic::register_deriving_handler(
        s(&["Lean", "Server", "RpcEncodable"]),
        lean_obj::Shared::new(rpc_encodable_derive_instance().into_obj()).into_inner(),
    )?;
    slean_core::rt::trace::register_trace_classes(
        &[("Elab.Deriving.RpcEncodable", false)],
        slean_core::rt::names::hygienic_private_name(
            &["Lean", "Server", "Rpc", "Deriving"],
            &["Lean", "Server", "RpcEncodable", "initFn"],
            198155338,
            2,
        ),
    )
}

lean_obj::import! {
    pap fn rpc_encodable_derive_instance() -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_Deriving_0__Lean_Server_RpcEncodable_deriveInstance___boxed" / 4;
}

type Hash = lean_types::Boxed<u64>;

fn cmp_hash(a: &Hash, b: &Hash) -> std::cmp::Ordering {
    use lean_types::BoxedApi as _;
    a.get().cmp(&b.get())
}

/// `src/Lean/Widget/UserWidget.lean`'s `private builtin_initialize moduleRegistry : ModuleRegistry ←
/// registerSimplePersistentEnvExtension { addImportedFn := fun xss => xss.foldl (Array.foldl (fun s
/// n => s.insert n.1 n.2)) ∅, addEntryFn := fun s n => s.insert n.1 n.2, toArrayFn := fun es =>
/// es.toArray }`: its `initFn`, the callbacks the paps of the exported lambdas (FR26).
pub fn init_fn_module_registry() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::env_extension::{
        SimplePersistentEnvExtensionDescr, SimplePersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let descr = SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(slean_data::data::options::private_name(
            "Lean.Widget.UserWidget",
            "Lean.Widget.moduleRegistry",
        ))
        .into_inner(),
        shared(module_registry_add_entry().into_obj()),
        shared(module_registry_add_imported(lean_obj::Nat::from_u64(0).into_obj()).into_obj()),
        shared(module_registry_to_array().into_obj()),
        lean_types::Option::none(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    lean_calls::lean::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `moduleRegistry`'s `addEntryFn := fun s n => s.insert n.1 n.2` (`initFn._lam_0`).
pub fn module_registry_lam_0(s: Obj, n: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::ProdApi as _;
    let n = lean_types::Prod::<Hash, Obj>::from_obj(n);
    lean_types::lean_std::data::tree_map::basic::TreeMap::<Hash, Obj>::from_obj(s)
        .insert(cmp_hash, n.fst().clone(), n.snd().clone())
        .into_obj()
}

/// `moduleRegistry`'s `toArrayFn := fun es => es.toArray` (`initFn._lam_1`).
pub fn module_registry_lam_1(es: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `moduleRegistry`'s `addImportedFn` (`initFn._lam_2`, the fold's start index the closed term's
/// fixed `0`): every imported entry inserted into `∅`.
pub fn module_registry_lam_2(start: &Obj, xss: &Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    let start = lean_obj::Nat::cast_ref(start).to_u64().unwrap_or(u64::MAX) as usize;
    let mut s =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Hash, Obj>::from_obj(Obj::boxed(1));
    for xs in lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(xss)
        .iter()
        .skip(start)
    {
        for n in xs.iter() {
            let n = lean_types::Prod::<Hash, Obj>::cast_ref(n);
            s = s.insert(cmp_hash, n.fst().clone(), n.snd().clone());
        }
    }
    s.into_obj()
}

/// `src/Lean/Widget/UserWidget.lean`'s `private builtin_initialize panelWidgetsExt :
/// PanelWidgetsExt ← registerSimpleScopedEnvExtension { addEntry := fun s (h, n) => s.insert h
/// (.global n :: s.getD h []), initial := .empty }`: its `initFn`.
pub fn init_fn_panel_widgets_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let descr = SimpleScopedEnvExtensionDescr::<Obj, Obj>::mk(
        slean_data::data::options::private_name(
            "Lean.Widget.UserWidget",
            "Lean.Widget.panelWidgetsExt",
        ),
        panel_widgets_add_entry().into_obj(),
        Obj::boxed(1),
        panel_widgets_finalize_import().into_obj(),
        panel_widgets_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    lean_calls::lean::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `panelWidgetsExt`'s `addEntry := fun s (h, n) => s.insert h (.global n :: s.getD h [])`
/// (`initFn._lam_0`).
pub fn panel_widgets_ext_lam_0(s: Obj, e: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::widget::user_widget::{
        PanelWidgetsExtEntry, PanelWidgetsExtEntryApi as _,
    };
    let e = lean_types::Prod::<Hash, lean_types::init::prelude::Name>::from_obj(e);
    let s = lean_types::lean_std::data::tree_map::basic::TreeMap::<
        Hash,
        lean_types::List<PanelWidgetsExtEntry>,
    >::from_obj(s);
    let old = s
        .get(cmp_hash, e.fst())
        .cloned()
        .unwrap_or_else(lean_types::List::nil);
    let l = lean_types::List::cons(PanelWidgetsExtEntry::global(e.snd().clone()), old);
    s.insert(cmp_hash, e.fst().clone(), l).into_obj()
}

/// `panelWidgetsExt`'s `exportEntry?`, the default (`initFn._lam_1`): the entry at every `.olean`
/// level.
pub fn panel_widgets_ext_lam_1(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `panelWidgetsExt`'s `finalizeImport := id` (`initFn._lam_2`).
pub fn panel_widgets_ext_lam_2(s: &Obj) -> Obj {
    s.clone()
}

lean_obj::import! {
    pap fn module_registry_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 2;
    pap fn module_registry_to_array() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 1;
    pap fn module_registry_add_imported(start: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_" / 2;
    pap fn panel_widgets_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 1;
}

// ----- `builtin_initialize registerBuiltinRpcProcedure method paramType respType handler` -----
//
// The compiled initFns call `registerBuiltinRpcProcedure` specialized at their `RpcEncodable`
// instances; the ports call the generic port with those instances, as the elaborator resolved
// them (later-declared instances first: `Option`/`Array`/`TaggedText` over the `FromJson`/`ToJson`
// one), every value multi-threaded (FR25).

mod rpc_insts {
    lean_obj::global! {
        pub static FROM_JSON_GET_WIDGET_SOURCE_PARAMS: lean_obj::Obj = "l_Lean_Widget_instFromJsonGetWidgetSourceParams";
        pub static TO_JSON_GET_WIDGET_SOURCE_PARAMS: lean_obj::Obj = "l_Lean_Widget_instToJsonGetWidgetSourceParams";
        pub static FROM_JSON_WIDGET_SOURCE: lean_obj::Obj = "l_Lean_Widget_instFromJsonWidgetSource";
        pub static TO_JSON_WIDGET_SOURCE: lean_obj::Obj = "l_Lean_Widget_instToJsonWidgetSource";
        pub static FROM_JSON_POSITION: lean_obj::Obj = "l_Lean_Lsp_instFromJsonPosition";
        pub static TO_JSON_POSITION: lean_obj::Obj = "l_Lean_Lsp_instToJsonPosition";
        pub static FROM_JSON_PLAIN_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonPlainGoalParams";
        pub static TO_JSON_PLAIN_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instToJsonPlainGoalParams";
        pub static FROM_JSON_PLAIN_TERM_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonPlainTermGoalParams";
        pub static TO_JSON_PLAIN_TERM_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instToJsonPlainTermGoalParams";
        pub static RPC_GET_WIDGETS_RESPONSE: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableGetWidgetsResponse";
        pub static RPC_INFO_POPUP: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableInfoPopup";
        pub static RPC_MSG_EMBED: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableMsgEmbed";
        pub static RPC_HIGHLIGHT_MATCHES_PARAMS: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableHighlightMatchesParams";
        pub static RPC_HIGHLIGHTED_MSG_EMBED: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableHighlightedMsgEmbed";
        pub static RPC_INTERACTIVE_TERM_GOAL: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableInteractiveTermGoal";
        pub static RPC_INTERACTIVE_GOALS: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableInteractiveGoals";
        pub static TYPE_NAME_INFO_WITH_CTX: lean_obj::Obj = "l_Lean_Widget_instTypeNameInfoWithCtx";
        pub static TYPE_NAME_LAZY_TRACE_CHILDREN: lean_obj::Obj = "l_Lean_Widget_instTypeNameLazyTraceChildren";
        pub static RPC_MSG_TO_INTERACTIVE: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableMsgToInteractive";
    }
}

type Rpc = lean_types::lean::server::rpc::basic::RpcEncodable<Obj>;

/// `instRpcEncodableOfFromJsonOfToJson` at the type's `FromJson` and `ToJson` instances.
fn rpc_json(
    from: &'static lean_obj::ffi::Global<Obj>,
    to: &'static lean_obj::ffi::Global<Obj>,
) -> Rpc {
    crate::server::rpc::basic::inst_rpc_encodable_of_from_json_of_to_json(
        lean_obj::Value::from_obj(from.get().clone()),
        lean_obj::Value::from_obj(to.get().clone()),
    )
}

/// A derived `RpcEncodable` instance's global.
fn rpc_inst(g: &'static lean_obj::ffi::Global<Obj>) -> Rpc {
    lean_obj::Value::from_obj(g.get().clone())
}

/// `instRpcEncodableWithRpcRefOfTypeName` at the type's `TypeName` instance.
fn rpc_ref(type_name: &'static lean_obj::ffi::Global<Obj>) -> Rpc {
    lean_obj::Value::from_obj(
        crate::server::rpc::basic::inst_rpc_encodable_with_rpc_ref_of_type_name(
            lean_obj::Value::from_obj(type_name.get().clone()),
        )
        .into_obj(),
    )
}

/// `registerBuiltinRpcProcedure method _ _ handler` with the given instances.
fn register_rpc(
    method: &[&str],
    param: Rpc,
    resp: Rpc,
    handler: lean_obj::closure::Closure,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    crate::server::rpc::request_handling::register_builtin_rpc_procedure(
        lean_obj::Shared::new(slean_core::rt::names::name(method)).into_inner(),
        lean_obj::Value::from_obj(sh(param.into_obj())),
        lean_obj::Value::from_obj(sh(resp.into_obj())),
        sh(handler.into_obj()),
    )
}

/// `src/Lean/Widget/UserWidget.lean`'s `builtin_initialize Server.registerBuiltinRpcProcedure
/// ``getWidgetSource _ _ getWidgetSource`: its `initFn`.
pub fn init_fn_rpc_get_widget_source() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getWidgetSource"],
        rpc_json(
            &FROM_JSON_GET_WIDGET_SOURCE_PARAMS,
            &TO_JSON_GET_WIDGET_SOURCE_PARAMS,
        ),
        rpc_json(&FROM_JSON_WIDGET_SOURCE, &TO_JSON_WIDGET_SOURCE),
        rpc_handlers::get_widget_source(),
    )
}

/// `src/Lean/Widget/UserWidget.lean`'s `builtin_initialize Server.registerBuiltinRpcProcedure
/// ``getWidgets _ _ getWidgets`: its `initFn`.
pub fn init_fn_rpc_get_widgets() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getWidgets"],
        rpc_json(&FROM_JSON_POSITION, &TO_JSON_POSITION),
        rpc_inst(&RPC_GET_WIDGETS_RESPONSE),
        rpc_handlers::get_widgets(),
    )
}

/// `src/Lean/Server/FileWorker/WidgetRequests.lean`'s `builtin_initialize
/// registerBuiltinRpcProcedure `Lean.Widget.InteractiveDiagnostics.infoToInteractive (WithRpcRef
/// InfoWithCtx) InfoPopup makePopup`: its `initFn`.
pub fn init_fn_rpc_info_to_interactive() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &[
            "Lean",
            "Widget",
            "InteractiveDiagnostics",
            "infoToInteractive",
        ],
        rpc_ref(&TYPE_NAME_INFO_WITH_CTX),
        rpc_inst(&RPC_INFO_POPUP),
        rpc_handlers::make_popup(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// ``lazyTraceChildrenToInteractive _ _ lazyTraceChildrenToInteractive`: its `initFn` (the result
/// an `Array InteractiveMessage`, `InteractiveMessage := TaggedText MsgEmbed`).
pub fn init_fn_rpc_lazy_trace_children_to_interactive() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "lazyTraceChildrenToInteractive"],
        rpc_ref(&TYPE_NAME_LAZY_TRACE_CHILDREN),
        crate::server::rpc::basic::inst_rpc_encodable_array(
            crate::widget::tagged_text::inst_rpc_encodable(rpc_inst(&RPC_MSG_EMBED)),
        ),
        rpc_handlers::lazy_trace_children_to_interactive(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure ``highlightMatches _ _
/// highlightMatches`: its `initFn` (`HighlightedInteractiveMessage := TaggedText
/// HighlightedMsgEmbed`).
pub fn init_fn_rpc_highlight_matches() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "highlightMatches"],
        rpc_inst(&RPC_HIGHLIGHT_MATCHES_PARAMS),
        crate::widget::tagged_text::inst_rpc_encodable(rpc_inst(&RPC_HIGHLIGHTED_MSG_EMBED)),
        rpc_handlers::highlight_matches(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.getInteractiveTermGoal Lsp.PlainTermGoalParams (Option InteractiveTermGoal)
/// FileWorker.getInteractiveTermGoal`: its `initFn`.
pub fn init_fn_rpc_get_interactive_term_goal() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getInteractiveTermGoal"],
        rpc_json(
            &FROM_JSON_PLAIN_TERM_GOAL_PARAMS,
            &TO_JSON_PLAIN_TERM_GOAL_PARAMS,
        ),
        crate::server::rpc::basic::inst_rpc_encodable_option(rpc_inst(&RPC_INTERACTIVE_TERM_GOAL)),
        rpc_handlers::get_interactive_term_goal(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.getInteractiveGoals Lsp.PlainGoalParams (Option InteractiveGoals)
/// FileWorker.getInteractiveGoals`: its `initFn`.
pub fn init_fn_rpc_get_interactive_goals() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getInteractiveGoals"],
        rpc_json(&FROM_JSON_PLAIN_GOAL_PARAMS, &TO_JSON_PLAIN_GOAL_PARAMS),
        crate::server::rpc::basic::inst_rpc_encodable_option(rpc_inst(&RPC_INTERACTIVE_GOALS)),
        rpc_handlers::get_interactive_goals(),
    )
}

mod rpc_handlers {
    lean_obj::import! {
        pub pap fn get_widget_source() -> lean_obj::closure::Closure = "l_Lean_Widget_getWidgetSource___boxed" / 3;
        pub pap fn get_widgets() -> lean_obj::closure::Closure = "l_Lean_Widget_getWidgets___boxed" / 3;
        pub pap fn make_popup() -> lean_obj::closure::Closure = "l_Lean_Widget_makePopup___boxed" / 3;
        pub pap fn lazy_trace_children_to_interactive() -> lean_obj::closure::Closure = "l_Lean_Widget_lazyTraceChildrenToInteractive___boxed" / 3;
        pub pap fn highlight_matches() -> lean_obj::closure::Closure = "l_Lean_Widget_highlightMatches___boxed" / 3;
        pub pap fn get_interactive_term_goal() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_getInteractiveTermGoal___boxed" / 3;
        pub pap fn get_interactive_goals() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_getInteractiveGoals___boxed" / 3;
    }
}

// src/Lean/Server/FileWorker.lean
slean_data::builtin_options! {
    namespace "Lean.Server.FileWorker";
    init_fn_server_report_delay_ms = "server.reportDelayMs": Nat = 200,
        "(server) time in milliseconds to wait before reporting progress and diagnostics on document edit in order to reduce flickering\n\nThis option can only be set on the command line, not in the lakefile or via `set_option`.";
}

/// `mkMapDeclarationExtension`'s default `exportEntriesFn env s`: the entries of declarations the
/// environment has (`skipRealize := false`), the exported and server levels only those it has
/// when exporting (one array for both).
fn map_declaration_export(env: Obj, s: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::Name;
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let exporting = lean_calls::lean::environment::set_exporting(env.clone(), true);
    let pairs: Vec<(Obj, Obj)> =
        lean_containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|(n, _)| {
            lean_calls::lean::environment::contains(env.clone(), Name::cast_ref(n).clone(), false)
        })
        .map(|(n, v)| Prod::<Obj, Obj>::new(n, v).into_obj())
        .collect();
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            lean_calls::lean::environment::contains(exporting.clone(), Name::from_obj(n), false)
        })
        .cloned()
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    let all = lean_obj::LArray::from_iter(all);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(exported.clone(), exported, all).into_obj()
}

/// `src/Lean/Server/Rpc/RequestHandling.lean`'s `builtin_initialize userRpcProcedures :
/// MapDeclarationExtension Name ← mkMapDeclarationExtension`: its `initFn` (`asyncMode := .async
/// .mainEnv`, `logWrites := false`, `exportEntriesFn` the default, its `_lam_0`).
pub fn init_fn_user_rpc_procedures() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    lean_calls::lean::env_extension::mk_map_declaration_extension::<Obj>(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Server",
            "userRpcProcedures",
        ]))
        .into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        false,
        lean_obj::Shared::new(user_rpc_procedures_export().into_obj()).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `userRpcProcedures`'s `exportEntriesFn`, the default (`initFn._lam_0`).
pub fn user_rpc_procedures_lam_0(env: Obj, s: &Obj) -> Obj {
    map_declaration_export(env, s)
}

/// `RequestHandling.lean`'s `builtin_initialize registerLspRequestHandler "$/lean/rpc/call"
/// Lsp.RpcCallParams Json handleRpcCall`: its `initFn`, through the ported
/// `registerLspRequestHandler` at the `FromJson`/`FileSource` instances of `RpcCallParams` and
/// `ToJson Json`.
pub fn init_fn_rpc_call_handler() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    crate::server::requests::register_lsp_request_handler(
        lean_obj::Shared::new(lean_obj::LString::new("$/lean/rpc/call")).into_inner(),
        lean_obj::Value::from_obj(sh(lsp_insts::FROM_JSON_RPC_CALL_PARAMS.get().clone())),
        lean_obj::Value::from_obj(sh(lsp_insts::FILE_SOURCE_RPC_CALL_PARAMS.get().clone())),
        lean_obj::Value::from_obj(sh(lsp_insts::TO_JSON_JSON.get().clone())),
        sh(handle_rpc_call().into_obj()),
        lean_types::Option::none(),
    )
}

mod lsp_insts {
    lean_obj::global! {
        pub static FROM_JSON_RPC_CALL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonRpcCallParams";
        pub static FILE_SOURCE_RPC_CALL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceRpcCallParams";
        pub static TO_JSON_JSON: lean_obj::Obj = "l_Lean_instToJsonJson";
    }
}

/// `RequestHandling.lean`'s `builtin_initialize registerBuiltinAttribute { name :=
/// `server_rpc_method, descr := "…", applicationTime := .afterCompilation, add := fun decl _
/// attrKind => do ensureAttrDeclIsMeta `server_rpc_method decl attrKind; registerRpcProcedure
/// decl }`: its `initFn` (`ref` its own name, `erase` the default).
pub fn init_fn_server_rpc_method_attr() -> Result<Obj, IoError> {
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Server", "Rpc", "RequestHandling"],
        &["Lean", "Server", "initFn"],
        1988373275,
        2,
    );
    let attr = s(slean_core::rt::names::name(&["server_rpc_method"]));
    slean_meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "Marks a function as a Lean server RPC method.\n    Shorthand for `registerRpcProcedure`.\n    The function must have type `α → RequestM (RequestTask β)` with\n    `[RpcEncodable α]` and `[RpcEncodable β]`.",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        server_rpc_method_add(attr.clone().into_obj()),
        server_rpc_method_erase(attr.into_obj()),
    )
}

/// `server_rpc_method`'s `add` (`initFn._lam_0`, over the attribute's name).
pub fn server_rpc_method_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    decl: Obj,
    _stx: &Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    lean_calls::lean::attributes::ensure_attr_decl_is_meta(
        m,
        lean_types::init::prelude::Name::from_obj(attr),
        decl.clone(),
        kind,
    )?;
    crate::server::rpc::request_handling::register_rpc_procedure(m, decl)
}

/// `server_rpc_method`'s default `erase` (`initFn._lam_1`): the attribute cannot be erased.
pub fn server_rpc_method_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    slean_meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn user_rpc_procedures_export() -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__0_00___x40_Lean_Server_Rpc_RequestHandling_2946836025____hygCtx___hyg_2____boxed" / 2;
    pap fn handle_rpc_call() -> lean_obj::closure::Closure = "l_Lean_Server_handleRpcCall___boxed" / 3;
    pap fn server_rpc_method_add(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__0_00___x40_Lean_Server_Rpc_RequestHandling_1988373275____hygCtx___hyg_2____boxed" / 7;
    pap fn server_rpc_method_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__1_00___x40_Lean_Server_Rpc_RequestHandling_1988373275____hygCtx___hyg_2____boxed" / 5;
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.InteractiveDiagnostics.msgToInteractive MsgToInteractive InteractiveMessage fun ⟨m,
/// i⟩ => RequestM.pureTask do msgToInteractive m.val i (hasWidgets := true)`: its `initFn`, the
/// handler the pap of its exported `_lam_1`.
pub fn init_fn_rpc_msg_to_interactive() -> Result<Obj, IoError> {
    register_rpc(
        &[
            "Lean",
            "Widget",
            "InteractiveDiagnostics",
            "msgToInteractive",
        ],
        rpc_inst(&rpc_insts::RPC_MSG_TO_INTERACTIVE),
        crate::widget::tagged_text::inst_rpc_encodable(rpc_inst(&rpc_insts::RPC_MSG_EMBED)),
        msg_to_interactive_handler(),
    )
}

/// `msgToInteractive`'s handler `fun ⟨m, i⟩ => RequestM.pureTask do msgToInteractive m.val i
/// (hasWidgets := true)` (`initFn._lam_1`): the body the pap of `_lam_0`.
pub fn msg_to_interactive_lam_1(x: Obj, rc: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::server::file_worker::widget_requests::{
        MsgToInteractive, MsgToInteractiveApi as _,
    };
    use lean_types::lean::server::rpc::basic::WithRpcRefApi as _;
    let x = MsgToInteractive::from_obj(x);
    let body = msg_to_interactive_body(
        x.msg().val().clone().into_obj(),
        Obj::boxed(1),
        x.indent().clone().into_obj(),
    );
    let rc = lean_types::lean::server::requests::RequestContext::from_obj(rc.clone());
    let r = crate::server::requests::request_m_pure_task(body.into_obj(), &rc);
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `msgToInteractive m.val i (hasWidgets := true)`, its `IO` errors as `RequestError`s
/// (`initFn._lam_0`).
pub fn msg_to_interactive_lam_0(msg: Obj, has_widgets: u8, indent: Obj, _rc: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = crate::widget::interactive_diagnostic::msg_to_interactive(
        lean_types::lean::message::MessageData::from_obj(msg),
        has_widgets != 0,
        lean_obj::Nat::from_obj(indent),
    );
    lean_obj::closure::est_out(
        r.map(lean_obj::Value::into_obj)
            .map_err(|e| crate::server::requests::request_error_of_io_error(e).into_obj()),
    )
}

lean_obj::import! {
    pap fn msg_to_interactive_handler() -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Server_FileWorker_WidgetRequests_1264552272____hygCtx___hyg_2____boxed" / 3;
    pap fn msg_to_interactive_body(msg: Obj, has_widgets: Obj, indent: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Server_FileWorker_WidgetRequests_1264552272____hygCtx___hyg_2____boxed" / 5;
}
