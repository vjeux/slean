//! Startup code of the server and widget modules (spec 002 FR24): `builtin_initialize`/`initialize`
//! blocks the oracle's all-Rust finish line lists as init steps. Ported by compiler-ir (the
//! coordinator's reassignment of runtime's remaining init steps, Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;

/// `src/Lean/Server/Rpc/Deriving.lean`'s `initialize registerDerivingHandler ``RpcEncodable
/// deriveInstance; registerTraceClass `Elab.Deriving.RpcEncodable`: its `initFn` (the handler the
/// pap of the ported `deriveInstance`'s boxed entry, `ref` the initFn's own name), FR25/FR26.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.RpcEncodable.initFn._@.Lean.Server.Rpc.Deriving.198155338._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_encodable_deriving() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    crate::tactic::elab::deriving::basic::exports::register_deriving_handler(
        s(&["Lean", "Server", "RpcEncodable"]),
        lean_obj::Shared::new(rpc_encodable_derive_instance().into_obj()).into_inner(),
    )?;
    crate::core::rt::trace::register_trace_classes(
        &[("Elab.Deriving.RpcEncodable", false)],
        crate::core::rt::names::hygienic_private_name(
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
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.925824488._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_module_registry() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;

    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let shared = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Obj, Obj>::mk(
        lean_obj::Shared::new(crate::data::data::options::private_name(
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
    crate::env::env_extension::register_simple_persistent_env_extension(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `moduleRegistry`'s `addEntryFn := fun s n => s.insert n.1 n.2` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_0._@.Lean.Widget.UserWidget.925824488._hygCtx._hyg.2"
)]
pub fn module_registry_lam_0(s: Obj, n: Obj) -> Obj {
    use lean_types::ProdApi as _;
    use slean_rt::containers::TreeMapExt as _;
    let n = lean_types::Prod::<Hash, Obj>::from_obj(n);
    lean_types::lean_std::data::tree_map::basic::TreeMap::<Hash, Obj>::from_obj(s)
        .insert(cmp_hash, n.fst().clone(), n.snd().clone())
        .into_obj()
}

/// `moduleRegistry`'s `toArrayFn := fun es => es.toArray` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_1._@.Lean.Widget.UserWidget.925824488._hygCtx._hyg.2"
)]
pub fn module_registry_lam_1(es: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::containers::ListApi as _;
    lean_obj::LArray::from_iter(lean_types::List::<Obj>::from_obj(es).iter().cloned()).into_obj()
}

/// `moduleRegistry`'s `addImportedFn` (`initFn._lam_2`, the fold's start index the closed term's
/// fixed `0`): every imported entry inserted into `∅`.
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_2._@.Lean.Widget.UserWidget.925824488._hygCtx._hyg.2",
    boxed
)]
pub fn module_registry_lam_2(start: &Obj, xss: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use slean_rt::containers::TreeMapExt as _;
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
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_panel_widgets_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;

    let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        crate::data::data::options::private_name(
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
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `panelWidgetsExt`'s `addEntry := fun s (h, n) => s.insert h (.global n :: s.getD h [])`
/// (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_3._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2"
)]
pub fn panel_widgets_ext_lam_3(s: Obj, e: Obj) -> Obj {
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::widget::user_widget::{
        PanelWidgetsExtEntry, PanelWidgetsExtEntryApi as _,
    };
    use slean_rt::containers::TreeMapExt as _;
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

/// `panelWidgetsExt`'s `exportEntry?`, the default (`initFn._lam_2`): the entry at every `.olean`
/// level.
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_2._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2",
    boxed
)]
pub fn panel_widgets_ext_lam_2(_s: &Obj, e: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `panelWidgetsExt`'s `finalizeImport := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_0._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2",
    boxed
)]
pub fn panel_widgets_ext_lam_0(s: &Obj) -> Obj {
    s.clone()
}

/// `panelWidgetsExt`'s `ofOLeanEntry := fun _ a => return a` (`initFn._lam_1`, at `ImportM`).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_1._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn panel_widgets_ext_lam_1(_s: &Obj, a: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `panelWidgetsExt`'s `mkInitial := return initial` (`initFn._lam_4`, `initial` closed over).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_4._@.Lean.Widget.UserWidget.1015473889._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn panel_widgets_ext_lam_4(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

lean_obj::import! {
    pap fn module_registry_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 2;
    pap fn module_registry_to_array() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_" / 1;
    pap fn module_registry_add_imported(start: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_" / 2;
    pap fn panel_widgets_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 2;
    pap fn panel_widgets_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed" / 1;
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
    crate::server::server::rpc::basic::inst_rpc_encodable_of_from_json_of_to_json(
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
        crate::server::server::rpc::basic::inst_rpc_encodable_with_rpc_ref_of_type_name(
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
    crate::server::server::rpc::request_handling::register_builtin_rpc_procedure(
        lean_obj::Shared::new(crate::core::rt::names::name(method)).into_inner(),
        lean_obj::Value::from_obj(sh(param.into_obj())),
        lean_obj::Value::from_obj(sh(resp.into_obj())),
        sh(handler.into_obj()),
    )
}

/// `src/Lean/Widget/UserWidget.lean`'s `builtin_initialize Server.registerBuiltinRpcProcedure
/// ``getWidgetSource _ _ getWidgetSource`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.2369312278._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.915949662._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.1454953308._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.2425369468._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_lazy_trace_children_to_interactive() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "lazyTraceChildrenToInteractive"],
        rpc_ref(&TYPE_NAME_LAZY_TRACE_CHILDREN),
        crate::server::server::rpc::basic::inst_rpc_encodable_array(
            crate::server::widget::tagged_text::inst_rpc_encodable(rpc_inst(&RPC_MSG_EMBED)),
        ),
        rpc_handlers::lazy_trace_children_to_interactive(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure ``highlightMatches _ _
/// highlightMatches`: its `initFn` (`HighlightedInteractiveMessage := TaggedText
/// HighlightedMsgEmbed`).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.2782638367._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_highlight_matches() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "highlightMatches"],
        rpc_inst(&RPC_HIGHLIGHT_MATCHES_PARAMS),
        crate::server::widget::tagged_text::inst_rpc_encodable(rpc_inst(
            &RPC_HIGHLIGHTED_MSG_EMBED,
        )),
        rpc_handlers::highlight_matches(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.getInteractiveTermGoal Lsp.PlainTermGoalParams (Option InteractiveTermGoal)
/// FileWorker.getInteractiveTermGoal`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.3220324137._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_get_interactive_term_goal() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getInteractiveTermGoal"],
        rpc_json(
            &FROM_JSON_PLAIN_TERM_GOAL_PARAMS,
            &TO_JSON_PLAIN_TERM_GOAL_PARAMS,
        ),
        crate::server::server::rpc::basic::inst_rpc_encodable_option(rpc_inst(
            &RPC_INTERACTIVE_TERM_GOAL,
        )),
        rpc_handlers::get_interactive_term_goal(),
    )
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.getInteractiveGoals Lsp.PlainGoalParams (Option InteractiveGoals)
/// FileWorker.getInteractiveGoals`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.616148837._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_get_interactive_goals() -> Result<Obj, IoError> {
    use rpc_insts::*;
    register_rpc(
        &["Lean", "Widget", "getInteractiveGoals"],
        rpc_json(&FROM_JSON_PLAIN_GOAL_PARAMS, &TO_JSON_PLAIN_GOAL_PARAMS),
        crate::server::server::rpc::basic::inst_rpc_encodable_option(rpc_inst(
            &RPC_INTERACTIVE_GOALS,
        )),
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
crate::builtin_options! {
    namespace "Lean.Server.FileWorker";
    #[lean_obj::lean_export("_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.initFn._@.Lean.Server.FileWorker.3591085687._hygCtx._hyg.4", io, boxed)] init_fn_server_report_delay_ms = "server.reportDelayMs": Nat = 200,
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
    let exporting = crate::env::environment::set_exporting(env.clone(), true);
    let pairs: Vec<(Obj, Obj)> =
        slean_rt::containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let all: Vec<Obj> = pairs
        .into_iter()
        .filter(|(n, _)| {
            crate::env::environment::contains(env.clone(), Name::cast_ref(n).clone(), false)
        })
        .map(|(n, v)| Prod::<Obj, Obj>::new(n, v).into_obj())
        .collect();
    let exported: Vec<Obj> = all
        .iter()
        .filter(|p| {
            let n = Prod::<Obj, Obj>::cast_ref(p).fst().clone();
            crate::env::environment::contains(exporting.clone(), Name::from_obj(n), false)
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
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._@.Lean.Server.Rpc.RequestHandling.2946836025._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_user_rpc_procedures() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_map_declaration_extension(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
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
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._lam_0._@.Lean.Server.Rpc.RequestHandling.2946836025._hygCtx._hyg.2",
    boxed
)]
pub fn user_rpc_procedures_lam_0(env: Obj, s: &Obj) -> Obj {
    map_declaration_export(env, s)
}

/// `RequestHandling.lean`'s `builtin_initialize registerLspRequestHandler "$/lean/rpc/call"
/// Lsp.RpcCallParams Json handleRpcCall`: its `initFn`, through the ported
/// `registerLspRequestHandler` at the `FromJson`/`FileSource` instances of `RpcCallParams` and
/// `ToJson Json`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._@.Lean.Server.Rpc.RequestHandling.1370296685._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_call_handler() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    crate::server::server::requests::register_lsp_request_handler(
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
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._@.Lean.Server.Rpc.RequestHandling.1988373275._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_server_rpc_method_attr() -> Result<Obj, IoError> {
    let s = |n: lean_types::init::prelude::Name| lean_obj::Shared::new(n).into_inner();
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Server", "Rpc", "RequestHandling"],
        &["Lean", "Server", "initFn"],
        1988373275,
        2,
    );
    let attr = s(crate::core::rt::names::name(&["server_rpc_method"]));
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "Marks a function as a Lean server RPC method.\n    Shorthand for `registerRpcProcedure`.\n    The function must have type `α → RequestM (RequestTask β)` with\n    `[RpcEncodable α]` and `[RpcEncodable β]`.",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        server_rpc_method_add(attr.clone().into_obj()),
        server_rpc_method_erase(attr.into_obj()),
    )
}

/// `server_rpc_method`'s `add` (`initFn._lam_0`, over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._lam_1._@.Lean.Server.Rpc.RequestHandling.1988373275._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn server_rpc_method_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    decl: Obj,
    _stx: &Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    crate::env::attributes::ensure_attr_decl_is_meta(
        m,
        lean_types::init::prelude::Name::from_obj(attr),
        decl.clone(),
        lean_types::lean::attributes::AttributeKind::from_repr(kind),
    )?;
    crate::server::server::rpc::request_handling::register_rpc_procedure(m, decl)
}

/// `server_rpc_method`'s default `erase` (`initFn._lam_1`): the attribute cannot be erased.
#[lean_obj::lean_export(
    "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.initFn._lam_2._@.Lean.Server.Rpc.RequestHandling.1988373275._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn server_rpc_method_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn user_rpc_procedures_export() -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__0_00___x40_Lean_Server_Rpc_RequestHandling_2946836025____hygCtx___hyg_2____boxed" / 2;
    pap fn handle_rpc_call() -> lean_obj::closure::Closure = "l_Lean_Server_handleRpcCall___boxed" / 3;
    pap fn server_rpc_method_add(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__1_00___x40_Lean_Server_Rpc_RequestHandling_1988373275____hygCtx___hyg_2____boxed" / 7;
    pap fn server_rpc_method_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_initFn___lam__2_00___x40_Lean_Server_Rpc_RequestHandling_1988373275____hygCtx___hyg_2____boxed" / 5;
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.InteractiveDiagnostics.msgToInteractive MsgToInteractive InteractiveMessage fun ⟨m,
/// i⟩ => RequestM.pureTask do msgToInteractive m.val i (hasWidgets := true)`: its `initFn`, the
/// handler the pap of its exported `_lam_1`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.1264552272._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_msg_to_interactive() -> Result<Obj, IoError> {
    register_rpc(
        &[
            "Lean",
            "Widget",
            "InteractiveDiagnostics",
            "msgToInteractive",
        ],
        rpc_inst(&rpc_insts::RPC_MSG_TO_INTERACTIVE),
        crate::server::widget::tagged_text::inst_rpc_encodable(rpc_inst(&rpc_insts::RPC_MSG_EMBED)),
        msg_to_interactive_handler(),
    )
}

/// `msgToInteractive`'s handler `fun ⟨m, i⟩ => RequestM.pureTask do msgToInteractive m.val i
/// (hasWidgets := true)` (`initFn._lam_1`): the body the pap of `_lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._lam_1._@.Lean.Server.FileWorker.WidgetRequests.1264552272._hygCtx._hyg.2",
    world,
    boxed
)]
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
    let r = crate::server::server::requests::request_m_pure_task(body.into_obj(), &rc);
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `msgToInteractive m.val i (hasWidgets := true)`, its `IO` errors as `RequestError`s
/// (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._lam_0._@.Lean.Server.FileWorker.WidgetRequests.1264552272._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn msg_to_interactive_lam_0(msg: Obj, has_widgets: u8, indent: Obj, _rc: &Obj) -> Obj {
    use lean_obj::Value as _;
    let r = crate::server::widget::interactive_diagnostic::msg_to_interactive(
        lean_types::lean::message::MessageData::from_obj(msg),
        has_widgets != 0,
        lean_obj::Nat::from_obj(indent),
    );
    lean_obj::closure::est_out(
        r.map(lean_obj::Value::into_obj)
            .map_err(|e| crate::server::server::requests::request_error_of_io_error(e).into_obj()),
    )
}

lean_obj::import! {
    pap fn msg_to_interactive_handler() -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Server_FileWorker_WidgetRequests_1264552272____hygCtx___hyg_2____boxed" / 3;
    pap fn msg_to_interactive_body(msg: Obj, has_widgets: Obj, indent: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Server_FileWorker_WidgetRequests_1264552272____hygCtx___hyg_2____boxed" / 5;
}

// ----- `RequestHandling.lean`'s `builtin_initialize` of its LSP request handlers -----

mod lsp_rh_insts {
    lean_obj::global! {
        pub static FJ_WAIT_FOR_DIAGNOSTICS_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonWaitForDiagnosticsParams";
        pub static FS_WAIT_FOR_DIAGNOSTICS_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceWaitForDiagnosticsParams";
        pub static TJ_WAIT_FOR_DIAGNOSTICS: lean_obj::Obj = "l_Lean_Lsp_instToJsonWaitForDiagnostics";
        pub static FJ_COMPLETION_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonCompletionParams";
        pub static FS_COMPLETION_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceCompletionParams";
        pub static TJ_RESOLVABLE_COMPLETION_LIST: lean_obj::Obj = "l_Lean_Lsp_instToJsonResolvableCompletionList";
        pub static FJ_COMPLETION_ITEM: lean_obj::Obj = "l_Lean_Lsp_instFromJsonCompletionItem";
        pub static FS_COMPLETION_ITEM: lean_obj::Obj = "l_Lean_Lsp_instFileSourceCompletionItem";
        pub static TJ_COMPLETION_ITEM: lean_obj::Obj = "l_Lean_Lsp_instToJsonCompletionItem";
        pub static FJ_HOVER_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonHoverParams";
        pub static FS_HOVER_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceHoverParams";
        pub static TJ_HOVER: lean_obj::Obj = "l_Lean_Lsp_instToJsonHover";
        pub static FJ_TEXT_DOCUMENT_POSITION_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonTextDocumentPositionParams";
        pub static FS_TEXT_DOCUMENT_POSITION_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceTextDocumentPositionParams";
        pub static TJ_LEAN_LOCATION_LINK: lean_obj::Obj = "l_Lean_Lsp_instToJsonLeanLocationLink";
        pub static FJ_DOCUMENT_HIGHLIGHT_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonDocumentHighlightParams";
        pub static FS_DOCUMENT_HIGHLIGHT_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceDocumentHighlightParams";
        pub static TJ_DOCUMENT_HIGHLIGHT: lean_obj::Obj = "l_Lean_Lsp_instToJsonDocumentHighlight";
        pub static FJ_DOCUMENT_SYMBOL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonDocumentSymbolParams";
        pub static FS_DOCUMENT_SYMBOL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceDocumentSymbolParams";
        pub static TJ_DOCUMENT_SYMBOL_RESULT: lean_obj::Obj = "l_Lean_Lsp_instToJsonDocumentSymbolResult";
        pub static FJ_FOLDING_RANGE_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonFoldingRangeParams";
        pub static FS_FOLDING_RANGE_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceFoldingRangeParams";
        pub static TJ_FOLDING_RANGE: lean_obj::Obj = "l_Lean_Lsp_instToJsonFoldingRange";
        pub static FJ_SIGNATURE_HELP_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonSignatureHelpParams";
        pub static FS_SIGNATURE_HELP_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceSignatureHelpParams";
        pub static TJ_SIGNATURE_HELP: lean_obj::Obj = "l_Lean_Lsp_instToJsonSignatureHelp";
        pub static FJ_DOCUMENT_COLOR_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonDocumentColorParams";
        pub static FS_DOCUMENT_COLOR_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceDocumentColorParams";
        pub static TJ_COLOR_INFORMATION: lean_obj::Obj = "l_Lean_Lsp_instToJsonColorInformation";
        pub static FJ_PLAIN_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonPlainGoalParams";
        pub static FS_PLAIN_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourcePlainGoalParams";
        pub static TJ_PLAIN_GOAL: lean_obj::Obj = "l_Lean_Lsp_instToJsonPlainGoal";
        pub static FJ_PLAIN_TERM_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonPlainTermGoalParams";
        pub static FS_PLAIN_TERM_GOAL_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourcePlainTermGoalParams";
        pub static TJ_PLAIN_TERM_GOAL: lean_obj::Obj = "l_Lean_Lsp_instToJsonPlainTermGoal";
    }
}

type ToJsonInst = lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>;

fn to_json_of(g: &'static lean_obj::ffi::Global<Obj>) -> ToJsonInst {
    lean_obj::Value::from_obj(g.get().clone())
}

/// `ToJson (Option α)` at `α`'s instance (`instToJsonOption`).
fn to_json_option(inst: ToJsonInst) -> ToJsonInst {
    lean_obj::Value::from_obj(crate::data::data::json_from_to::inst_to_json_option(inst).into_obj())
}

/// `ToJson (Array α)` at `α`'s instance (`instToJsonArray`).
fn to_json_array(inst: ToJsonInst) -> ToJsonInst {
    lean_obj::Value::from_obj(crate::data::data::json_from_to::inst_to_json_array(inst).into_obj())
}

/// `registerLspRequestHandler method paramType respType handler serialize?` at the param type's
/// `FromJson`/`FileSource` instances and the response type's `ToJson`.
fn register_lsp(
    method: &str,
    from_json: &'static lean_obj::ffi::Global<Obj>,
    file_source: &'static lean_obj::ffi::Global<Obj>,
    to_json: ToJsonInst,
    handler: lean_obj::closure::Closure,
    serialize: Option<lean_obj::closure::Closure>,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    crate::server::server::requests::register_lsp_request_handler(
        lean_obj::Shared::new(lean_obj::LString::new(method)).into_inner(),
        lean_obj::Value::from_obj(sh(from_json.get().clone())),
        lean_obj::Value::from_obj(sh(file_source.get().clone())),
        lean_obj::Value::from_obj(sh(to_json.into_obj())),
        sh(handler.into_obj()),
        match serialize {
            Some(f) => lean_types::Option::some(sh(f.into_obj())),
            None => lean_types::Option::none(),
        },
    )
}

/// `src/Lean/Server/FileWorker/RequestHandling.lean`'s `builtin_initialize` registering its
/// fourteen LSP request handlers (RequestHandling.lean:496): its `initFn`, each registration at
/// the instances the compiled code specializes it at.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.RequestHandling.0.Lean.Server.FileWorker.initFn._@.Lean.Server.FileWorker.RequestHandling.785312855._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_request_handling_handlers() -> Result<Obj, IoError> {
    use lsp_rh_insts::*;
    register_lsp(
        "textDocument/waitForDiagnostics",
        &FJ_WAIT_FOR_DIAGNOSTICS_PARAMS,
        &FS_WAIT_FOR_DIAGNOSTICS_PARAMS,
        to_json_of(&TJ_WAIT_FOR_DIAGNOSTICS),
        rh_handlers::handle_wait_for_diagnostics(),
        None,
    )?;
    register_lsp(
        "textDocument/completion",
        &FJ_COMPLETION_PARAMS,
        &FS_COMPLETION_PARAMS,
        to_json_of(&TJ_RESOLVABLE_COMPLETION_LIST),
        rh_handlers::handle_completion(),
        Some(rh_handlers::compress_fast()),
    )?;
    register_lsp(
        "completionItem/resolve",
        &FJ_COMPLETION_ITEM,
        &FS_COMPLETION_ITEM,
        to_json_of(&TJ_COMPLETION_ITEM),
        rh_handlers::handle_completion_item_resolve(),
        None,
    )?;
    register_lsp(
        "textDocument/hover",
        &FJ_HOVER_PARAMS,
        &FS_HOVER_PARAMS,
        to_json_option(to_json_of(&TJ_HOVER)),
        rh_handlers::handle_hover(),
        None,
    )?;
    // `handleDefinition GoToKind.declaration/definition/type`.
    for (method, kind) in [
        ("textDocument/declaration", 0),
        ("textDocument/definition", 1),
        ("textDocument/typeDefinition", 2),
    ] {
        register_lsp(
            method,
            &FJ_TEXT_DOCUMENT_POSITION_PARAMS,
            &FS_TEXT_DOCUMENT_POSITION_PARAMS,
            to_json_array(to_json_of(&TJ_LEAN_LOCATION_LINK)),
            rh_handlers::handle_definition(Obj::boxed(kind)),
            None,
        )?;
    }
    register_lsp(
        "textDocument/documentHighlight",
        &FJ_DOCUMENT_HIGHLIGHT_PARAMS,
        &FS_DOCUMENT_HIGHLIGHT_PARAMS,
        to_json_array(to_json_of(&TJ_DOCUMENT_HIGHLIGHT)),
        rh_handlers::handle_document_highlight(),
        None,
    )?;
    register_lsp(
        "textDocument/documentSymbol",
        &FJ_DOCUMENT_SYMBOL_PARAMS,
        &FS_DOCUMENT_SYMBOL_PARAMS,
        to_json_of(&TJ_DOCUMENT_SYMBOL_RESULT),
        rh_handlers::handle_document_symbol(),
        None,
    )?;
    register_lsp(
        "textDocument/foldingRange",
        &FJ_FOLDING_RANGE_PARAMS,
        &FS_FOLDING_RANGE_PARAMS,
        to_json_array(to_json_of(&TJ_FOLDING_RANGE)),
        rh_handlers::handle_folding_range(),
        None,
    )?;
    register_lsp(
        "textDocument/signatureHelp",
        &FJ_SIGNATURE_HELP_PARAMS,
        &FS_SIGNATURE_HELP_PARAMS,
        to_json_option(to_json_of(&TJ_SIGNATURE_HELP)),
        rh_handlers::handle_signature_help(),
        None,
    )?;
    register_lsp(
        "textDocument/documentColor",
        &FJ_DOCUMENT_COLOR_PARAMS,
        &FS_DOCUMENT_COLOR_PARAMS,
        to_json_array(to_json_of(&TJ_COLOR_INFORMATION)),
        rh_handlers::handle_document_color(),
        None,
    )?;
    register_lsp(
        "$/lean/plainGoal",
        &FJ_PLAIN_GOAL_PARAMS,
        &FS_PLAIN_GOAL_PARAMS,
        to_json_option(to_json_of(&TJ_PLAIN_GOAL)),
        rh_handlers::handle_plain_goal(),
        None,
    )?;
    register_lsp(
        "$/lean/plainTermGoal",
        &FJ_PLAIN_TERM_GOAL_PARAMS,
        &FS_PLAIN_TERM_GOAL_PARAMS,
        to_json_option(to_json_of(&TJ_PLAIN_TERM_GOAL)),
        rh_handlers::handle_plain_term_goal(),
        None,
    )
}

mod rh_handlers {
    lean_obj::import! {
        pub pap fn handle_wait_for_diagnostics() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleWaitForDiagnostics___boxed" / 3;
        pub pap fn handle_completion() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleCompletion___boxed" / 3;
        pub pap fn compress_fast() -> lean_obj::closure::Closure = "l_Lean_Lsp_ResolvableCompletionList_compressFast___boxed" / 1;
        pub pap fn handle_completion_item_resolve() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleCompletionItemResolve___boxed" / 3;
        pub pap fn handle_hover() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleHover___boxed" / 3;
        pub pap fn handle_definition(kind: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleDefinition___boxed" / 4;
        pub pap fn handle_document_highlight() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleDocumentHighlight___boxed" / 3;
        pub pap fn handle_document_symbol() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleDocumentSymbol___boxed" / 3;
        pub pap fn handle_folding_range() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleFoldingRange___boxed" / 3;
        pub pap fn handle_signature_help() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleSignatureHelp___boxed" / 3;
        pub pap fn handle_document_color() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleDocumentColor___boxed" / 3;
        pub pap fn handle_plain_goal() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handlePlainGoal___boxed" / 3;
        pub pap fn handle_plain_term_goal() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handlePlainTermGoal___boxed" / 3;
    }
}

mod lsp_stateful_insts {
    lean_obj::global! {
        pub static FJ_INLAY_HINT_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonInlayHintParams";
        pub static FS_INLAY_HINT_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceInlayHintParams";
        pub static TJ_INLAY_HINT: lean_obj::Obj = "l_Lean_Lsp_instToJsonInlayHint";
        pub static TN_INLAY_HINT_STATE: lean_obj::Obj = "l_Lean_Server_FileWorker_instImpl_00___x40_Lean_Server_FileWorker_InlayHints_3310298766____hygCtx___hyg_16_";
        pub static INLAY_HINT_STATE_INIT: lean_obj::Obj = "l_Lean_Server_FileWorker_InlayHintState_init";
        pub static FJ_SEMANTIC_TOKENS_RANGE_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonSemanticTokensRangeParams";
        pub static FS_SEMANTIC_TOKENS_RANGE_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceSemanticTokensRangeParams";
        pub static FJ_SEMANTIC_TOKENS_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFromJsonSemanticTokensParams";
        pub static FS_SEMANTIC_TOKENS_PARAMS: lean_obj::Obj = "l_Lean_Lsp_instFileSourceSemanticTokensParams";
        pub static TJ_SEMANTIC_TOKENS: lean_obj::Obj = "l_Lean_Lsp_instToJsonSemanticTokens";
        pub static TN_SEMANTIC_TOKENS_STATE: lean_obj::Obj = "l_Lean_Server_FileWorker_instImpl_00___x40_Lean_Server_FileWorker_SemanticHighlighting_607881837____hygCtx___hyg_7_";
    }
}

/// `registerPartialStatefulLspRequestHandler method refreshMethod refreshIntervalMs paramType
/// respType stateType initState handler onDidChange` at the param type's `FromJson`/`FileSource`
/// instances, the response type's `ToJson` and the state type's `TypeName`.
#[allow(clippy::too_many_arguments)]
fn register_partial_stateful_lsp(
    method: &str,
    refresh_method: &str,
    refresh_interval_ms: u64,
    from_json: &'static lean_obj::ffi::Global<Obj>,
    file_source: &'static lean_obj::ffi::Global<Obj>,
    to_json: ToJsonInst,
    type_name: &'static lean_obj::ffi::Global<Obj>,
    init_state: Obj,
    handler: lean_obj::closure::Closure,
    on_did_change: lean_obj::closure::Closure,
) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    crate::server::server::requests::register_partial_stateful_lsp_request_handler(
        lean_obj::Shared::new(lean_obj::LString::new(method)).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(refresh_method)).into_inner(),
        lean_obj::Nat::from_u64(refresh_interval_ms),
        lean_obj::Value::from_obj(sh(from_json.get().clone())),
        lean_obj::Value::from_obj(sh(file_source.get().clone())),
        lean_obj::Value::from_obj(sh(to_json.into_obj())),
        lean_obj::Value::from_obj(sh(type_name.get().clone())),
        sh(init_state),
        sh(handler.into_obj()),
        sh(on_did_change.into_obj()),
    )
}

/// `src/Lean/Server/FileWorker/InlayHints.lean`'s `builtin_initialize
/// registerPartialStatefulLspRequestHandler "textDocument/inlayHint" "workspace/inlayHint/refresh"
/// 500 InlayHintParams (Array InlayHint) InlayHintState .init handleInlayHints
/// handleInlayHintsDidChange` (InlayHints.lean:244): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.InlayHints.0.Lean.Server.FileWorker.initFn._@.Lean.Server.FileWorker.InlayHints.453813542._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_inlay_hints_handler() -> Result<Obj, IoError> {
    use lsp_stateful_insts::*;
    register_partial_stateful_lsp(
        "textDocument/inlayHint",
        "workspace/inlayHint/refresh",
        500,
        &FJ_INLAY_HINT_PARAMS,
        &FS_INLAY_HINT_PARAMS,
        to_json_array(to_json_of(&TJ_INLAY_HINT)),
        &TN_INLAY_HINT_STATE,
        INLAY_HINT_STATE_INIT.get().clone(),
        stateful_handlers::handle_inlay_hints(),
        stateful_handlers::handle_inlay_hints_did_change(),
    )
}

/// `src/Lean/Server/FileWorker/SemanticHighlighting.lean`'s `builtin_initialize
/// registerLspRequestHandler "textDocument/semanticTokens/range" … handleSemanticTokensRange;
/// registerPartialStatefulLspRequestHandler "textDocument/semanticTokens/full"
/// "workspace/semanticTokens/refresh" 2000 SemanticTokensParams SemanticTokens SemanticTokensState
/// ⟨⟩ handleSemanticTokensFull handleSemanticTokensDidChange` (SemanticHighlighting.lean:573): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.SemanticHighlighting.0.Lean.Server.FileWorker.initFn._@.Lean.Server.FileWorker.SemanticHighlighting.3469202329._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_semantic_highlighting_handlers() -> Result<Obj, IoError> {
    use lsp_stateful_insts::*;
    register_lsp(
        "textDocument/semanticTokens/range",
        &FJ_SEMANTIC_TOKENS_RANGE_PARAMS,
        &FS_SEMANTIC_TOKENS_RANGE_PARAMS,
        to_json_of(&TJ_SEMANTIC_TOKENS),
        stateful_handlers::handle_semantic_tokens_range(),
        None,
    )?;
    register_partial_stateful_lsp(
        "textDocument/semanticTokens/full",
        "workspace/semanticTokens/refresh",
        2000,
        &FJ_SEMANTIC_TOKENS_PARAMS,
        &FS_SEMANTIC_TOKENS_PARAMS,
        to_json_of(&TJ_SEMANTIC_TOKENS),
        &TN_SEMANTIC_TOKENS_STATE,
        // `⟨⟩ : SemanticTokensState`.
        Obj::boxed(0),
        stateful_handlers::handle_semantic_tokens_full(),
        stateful_handlers::handle_semantic_tokens_did_change(),
    )
}

mod stateful_handlers {
    lean_obj::import! {
        pub pap fn handle_inlay_hints() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleInlayHints___boxed" / 4;
        pub pap fn handle_inlay_hints_did_change() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleInlayHintsDidChange___boxed" / 4;
        pub pap fn handle_semantic_tokens_range() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleSemanticTokensRange___boxed" / 3;
        pub pap fn handle_semantic_tokens_full() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleSemanticTokensFull___boxed" / 4;
        pub pap fn handle_semantic_tokens_did_change() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_handleSemanticTokensDidChange___boxed" / 4;
    }
}

/// `WidgetRequests.lean`'s `builtin_initialize registerBuiltinRpcProcedure
/// `Lean.Widget.getGoToLocation GetGoToLocationParams (Array Lsp.LocationLink) fun ⟨kind, i⟩ =>
/// RequestM.pureTask do …` (WidgetRequests.lean:127): its `initFn`, the handler the pap of its
/// exported `_lam_2`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._@.Lean.Server.FileWorker.WidgetRequests.4152489880._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rpc_get_go_to_location() -> Result<Obj, IoError> {
    use go_to_insts::*;
    register_rpc(
        &["Lean", "Widget", "getGoToLocation"],
        rpc_inst(&RPC_GET_GO_TO_LOCATION_PARAMS),
        crate::server::server::rpc::basic::inst_rpc_encodable_array(rpc_json(
            &FROM_JSON_LOCATION_LINK,
            &TO_JSON_LOCATION_LINK,
        )),
        go_to_location_handler(),
    )
}

mod go_to_insts {
    lean_obj::global! {
        pub static RPC_GET_GO_TO_LOCATION_PARAMS: lean_obj::Obj = "l_Lean_Widget_instRpcEncodableGetGoToLocationParams";
        pub static FROM_JSON_LOCATION_LINK: lean_obj::Obj = "l_Lean_Lsp_instFromJsonLocationLink";
        pub static TO_JSON_LOCATION_LINK: lean_obj::Obj = "l_Lean_Lsp_instToJsonLocationLink";
    }
}

/// `getGoToLocation`'s handler `fun ⟨kind, i⟩ => RequestM.pureTask do …` (`initFn._lam_2`): the
/// body the pap of `_lam_1` over the kind and `i.val`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._lam_2._@.Lean.Server.FileWorker.WidgetRequests.4152489880._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn go_to_location_lam_2(x: Obj, rc: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::server::file_worker::widget_requests::{
        GetGoToLocationParams, GetGoToLocationParamsApi as _,
    };
    use lean_types::lean::server::rpc::basic::WithRpcRefApi as _;
    let x = GetGoToLocationParams::from_obj(x);
    let body = go_to_location_body(
        Obj::boxed(x.kind() as usize),
        x.info().val().clone().into_obj(),
    );
    let rc = lean_types::lean::server::requests::RequestContext::from_obj(rc.clone());
    let r = crate::server::server::requests::request_m_pure_task(body.into_obj(), &rc);
    lean_obj::closure::est_out(r.map_err(lean_obj::Value::into_obj))
}

/// `ls.map (·.toLocationLink)` from index `start`.
fn to_location_links(
    ls: &lean_obj::LArray<lean_types::lean::data::lsp::internal::LeanLocationLink>,
    start: usize,
) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::data::lsp::internal::LeanLocationLinkApi as _;
    let mut v: Vec<Obj> = ls.iter().map(|l| l.clone().into_obj()).collect();
    for e in v.iter_mut().skip(start) {
        let l = lean_types::lean::data::lsp::internal::LeanLocationLink::from_obj(e.clone());
        *e = l.to_location_link().clone().into_obj();
    }
    lean_obj::LArray::from_vec(v).into_obj()
}

/// `getGoToLocation`'s body (`initFn._lam_1`): the info node's links as plain location links, else,
/// for an application of a constant, the constant's declaration's in `GoToM` (`_lam_0`); `IO`
/// errors as `RequestError.ofIoError`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._lam_1._@.Lean.Server.FileWorker.WidgetRequests.4152489880._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn go_to_location_lam_1(kind: u8, i: Obj, rc: &Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::BoxedApi as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::info_tree::types::{InfoView, TermInfoApi as _};
    use lean_types::lean::elab::info_tree::util::{InfoWithCtx, InfoWithCtxApi as _};
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::server::file_worker::utils::{
        EditableDocumentApi as _, EditableDocumentCoreApi as _,
    };
    use lean_types::lean::server::go_to::{GoToContext, GoToContextApi as _, GoToKind};
    use lean_types::lean::server::requests::{RequestContext, RequestContextApi as _};
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let io_err =
        |e: IoError| crate::server::server::requests::request_error_of_io_error(e).into_obj();
    let r = (|| -> Result<Obj, Obj> {
        let rc = RequestContext::from_obj(rc.clone());
        let doc_meta = rc.doc().to_editable_document_core().meta().clone();
        let kind = GoToKind::from_repr(kind);
        let i = InfoWithCtx::from_obj(i);
        let ls = crate::server::server::go_to::location_links_of_info(
            doc_meta.clone(),
            kind,
            i.clone(),
            lean_types::Option::none(),
        )
        .map_err(io_err)?;
        let ls = to_location_links(&ls, 0);
        let empty = || lean_obj::LArray::<Obj>::new().into_obj();
        if !lean_obj::LArray::<Obj>::cast_ref(&ls).is_empty() {
            return Ok(ls);
        }
        let InfoView::OfTermInfo { i: ti } = i.info().view() else {
            return Ok(empty());
        };
        let ExprView::App { .. } = ti.expr().view() else {
            return Ok(empty());
        };
        let Some(nm) = crate::data::vocab::expr::const_name_q(
            &crate::data::vocab::expr::get_app_fn(ti.expr()),
        )
        .get()
        .cloned() else {
            return Ok(empty());
        };
        let ctx = GoToContext::mk(
            doc_meta,
            kind,
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        );
        let act =
            go_to_location_decl_links(nm.into_obj(), lean_types::Boxed::<usize>::new(0).into_obj());
        crate::server::server::go_to::go_to_m_run(
            ctx,
            i.ctx().clone(),
            ti.lctx().clone(),
            act.into_obj(),
        )
        .map_err(io_err)
    })();
    lean_obj::closure::est_out(r)
}

/// `getGoToLocation`'s `GoToM` part (`initFn._lam_0`): `locationLinksFromDecl nm`, mapped to
/// plain location links from index `start`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.initFn._lam_0._@.Lean.Server.FileWorker.WidgetRequests.4152489880._hygCtx._hyg.2",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn go_to_location_lam_0(
    m: &mut lean_types::monad::MetaM<'_>,
    nm: Obj,
    start: usize,
    ctx: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_types::lean::server::go_to::GoToContext::cast_ref(ctx);
    let mut gm: lean_types::monad::GoToM<'_> = lean_obj::monad::ReaderLayer::new(ctx, m.reborrow());
    let ls = crate::server::server::go_to::location_links_from_decl(
        &mut gm,
        lean_types::init::prelude::Name::from_obj(nm),
    )?;
    Ok(to_location_links(&ls, start))
}

lean_obj::import! {
    pap fn go_to_location_handler() -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Server_FileWorker_WidgetRequests_4152489880____hygCtx___hyg_2____boxed" / 3;
    pap fn go_to_location_body(kind: Obj, i: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Server_FileWorker_WidgetRequests_4152489880____hygCtx___hyg_2____boxed" / 4;
    pap fn go_to_location_decl_links(nm: Obj, start: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Server_FileWorker_WidgetRequests_4152489880____hygCtx___hyg_2____boxed" / 8;
}

// ----- `UserWidget.lean`'s `widgetModuleAttrImpl` (`[builtin_widget_module]`/`[widget_module]`) -----

/// `src/Lean/Widget/UserWidget.lean`'s `builtin_initialize widgetModuleAttrImpl : AttributeImpl ←
/// let mkAttr … ; let _ ← mkAttr true `builtin_widget_module; mkAttr false `widget_module`
/// (UserWidget.lean:60): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._@.Lean.Widget.UserWidget.1579414551._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_widget_module_attr() -> Result<Obj, IoError> {
    let leaf = Obj::boxed(1);
    mk_widget_module_attr(
        leaf.clone(),
        true,
        crate::core::rt::names::name(&["builtin_widget_module"]).into_obj(),
    )?;
    mk_widget_module_attr(
        leaf,
        false,
        crate::core::rt::names::name(&["widget_module"]).into_obj(),
    )
}

/// `mkAttr builtin name`: the attribute registered, its implementation returned (`ref :=
/// decl_name%`, `Lean.Widget.widgetModuleAttrImpl`; `applicationTime := .afterCompilation`).
fn mk_widget_module_attr(leaf: Obj, builtin: bool, name: Obj) -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let sh = |o: Obj| lean_obj::Shared::new(o).into_inner();
    let s = |x: &str| lean_obj::LString::new(x).into_obj();
    let add = widget_module_add(
        Obj::boxed(builtin as usize),
        Obj::boxed(1),
        s("Lean"),
        s("Widget"),
        name.clone(),
        leaf,
    );
    let erase = widget_module_erase(name.clone());
    let descr = format!(
        "{}Registers a widget module. Its type must implement Lean.Widget.ToModule.",
        if builtin { "(builtin) " } else { "" }
    );
    let core = AttributeImplCore::mk(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Widget",
            "widgetModuleAttrImpl",
        ]))
        .into_inner(),
        lean_types::init::prelude::Name::from_obj(sh(name)),
        lean_obj::LString::new(&descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let attr = lean_obj::Shared::new(AttributeImpl::mk(
        core,
        sh(add.into_obj()),
        sh(erase.into_obj()),
        crate::env::attributes::default_forwarded_attrs(),
    ))
    .into_inner();
    crate::env::attributes::register_builtin_attribute(attr.clone())?;
    Ok(attr.into_obj())
}

/// `mkAttr` (`initFn._lam_4`): as the `initFn` calls it.
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_5._@.Lean.Widget.UserWidget.1579414551._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn widget_module_lam_4(_x0: Obj, leaf: Obj, builtin: u8, name: Obj) -> Obj {
    lean_obj::closure::est_out(
        mk_widget_module_attr(leaf, builtin != 0, name).map_err(lean_obj::Value::into_obj),
    )
}

/// The attributes' `add := fun decl stx kind => Prod.fst <$> MetaM.run do withoutExporting do …`
/// (`initFn._lam_3`, over `builtin`, `true`, `"Lean"`, `"Widget"`, the attribute's name and the
/// empty tree the `{}` context is built with).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_4._@.Lean.Widget.UserWidget.1579414551._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn widget_module_attr_add(
    m: &mut lean_types::monad::CoreM<'_>,
    builtin: u8,
    full_names: u8,
    lean: Obj,
    widget: Obj,
    name: Obj,
    _leaf: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::core::rt::defaults::meta_context();
    let st = crate::core::rt::defaults::meta_state();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        crate::meta::imports::without_exporting(&mut m3, |mm| {
            widget_module_add_body(mm, builtin, decl, full_names, lean, widget, stx, kind, name)
        })
    });
    r
}

/// The `MetaM` part of `add` (`initFn._lam_2`): `ensureNoArgs`, global only, `e := toModule decl`
/// evaluated, the hash-collision warnings, then `declareBuiltin` of `addBuiltinModule` (builtin)
/// or `moduleRegistry.addEntry`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_3._@.Lean.Widget.UserWidget.1579414551._hygCtx._hyg.2",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn widget_module_add_body(
    m: &mut lean_types::monad::MetaM<'_>,
    builtin: u8,
    decl: Obj,
    full_names: u8,
    lean: Obj,
    widget: Obj,
    stx: Obj,
    kind: u8,
    name: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::expr::{Expr, ExprApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::lean::widget::types::ModuleApi as _;
    use lean_types::{BoxedApi as _, ProdApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let (builtin, full_names) = (builtin != 0, full_names != 0);
    let str_ = |o: &Obj| lean_obj::LString::cast_ref(o).as_str().to_owned();
    let (lean, widget) = (str_(&lean), str_(&widget));
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let attr = lean_types::init::prelude::Name::from_obj(name);
    let sm = |x: &str| {
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(x))
    };
    crate::env::attributes::ensure_no_args(
        m.inner_mut(),
        lean_types::init::prelude::Syntax::from_obj(stx),
    )?;
    if kind != 0 {
        return crate::meta::startup::throw_attr_must_be_global(m, &attr, kind);
    }
    let to_module = crate::core::rt::names::name(&[&lean, &widget, "ToModule", "toModule"]);
    let e = crate::meta::app_builder::mk_app_m(
        m,
        &to_module,
        &[Expr::r#const(decl.clone(), lean_types::List::nil())],
    )?;
    let module = crate::server::widget::user_widget::eval_module_unsafe_ported(m, e.clone())?;
    let hash = crate::server::widget::user_widget::Hash::new(module.javascript_hash());
    let env = m.env();
    if !builtin
        && crate::server::widget::user_widget::builtin_modules_ref()
            .get()
            .get(crate::server::widget::user_widget::cmp_hash, &hash)
            .is_some()
    {
        crate::core::rt::log::log_warning(
            m,
            sm(
                "A builtin widget module with the same hash (JS source code) was already registered.",
            ),
        )?;
    }
    if let Some(p) = crate::server::widget::user_widget::module_registry_state(env)
        .get(crate::server::widget::user_widget::cmp_hash, &hash)
        .cloned()
    {
        let msg = MessageData::compose(
            MessageData::compose(
                sm(
                    "A widget module with the same hash (JS source code) was already registered at ",
                ),
                crate::data::vocab::message_format::of_const_name_port(p.fst().clone(), full_names),
            ),
            sm("."),
        );
        crate::core::rt::log::log_warning(m, msg)?;
    }
    let env = m.env();
    if builtin {
        let h = Expr::r#const(decl.clone(), lean_types::List::nil());
        let value = crate::data::vocab::expr::mk_app_b(
            Expr::r#const(
                crate::core::rt::names::name(&[&lean, &widget, "addBuiltinModule"]),
                lean_types::List::nil(),
            ),
            crate::data::vocab::to_expr::name_to_expr_aux(decl.clone()),
            h,
        );
        crate::compiler_ir::compiler::init_attr::declare_builtin(m.inner_mut(), decl, value)?;
    } else {
        use lean_types::init::prelude::NameApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(
            crate::lean_globals::lean::widget::user_widget::MODULE_REGISTRY
                .get()
                .clone(),
        );
        let async_mode = ext.to_env_extension().async_mode().clone();
        let entry = lean_types::Prod::<crate::server::widget::user_widget::Hash, Obj>::new(
            hash,
            lean_types::Prod::<lean_types::init::prelude::Name, Expr>::new(decl, e).into_obj(),
        )
        .into_obj();
        let env = crate::env::environment::add_entry(
            ext,
            env,
            entry,
            &async_mode,
            lean_types::init::prelude::Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        );
        crate::meta::imports::meta_modify_env(m, |_| env);
    }
    Ok(Obj::boxed(0))
}

/// The attributes' default `erase` (`initFn._lam_0`, over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Widget.UserWidget.0.Lean.Widget.initFn._lam_1._@.Lean.Widget.UserWidget.1579414551._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn widget_module_attr_erase(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(m, &attr)
}

lean_obj::import! {
    pap fn widget_module_add(builtin: Obj, full_names: Obj, lean: Obj, widget: Obj, name: Obj, leaf: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed" / 12;
    pap fn widget_module_erase(name: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed" / 5;
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_server_instinhabitedrpcprocedure_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Server_instInhabitedRpcProcedure_default___lam__0___boxed" / 4;
        pap fn p_l_lean_widget_instrpcencodablegetwidgetsresponse_dec_00_x40_lean_widget_userwidget_577854155_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablegetwidgetsresponse_enc_00_x40_lean_widget_userwidget_577854155_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodablepanelwidgetinstance_dec_00_x40_lean_widget_userwidget_3433604829_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablepanelwidgetinstance_enc_00_x40_lean_widget_userwidget_3433604829_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodablePanelWidgetInstance_enc_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.instInhabitedRpcProcedure", module = "Lean.Server.Rpc.RequestHandling")] pub c_l_lean_server_instinhabitedrpcprocedure "Lean.Server.instInhabitedRpcProcedure" = { c_l_lean_server_instinhabitedrpcprocedure_default_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.instInhabitedRpcProcedure.default", module = "Lean.Server.Rpc.RequestHandling")] pub c_l_lean_server_instinhabitedrpcprocedure_default "Lean.Server.instInhabitedRpcProcedure.default" = { c_l_lean_server_instinhabitedrpcprocedure_default_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_instinhabitedrpcprocedure_default_closed_0 "Lean.Server.instInhabitedRpcProcedure.default._closed_0" = {
        obj(p_l_lean_server_instinhabitedrpcprocedure_default_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableGetWidgetsResponse", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_instrpcencodablegetwidgetsresponse "Lean.Widget.instRpcEncodableGetWidgetsResponse" = {
        let v1824_x_1 = obj(p_l_lean_widget_instrpcencodablegetwidgetsresponse_dec_00_x40_lean_widget_userwidget_577854155_hygctx_hyg_1_boxed_0());
        let v1824_x_2 = obj(p_l_lean_widget_instrpcencodablegetwidgetsresponse_enc_00_x40_lean_widget_userwidget_577854155_hygctx_hyg_1_0());
        ctor(0, [v1824_x_2.clone(), v1824_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodablePanelWidgetInstance", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_instrpcencodablepanelwidgetinstance "Lean.Widget.instRpcEncodablePanelWidgetInstance" = {
        let v1854_x_1 = obj(p_l_lean_widget_instrpcencodablepanelwidgetinstance_dec_00_x40_lean_widget_userwidget_3433604829_hygctx_hyg_1_boxed_0());
        let v1854_x_2 = obj(p_l_lean_widget_instrpcencodablepanelwidgetinstance_enc_00_x40_lean_widget_userwidget_3433604829_hygctx_hyg_1_0());
        ctor(0, [v1854_x_2.clone(), v1854_x_1.clone()], 0).finish()
    } }
}
