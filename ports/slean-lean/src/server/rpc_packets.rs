//! The derived `FromJson` and `ToJson` instances of the `RpcEncodablePacket` types that Lean
//! v4.37.0's `deriving RpcEncodable` handler (src/Lean/Server/Rpc/Deriving.lean, Copyright
//! Microsoft Corporation and the Lean FRO, Apache 2.0) makes in src/Lean/Widget/{Types,
//! UserWidget,InteractiveCode,InteractiveGoal,InteractiveDiagnostic}.lean and
//! src/Lean/Server/FileWorker/WidgetRequests.lean. Compiled code reads their instances
//! (`instFromJsonRpcEncodablePacket._@…`, closures over these functions) as globals.
//!
//! - A structure's packet holds each field's JSON (`Option Json` for an `Option` field): `toJson`
//!   is `Json.mkObj` of the fields in order, an `Option` field's key without its `?` and absent
//!   when `none` (`opt`); `fromJson?` reads each key back (`getObjValAs? j Json k`, the property or
//!   `null`; an absent or `null` `Option` field is `none`) and never fails. A packet with one
//!   field is that field (a trivial structure).
//! - An inductive's packet is tagged by its constructor: `{"expr": j}` for an argument without a
//!   user name, `{"widget": {"wi": …, "alt": …}}` for named ones, the nullary `"highlighted"`;
//!   `fromJson?` is `Json.getTag?` and `Json.parseCtorFields`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::derive::JsonRt;
use lean_types::derive_rpc::packet_opt;
use lean_types::init::prelude::{Except, ExceptApi as _};
use lean_types::lean::data::json::basic::{Json, JsonApi as _, JsonView};
use lean_types::prelude::*;

type Rt = crate::data::derive_rt::Rt;

/// A packet structure's field: its JSON key, and whether it is an `Option Json`.
type Field = (&'static str, bool);

/// A structure packet's `toJson`.
fn struct_to_json(p: &Obj, fields: &[Field]) -> Json {
    let c = p.ctor().expect("a packet structure");
    let mut pairs = Vec::new();
    for (i, &(k, opt)) in fields.iter().enumerate() {
        let v = c.field(i).clone();
        if opt {
            pairs.extend(packet_opt(k, LOption::<Json>::from_obj(v).get().cloned()));
        } else {
            pairs.push((LString::new(k), Json::from_obj(v)));
        }
    }
    Rt::mk_obj(pairs)
}

/// A structure packet's `fromJson?`.
fn struct_from_json(j: &Json, fields: &[Field]) -> Except<LString, Obj> {
    let vals: Vec<Obj> = fields
        .iter()
        .map(|&(k, opt)| {
            let v = Rt::get_obj_val_d(j, k);
            match (opt, v.view()) {
                (true, JsonView::Null) => LOption::<Json>::none().into_obj(),
                (true, _) => LOption::some(v).into_obj(),
                (false, _) => v.into_obj(),
            }
        })
        .collect();
    Except::ok(Obj::new_ctor_from(0, vals, &[]))
}

/// A one-field packet's `toJson` (the packet is its field).
fn single_to_json(k: &str, v: Json) -> Json {
    Rt::mk_obj(vec![(LString::new(k), v)])
}

/// The constructors of `MsgEmbed`'s packets, in order: their tags and named arguments
/// (`None`: one argument without a user name).
const MSG_EMBED: [(&str, usize, Option<&[&str]>); 4] = [
    ("expr", 1, None),
    ("goal", 1, None),
    ("widget", 2, Some(&["wi", "alt"])),
    (
        "trace",
        5,
        Some(&["indent", "cls", "msg", "collapsed", "children"]),
    ),
];

/// `MsgEmbed`'s packets' `toJson`; `highlighted` is the nullary constructor of WidgetRequests'.
fn msg_embed_to_json(p: &Obj) -> Json {
    let Some(c) = p.ctor() else {
        // `highlighted` (tag 4): `Json.str "highlighted"`.
        return Json::from_obj(
            Obj::new_ctor(3, [LString::new("highlighted").into_obj()], 0).finish(),
        );
    };
    let (tag, n, names) = MSG_EMBED[c.tag() as usize];
    let field = |i: usize| Json::from_obj(c.field(i).clone());
    let v = match names {
        None => field(0),
        Some(names) => Rt::mk_obj(
            names
                .iter()
                .take(n)
                .enumerate()
                .map(|(i, k)| (LString::new(k), field(i)))
                .collect(),
        ),
    };
    single_to_json(tag, v)
}

/// `MsgEmbed`'s packets' `fromJson?`; `highlighted` accepts the nullary constructor.
fn msg_embed_from_json(j: &Json, highlighted: bool) -> Except<LString, Obj> {
    let Some(tag) = Rt::get_tag_q(j) else {
        return Except::error(LString::new("no inductive tag found"));
    };
    if highlighted && tag.as_str() == "highlighted" {
        return Except::ok(Obj::boxed(4));
    }
    let Some(ctor) = MSG_EMBED.iter().position(|(t, _, _)| *t == tag.as_str()) else {
        return Except::error(LString::new("no inductive constructor matched"));
    };
    let (_, n, names) = MSG_EMBED[ctor];
    match Rt::parse_ctor_fields(j, tag.as_str(), n, names) {
        Ok(vals) => {
            // `vals[i]!` with `null` as the default.
            let fields: Vec<Obj> = (0..n)
                .map(|i| vals.get(i).cloned().unwrap_or_else(Json::null).into_obj())
                .collect();
            Except::ok(Obj::new_ctor_from(ctor as u8, fields, &[]))
        }
        Err(e) => Except::error(e),
    }
}

// ----- Lean.Widget.Types -----

const WIDGET_INSTANCE: &[Field] = &[("id", false), ("javascriptHash", false), ("props", false)];

/// `WidgetInstance`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.Types.3328362917._hygCtx._hyg.14"
)]
pub fn widget_instance_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, WIDGET_INSTANCE)
}

/// `WidgetInstance`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.Types.3328362917._hygCtx._hyg.36",
    boxed
)]
pub fn widget_instance_to_json(p: &Obj) -> Json {
    struct_to_json(p, WIDGET_INSTANCE)
}

// ----- Lean.Widget.UserWidget -----

const PANEL_WIDGET_INSTANCE: &[Field] = &[
    ("id", false),
    ("javascriptHash", false),
    ("props", false),
    ("range", true),
    ("name", true),
];

/// `PanelWidgetInstance`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.20"
)]
pub fn panel_widget_instance_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, PANEL_WIDGET_INSTANCE)
}

/// `PanelWidgetInstance`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.42",
    boxed
)]
pub fn panel_widget_instance_to_json(p: &Obj) -> Json {
    struct_to_json(p, PANEL_WIDGET_INSTANCE)
}

/// `GetWidgetsResponse`'s packet's derived `fromJson?` (one field, `widgets`).
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.10"
)]
pub fn get_widgets_response_from_json(j: Json) -> Except<LString, Json> {
    Except::ok(Rt::get_obj_val_d(&j, "widgets"))
}

/// `GetWidgetsResponse`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.32"
)]
pub fn get_widgets_response_to_json(p: Json) -> Json {
    single_to_json("widgets", p)
}

// ----- Lean.Widget.InteractiveCode -----

const SUBEXPR_INFO: &[Field] = &[("info", false), ("subexprPos", false), ("diffStatus", true)];

/// `SubexprInfo`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.15"
)]
pub fn subexpr_info_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, SUBEXPR_INFO)
}

/// `SubexprInfo`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.37",
    boxed
)]
pub fn subexpr_info_to_json(p: &Obj) -> Json {
    struct_to_json(p, SUBEXPR_INFO)
}

// ----- Lean.Widget.InteractiveGoal -----

const INTERACTIVE_HYPOTHESIS_BUNDLE: &[Field] = &[
    ("names", false),
    ("fvarIds", false),
    ("type", false),
    ("val", true),
    ("isInstance", true),
    ("isType", true),
    ("isInserted", true),
    ("isRemoved", true),
];

/// `InteractiveHypothesisBundle`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.29"
)]
pub fn interactive_hypothesis_bundle_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, INTERACTIVE_HYPOTHESIS_BUNDLE)
}

/// `InteractiveHypothesisBundle`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.51",
    boxed
)]
pub fn interactive_hypothesis_bundle_to_json(p: &Obj) -> Json {
    struct_to_json(p, INTERACTIVE_HYPOTHESIS_BUNDLE)
}

const INTERACTIVE_TERM_GOAL: &[Field] = &[
    ("hyps", false),
    ("type", false),
    ("ctx", false),
    ("range", false),
    ("term", false),
];

/// `InteractiveTermGoal`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.18"
)]
pub fn interactive_term_goal_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, INTERACTIVE_TERM_GOAL)
}

/// `InteractiveTermGoal`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.40",
    boxed
)]
pub fn interactive_term_goal_to_json(p: &Obj) -> Json {
    struct_to_json(p, INTERACTIVE_TERM_GOAL)
}

const INTERACTIVE_GOAL: &[Field] = &[
    ("hyps", false),
    ("type", false),
    ("ctx", false),
    ("userName", true),
    ("goalPrefix", false),
    ("mvarId", false),
    ("isInserted", true),
    ("isRemoved", true),
];

/// `InteractiveGoal`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.27"
)]
pub fn interactive_goal_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, INTERACTIVE_GOAL)
}

/// `InteractiveGoal`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.49",
    boxed
)]
pub fn interactive_goal_to_json(p: &Obj) -> Json {
    struct_to_json(p, INTERACTIVE_GOAL)
}

/// `InteractiveGoals`' packet's derived `fromJson?` (one field, `goals`).
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.10"
)]
pub fn interactive_goals_from_json(j: Json) -> Except<LString, Json> {
    Except::ok(Rt::get_obj_val_d(&j, "goals"))
}

/// `InteractiveGoals`' packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.32"
)]
pub fn interactive_goals_to_json(p: Json) -> Json {
    single_to_json("goals", p)
}

// ----- Lean.Widget.InteractiveDiagnostic -----

const DIAGNOSTIC_WITH: &[Field] = &[
    ("range", false),
    ("fullRange", true),
    ("severity", true),
    ("isSilent", true),
    ("code", true),
    ("source", true),
    ("message", false),
    ("tags", true),
    ("leanTags", true),
    ("relatedInformation", true),
    ("data", true),
];

/// `DiagnosticWith`'s packet's derived `fromJson?` (its `toJson` is in derive_rpc_generic.rs).
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.39"
)]
pub fn diagnostic_with_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, DIAGNOSTIC_WITH)
}

/// `MsgEmbed`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.37"
)]
pub fn msg_embed_packet_from_json(j: Json) -> Except<LString, Obj> {
    msg_embed_from_json(&j, false)
}

/// `MsgEmbed`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.68"
)]
pub fn msg_embed_packet_to_json(p: Obj) -> Json {
    msg_embed_to_json(&p)
}

// ----- Lean.Server.FileWorker.WidgetRequests -----

const MSG_TO_INTERACTIVE: &[Field] = &[("msg", false), ("indent", false)];

/// `MsgToInteractive`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.12"
)]
pub fn msg_to_interactive_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, MSG_TO_INTERACTIVE)
}

/// `MsgToInteractive`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.34"
)]
pub fn msg_to_interactive_to_json(p: Obj) -> Json {
    struct_to_json(&p, MSG_TO_INTERACTIVE)
}

const GET_GO_TO_LOCATION_PARAMS: &[Field] = &[("kind", false), ("info", false)];

/// `GetGoToLocationParams`' packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.12"
)]
pub fn get_go_to_location_params_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, GET_GO_TO_LOCATION_PARAMS)
}

/// `GetGoToLocationParams`' packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.34"
)]
pub fn get_go_to_location_params_to_json(p: Obj) -> Json {
    struct_to_json(&p, GET_GO_TO_LOCATION_PARAMS)
}

const HIGHLIGHT_MATCHES_PARAMS: &[Field] = &[("query", false), ("msg", false)];

/// `HighlightMatchesParams`' packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.12"
)]
pub fn highlight_matches_params_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, HIGHLIGHT_MATCHES_PARAMS)
}

/// `HighlightMatchesParams`' packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.34"
)]
pub fn highlight_matches_params_to_json(p: Obj) -> Json {
    struct_to_json(&p, HIGHLIGHT_MATCHES_PARAMS)
}

const INFO_POPUP: &[Field] = &[("type", false), ("exprExplicit", false), ("doc", false)];

/// `InfoPopup`'s packet's derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.14"
)]
pub fn info_popup_from_json(j: Json) -> Except<LString, Obj> {
    struct_from_json(&j, INFO_POPUP)
}

/// `InfoPopup`'s packet's derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.36",
    boxed
)]
pub fn info_popup_to_json(p: &Obj) -> Json {
    struct_to_json(p, INFO_POPUP)
}

/// The packet of WidgetRequests' `MsgEmbed` with highlights: its derived `fromJson?`.
#[lean_obj::lean_export(
    "Lean.Widget.instFromJsonRpcEncodablePacket.fromJson._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.39"
)]
pub fn highlighted_msg_embed_from_json(j: Json) -> Except<LString, Obj> {
    msg_embed_from_json(&j, true)
}

/// Its derived `toJson`.
#[lean_obj::lean_export(
    "Lean.Widget.instToJsonRpcEncodablePacket.toJson._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.70"
)]
pub fn highlighted_msg_embed_to_json(p: Obj) -> Json {
    msg_embed_to_json(&p)
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_types_3328362917_hygctx_hyg_14_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_14_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_types_3328362917_hygctx_hyg_36_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_Types_3328362917____hygCtx___hyg_36____boxed" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_20_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_20_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_10_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_42_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_42____boxed" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_32_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_32_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_15_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveCode_2818889736____hygCtx___hyg_15_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_37_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveCode_2818889736____hygCtx___hyg_37____boxed" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_27_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveGoal_1056429149____hygCtx___hyg_27_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_29_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveGoal_1924226853____hygCtx___hyg_29_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_10_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveGoal_2032952811____hygCtx___hyg_10_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_18_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveGoal_2427803292____hygCtx___hyg_18_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_49_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveGoal_1056429149____hygCtx___hyg_49____boxed" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_51_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveGoal_1924226853____hygCtx___hyg_51____boxed" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_32_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveGoal_2032952811____hygCtx___hyg_32_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_40_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveGoal_2427803292____hygCtx___hyg_40____boxed" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_37_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_37_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_17_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_39_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_39_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_68_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_68_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_41_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41____boxed" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_61_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_61____boxed" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_14_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Server_FileWorker_WidgetRequests_1691946469____hygCtx___hyg_14_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_12_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Server_FileWorker_WidgetRequests_3927793126____hygCtx___hyg_12_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_12_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Server_FileWorker_WidgetRequests_3934210649____hygCtx___hyg_12_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_12_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Server_FileWorker_WidgetRequests_433270988____hygCtx___hyg_12_" / 1;
        pap fn p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_39_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Server_FileWorker_WidgetRequests_433376973____hygCtx___hyg_39_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_36_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Server_FileWorker_WidgetRequests_1691946469____hygCtx___hyg_36____boxed" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_34_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Server_FileWorker_WidgetRequests_3927793126____hygCtx___hyg_34_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_34_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Server_FileWorker_WidgetRequests_3934210649____hygCtx___hyg_34_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_34_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Server_FileWorker_WidgetRequests_433270988____hygCtx___hyg_34_" / 1;
        pap fn p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_70_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Server_FileWorker_WidgetRequests_433376973____hygCtx___hyg_70_" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.Types.3328362917._hygCtx._hyg.19", module = "Lean.Widget.Types")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_types_3328362917_hygctx_hyg_19 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.Types.3328362917._hygCtx._hyg.19" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_types_3328362917_hygctx_hyg_19();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_types_3328362917_hygctx_hyg_19 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.Types.3328362917._hygCtx._hyg.19" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_types_3328362917_hygctx_hyg_14_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.Types.3328362917._hygCtx._hyg.42", module = "Lean.Widget.Types")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_types_3328362917_hygctx_hyg_42 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.Types.3328362917._hygCtx._hyg.42" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_types_3328362917_hygctx_hyg_42();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_types_3328362917_hygctx_hyg_42 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.Types.3328362917._hygCtx._hyg.42" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_types_3328362917_hygctx_hyg_36_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.25", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_25 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.25" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_25();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.15", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_15 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.15" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_15();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_25 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.25" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_20_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_15 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.15" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_10_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.48", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_48 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.48" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_48();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.38", module = "Lean.Widget.UserWidget")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_38 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.38" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_38();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_48 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.UserWidget.3273022877._hygCtx._hyg.48" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_userwidget_3273022877_hygctx_hyg_42_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_38 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.UserWidget.629054736._hygCtx._hyg.38" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_userwidget_629054736_hygctx_hyg_32_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.20", module = "Lean.Widget.InteractiveCode")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_20 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.20" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_20();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_20 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.20" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_15_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.43", module = "Lean.Widget.InteractiveCode")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_43 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.43" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_43();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_43 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveCode.2818889736._hygCtx._hyg.43" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivecode_2818889736_hygctx_hyg_37_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.32", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_32 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.32" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_32();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.34", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_34 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.34" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_34();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.15", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_15 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.15" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_15();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.23", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_23 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.23" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_23();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_32 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.32" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_27_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_34 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.34" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_29_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_15 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.15" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_10_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_23 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.23" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_18_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.55", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_55 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.55" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_55();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.57", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_57 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.57" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_57();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.38", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_38 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.38" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_38();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.46", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_46 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.46" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_46();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_55 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.1056429149._hygCtx._hyg.55" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_1056429149_hygctx_hyg_49_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_57 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.1924226853._hygCtx._hyg.57" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_1924226853_hygctx_hyg_51_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_38 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.2032952811._hygCtx._hyg.38" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_2032952811_hygctx_hyg_32_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_46 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveGoal.2427803292._hygCtx._hyg.46" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivegoal_2427803292_hygctx_hyg_40_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.51", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_51 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.51" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_51();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.24", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_24 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.24" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_24();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.44", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_44 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.44" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_44();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_51 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.51" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_37_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_24 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.24" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_17_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_44 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.44" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_39_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.83", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_83 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.83" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_83();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.49", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_49 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.49" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_49();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.67", module = "Lean.Widget.InteractiveDiagnostic")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_67 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.67" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_67();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_83 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.2315129857._hygCtx._hyg.83" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_2315129857_hygctx_hyg_68_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_49 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.29703178._hygCtx._hyg.49" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_29703178_hygctx_hyg_41_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_67 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Widget.InteractiveDiagnostic.3833933514._hygCtx._hyg.67" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_widget_interactivediagnostic_3833933514_hygctx_hyg_61_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.19", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_19 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.19" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_19();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.17", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.17" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_17();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.17", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.17" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_17();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.17", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.17" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_17();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.53", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instfromjsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_53 "Lean.Widget.instFromJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.53" = {
        let x_1 = c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_53();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_19 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.19" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_14_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.17" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_12_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.17" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_12_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_17 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.17" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_12_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instfromjsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_53 "Lean.Widget.instFromJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.53" = {
        let x_1 = obj(p_l_lean_widget_instfromjsonrpcencodablepacket_fromjson_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_39_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.42", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_42 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.42" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_42();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.40", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.40" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_40();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.40", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.40" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_40();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.40", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.40" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_40();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.85", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_insttojsonrpcencodablepacket_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_85 "Lean.Widget.instToJsonRpcEncodablePacket._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.85" = {
        let x_1 = c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_85();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_42 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.1691946469._hygCtx._hyg.42" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_1691946469_hygctx_hyg_36_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.3927793126._hygCtx._hyg.40" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_3927793126_hygctx_hyg_34_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.3934210649._hygCtx._hyg.40" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_3934210649_hygctx_hyg_34_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_40 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.433270988._hygCtx._hyg.40" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_433270988_hygctx_hyg_34_0());
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_insttojsonrpcencodablepacket_closed_0_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_85 "Lean.Widget.instToJsonRpcEncodablePacket._closed_0._@.Lean.Server.FileWorker.WidgetRequests.433376973._hygCtx._hyg.85" = {
        let x_1 = obj(p_l_lean_widget_insttojsonrpcencodablepacket_tojson_00_x40_lean_server_fileworker_widgetrequests_433376973_hygctx_hyg_70_0());
        x_1
    } }
}
