//! Lean module `Lean.Server.FileWorker.WidgetRequests`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Widget.GetGoToLocationParams")]
#[derive(LeanRpcEncodable)]
#[lean(
    inst(
        RpcEncodable = "Lean.Widget.instRpcEncodableGetGoToLocationParams._@.Lean.Server.FileWorker.WidgetRequests.1564534894._hygCtx._hyg.1"
    ),
    borrowed(RpcEncodable)
)]
pub struct GetGoToLocationParams {
    #[lean(scalar = u8)]
    kind: crate::lean::server::go_to::GoToKind,
    info: crate::lean::server::rpc::basic::WithRpcRef<
        crate::lean::elab::info_tree::util::InfoWithCtx,
    >,
}

#[lean_obj::lean_struct("Lean.Widget.GetInteractiveDiagnosticsParams", trivial)]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <GetInteractiveDiagnosticsParams as GetInteractiveDiagnosticsParamsApi>::mk(<crate::Option<crate::lean::data::lsp::extra::LineRange> as crate::OptionApi<_>>::none()))]
pub struct GetInteractiveDiagnosticsParams {
    #[lean("lineRange?")]
    line_range_q: crate::Option<crate::lean::data::lsp::extra::LineRange>,
}

#[lean_obj::lean_struct("Lean.Widget.HighlightMatchesParams")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableHighlightMatchesParams._@.Lean.Server.FileWorker.WidgetRequests.4177755762._hygCtx._hyg.1"
))]
pub struct HighlightMatchesParams {
    query: lean_obj::LString,
    msg: crate::lean::widget::tagged_text::TaggedText<
        crate::lean::widget::interactive_diagnostic::MsgEmbed,
    >,
}

#[lean_obj::lean_enum("Lean.Widget.HighlightedMsgEmbed")]
#[derive(LeanInhabited, LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableHighlightedMsgEmbed._@.Lean.Server.FileWorker.WidgetRequests.2377472685._hygCtx._hyg.1"
))]
#[lean(default = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::expr(<crate::lean::widget::tagged_text::TaggedText<HighlightedSubexprInfo> as crate::lean::widget::tagged_text::TaggedTextApi<HighlightedSubexprInfo>>::text(lean_obj::LString::new(""))))]
pub enum HighlightedMsgEmbed {
    Expr(crate::lean::widget::tagged_text::TaggedText<HighlightedSubexprInfo>),
    Goal(crate::lean::widget::interactive_goal::InteractiveGoal),
    Widget {
        wi: crate::lean::widget::types::WidgetInstance,
        alt: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>,
    },
    Trace {
        indent: lean_obj::Nat,
        cls: crate::init::prelude::Name,
        msg: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>,
        collapsed: bool,
        children: crate::lean::widget::interactive_diagnostic::StrictOrLazy<
            lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>>,
            crate::lean::server::rpc::basic::WithRpcRef<
                crate::lean::widget::interactive_diagnostic::LazyTraceChildren,
            >,
        >,
    },
    Highlighted,
}

#[lean_obj::lean_enum("Lean.Widget.HighlightedSubexprInfo")]
pub enum HighlightedSubexprInfo {
    Subexpr {
        info: crate::lean::widget::interactive_code::SubexprInfo,
    },
    Highlighted,
}

#[lean_obj::lean_struct("Lean.Widget.InfoPopup")]
#[derive(LeanInhabited, LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableInfoPopup._@.Lean.Server.FileWorker.WidgetRequests.2734021171._hygCtx._hyg.1"
))]
#[lean(default = <InfoPopup as InfoPopupApi>::mk(<crate::Option<crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()))]
pub struct InfoPopup {
    r#type: crate::Option<
        crate::lean::widget::tagged_text::TaggedText<
            crate::lean::widget::interactive_code::SubexprInfo,
        >,
    >,
    expr_explicit: crate::Option<
        crate::lean::widget::tagged_text::TaggedText<
            crate::lean::widget::interactive_code::SubexprInfo,
        >,
    >,
    doc: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Widget.MsgToInteractive")]
#[derive(LeanInhabited, LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableMsgToInteractive._@.Lean.Server.FileWorker.WidgetRequests.1923616455._hygCtx._hyg.1"
))]
#[lean(default = <MsgToInteractive as MsgToInteractiveApi>::mk(<crate::lean::server::rpc::basic::WithRpcRef<crate::lean::message::MessageData> as crate::lean::server::rpc::basic::WithRpcRefApi<crate::lean::message::MessageData>>::mk(<crate::lean::message::MessageData as crate::derive::Inhabited>::default_value(), 0usize), lean_obj::Nat::from_u64(0)))]
pub struct MsgToInteractive {
    msg: crate::lean::server::rpc::basic::WithRpcRef<crate::lean::message::MessageData>,
    indent: lean_obj::Nat,
}

#[lean_obj::lean_struct("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.Highlighted")]
pub struct Highlighted {
    msg: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>,
    is_highlighted: bool,
    is_trace: bool,
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.TaggedTextHighlightState"
)]
pub struct TaggedTextHighlightState {
    query: lean_obj::LString,
    ms: lean_obj::LArray<crate::init::prelude::PosRaw>,
    p: crate::init::prelude::PosRaw,
    any_highlight: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GetGoToLocationParams;
    pub struct GetInteractiveDiagnosticsParams;
    pub struct HighlightMatchesParams;
    pub struct HighlightedMsgEmbed;
    pub struct HighlightedSubexprInfo;
    pub struct InfoPopup;
    pub struct MsgToInteractive;
    pub struct Highlighted;
    pub struct TaggedTextHighlightState;
}
