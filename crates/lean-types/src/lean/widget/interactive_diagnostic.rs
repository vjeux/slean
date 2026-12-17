//! Lean module `Lean.Widget.InteractiveDiagnostic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Widget.LazyTraceChildren")]
pub struct LazyTraceChildren {
    indent: lean_obj::Nat,
    children: lean_obj::LArray<
        crate::lean::server::rpc::basic::WithRpcRef<crate::lean::message::MessageData>,
    >,
}

#[lean_obj::lean_enum("Lean.Widget.MsgEmbed")]
#[derive(LeanInhabited, LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableMsgEmbed._@.Lean.Widget.InteractiveDiagnostic.1765450820._hygCtx._hyg.1"
))]
#[lean(default = <MsgEmbed as MsgEmbedApi>::expr(<crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo> as crate::lean::widget::tagged_text::TaggedTextApi<crate::lean::widget::interactive_code::SubexprInfo>>::text(lean_obj::LString::new(""))))]
pub enum MsgEmbed {
    Expr(
        crate::lean::widget::tagged_text::TaggedText<
            crate::lean::widget::interactive_code::SubexprInfo,
        >,
    ),
    Goal(crate::lean::widget::interactive_goal::InteractiveGoal),
    Widget {
        wi: crate::lean::widget::types::WidgetInstance,
        alt: crate::lean::widget::tagged_text::TaggedText<MsgEmbed>,
    },
    Trace {
        indent: lean_obj::Nat,
        cls: crate::init::prelude::Name,
        msg: crate::lean::widget::tagged_text::TaggedText<MsgEmbed>,
        collapsed: bool,
        children: StrictOrLazy<
            lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<MsgEmbed>>,
            crate::lean::server::rpc::basic::WithRpcRef<LazyTraceChildren>,
        >,
    },
}

#[lean_obj::lean_enum(
    "Lean.Widget.RpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1"
)]
#[lean(skip(Elim))]
pub enum _2157017296_hygCtx_hyg1 {
    Strict(crate::lean::data::json::basic::Json),
    Lazy(crate::lean::data::json::basic::Json),
}

#[lean_obj::lean_struct(
    "Lean.Widget.RpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2989700264._hygCtx._hyg.2"
)]
pub struct _2 {
    range: crate::lean::data::json::basic::Json,
    #[lean("fullRange?")]
    full_range_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("severity?")]
    severity_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("isSilent?")]
    is_silent_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("code?")]
    code_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("source?")]
    source_q: crate::Option<crate::lean::data::json::basic::Json>,
    message: crate::lean::data::json::basic::Json,
    #[lean("tags?")]
    tags_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("leanTags?")]
    lean_tags_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("relatedInformation?")]
    related_information_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_enum("Lean.Widget.StrictOrLazy")]
#[derive(LeanRpcEncodable)]
pub enum StrictOrLazy<T0, T1> {
    Strict(T0),
    Lazy(T1),
}

#[lean_obj::lean_enum("_private.Lean.Widget.InteractiveDiagnostic.0.Lean.Widget.EmbedFmt")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Widget.instInhabitedEmbedFmt"))]
#[lean(default = <EmbedFmt as EmbedFmtApi>::trace(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::data::format::basic::Format as crate::derive::Inhabited>::default_value(), false, <StrictOrLazy<lean_obj::LArray<crate::init::data::format::basic::Format>, lean_obj::LArray<crate::lean::message::MessageData>> as StrictOrLazyApi<lean_obj::LArray<crate::init::data::format::basic::Format>, lean_obj::LArray<crate::lean::message::MessageData>>>::strict(<lean_obj::LArray<crate::init::data::format::basic::Format>>::new())))]
pub enum EmbedFmt {
    Code {
        ctx: crate::lean::elab::info_tree::types::ContextInfo,
        infos: crate::lean_std::data::tree_map::basic::TreeMap<
            lean_obj::Nat,
            crate::lean::elab::info_tree::types::Info,
        >,
    },
    Goal {
        ctx: crate::lean::elab::info_tree::types::ContextInfo,
        lctx: crate::lean::local_context::LocalContext,
        g: crate::lean::expr::MVarId,
    },
    Widget {
        wi: crate::lean::widget::types::WidgetInstance,
        alt: crate::init::data::format::basic::Format,
    },
    Trace {
        cls: crate::init::prelude::Name,
        msg: crate::init::data::format::basic::Format,
        collapsed: bool,
        children: StrictOrLazy<
            lean_obj::LArray<crate::init::data::format::basic::Format>,
            lean_obj::LArray<crate::lean::message::MessageData>,
        >,
    },
    IgnoreTags,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LazyTraceChildren;
    pub struct MsgEmbed;
    pub struct _2157017296_hygCtx_hyg1;
    pub struct _2;
    pub struct StrictOrLazy<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct EmbedFmt;
}
