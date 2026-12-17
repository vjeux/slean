//! Lean module `Lean.Server.Test.Runner`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.GetGoToLocationParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
#[lean(field = "kind", get = kind, ty = crate::lean::server::go_to::GoToKind)]
#[lean(field = "info", get = info, ty = usize, via = crate::derive_hand::RpcRefJson)]
pub struct GetGoToLocationParams {
    #[lean(scalar = u8)]
    kind: crate::lean::server::go_to::GoToKind,
    info: usize,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.HighlightMatchesParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct HighlightMatchesParams {
    query: lean_obj::LString,
    msg: crate::lean::widget::tagged_text::TaggedText<MsgEmbed>,
}

#[lean_obj::lean_enum("Lean.Server.Test.Runner.Client.HighlightedMsgEmbed")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(ctor = "expr", variant = Expr, mk = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::expr(a0), fields(a0: crate::lean::widget::tagged_text::TaggedText<HighlightedSubexprInfo> = _))]
#[lean(ctor = "goal", variant = Goal, mk = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::goal(a0), fields(a0: InteractiveGoal = _))]
#[lean(ctor = "widget", variant = Widget, mk = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::widget(wi, alt), fields(wi: WidgetInstance = "wi", alt: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed> = "alt"))]
#[lean(ctor = "trace", variant = Trace, mk = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::trace(indent, cls, msg, collapsed, children), fields(indent: lean_obj::Nat = "indent", cls: crate::init::prelude::Name = "cls", msg: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed> = "msg", collapsed: bool = "collapsed", children: StrictOrLazy<lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>>, crate::Boxed<usize>> as StrictOrLazy<lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>>, crate::derive_hand::RpcRefBoxed> = "children"))]
#[lean(ctor = "highlighted", variant = Highlighted, mk = <HighlightedMsgEmbed as HighlightedMsgEmbedApi>::highlighted(), fields())]
pub enum HighlightedMsgEmbed {
    Expr(crate::lean::widget::tagged_text::TaggedText<HighlightedSubexprInfo>),
    Goal(InteractiveGoal),
    Widget {
        wi: WidgetInstance,
        alt: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>,
    },
    Trace {
        indent: lean_obj::Nat,
        cls: crate::init::prelude::Name,
        msg: crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>,
        collapsed: bool,
        children: StrictOrLazy<
            lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<HighlightedMsgEmbed>>,
            crate::Boxed<usize>,
        >,
    },
    Highlighted,
}

#[lean_obj::lean_enum("Lean.Server.Test.Runner.Client.HighlightedSubexprInfo")]
#[derive(LeanToJson, LeanFromJson)]
pub enum HighlightedSubexprInfo {
    Subexpr { info: SubexprInfo },
    Highlighted,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.Hyp")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Hyp {
    r#type: crate::lean::widget::tagged_text::TaggedText<SubexprInfo>,
    names: lean_obj::LArray<lean_obj::LString>,
    fvar_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
    #[lean("val?")]
    val_q: crate::Option<crate::lean::widget::tagged_text::TaggedText<SubexprInfo>>,
    #[lean("isInstance?")]
    is_instance_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isType?")]
    is_type_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isInserted?")]
    is_inserted_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isRemoved?")]
    is_removed_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.InfoPopup")]
#[derive(LeanToJson, LeanFromJson)]
pub struct InfoPopup {
    r#type: crate::Option<crate::lean::widget::tagged_text::TaggedText<SubexprInfo>>,
    expr_explicit: crate::Option<crate::lean::widget::tagged_text::TaggedText<SubexprInfo>>,
    doc: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.InteractiveGoal")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "hyps", get = to_interactive_goal_core.hyps, ty = lean_obj::LArray<Hyp>)]
#[lean(field = "type", get = to_interactive_goal_core.r#type, ty = crate::lean::widget::tagged_text::TaggedText<SubexprInfo>)]
#[lean(field = "ctx", get = to_interactive_goal_core.ctx, ty = usize, via = crate::derive_hand::RpcRefJson)]
#[lean(field = "userName?", get = user_name_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "goalPrefix", get = goal_prefix, ty = lean_obj::LString)]
#[lean(field = "mvarId", get = mvar_id, ty = crate::lean::expr::MVarId)]
#[lean(field = "isInserted?", get = is_inserted_q, ty = crate::Option<crate::Boxed<bool>>)]
#[lean(field = "isRemoved?", get = is_removed_q, ty = crate::Option<crate::Boxed<bool>>)]
#[lean(mk = <InteractiveGoal as InteractiveGoalApi>::mk(<InteractiveGoalCore as InteractiveGoalCoreApi>::mk(hyps, r#type, ctx), user_name_q, goal_prefix, mvar_id, is_inserted_q, is_removed_q))]
pub struct InteractiveGoal {
    to_interactive_goal_core: InteractiveGoalCore,
    #[lean("userName?")]
    user_name_q: crate::Option<lean_obj::LString>,
    goal_prefix: lean_obj::LString,
    mvar_id: crate::lean::expr::MVarId,
    #[lean("isInserted?")]
    is_inserted_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isRemoved?")]
    is_removed_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.InteractiveGoalCore")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "hyps", get = hyps, ty = lean_obj::LArray<Hyp>)]
#[lean(field = "type", get = r#type, ty = crate::lean::widget::tagged_text::TaggedText<SubexprInfo>)]
#[lean(field = "ctx", get = ctx, ty = usize, via = crate::derive_hand::RpcRefJson)]
pub struct InteractiveGoalCore {
    hyps: lean_obj::LArray<Hyp>,
    r#type: crate::lean::widget::tagged_text::TaggedText<SubexprInfo>,
    ctx: usize,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.InteractiveGoals", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct InteractiveGoals {
    goals: lean_obj::LArray<InteractiveGoal>,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.InteractiveTermGoal")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "hyps", get = to_interactive_goal_core.hyps, ty = lean_obj::LArray<Hyp>)]
#[lean(field = "type", get = to_interactive_goal_core.r#type, ty = crate::lean::widget::tagged_text::TaggedText<SubexprInfo>)]
#[lean(field = "ctx", get = to_interactive_goal_core.ctx, ty = usize, via = crate::derive_hand::RpcRefJson)]
#[lean(field = "range", get = range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(field = "term", get = term, ty = usize, via = crate::derive_hand::RpcRefJson)]
#[lean(mk = <InteractiveTermGoal as InteractiveTermGoalApi>::mk(<InteractiveGoalCore as InteractiveGoalCoreApi>::mk(hyps, r#type, ctx), range, term))]
pub struct InteractiveTermGoal {
    to_interactive_goal_core: InteractiveGoalCore,
    range: crate::lean::data::lsp::basic_aux::Range,
    term: usize,
}

#[lean_obj::lean_enum("Lean.Server.Test.Runner.Client.MsgEmbed")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(ctor = "expr", variant = Expr, mk = <MsgEmbed as MsgEmbedApi>::expr(a0), fields(a0: crate::lean::widget::tagged_text::TaggedText<SubexprInfo> = _))]
#[lean(ctor = "goal", variant = Goal, mk = <MsgEmbed as MsgEmbedApi>::goal(a0), fields(a0: InteractiveGoal = _))]
#[lean(ctor = "widget", variant = Widget, mk = <MsgEmbed as MsgEmbedApi>::widget(wi, alt), fields(wi: WidgetInstance = "wi", alt: crate::lean::widget::tagged_text::TaggedText<MsgEmbed> = "alt"))]
#[lean(ctor = "trace", variant = Trace, mk = <MsgEmbed as MsgEmbedApi>::trace(indent, cls, msg, collapsed, children), fields(indent: lean_obj::Nat = "indent", cls: crate::init::prelude::Name = "cls", msg: crate::lean::widget::tagged_text::TaggedText<MsgEmbed> = "msg", collapsed: bool = "collapsed", children: StrictOrLazy<lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<MsgEmbed>>, crate::Boxed<usize>> as StrictOrLazy<lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<MsgEmbed>>, crate::derive_hand::RpcRefBoxed> = "children"))]
pub enum MsgEmbed {
    Expr(crate::lean::widget::tagged_text::TaggedText<SubexprInfo>),
    Goal(InteractiveGoal),
    Widget {
        wi: WidgetInstance,
        alt: crate::lean::widget::tagged_text::TaggedText<MsgEmbed>,
    },
    Trace {
        indent: lean_obj::Nat,
        cls: crate::init::prelude::Name,
        msg: crate::lean::widget::tagged_text::TaggedText<MsgEmbed>,
        collapsed: bool,
        children: StrictOrLazy<
            lean_obj::LArray<crate::lean::widget::tagged_text::TaggedText<MsgEmbed>>,
            crate::Boxed<usize>,
        >,
    },
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.NormalizeState")]
pub struct NormalizeState {
    fresh_ptr: usize,
    known_ptrs:
        crate::lean_std::data::tree_map::basic::TreeMap<crate::Boxed<usize>, crate::Boxed<usize>>,
}

#[lean_obj::lean_enum("Lean.Server.Test.Runner.Client.StrictOrLazy")]
#[derive(LeanToJson, LeanFromJson)]
pub enum StrictOrLazy<T0, T1> {
    Strict(T0),
    Lazy(T1),
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.SubexprInfo")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "info", get = info, ty = usize, via = crate::derive_hand::RpcRefJson)]
#[lean(field = "subexprPos", get = subexpr_pos, ty = lean_obj::LString)]
#[lean(field = "diffStatus?", get = diff_status_q, ty = crate::Option<lean_obj::LString>)]
pub struct SubexprInfo {
    info: usize,
    subexpr_pos: lean_obj::LString,
    #[lean("diffStatus?")]
    diff_status_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.Client.WidgetInstance")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WidgetInstance {
    id: crate::init::prelude::Name,
    javascript_hash: u64,
    props: crate::lean::data::json::basic::Json,
}

#[lean_obj::lean_struct("Lean.Server.Test.Runner.RunnerState")]
pub struct RunnerState {
    uri: lean_obj::LString,
    synced: bool,
    rpc_session_id: crate::Option<crate::Boxed<u64>>,
    line_no: lean_obj::Nat,
    last_actual_line_no: lean_obj::Nat,
    pos: crate::lean::data::lsp::basic_aux::Position,
    method: lean_obj::LString,
    params: lean_obj::LString,
    version_no: lean_obj::Nat,
    request_no: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GetGoToLocationParams;
    pub struct HighlightMatchesParams;
    pub struct HighlightedMsgEmbed;
    pub struct HighlightedSubexprInfo;
    pub struct Hyp;
    pub struct InfoPopup;
    pub struct InteractiveGoal;
    pub struct InteractiveGoalCore;
    pub struct InteractiveGoals;
    pub struct InteractiveTermGoal;
    pub struct MsgEmbed;
    pub struct NormalizeState;
    pub struct StrictOrLazy<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct SubexprInfo;
    pub struct WidgetInstance;
    pub struct RunnerState;
}
