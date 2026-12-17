//! Lean module `Lean.Widget.InteractiveGoal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Widget.InteractiveGoal")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableInteractiveGoal._@.Lean.Widget.InteractiveGoal.3114798910._hygCtx._hyg.1"
))]
#[lean(field = "hyps", get = to_interactive_goal_core.hyps, ty = lean_obj::LArray<InteractiveHypothesisBundle>)]
#[lean(field = "type", get = to_interactive_goal_core.r#type, ty = crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo>)]
#[lean(field = "ctx", get = to_interactive_goal_core.ctx, ty = crate::lean::server::rpc::basic::WithRpcRef<crate::lean::elab::info_tree::types::ContextInfo>)]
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

#[lean_obj::lean_struct("Lean.Widget.InteractiveGoalCore")]
pub struct InteractiveGoalCore {
    hyps: lean_obj::LArray<InteractiveHypothesisBundle>,
    r#type: crate::lean::widget::tagged_text::TaggedText<
        crate::lean::widget::interactive_code::SubexprInfo,
    >,
    ctx: crate::lean::server::rpc::basic::WithRpcRef<
        crate::lean::elab::info_tree::types::ContextInfo,
    >,
}

#[lean_obj::lean_struct("Lean.Widget.InteractiveGoals", trivial)]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableInteractiveGoals._@.Lean.Widget.InteractiveGoal.1490754142._hygCtx._hyg.1"
))]
pub struct InteractiveGoals {
    goals: lean_obj::LArray<InteractiveGoal>,
}

#[lean_obj::lean_struct("Lean.Widget.InteractiveHypothesisBundle")]
#[derive(LeanInhabited, LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableInteractiveHypothesisBundle._@.Lean.Widget.InteractiveGoal.562241082._hygCtx._hyg.1"
))]
#[lean(default = <InteractiveHypothesisBundle as InteractiveHypothesisBundleApi>::mk(<lean_obj::LArray<lean_obj::LString>>::new(), <lean_obj::LArray<crate::lean::expr::FVarId>>::new(), <crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo> as crate::lean::widget::tagged_text::TaggedTextApi<crate::lean::widget::interactive_code::SubexprInfo>>::text(lean_obj::LString::new("")), <crate::Option<crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo>> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<bool>> as crate::OptionApi<_>>::none()))]
pub struct InteractiveHypothesisBundle {
    names: lean_obj::LArray<lean_obj::LString>,
    fvar_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
    r#type: crate::lean::widget::tagged_text::TaggedText<
        crate::lean::widget::interactive_code::SubexprInfo,
    >,
    #[lean("val?")]
    val_q: crate::Option<
        crate::lean::widget::tagged_text::TaggedText<
            crate::lean::widget::interactive_code::SubexprInfo,
        >,
    >,
    #[lean("isInstance?")]
    is_instance_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isType?")]
    is_type_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isInserted?")]
    is_inserted_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isRemoved?")]
    is_removed_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Widget.InteractiveTermGoal")]
#[derive(LeanRpcEncodable)]
#[lean(inst(
    RpcEncodable = "Lean.Widget.instRpcEncodableInteractiveTermGoal._@.Lean.Widget.InteractiveGoal.2553565095._hygCtx._hyg.1"
))]
#[lean(field = "hyps", get = to_interactive_goal_core.hyps, ty = lean_obj::LArray<InteractiveHypothesisBundle>)]
#[lean(field = "type", get = to_interactive_goal_core.r#type, ty = crate::lean::widget::tagged_text::TaggedText<crate::lean::widget::interactive_code::SubexprInfo>)]
#[lean(field = "ctx", get = to_interactive_goal_core.ctx, ty = crate::lean::server::rpc::basic::WithRpcRef<crate::lean::elab::info_tree::types::ContextInfo>)]
#[lean(field = "range", get = range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(field = "term", get = term, ty = crate::lean::server::rpc::basic::WithRpcRef<crate::lean::elab::info_tree::types::TermInfo>)]
#[lean(mk = <InteractiveTermGoal as InteractiveTermGoalApi>::mk(<InteractiveGoalCore as InteractiveGoalCoreApi>::mk(hyps, r#type, ctx), range, term))]
pub struct InteractiveTermGoal {
    to_interactive_goal_core: InteractiveGoalCore,
    range: crate::lean::data::lsp::basic_aux::Range,
    term:
        crate::lean::server::rpc::basic::WithRpcRef<crate::lean::elab::info_tree::types::TermInfo>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InteractiveGoal;
    pub struct InteractiveGoalCore;
    pub struct InteractiveGoals;
    pub struct InteractiveHypothesisBundle;
    pub struct InteractiveTermGoal;
}
