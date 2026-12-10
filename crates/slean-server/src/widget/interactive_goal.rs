//! Port of `Lean.Widget.InteractiveGoal` (`src/Lean/Widget/InteractiveGoal.lean`): tactic-mode
//! and term-mode goals with embedded `CodeWithInfos`. The instances are built here;
//! the functions `deriving RpcEncodable` generated stay compiled. `withGoalCtx` is here twice:
//! over the caller's dictionaries, and at `MetaM` for `goalToInteractive`.

use crate::server::rpc::basic::with_rpc_ref_mk;
use crate::support;
use crate::widget::interactive_code::pp_expr_tagged;
use crate::widget::tagged_text::strip_tags;
use lean_calls::init::prelude as prelude_calls;
use lean_calls::lean::expr as expr_calls;
use lean_calls::lean::local_context as lctx_calls;
use lean_calls::lean::meta::pp_goal as pp_goal_calls;
use lean_calls::lean::metavar_context as mctx_calls;
use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatView};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::elab::info_tree::types::ContextInfo;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::hygiene::NameSanitizerState;
use lean_types::lean::local_context::{LocalContext, LocalDeclKind, LocalDeclView};
use lean_types::lean::metavar_context::{MetavarDecl, MetavarKind};
use lean_types::lean::pretty_printer::delaborator::basic::OmissionReason;
use lean_types::lean::server::rpc::basic::WithRpcRef;
use lean_types::lean::widget::interactive_code::SubexprInfo;
use lean_types::lean::widget::interactive_goal::{
    InteractiveGoal, InteractiveGoalCore, InteractiveGoals, InteractiveHypothesisBundle,
    InteractiveTermGoal,
};
use lean_types::lean::widget::tagged_text::TaggedText;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption, Prod};
use slean_meta::basic::MetaOps;
use slean_meta::synth_instance::throw_error;

type CodeWithInfos = TaggedText<SubexprInfo>;

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

fn is_nil(f: &Format) -> bool {
    matches!(f.view(), FormatView::Nil)
}

fn strip(c: &CodeWithInfos) -> LString {
    strip_tags(TaggedText::from_obj(c.clone().into_obj()))
}

/// `Lean.Widget.InteractiveGoalCore.pretty g userName? goalPrefix`: the goal as `case`, the
/// hypotheses one per line and the target after `goalPrefix`.
pub fn interactive_goal_core_pretty(
    g: InteractiveGoalCore,
    user_name_q: LOption<LString>,
    goal_prefix: LString,
) -> Format {
    // `let indent := 2`.
    let indent = || Int::from_i64(2);
    let mut ret = match user_name_q.get() {
        // `f!"case {userName}"`.
        Some(user_name) => app(text("case "), Format::text(user_name.clone())),
        None => Format::nil(),
    };
    let anonymous = support::name_to_string(&Name::anonymous());
    for hyp in g.hyps().iter() {
        ret = interactive_goal_core_pretty_add_line(ret);
        let names: Vec<&str> = hyp
            .names()
            .iter()
            .map(|n| n.as_str())
            .filter(|n| *n != anonymous.as_str())
            .collect();
        let names = names.join(" ");
        let ty = Format::text(strip(hyp.r#type()));
        let line_nest = |t: Format| Format::nest(indent(), app(Format::line(), t));
        if names.is_empty() {
            // `Format.group f!":{Format.nest indent (Format.line ++ hyp.type.stripTags)}"`.
            ret = app(
                ret,
                Format::group(app(text(":"), line_nest(ty)), FlattenBehavior::AllOrNone),
            );
        } else {
            match hyp.val_q().get() {
                Some(val) => {
                    // `f!"{names} : {hyp.type.stripTags} :={Format.nest indent (Format.line ++
                    // val.stripTags)}"`.
                    let f = app(
                        app(app(app(text(&names), text(" : ")), ty), text(" :=")),
                        line_nest(Format::text(strip(val))),
                    );
                    ret = app(ret, Format::group(f, FlattenBehavior::AllOrNone));
                }
                None => {
                    // `f!"{names} :{Format.nest indent (Format.line ++ hyp.type.stripTags)}"`.
                    let f = app(app(text(&names), text(" :")), line_nest(ty));
                    ret = app(ret, Format::group(f, FlattenBehavior::AllOrNone));
                }
            }
        }
    }
    ret = interactive_goal_core_pretty_add_line(ret);
    // `f!"{goalPrefix}{Format.nest indent g.type.stripTags}"`.
    let tgt = Format::nest(indent(), Format::text(strip(g.r#type())));
    app(ret, app(Format::text(goal_prefix), tgt))
}

/// `Lean.Widget.InteractiveGoalCore.pretty.addLine fmt`: `fmt ++ Format.line` unless `fmt` is nil.
pub fn interactive_goal_core_pretty_add_line(fmt: Format) -> Format {
    if is_nil(&fmt) {
        fmt
    } else {
        app(fmt, Format::line())
    }
}

/// `Lean.Widget.InteractiveGoal.pretty g`.
pub fn interactive_goal_pretty(g: InteractiveGoal) -> Format {
    interactive_goal_core_pretty(
        g.to_interactive_goal_core().clone(),
        g.user_name_q().clone(),
        g.goal_prefix().clone(),
    )
}

/// `Lean.Widget.InteractiveTermGoal.pretty g`: with no case name and `⊢ `.
pub fn interactive_term_goal_pretty(g: InteractiveTermGoal) -> Format {
    static PREFIX: LeanLazy<LString> = LeanLazy::new(|| LString::new("⊢ "));
    interactive_goal_core_pretty(
        g.to_interactive_goal_core().clone(),
        LOption::none(),
        PREFIX.get().clone(),
    )
}

/// `Lean.Widget.InteractiveGoals.append l r`.
pub fn interactive_goals_append(l: InteractiveGoals, r: &InteractiveGoals) -> InteractiveGoals {
    let mut goals: Vec<InteractiveGoal> = l.goals().iter().cloned().collect();
    goals.extend(r.goals().iter().cloned());
    InteractiveGoals::mk(LArray::from_vec(goals))
}

/// `PrettyPrinter.Delaborator.omission reason` as a `Delab` closure.
fn omission_delab(reason: OmissionReason) -> Obj {
    omission_pap(reason.into_obj()).into_obj()
}

lean_obj::import! {
    /// `Lean.PrettyPrinter.Delaborator.omission reason`, partially applied: a `Delab`.
    pap fn omission_pap(reason: Obj) -> Closure = "l_Lean_PrettyPrinter_Delaborator_omission___boxed" / 8;
    /// `Lean.PrettyPrinter.Delaborator.delab` as a `Delab` closure.
    pap fn delab_pap() -> Closure = "l_Lean_PrettyPrinter_Delaborator_delab___boxed" / 7;
}

/// `Lean.Widget.addInteractiveHypothesisBundle hyps ids type value? tactic` (MetaM): `hyps` with
/// the bundle of the variables `ids` of type `type` (and value `value?`) pushed.
pub fn add_interactive_hypothesis_bundle(
    m: &mut MetaM<'_>,
    hyps: LArray<InteractiveHypothesisBundle>,
    ids: LArray<Prod<LString, FVarId>>,
    r#type: Expr,
    value_q: LOption<Expr>,
    tactic: bool,
) -> Result<LArray<InteractiveHypothesisBundle>, Exception> {
    if ids.is_empty() {
        static MSG: LeanLazy<lean_types::lean::message::MessageData> = LeanLazy::new(|| {
            support::msg("Can only add a nonzero number of ids as an InteractiveHypothesisBundle.")
        });
        return throw_error(m, MSG.get().clone());
    }
    let fvar_ids: LArray<FVarId> = ids.iter().map(|p| p.snd().clone()).collect();
    let names: LArray<LString> = ids.iter().map(|p| p.fst().clone()).collect();
    let ty = pp_expr_tagged(m, r#type.clone(), default_delab())?;
    let val = match value_q.get() {
        Some(v) => LOption::some(add_interactive_hypothesis_bundle_pp_let_value_expr_tagged(
            m,
            tactic,
            v.clone(),
        )?),
        None => LOption::none(),
    };
    let is_instance = if m.is_class(r#type.clone())?.is_some() {
        LOption::some(Boxed::new(true))
    } else {
        LOption::none()
    };
    let is_type = if matches!(m.instantiate_mvars(r#type).view(), ExprView::Sort { .. }) {
        LOption::some(Boxed::new(true))
    } else {
        LOption::none()
    };
    Ok(hyps.push(InteractiveHypothesisBundle::mk(
        names,
        fvar_ids,
        ty,
        val,
        is_instance,
        is_type,
        LOption::none(),
        LOption::none(),
    )))
}

/// `Delaborator.delab`, the default delaborator of `ppExprTagged`.
pub(crate) fn default_delab() -> Obj {
    static D: LeanLazy<Obj> = LeanLazy::new(|| delab_pap().into_obj());
    D.get().clone()
}

/// `Lean.Widget.addInteractiveHypothesisBundle.ppLetValueExprTagged tactic value` (MetaM): the
/// value, or an omission when `ppGoal.shouldShowLetValue` says to hide it.
pub fn add_interactive_hypothesis_bundle_pp_let_value_expr_tagged(
    m: &mut MetaM<'_>,
    tactic: bool,
    value: Expr,
) -> Result<CodeWithInfos, Exception> {
    if pp_goal_calls::should_show_let_value(m, tactic, &value)? {
        pp_expr_tagged(m, value, default_delab())
    } else {
        let reason = if tactic {
            "Value omitted since `pp.showLetValues` is false and the expression's depth exceeds both `pp.showLetValues.tactic.threshold` and `pp.showLetValues.threshold`."
        } else {
            "Value omitted since `pp.showLetValues` is false and the expression's depth exceeds `pp.showLetValues.threshold`."
        };
        let reason = OmissionReason::string(LString::new(reason));
        pp_expr_tagged(m, value, omission_delab(reason))
    }
}

/// `withGoalCtx goal action` at `MetaM`: `action` under the goal's local context (its names
/// sanitized) and local instances.
pub(crate) fn with_goal_ctx<R>(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    action: impl FnOnce(&mut MetaM<'_>, LocalContext, MetavarDecl) -> Result<R, Exception>,
) -> Result<R, Exception> {
    let Some(mvar_decl) = mctx_calls::find_decl_q(&m.mctx(), goal).get().cloned() else {
        // `throwError "unknown goal {goal.name}"`.
        let msg = lean_types::lean::message::MessageData::compose(
            support::msg("unknown goal "),
            lean_calls::lean::message::of_name(goal.name().clone()),
        );
        return throw_error(m, msg);
    };
    let lctx = sanitize_names(mvar_decl.lctx().clone(), m.options().clone());
    let insts = mvar_decl.local_instances().clone();
    m.with_local_context(lctx.clone(), insts, |m| action(m, lctx, mvar_decl))
}

/// `lctx.sanitizeNames.run' { options := opts }`.
pub(crate) fn sanitize_names(
    lctx: LocalContext,
    opts: lean_types::lean::data::options::Options,
) -> LocalContext {
    let st = NameSanitizerState::mk(
        opts,
        lean_containers::tree_map::raw::empty(),
        lean_containers::tree_map::raw::empty(),
    );
    let r = Prod::<LocalContext, Obj>::from_obj(lctx_calls::sanitize_names(lctx, st));
    r.fst().clone()
}

/// `pp.auxDecls` and `pp.implementationDetailHyps` (registered in `Lean.Meta.PPGoal`, default
/// `false`).
fn pp_names() -> (&'static Name, &'static Name) {
    static AUX: LeanLazy<Name> = LeanLazy::new(|| support::name(&["pp", "auxDecls"]));
    static IMPL: LeanLazy<Name> =
        LeanLazy::new(|| support::name(&["pp", "implementationDetailHyps"]));
    (AUX.get(), IMPL.get())
}

/// `Lean.Widget.goalToInteractive mvarId` (MetaM): `Meta.ppGoal` keeping the subexpression
/// information, hypotheses of equal types bundled.
pub fn goal_to_interactive(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
) -> Result<InteractiveGoal, Exception> {
    let (aux, impl_) = pp_names();
    let pp_aux_decls = support::get_bool(m.options(), aux, false);
    let pp_impl_detail_hyps = support::get_bool(m.options(), impl_, false);
    let goal = mvar_id.clone();
    with_goal_ctx(m, &goal, move |m, lctx, mvar_decl| {
        // See `Lean.Meta.ppGoal` about this synthetic opaque heuristic.
        let tactic = mvar_decl.kind() == MetavarKind::SyntheticOpaque;
        let push_pending = |m: &mut MetaM<'_>,
                            ids: &[Prod<LString, FVarId>],
                            type_q: &Option<Expr>,
                            hyps: LArray<InteractiveHypothesisBundle>|
         -> Result<LArray<InteractiveHypothesisBundle>, Exception> {
            if ids.is_empty() {
                return Ok(hyps);
            }
            match type_q {
                None => Ok(hyps),
                Some(ty) => add_interactive_hypothesis_bundle(
                    m,
                    hyps,
                    LArray::from_vec(ids.to_vec()),
                    ty.clone(),
                    LOption::none(),
                    false,
                ),
            }
        };
        let mut var_names: Vec<Prod<LString, FVarId>> = Vec::new();
        let mut prev_type: Option<Expr> = None;
        let mut hyps: LArray<InteractiveHypothesisBundle> = LArray::new();
        for local_decl in support::lctx_decls(&lctx) {
            let (kind, is_aux) = match local_decl.view() {
                LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => {
                    (kind, kind == LocalDeclKind::AuxDecl)
                }
                _ => unreachable!(),
            };
            let is_impl_detail = kind != LocalDeclKind::Default;
            if (!pp_aux_decls && is_aux) || (!pp_impl_detail_hyps && is_impl_detail) {
                continue;
            }
            match local_decl.view() {
                LocalDeclView::Cdecl {
                    fvar_id,
                    user_name,
                    r#type,
                    ..
                }
                | LocalDeclView::Ldecl {
                    fvar_id,
                    user_name,
                    r#type,
                    nondep: true,
                    ..
                } => {
                    // `withGoalCtx` sanitized the names, so `toString` suffices.
                    let var_name = support::name_to_string(user_name);
                    let ty = m.instantiate_mvars(r#type.clone());
                    let same = match &prev_type {
                        None => true,
                        Some(p) => expr_calls::eqv(p, &ty),
                    };
                    if same {
                        var_names.push(Prod::new(var_name, fvar_id.clone()));
                    } else {
                        hyps = push_pending(m, &var_names, &prev_type, hyps)?;
                        var_names = vec![Prod::new(var_name, fvar_id.clone())];
                    }
                    prev_type = Some(ty);
                }
                LocalDeclView::Ldecl {
                    fvar_id,
                    user_name,
                    r#type,
                    value,
                    ..
                } => {
                    let var_name = support::name_to_string(user_name);
                    hyps = push_pending(m, &var_names, &prev_type, hyps)?;
                    let ty = m.instantiate_mvars(r#type.clone());
                    let val = m.instantiate_mvars(value.clone());
                    hyps = add_interactive_hypothesis_bundle(
                        m,
                        hyps,
                        LArray::from_vec(vec![Prod::new(var_name, fvar_id.clone())]),
                        ty,
                        LOption::some(val),
                        tactic,
                    )?;
                    var_names = Vec::new();
                    prev_type = None;
                }
                _ => unreachable!(),
            }
        }
        hyps = push_pending(m, &var_names, &prev_type, hyps)?;
        let goal_tp = m.instantiate_mvars(mvar_decl.r#type().clone());
        let goal_fmt = pp_expr_tagged(m, goal_tp, default_delab())?;
        let user_name_q = match mvar_decl.user_name().view() {
            NameView::Anonymous => LOption::none(),
            _ => LOption::some(support::name_to_string(&prelude_calls::erase_macro_scopes(
                mvar_decl.user_name(),
            ))),
        };
        let cci = support::save_command_context_info(m);
        let ctx = ContextInfo::mk(cci, LOption::none(), LArray::new());
        let ctx = WithRpcRef::from_obj(with_rpc_ref_mk(ctx.into_obj()).into_obj());
        let core = InteractiveGoalCore::mk(hyps, goal_fmt, ctx);
        Ok(InteractiveGoal::mk(
            core,
            user_name_q,
            pp_goal_calls::get_goal_prefix(&mvar_decl),
            mvar_id,
            LOption::none(),
            LOption::none(),
        ))
    })
}

// The module's constants and instances, built here (spec 002 FR16).

lean_obj::import! {
    pap fn interactive_goals_append_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_InteractiveGoals_append___boxed" / 2;
    pap fn interactive_goal_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoal_enc_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_" / 2;
    pap fn interactive_goal_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoal_dec_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1____boxed" / 2;
    pap fn interactive_goals_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoals_enc_00___x40_Lean_Widget_InteractiveGoal_1490754142____hygCtx___hyg_1_" / 2;
    pap fn interactive_goals_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoals_dec_00___x40_Lean_Widget_InteractiveGoal_1490754142____hygCtx___hyg_1____boxed" / 2;
    pap fn hypothesis_bundle_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveHypothesisBundle_enc_00___x40_Lean_Widget_InteractiveGoal_562241082____hygCtx___hyg_1_" / 2;
    pap fn hypothesis_bundle_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveHypothesisBundle_dec_00___x40_Lean_Widget_InteractiveGoal_562241082____hygCtx___hyg_1____boxed" / 2;
    pap fn term_goal_enc_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveTermGoal_enc_00___x40_Lean_Widget_InteractiveGoal_2553565095____hygCtx___hyg_1_" / 2;
    pap fn term_goal_dec_pap() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveTermGoal_dec_00___x40_Lean_Widget_InteractiveGoal_2553565095____hygCtx___hyg_1____boxed" / 2;
}

/// `Lean.Widget.instAppendInteractiveGoals`: `InteractiveGoals.append`.
pub fn inst_append_interactive_goals()
-> lean_types::init::prelude::Append<lean_types::lean::widget::interactive_goal::InteractiveGoals> {
    lean_types::init::prelude::Append::from_obj(interactive_goals_append_pap().into_obj())
}

/// `Lean.Widget.instEmptyCollectionInteractiveGoals`: `⟨#[]⟩`.
pub fn inst_empty_collection_interactive_goals() -> lean_types::init::core::EmptyCollection<
    lean_types::lean::widget::interactive_goal::InteractiveGoals,
> {
    lean_types::init::core::EmptyCollection::from_obj(
        lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
    )
}

/// `Lean.Widget.instRpcEncodableInteractiveGoal` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_interactive_goal() -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_goal::InteractiveGoal,
> {
    crate::support::rpc_encodable(interactive_goal_enc_pap(), interactive_goal_dec_pap())
}

/// `Lean.Widget.instRpcEncodableInteractiveGoals` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_interactive_goals() -> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_goal::InteractiveGoals,
> {
    crate::support::rpc_encodable(interactive_goals_enc_pap(), interactive_goals_dec_pap())
}

/// `Lean.Widget.instRpcEncodableInteractiveHypothesisBundle` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_interactive_hypothesis_bundle()
-> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_goal::InteractiveHypothesisBundle,
> {
    crate::support::rpc_encodable(hypothesis_bundle_enc_pap(), hypothesis_bundle_dec_pap())
}

/// `Lean.Widget.instRpcEncodableInteractiveTermGoal` (`deriving RpcEncodable`).
pub fn inst_rpc_encodable_interactive_term_goal()
-> lean_types::lean::server::rpc::basic::RpcEncodable<
    lean_types::lean::widget::interactive_goal::InteractiveTermGoal,
> {
    crate::support::rpc_encodable(term_goal_enc_pap(), term_goal_dec_pap())
}

/// `Lean.Widget.instInhabitedInteractiveHypothesisBundle.default` (`deriving Inhabited`).
pub fn inst_inhabited_interactive_hypothesis_bundle_default()
-> lean_types::lean::widget::interactive_goal::InteractiveHypothesisBundle {
    use lean_types::lean::widget::interactive_goal::{
        InteractiveHypothesisBundle, InteractiveHypothesisBundleApi as _,
    };
    use lean_types::lean::widget::tagged_text::{TaggedText, TaggedTextApi as _};
    InteractiveHypothesisBundle::mk(
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        TaggedText::text(lean_obj::LString::new("")),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `Lean.Widget.instInhabitedInteractiveHypothesisBundle`.
pub fn inst_inhabited_interactive_hypothesis_bundle() -> lean_types::init::prelude::Inhabited<
    lean_types::lean::widget::interactive_goal::InteractiveHypothesisBundle,
> {
    lean_types::init::prelude::Inhabited::from_obj(
        inst_inhabited_interactive_hypothesis_bundle_default().into_obj(),
    )
}

// The monad-generic definitions (PORTING.md: plain Rust over the caller's dictionaries).

/// `Lean.Widget.withGoalCtx goal action`: `action` with the goal's (sanitized) local context and
/// local instances, in any monad that controls `MetaM`; throws for an unknown goal.
pub fn with_goal_ctx_generic(
    inst_control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>,
    goal: lean_types::lean::expr::MVarId,
    action: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::data::options::MonadOptionsApi as _;
    use lean_types::lean::metavar_context::{
        MetavarContext, MetavarDeclApi as _, MonadMCtxApi as _,
    };
    let d = std::rc::Rc::new(slean_data::monad::Dict::new(&inst_monad));
    let get_mctx = inst_mctx.get_m_ctx().clone();
    let d2 = d.clone();
    d.bind(get_mctx, move |mctx| {
        let mctx = MetavarContext::from_obj(mctx);
        match lean_calls::lean::metavar_context::find_decl_q(&mctx, &goal)
            .get()
            .cloned()
        {
            Some(mvar_decl) => {
                let (inst_control, inst_monad, action) =
                    (inst_control.clone(), inst_monad.clone(), action.clone());
                d2.bind(inst_options.get_options().clone(), move |opts| {
                    use lean_types::lean::hygiene::{
                        NameSanitizerState, NameSanitizerStateApi as _,
                    };
                    let st = NameSanitizerState::mk(
                        lean_types::lean::data::options::Options::from_obj(opts),
                        lean_containers::tree_map::raw::empty(),
                        lean_containers::tree_map::raw::empty(),
                    );
                    // `(lctx.sanitizeNames).run' st`.
                    let r = lean_calls::lean::local_context::sanitize_names(
                        mvar_decl.lctx().clone(),
                        st,
                    );
                    let lctx = lean_types::lean::local_context::LocalContext::from_obj(
                        lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(r)
                            .fst()
                            .clone(),
                    );
                    let x = lean_obj::closure::Closure::cast_ref(&action)
                        .apply2(lctx.clone().into_obj(), mvar_decl.clone().into_obj());
                    lean_calls::lean::meta::basic::with_l_ctx(
                        inst_control.clone(),
                        inst_monad.clone(),
                        lctx,
                        mvar_decl.local_instances().clone(),
                        x,
                    )
                })
            }
            None => {
                use lean_types::lean::message::{MessageData, MessageDataApi as _};
                let msg = MessageData::compose(
                    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                        "unknown goal ",
                    )),
                    lean_calls::lean::message::of_name(goal.name().clone()),
                );
                lean_calls::lean::exception::throw_error(
                    inst_monad.clone(),
                    inst_error.clone(),
                    msg,
                )
            }
        }
    })
}
