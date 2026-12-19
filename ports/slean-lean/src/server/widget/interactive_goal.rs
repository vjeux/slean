//! Port of `Lean.Widget.InteractiveGoal` (`src/Lean/Widget/InteractiveGoal.lean`): tactic-mode
//! and term-mode goals with embedded `CodeWithInfos`. Its `Append` and
//! `EmptyCollection` instances are built here, the derived ones (`Inhabited`, `RpcEncodable`)
//! are lean-derive's. `withGoalCtx` is here twice:
//! over the caller's dictionaries, and at `MetaM` for `goalToInteractive`.

use crate::meta::basic::MetaOps;
use crate::meta::synth_instance::throw_error;
use crate::server::server::rpc::basic::with_rpc_ref_mk;
use crate::server::support;
use crate::server::widget::interactive_code::pp_expr_tagged;
use crate::server::widget::tagged_text::strip_tags;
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
#[lean_obj::lean_export("Lean.Widget.InteractiveGoalCore.pretty")]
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
#[lean_obj::lean_export(
    "_private.Lean.Widget.InteractiveGoal.0.Lean.Widget.InteractiveGoalCore.pretty.addLine"
)]
pub fn interactive_goal_core_pretty_add_line(fmt: Format) -> Format {
    if is_nil(&fmt) {
        fmt
    } else {
        app(fmt, Format::line())
    }
}

/// `Lean.Widget.InteractiveGoal.pretty g`.
#[lean_obj::lean_export("Lean.Widget.InteractiveGoal.pretty")]
pub fn interactive_goal_pretty(g: InteractiveGoal) -> Format {
    interactive_goal_core_pretty(
        g.to_interactive_goal_core().clone(),
        g.user_name_q().clone(),
        g.goal_prefix().clone(),
    )
}

/// `Lean.Widget.InteractiveTermGoal.pretty g`: with no case name and `⊢ `.
#[lean_obj::lean_export("Lean.Widget.InteractiveTermGoal.pretty")]
pub fn interactive_term_goal_pretty(g: InteractiveTermGoal) -> Format {
    static PREFIX: LeanLazy<LString> = LeanLazy::new(|| LString::new("⊢ "));
    interactive_goal_core_pretty(
        g.to_interactive_goal_core().clone(),
        LOption::none(),
        PREFIX.get().clone(),
    )
}

/// `Lean.Widget.InteractiveGoals.append l r`.
#[lean_obj::lean_export("Lean.Widget.InteractiveGoals.append", boxed)]
pub fn interactive_goals_append(l: InteractiveGoals, r: &InteractiveGoals) -> InteractiveGoals {
    let mut goals: Vec<InteractiveGoal> = l.goals().iter().cloned().collect();
    goals.extend(r.goals().iter().cloned());
    InteractiveGoals::mk(LArray::from_vec(goals))
}

lean_obj::import! {
    /// `Lean.PrettyPrinter.Delaborator.omission reason` in `DelabM` (its six context arguments).
    fn omission_c(reason: &Obj, a1: &Obj, a2: &Obj, a3: &Obj, a4: &Obj, a5: &Obj, a6: &Obj) -> Obj =
        "l_Lean_PrettyPrinter_Delaborator_omission";
    /// `Lean.PrettyPrinter.Delaborator.delab` in `DelabM`.
    fn delab_c(a1: &Obj, a2: &Obj, a3: &Obj, a4: &Obj, a5: &Obj, a6: &Obj) -> Obj =
        "l_Lean_PrettyPrinter_Delaborator_delab";
}

/// `PrettyPrinter.Delaborator.omission reason` as a `Delab` closure (of `DelabM`'s six context
/// arguments and the world).
fn omission_delab(reason: OmissionReason) -> Obj {
    Closure::from_fn_with(vec![reason.into_obj()], 7, |c, a| {
        omission_c(&c[0], &a[0], &a[1], &a[2], &a[3], &a[4], &a[5])
    })
    .into_obj()
}

/// `Lean.PrettyPrinter.Delaborator.delab` as a `Delab` closure.
fn delab_closure() -> Closure {
    Closure::from_fn_with(vec![], 7, |_, a| {
        delab_c(&a[0], &a[1], &a[2], &a[3], &a[4], &a[5])
    })
}

/// `Lean.Widget.addInteractiveHypothesisBundle hyps ids type value? tactic` (MetaM): `hyps` with
/// the bundle of the variables `ids` of type `type` (and value `value?`) pushed.
#[lean_obj::lean_export("Lean.Widget.addInteractiveHypothesisBundle", boxed)]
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
    static D: LeanLazy<Obj> = LeanLazy::new(|| delab_closure().into_obj());
    D.get().clone()
}

/// `Lean.Widget.addInteractiveHypothesisBundle.ppLetValueExprTagged tactic value` (MetaM): the
/// value, or an omission when `ppGoal.shouldShowLetValue` says to hide it.
#[lean_obj::lean_export(
    "_private.Lean.Widget.InteractiveGoal.0.Lean.Widget.addInteractiveHypothesisBundle.ppLetValueExprTagged",
    boxed
)]
pub fn add_interactive_hypothesis_bundle_pp_let_value_expr_tagged(
    m: &mut MetaM<'_>,
    tactic: bool,
    value: Expr,
) -> Result<CodeWithInfos, Exception> {
    if crate::meta::pp_goal::exports::should_show_let_value(m, tactic, &value)? {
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
    let Some(mvar_decl) = crate::data::vocab::metavar_context::find_decl_q(&m.mctx(), goal)
        .get()
        .cloned()
    else {
        // `throwError "unknown goal {goal.name}"`.
        let msg = lean_types::lean::message::MessageData::compose(
            support::msg("unknown goal "),
            crate::data::vocab::message::message_of_name(goal.name().clone()),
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
        slean_rt::containers::tree_map::raw::empty(),
        slean_rt::containers::tree_map::raw::empty(),
    );
    let r = Prod::<LocalContext, Obj>::from_obj(::lean_obj::retype(
        crate::data::vocab::local_context::sanitize_names(lctx, st),
    ));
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
#[lean_obj::lean_export("Lean.Widget.goalToInteractive", boxed)]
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
                        Some(p) => slean_leanobj::expr_eq::expr_eqv(p, &ty),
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
            _ => LOption::some(support::name_to_string(
                &slean_init::core_data::init::prelude::name_erase_macro_scopes(
                    mvar_decl.user_name(),
                ),
            )),
        };
        let cci = support::save_command_context_info(m);
        let ctx = ContextInfo::mk(cci, LOption::none(), LArray::new());
        let ctx = WithRpcRef::from_obj(with_rpc_ref_mk(ctx.into_obj()).into_obj());
        let core = InteractiveGoalCore::mk(hyps, goal_fmt, ctx);
        Ok(InteractiveGoal::mk(
            core,
            user_name_q,
            crate::meta::pp_goal::exports::get_goal_prefix(&mvar_decl),
            mvar_id,
            LOption::none(),
            LOption::none(),
        ))
    })
}

// The module's constants and instances, built here (spec 002 FR16).

/// `Lean.Widget.instAppendInteractiveGoals`: `InteractiveGoals.append`.
#[lean_obj::lean_export(
    "Lean.Widget.instAppendInteractiveGoals",
    module = "Lean.Widget.InteractiveGoal"
)]
pub fn inst_append_interactive_goals()
-> lean_types::init::prelude::Append<lean_types::lean::widget::interactive_goal::InteractiveGoals> {
    let f = lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, a| {
        interactive_goals_append(
            InteractiveGoals::from_obj(a[0].clone()),
            InteractiveGoals::cast_ref(&a[1]),
        )
        .into_obj()
    });
    lean_types::init::prelude::Append::from_obj(f.into_obj())
}

/// `Lean.Widget.instEmptyCollectionInteractiveGoals`: `⟨#[]⟩`.
#[lean_obj::lean_export(
    "Lean.Widget.instEmptyCollectionInteractiveGoals",
    module = "Lean.Widget.InteractiveGoal"
)]
pub fn inst_empty_collection_interactive_goals() -> lean_types::init::core::EmptyCollection<
    lean_types::lean::widget::interactive_goal::InteractiveGoals,
> {
    lean_types::init::core::EmptyCollection::from_obj(
        lean_obj::LArray::<lean_obj::Obj>::new().into_obj(),
    )
}

// The monad-generic definitions (plain Rust over the caller's dictionaries).

/// `Lean.Widget.withGoalCtx goal action`: `action` with the goal's (sanitized) local context and
/// local instances, in any monad that controls `MetaM`; throws for an unknown goal. The
/// continuations' Lean values (the instances, the goal, `action`, the declaration) are their
/// captures (spec 003 FR13).
#[lean_obj::lean_export("Lean.Widget.withGoalCtx", erased = [0, 6], red_arg(x1, x2, x3, x4, x5, x7, x8))]
pub fn with_goal_ctx_generic(
    inst_control: lean_types::init::control::basic::MonadControlT<lean_obj::Obj, lean_obj::Obj>,
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_error: lean_types::lean::exception::MonadError<lean_obj::Obj>,
    inst_options: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    inst_mctx: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj>,
    goal: lean_types::lean::expr::MVarId,
    action: lean_obj::Obj,
) -> lean_obj::Obj {
    use crate::data::monad::Dict;
    use lean_obj::Value as _;
    use lean_types::lean::metavar_context::MonadMCtxApi as _;
    let d = Dict::new(&inst_monad);
    let get_mctx = inst_mctx.get_m_ctx().clone();
    let caps = vec![
        d.inst(),
        inst_control.into_obj(),
        inst_error.into_obj(),
        inst_options.into_obj(),
        goal.into_obj(),
        action,
    ];
    d.bind_with(get_mctx, caps, |c, mctx| {
        use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi as _};
        use lean_types::lean::metavar_context::MetavarContext;
        let d = Dict::of(&c[0]);
        let goal = lean_types::lean::expr::MVarId::cast_ref(&c[4]);
        let mctx = MetavarContext::from_obj(mctx);
        match crate::data::vocab::metavar_context::find_decl_q(&mctx, goal)
            .get()
            .cloned()
        {
            Some(mvar_decl) => {
                let get_options = MonadOptions::<lean_obj::Obj>::cast_ref(&c[3])
                    .get_options()
                    .clone();
                let caps = vec![
                    c[0].clone(),
                    c[1].clone(),
                    c[5].clone(),
                    mvar_decl.into_obj(),
                ];
                d.bind_with(get_options, caps, |c, opts| {
                    use lean_types::lean::hygiene::{
                        NameSanitizerState, NameSanitizerStateApi as _,
                    };
                    use lean_types::lean::metavar_context::{MetavarDecl, MetavarDeclApi as _};
                    let mvar_decl = MetavarDecl::cast_ref(&c[3]);
                    let st = NameSanitizerState::mk(
                        lean_types::lean::data::options::Options::from_obj(opts),
                        slean_rt::containers::tree_map::raw::empty(),
                        slean_rt::containers::tree_map::raw::empty(),
                    );
                    // `(lctx.sanitizeNames).run' st`.
                    let r = lean_obj::Value::into_obj(
                        crate::data::vocab::local_context::sanitize_names(
                            mvar_decl.lctx().clone(),
                            st,
                        ),
                    );
                    let lctx = lean_types::lean::local_context::LocalContext::from_obj(
                        lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(r)
                            .fst()
                            .clone(),
                    );
                    let x = lean_obj::closure::Closure::cast_ref(&c[2])
                        .apply2(lctx.clone().into_obj(), mvar_decl.clone().into_obj());
                    crate::meta::generic::with_lctx(
                        Value::from_obj(c[1].clone()),
                        Value::from_obj(c[0].clone()),
                        lctx,
                        mvar_decl.local_instances().clone(),
                        x,
                    )
                })
            }
            None => {
                use lean_types::lean::message::{MessageData, MessageDataApi as _};
                let msg = MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("unknown goal "),
                    ),
                    crate::data::vocab::message::message_of_name(goal.name().clone()),
                );
                crate::env::exception::throw_error(
                    Value::from_obj(c[0].clone()),
                    Value::from_obj(c[2].clone()),
                    msg,
                )
            }
        }
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_widget_instrpcencodableinteractivegoal_dec_00_x40_lean_widget_interactivegoal_3114798910_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoal_dec_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivegoal_enc_00_x40_lean_widget_interactivegoal_3114798910_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoal_enc_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivegoals_dec_00_x40_lean_widget_interactivegoal_1490754142_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoals_dec_00___x40_Lean_Widget_InteractiveGoal_1490754142____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivegoals_enc_00_x40_lean_widget_interactivegoal_1490754142_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveGoals_enc_00___x40_Lean_Widget_InteractiveGoal_1490754142____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivehypothesisbundle_dec_00_x40_lean_widget_interactivegoal_562241082_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveHypothesisBundle_dec_00___x40_Lean_Widget_InteractiveGoal_562241082____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivehypothesisbundle_enc_00_x40_lean_widget_interactivegoal_562241082_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveHypothesisBundle_enc_00___x40_Lean_Widget_InteractiveGoal_562241082____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivetermgoal_dec_00_x40_lean_widget_interactivegoal_2553565095_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveTermGoal_dec_00___x40_Lean_Widget_InteractiveGoal_2553565095____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodableinteractivetermgoal_enc_00_x40_lean_widget_interactivegoal_2553565095_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInteractiveTermGoal_enc_00___x40_Lean_Widget_InteractiveGoal_2553565095____hygCtx___hyg_1_" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableInteractiveGoal", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instrpcencodableinteractivegoal "Lean.Widget.instRpcEncodableInteractiveGoal" = {
        let v1836_x_1 = obj(p_l_lean_widget_instrpcencodableinteractivegoal_dec_00_x40_lean_widget_interactivegoal_3114798910_hygctx_hyg_1_boxed_0());
        let v1836_x_2 = obj(p_l_lean_widget_instrpcencodableinteractivegoal_enc_00_x40_lean_widget_interactivegoal_3114798910_hygctx_hyg_1_0());
        ctor(0, [v1836_x_2.clone(), v1836_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableInteractiveGoals", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instrpcencodableinteractivegoals "Lean.Widget.instRpcEncodableInteractiveGoals" = {
        let v1839_x_1 = obj(p_l_lean_widget_instrpcencodableinteractivegoals_dec_00_x40_lean_widget_interactivegoal_1490754142_hygctx_hyg_1_boxed_0());
        let v1839_x_2 = obj(p_l_lean_widget_instrpcencodableinteractivegoals_enc_00_x40_lean_widget_interactivegoal_1490754142_hygctx_hyg_1_0());
        ctor(0, [v1839_x_2.clone(), v1839_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableInteractiveHypothesisBundle", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instrpcencodableinteractivehypothesisbundle "Lean.Widget.instRpcEncodableInteractiveHypothesisBundle" = {
        let v1842_x_1 = obj(p_l_lean_widget_instrpcencodableinteractivehypothesisbundle_dec_00_x40_lean_widget_interactivegoal_562241082_hygctx_hyg_1_boxed_0());
        let v1842_x_2 = obj(p_l_lean_widget_instrpcencodableinteractivehypothesisbundle_enc_00_x40_lean_widget_interactivegoal_562241082_hygctx_hyg_1_0());
        ctor(0, [v1842_x_2.clone(), v1842_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableInteractiveTermGoal", module = "Lean.Widget.InteractiveGoal")] pub c_l_lean_widget_instrpcencodableinteractivetermgoal "Lean.Widget.instRpcEncodableInteractiveTermGoal" = {
        let v1845_x_1 = obj(p_l_lean_widget_instrpcencodableinteractivetermgoal_dec_00_x40_lean_widget_interactivegoal_2553565095_hygctx_hyg_1_boxed_0());
        let v1845_x_2 = obj(p_l_lean_widget_instrpcencodableinteractivetermgoal_enc_00_x40_lean_widget_interactivegoal_2553565095_hygctx_hyg_1_0());
        ctor(0, [v1845_x_2.clone(), v1845_x_1.clone()], 0).finish()
    } }
}
