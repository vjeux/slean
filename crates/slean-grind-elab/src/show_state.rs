//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/ShowState.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the `show_*` tactics printing grind's state (asserted
//! facts, true and false propositions, equivalence classes, case-split candidates, local theorems,
//! the term built so far).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::basic::{eval_grind_tactic, get_main_goal, lift_goal_m, with_main_context};
use crate::runtime::{Res, core_ctx, meta, throw_error, with_mvar_context};
use lean_containers::PersistentArrayExt;
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::meta::tactic::grind::filter::Filter;
use lean_types::lean::meta::tactic::grind::types::{GoalApi, GoalStateApi};
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;
use slean_core::m;
use slean_sym::name;
use slean_tactic::syntax::{arg, num_args};

name! {
    FACTS = "facts",
    PROPS = "props",
    EQC = "eqc",
    GRIND = "grind",
    UNDERSCORE = "_",
    TRUE = "True",
    FALSE = "False",
}

/// `{ cls, collapsed }` as a `TraceData` (the other fields at their defaults).
fn trace_data(cls: &Name, collapsed: bool) -> TraceData {
    TraceData::mk(
        cls.clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        collapsed,
        LString::new(""),
    )
}

/// The optional `grind_filter` of `show_* $[$filter?]?`.
fn filter_arg(stx: &Syntax) -> Res<lean_types::Option<TSyntax>> {
    if num_args(stx) != 2 {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    // `grindFilter := (colGt grind_filter)?`: a `grindFilter` node around the optional.
    let opt = arg(&arg(stx, 1), 0);
    Ok(if num_args(&opt) == 0 {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(TSyntax::from_obj(arg(&opt, 0).into_obj()))
    })
}

/// `elabFilter filter?` (the compiled original).
fn elab_filter(t: &mut GrindTacticM<'_>, filter: lean_types::Option<TSyntax>) -> Res<Filter> {
    lean_calls::lean::elab::tactic::grind::filter::elab_filter(t, filter)
}

/// `e.isTrue` / `e.isFalse`: the constants `True` / `False`.
fn is_const_of(e: &Expr, n: &Name) -> bool {
    use lean_types::lean::expr::ExprView;
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

/// `ppAsserted? filter collapsed`: the asserted facts the filter keeps.
pub fn pp_asserted_q(
    t: &mut GrindTacticM<'_>,
    filter: Filter,
    collapsed: bool,
) -> Res<lean_types::Option<MessageData>> {
    let facts = lift_goal_m(t, move |g| {
        let goal = slean_grind::handles::get_goal(g);
        let facts = PersistentArray::<Expr>::from_obj(goal.to_goal_state().facts().clone());
        let mut kept = Vec::new();
        for i in 0..PersistentArrayExt::size(&facts) {
            if let Some(e) = facts.get(i).cloned() {
                if lean_calls::lean::meta::tactic::grind::filter::eval(
                    g,
                    filter.clone(),
                    e.clone(),
                )? {
                    kept.push(e);
                }
            }
        }
        Ok(kept)
    })?;
    if facts.is_empty() {
        return Ok(lean_types::Option::none());
    }
    Ok(lean_types::Option::some(
        lean_calls::lean::meta::tactic::grind::pp::pp_expr_array(
            FACTS.get().clone(),
            LString::new("Asserted facts"),
            LArray::from_vec(facts),
            UNDERSCORE.get().clone(),
            collapsed,
        ),
    ))
}

/// `evalShowAsserted`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showAsserted",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowAsserted",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:22"
)]
pub fn eval_show_asserted(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    with_main_context(t, |t| {
        let filter = filter_arg(stx)?;
        let filter = elab_filter(t, filter)?;
        let Some(msg) = pp_asserted_q(t, filter, false)?.get().cloned() else {
            return throw_error(t, m!("no facts"));
        };
        slean_core::rt::log::log_info(t, msg)
    })
}

/// `ppProps? filter isTrue collapsed`: the propositions known to be true (false) the filter
/// keeps.
pub fn pp_props_q(
    t: &mut GrindTacticM<'_>,
    filter: Filter,
    is_true: bool,
    collapsed: bool,
) -> Res<lean_types::Option<MessageData>> {
    let props = lift_goal_m(t, move |g| {
        let e = if is_true {
            lean_calls::lean::meta::sym::sym_m::get_true_expr(slean_grind::handles::sym(g))?
        } else {
            lean_calls::lean::meta::sym::sym_m::get_false_expr(slean_grind::handles::sym(g))?
        };
        let eqc = lean_calls::lean::meta::tactic::grind::types::grind_get_eqc(g, e, false)?;
        let mut kept = Vec::new();
        for e in eqc.iter() {
            let keep =
                lean_calls::lean::meta::tactic::grind::filter::eval(g, filter.clone(), e.clone())?;
            if keep && !is_const_of(e, TRUE.get()) && !is_const_of(e, FALSE.get()) {
                kept.push(e.clone());
            }
        }
        Ok(kept)
    })?;
    if props.is_empty() {
        return Ok(lean_types::Option::none());
    }
    let header = if is_true {
        "True propositions"
    } else {
        "False propositions"
    };
    Ok(lean_types::Option::some(
        lean_calls::lean::meta::tactic::grind::pp::pp_expr_array(
            PROPS.get().clone(),
            LString::new(header),
            LArray::from_vec(props),
            UNDERSCORE.get().clone(),
            collapsed,
        ),
    ))
}

/// `showProps filter? isTrue`.
pub fn show_props(
    t: &mut GrindTacticM<'_>,
    filter: lean_types::Option<TSyntax>,
    is_true: bool,
) -> Res<()> {
    with_main_context(t, |t| {
        let filter = elab_filter(t, filter)?;
        let Some(msg) = pp_props_q(t, filter, is_true, false)?.get().cloned() else {
            let s = if is_true {
                "no true propositions"
            } else {
                "no false propositions"
            };
            return throw_error(t, slean_tactic::calls::string_to_message_data(s));
        };
        slean_core::rt::log::log_info(t, msg)
    })
}

/// `evalShowTrue`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showTrue",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowTrue",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:42"
)]
pub fn eval_show_true(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    let filter = filter_arg(stx)?;
    show_props(t, filter, true)
}

/// `evalShowFalse`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showFalse",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowFalse",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:46"
)]
pub fn eval_show_false(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    let filter = filter_arg(stx)?;
    show_props(t, filter, false)
}

/// `ppEqc eqc children`.
fn pp_eqc(eqc: &[Expr], children: Vec<MessageData>) -> MessageData {
    lean_calls::lean::meta::tactic::grind::pp::pp_eqc(
        List::from_vec(eqc.to_vec()),
        LArray::from_vec(children),
    )
}

/// `ppEqcs? filter collapsed`: the nontrivial equivalence classes with a member the filter keeps
/// (support applications apart), skipping proofs and the classes of `True` and `False`.
pub fn pp_eqcs_q(
    t: &mut GrindTacticM<'_>,
    filter: Filter,
    collapsed: bool,
) -> Res<lean_types::Option<MessageData>> {
    lift_goal_m(t, move |g| {
        let mut regular: Vec<MessageData> = Vec::new();
        let mut other: Vec<MessageData> = Vec::new();
        let goal = slean_grind::handles::get_goal(g);
        for eqc in lean_calls::lean::meta::tactic::grind::types::goal_get_eqcs(&goal, true).iter() {
            let es: Vec<Expr> = eqc.iter().cloned().collect();
            if es.iter().any(|e| is_const_of(e, TRUE.get())) {
                continue;
            }
            if es.iter().any(|e| is_const_of(e, FALSE.get())) {
                continue;
            }
            if es.len() < 2 {
                continue;
            }
            let m = slean_grind::handles::meta(g);
            if lean_calls::lean::meta::infer_type::is_proof(m, es[0].clone())? {
                continue;
            }
            let mut any = false;
            for e in &es {
                if lean_calls::lean::meta::tactic::grind::filter::eval(
                    g,
                    filter.clone(),
                    e.clone(),
                )? {
                    any = true;
                    break;
                }
            }
            if !any {
                continue;
            }
            let mut main = Vec::new();
            for e in &es {
                let m = slean_grind::handles::meta(g);
                if !lean_calls::lean::meta::tactic::grind::pp::is_support_app(m, e.clone())? {
                    main.push(e.clone());
                }
            }
            if main.len() <= 1 {
                other.push(pp_eqc(&es, Vec::new()));
            } else {
                let mut support = Vec::new();
                for e in &es {
                    let m = slean_grind::handles::meta(g);
                    if lean_calls::lean::meta::tactic::grind::pp::is_support_app(m, e.clone())? {
                        support.push(e.clone());
                    }
                }
                if support.is_empty() {
                    regular.push(pp_eqc(&main, Vec::new()));
                } else {
                    regular.push(pp_eqc(&main, vec![pp_eqc(&support, Vec::new())]));
                }
            }
        }
        if !other.is_empty() {
            regular.push(MessageData::trace(
                trace_data(EQC.get(), true),
                m!("others"),
                LArray::from_vec(other),
            ));
        }
        if regular.is_empty() {
            Ok(lean_types::Option::none())
        } else {
            Ok(lean_types::Option::some(MessageData::trace(
                trace_data(EQC.get(), collapsed),
                m!("Equivalence classes"),
                LArray::from_vec(regular),
            )))
        }
    })
}

/// `evalShowEqcs`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showEqcs",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowEqcs",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:85"
)]
pub fn eval_show_eqcs(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    with_main_context(t, |t| {
        let filter = filter_arg(stx)?;
        let filter = elab_filter(t, filter)?;
        let Some(msg) = pp_eqcs_q(t, filter, false)?.get().cloned() else {
            return throw_error(t, m!("no equivalence classes"));
        };
        slean_core::rt::log::log_info(t, msg)
    })
}

/// `pushIfSome msgs msg?`.
pub fn push_if_some(
    msgs: LArray<MessageData>,
    msg: lean_types::Option<MessageData>,
) -> LArray<MessageData> {
    match msg.get() {
        Some(m) => msgs.push(m.clone()),
        None => msgs,
    }
}

/// `showState filter isSilent`: facts, true and false propositions and equivalence classes,
/// logged as information.
pub fn show_state(t: &mut GrindTacticM<'_>, filter: Filter, is_silent: bool) -> Res<()> {
    let msgs = LArray::new();
    let msgs = push_if_some(msgs, pp_asserted_q(t, filter.clone(), true)?);
    let msgs = push_if_some(msgs, pp_props_q(t, filter.clone(), true, false)?);
    let msgs = push_if_some(msgs, pp_props_q(t, filter.clone(), false, false)?);
    let msgs = push_if_some(msgs, pp_eqcs_q(t, filter, false)?);
    let r = core_ctx(t).r#ref().clone();
    let msg = MessageData::trace(trace_data(GRIND.get(), false), m!("Grind state"), msgs);
    slean_core::rt::log::log_at(
        t,
        &r,
        msg,
        lean_types::lean::message::MessageSeverity::Information,
        is_silent,
    )
}

/// `evalShowState`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showState",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowState",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:102"
)]
pub fn eval_show_state(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    with_main_context(t, |t| {
        let filter = filter_arg(stx)?;
        let filter = elab_filter(t, filter)?;
        show_state(t, filter, false)
    })
}

/// `evalShowTerm`: the tactic run, then the main goal's term so far.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showTerm",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowTerm",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:127"
)]
pub fn eval_show_term(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    if num_args(stx) != 2 {
        return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let seq = arg(stx, 1);
    let mvar_id = get_main_goal(t)?.mvar_id().clone();
    eval_grind_tactic(t, seq)?;
    with_mvar_context(t, &mvar_id.clone(), move |t| {
        let e = slean_meta::basic::MetaOps::instantiate_mvars(meta(t), Expr::mvar(mvar_id));
        slean_core::rt::log::log_info(t, slean_core::rt::message::of_expr(&e))
    })
}

name! {
    SPLIT = "split",
    SPLITS = "splits",
    THM = "thm",
    THMS = "thms",
}

/// `#<anchor> := e`, the anchor printed with `numDigits` digits.
fn anchor_entry(cls: &Name, num_digits: &lean_obj::Nat, anchor: u64, e: Expr) -> MessageData {
    let s = lean_calls::lean::meta::tactic::grind::types::anchor_to_string(num_digits, anchor);
    MessageData::trace(
        trace_data(cls, true),
        m!(
            "#",
            slean_tactic::calls::string_to_message_data(s.as_str()),
            " := ",
            slean_core::rt::message::of_expr(&e)
        ),
        LArray::new(),
    )
}

/// `evalShowCases`: `show_cases filter?`, the case-split candidates (with their anchors) the
/// filter keeps.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showCases",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowCases",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:107"
)]
pub fn eval_show_cases(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::split::{
        SplitCandidateAnchorsApi, SplitCandidateWithAnchorApi,
    };
    let stx = &stx;
    with_main_context(t, |t| {
        let filter = filter_arg(stx)?;
        let filter = elab_filter(t, filter)?;
        let r = lift_goal_m(t, move |g| {
            let eval = lean_obj::closure::Closure::from_monadic_fn_with::<
                lean_types::monad::GoalFamily,
            >(
                vec![lean_obj::Value::into_obj(filter.clone())],
                1,
                |g, caps, mut args| {
                    let f = <lean_types::lean::meta::tactic::grind::filter::Filter as lean_obj::Value>::cast_ref(
                            &caps[0],
                        );
                    let e = Expr::from_obj(args.remove(0));
                    lean_calls::lean::meta::tactic::grind::filter::eval(g, f.clone(), e)
                        .map(|b| lean_obj::Obj::boxed(usize::from(b)))
                        .map_err(|e| e.into_obj())
                },
            );
            lean_calls::lean::meta::tactic::grind::split::get_split_candidate_anchors(
                g,
                lean_obj::Value::into_obj(eval),
                lean_types::Option::none(),
            )
        })?;
        let candidates = r.candidates().clone();
        if candidates.is_empty() {
            return throw_error(t, m!("no case splits"));
        }
        let num_digits = r.num_digits().clone();
        let msgs: Vec<MessageData> = candidates
            .iter()
            .map(|c| anchor_entry(SPLIT.get(), &num_digits, c.anchor(), c.e().clone()))
            .collect();
        let msg = MessageData::trace(
            trace_data(SPLITS.get(), false),
            m!("Case split candidates"),
            LArray::from_vec(msgs),
        );
        slean_core::rt::log::log_info(t, msg)
    })
}

/// `evalShowLocalThms`: the goal's local theorems with their anchors.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.showLocalThms",
    decl = "_private.Lean.Elab.Tactic.Grind.ShowState.0.Lean.Elab.Tactic.Grind.evalShowLocalThms",
    lean_src = "Lean/Elab/Tactic/Grind/ShowState.lean:118"
)]
pub fn eval_show_local_thms(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchorApi;
    with_main_context(t, |t| {
        let goal = get_main_goal(t)?;
        let entries = crate::basic::lift_grind_m(t, move |g| {
            lean_calls::lean::meta::tactic::grind::e_match_theorem_param::get_local_theorem_anchors(
                g, &goal,
            )
        })?;
        let num_digits = lean_calls::lean::meta::tactic::grind::anchor::get_num_digits_for_anchors(
            lean_calls::lean::meta::tactic::grind::anchor::INST_HAS_ANCHOR_EXPR_WITH_ANCHOR
                .get()
                .clone(),
            entries.clone(),
        );
        let msgs: Vec<MessageData> = entries
            .iter()
            .map(|x| anchor_entry(THM.get(), &num_digits, x.anchor(), x.e().clone()))
            .collect();
        let msg = MessageData::trace(
            trace_data(THMS.get(), false),
            m!("Local theorems"),
            LArray::from_vec(msgs),
        );
        slean_core::rt::log::log_info(t, msg)
    })
}
