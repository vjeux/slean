//! The `infotree` option of `slean repl` (spec 034 FR1): info trees filtered (`InfoTree.filter`,
//! `retainTacticInfo`, `retainOriginal`, `retainSubstantive` in REPL/Lean/InfoTree.lean) and
//! exported as JSON (`InfoTree.toJson` and its parts in REPL/Lean/InfoTree/ToJson.lean). Port of
//! the reference REPL's code (Copyright (c) 2023 Kim Morrison, Apache 2.0).

use super::infotree::{info_is_original, is_substantive, tactic_name};
use super::snapshots::{format_string, run_meta_m_in};
use super::{Uncaught, jstr, mk_obj};
use lean_containers::persistent_array::PersistentArrayExt as _;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::json::basic::{Json, JsonApi};
use lean_types::lean::data::position::PositionApi as _;
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfoApi as _, ContextInfo, ContextInfoApi as _, ElabInfoApi as _, Info, InfoTree,
    InfoTreeApi as _, InfoTreeView, InfoView, TacticInfoApi as _, TermInfoApi as _,
};
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::LocalContext;
use lean_types::prelude::*;
use slean_lean::meta::basic::MetaOps as _;

/// `InfoTree.filter p` (holes never kept): the nodes satisfying `p`, each over its kept
/// descendants, in place of the others.
pub fn filter(t: &InfoTree, p: &dyn Fn(&Info) -> bool) -> Vec<InfoTree> {
    match t.view() {
        InfoTreeView::Context { i, t } => filter(t, p)
            .into_iter()
            .map(|c| InfoTree::context(i.clone(), c))
            .collect(),
        InfoTreeView::Node { i, children } => {
            let kids: Vec<InfoTree> = slean_lean::data::data::persistent_array::to_list(children)
                .iter()
                .flat_map(|c| filter(c, p))
                .collect();
            if p(i) {
                let arr = kids.into_iter().fold(
                    lean_types::lean::data::persistent_array::PersistentArray::empty(),
                    |a, k| a.push(k),
                );
                vec![InfoTree::node(i.clone(), arr)]
            } else {
                kids
            }
        }
        _ => vec![],
    }
}

/// The trees the `infotree` option asks for: all (`full`), the tactics (`tactics`), those of
/// original syntax (`original`), or the substantive ones (`substantive`); none otherwise.
pub fn selected(trees: &[InfoTree], option: Option<&str>) -> Vec<InfoTree> {
    let tactics = |ts: &[InfoTree]| -> Vec<InfoTree> {
        ts.iter()
            .flat_map(|t| filter(t, &|i| matches!(i.view(), InfoView::OfTacticInfo { .. })))
            .collect()
    };
    match option {
        Some("full") => trees.to_vec(),
        Some("tactics") => tactics(trees),
        Some("original") => tactics(trees)
            .iter()
            .flat_map(|t| filter(t, &info_is_original))
            .collect(),
        Some("substantive") => tactics(trees)
            .iter()
            .flat_map(|t| {
                filter(t, &|i| match i.view() {
                    InfoView::OfTacticInfo { i } => is_substantive(i.to_elab_info().stx()),
                    _ => true,
                })
            })
            .collect(),
        _ => vec![],
    }
}

/// `Info.kind`.
fn info_kind(i: &Info) -> &'static str {
    match i.view() {
        InfoView::OfTacticInfo { .. } => "TacticInfo",
        InfoView::OfTermInfo { .. } => "TermInfo",
        InfoView::OfPartialTermInfo { .. } => "PartialTermInfo",
        InfoView::OfCommandInfo { .. } => "CommandInfo",
        InfoView::OfMacroExpansionInfo { .. } => "MacroExpansionInfo",
        InfoView::OfOptionInfo { .. } => "OptionInfo",
        InfoView::OfFieldInfo { .. } => "FieldInfo",
        InfoView::OfCompletionInfo { .. } => "CompletionInfo",
        InfoView::OfUserWidgetInfo { .. } => "UserWidgetInfo",
        InfoView::OfCustomInfo { .. } => "CustomInfo",
        InfoView::OfFVarAliasInfo { .. } => "FVarAliasInfo",
        InfoView::OfFieldRedeclInfo { .. } => "FieldRedeclInfo",
        InfoView::OfChoiceInfo { .. } => "ChoiceInfo",
        InfoView::OfDelabTermInfo { .. } => "DelabTermInfo",
        InfoView::OfErrorNameInfo { .. } => "ErrorNameInfo",
        InfoView::OfDocElabInfo { .. } => "DocElabInfo",
        InfoView::OfDocInfo { .. } => "DocInfo",
        _ => slean_version::if_else_ge_4_36!({
            match i.view() {
                InfoView::OfChoiceResolutionInfo { .. } => "ChoiceResolutionInfo",
                _ => unreachable!("Info's constructors"),
            }
        } else {
            unreachable!("Info's constructors")
        }),
    }
}

/// `toJson n` for a name: its escaped string.
fn name_json(n: &Name) -> Json {
    jstr(
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
            .as_str(),
    )
}

/// An elaborator's name, `null` for the anonymous one.
fn elaborator_json(n: &Name) -> Json {
    if slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), false).as_str()
        == "[anonymous]"
    {
        Json::null()
    } else {
        name_json(n)
    }
}

/// `toJson pos` (the derived instance for `Lean.Position`).
fn position_json(p: &lean_types::lean::data::position::Position) -> Json {
    mk_obj(vec![
        ("line", super::jnat(p.line())),
        ("column", super::jnat(p.column())),
    ])
}

/// `stx.toRange ctx`: where it starts and ends, and whether it is synthetic.
fn range_json(stx: &Syntax, ctx: &ContextInfo) -> Json {
    let (start, finish) = super::infotree::stx_range(ctx.to_command_context_info().file_map(), stx);
    let synthetic = !matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(stx).view(),
        lean_types::init::prelude::SourceInfoView::Original { .. }
    );
    mk_obj(vec![
        ("synthetic", Json::bool(synthetic)),
        ("start", position_json(&start)),
        ("finish", position_json(&finish)),
    ])
}

/// `stx.getKind.toString`.
fn kind_string(stx: &Syntax) -> Json {
    name_json(&slean_init::core_data::init::prelude::syntax_get_kind(
        stx.clone(),
    ))
}

/// `stx.argKinds`.
fn arg_kinds(stx: &Syntax) -> Json {
    Json::arr(LArray::from_vec(
        slean_init::core_data::init::prelude::syntax_get_args(stx)
            .iter()
            .map(kind_string)
            .collect(),
    ))
}

/// `toJson { pp, range, kind, argKinds : Syntax.Json }`.
fn syntax_json_of(pp: Option<String>, stx: &Syntax, ctx: &ContextInfo) -> Json {
    mk_obj(vec![
        ("pp", pp.map_or_else(Json::null, |s| jstr(&s))),
        ("range", range_json(stx, ctx)),
        ("kind", kind_string(stx)),
        ("argKinds", arg_kinds(stx)),
    ])
}

/// `Syntax.toJson stx ctx lctx`: printed as a term in the context (`ContextInfo.ppSyntax`),
/// `null` when that fails.
fn syntax_json(stx: &Syntax, ctx: &ContextInfo, lctx: &LocalContext) -> Json {
    let cci = ctx.to_command_context_info();
    let pp_ctx = <lean_types::lean::data::pp_context::PPContext as lean_types::lean::data::pp_context::PPContextApi>::mk(
        cci.env().clone(),
        cci.mctx().clone(),
        lctx.clone(),
        cci.options().clone(),
        cci.curr_namespace().clone(),
        cci.open_decls().clone(),
    );
    let f = slean_lean::env::pp_ext::pp_term(
        pp_ctx,
        lean_types::init::prelude::TSyntax::from_obj(stx.clone().into_obj()),
    );
    let s = format_string(f);
    let pp = (s != "failed to pretty print term (use 'set_option pp.rawOnError true' for raw representation)")
        .then_some(s);
    syntax_json_of(pp, stx, ctx)
}

/// `(← ctx.ppExpr lctx e).pretty` (REPL/Lean/ContextInfo.lean): `e` with its metavariables
/// instantiated, pretty-printed in the context.
fn pp_expr(
    ctx: &ContextInfo,
    lctx: &LocalContext,
    e: &lean_types::lean::expr::Expr,
) -> Result<String, Uncaught> {
    let r = run_meta_m_in(ctx, lctx.clone(), vec![e.clone().into_obj()], |m, caps| {
        let e = m.instantiate_mvars(lean_types::lean::expr::Expr::from_obj(caps[0].clone()));
        slean_lean::meta::basic_misc::exports::pp_expr(m, e).map(Value::into_obj)
    })
    .map_err(super::io_uncaught)?;
    Ok(format_string(
        lean_types::init::data::format::basic::Format::from_obj(r),
    ))
}

/// The goals printed in the context with the metavariable context `mctx` (`withMCtx`).
fn goal_state(
    ctx: &ContextInfo,
    mctx: &lean_types::lean::metavar_context::MetavarContext,
    goals: &[MVarId],
) -> Result<Vec<String>, Uncaught> {
    let gs = LArray::<Obj>::from_vec(goals.iter().map(|g| g.clone().into_obj()).collect());
    let r = run_meta_m_in(
        ctx,
        slean_lean::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        vec![mctx.clone().into_obj(), gs.into_obj()],
        |m, caps| {
            use lean_types::lean::meta::basic::StateApi as _;
            let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(caps[0].clone());
            m.state().update(|s| s.with_mctx(mctx));
            let mut out = vec![];
            for g in LArray::<Obj>::cast_ref(&caps[1]).iter() {
                out.push(
                    slean_lean::meta::pp_goal::exports::pp_goal(m, &MVarId::from_obj(g.clone()))?
                        .into_obj(),
                );
            }
            Ok(LArray::<Obj>::from_vec(out).into_obj())
        },
    )
    .map_err(super::io_uncaught)?;
    Ok(LArray::<Obj>::from_obj(r)
        .iter()
        .map(|f| {
            format_string(lean_types::init::data::format::basic::Format::from_obj(
                f.clone(),
            ))
        })
        .collect())
}

fn strings(v: Vec<String>) -> Json {
    Json::arr(LArray::from_vec(v.iter().map(|s| jstr(s)).collect()))
}

/// `InfoTree.toJson t ctx?`: each node's kind, its info's JSON for terms, commands and tactics
/// (`null` otherwise) and its children; a hole's goal. A node without a context is an error.
pub fn to_json(t: &InfoTree, ctx: Option<ContextInfo>) -> Result<Json, Uncaught> {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            let ctx = slean_lean::elab::info_tree::basic::merge_into_outer_q(
                i.clone(),
                match ctx {
                    Some(c) => lean_types::Option::some(c),
                    None => lean_types::Option::none(),
                },
            )
            .get()
            .cloned();
            to_json(t, ctx)
        }
        InfoTreeView::Node { i, children } => {
            let Some(ctx) = ctx else {
                return Err(Uncaught("No `ContextInfo` available.".to_string()));
            };
            let node = match i.view() {
                InfoView::OfTermInfo { i } => {
                    let e = i.to_elab_info();
                    let expected = match i.expected_type_q().get() {
                        Some(ty) => Some(pp_expr(&ctx, i.lctx(), ty)?),
                        None => None,
                    };
                    let mut fields = vec![
                        ("elaborator", elaborator_json(e.elaborator())),
                        ("stx", syntax_json(e.stx(), &ctx, i.lctx())),
                    ];
                    if let Some(s) = expected {
                        fields.push(("expectedType", jstr(&s)));
                    }
                    fields.push(("expr", jstr(&pp_expr(&ctx, i.lctx(), i.expr())?)));
                    fields.push(("isBinder", Json::bool(i.is_binder())));
                    mk_obj(fields)
                }
                InfoView::OfCommandInfo { i } => {
                    let e = i.to_elab_info();
                    mk_obj(vec![
                        ("elaborator", elaborator_json(e.elaborator())),
                        (
                            "stx",
                            syntax_json(
                                e.stx(),
                                &ctx,
                                &slean_lean::lean_globals::lean::local_context::EMPTY
                                    .get()
                                    .clone(),
                            ),
                        ),
                    ])
                }
                InfoView::OfTacticInfo { i } => {
                    let stx = i.to_elab_info().stx();
                    let pp = super::snapshots::pp_tactic(&ctx, stx).map_err(super::io_uncaught)?;
                    let before: Vec<MVarId> = i.goals_before().iter().cloned().collect();
                    let after: Vec<MVarId> = i.goals_after().iter().cloned().collect();
                    mk_obj(vec![
                        (
                            "name",
                            tactic_name(stx).map_or_else(Json::null, |n| name_json(&n)),
                        ),
                        ("stx", syntax_json_of(Some(pp), stx, &ctx)),
                        (
                            "goalsBefore",
                            strings(goal_state(&ctx, i.mctx_before(), &before)?),
                        ),
                        (
                            "goalsAfter",
                            strings(goal_state(&ctx, i.mctx_after(), &after)?),
                        ),
                    ])
                }
                _ => Json::null(),
            };
            let mut kids = vec![];
            for c in slean_lean::data::data::persistent_array::to_list(children).iter() {
                kids.push(to_json(c, Some(ctx.clone()))?);
            }
            Ok(mk_obj(vec![
                ("kind", jstr(info_kind(i))),
                ("node", node),
                ("children", Json::arr(LArray::from_vec(kids))),
            ]))
        }
        InfoTreeView::Hole { mvar_id } => {
            let Some(ctx) = ctx else {
                return Err(Uncaught("No `ContextInfo` available.".to_string()));
            };
            let r = run_meta_m_in(
                &ctx,
                slean_lean::lean_globals::lean::local_context::EMPTY
                    .get()
                    .clone(),
                vec![mvar_id.clone().into_obj()],
                |m, caps| {
                    slean_lean::meta::pp_goal::exports::pp_goal(
                        m,
                        &MVarId::from_obj(caps[0].clone()),
                    )
                    .map(Value::into_obj)
                },
            )
            .map_err(super::io_uncaught)?;
            Ok(mk_obj(vec![(
                "goalState",
                jstr(&format_string(
                    lean_types::init::data::format::basic::Format::from_obj(r),
                )),
            )]))
        }
        _ => unreachable!("InfoTree's constructors"),
    }
}
