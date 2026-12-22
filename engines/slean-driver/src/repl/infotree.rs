//! Info-tree queries of `slean repl` (spec 034 FR1): where `sorry`s are and what they left
//! (REPL/Lean/InfoTree.lean). Port of the reference REPL's code (Copyright (c) 2023 Scott
//! Morrison, Apache 2.0).

use lean_obj::Nat;
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::lean::data::position::{FileMap, Position};
use lean_types::lean::elab::info_tree::types::{
    CommandContextInfoApi as _, ContextInfo, ContextInfoApi as _, ElabInfoApi as _, Info, InfoTree,
    InfoTreeView, InfoView, TacticInfoApi as _, TermInfoApi as _,
};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::prelude::*;

/// `toString stx`: `formatStx stx` pretty-printed at the default width.
pub fn syntax_string(stx: &Syntax) -> String {
    let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
        stx.clone(),
        lean_types::Option::none(),
        false,
    );
    super::snapshots::format_string(f)
}

/// `Syntax.isSorryTactic`: an explicit invocation of the `sorry` tactic.
pub fn is_sorry_tactic(stx: &Syntax) -> bool {
    syntax_string(stx) == "(Tactic.tacticSorry \"sorry\")"
}

/// `Syntax.isSorryTerm`: an explicit `sorry` term.
pub fn is_sorry_term(stx: &Syntax) -> bool {
    syntax_string(stx) == "(Term.sorry \"sorry\")"
}

/// `stxRange fileMap stx`: where `stx` starts and ends, as lines and columns (its start, else 0;
/// its end, else its start).
pub fn stx_range(file_map: &FileMap, stx: &Syntax) -> (Position, Position) {
    let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
        .unwrap_or_else(|| <PosRaw as lean_types::init::prelude::PosRawApi>::mk(Nat::small(0)));
    let end_pos = slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
        .unwrap_or_else(|| pos.clone());
    (
        slean_lean::data::data::position::to_position(file_map.clone(), &pos),
        slean_lean::data::data::position::to_position(file_map.clone(), &end_pos),
    )
}

/// `InfoTree.findAllInfo t ctx? p stop`: every node satisfying `p` with its context, in order;
/// below a node satisfying `stop` nothing more is searched.
fn find_all_info(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    p: &dyn Fn(&Info) -> bool,
    stop: &dyn Fn(&Info) -> bool,
    out: &mut Vec<(Info, Option<ContextInfo>)>,
) {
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
            find_all_info(t, ctx, p, stop, out);
        }
        InfoTreeView::Node { i, children } => {
            if p(i) {
                out.push((i.clone(), ctx.clone()));
            }
            if !stop(i) {
                for c in slean_lean::data::data::persistent_array::to_list(children).iter() {
                    find_all_info(c, ctx.clone(), p, stop, out);
                }
            }
        }
        _ => {}
    }
}

/// What a `sorry` stands for (`SorryType`): a goal it closed, or a term of an expected type.
pub enum SorryType {
    Tactic(MVarId),
    Term(LocalContext, Option<Expr>),
}

/// A `sorry` found in an info tree: the context there, what it stands for, and its range.
pub struct FoundSorry {
    pub ctx: ContextInfo,
    pub kind: SorryType,
    pub pos: Position,
    pub end_pos: Position,
}

/// `InfoTree.sorries t`: the `sorry` tactics that closed a goal (each in the metavariable context
/// before it, with a child name generator), then the `sorry` terms outside them.
pub fn sorries(t: &InfoTree) -> Vec<FoundSorry> {
    let mut out = vec![];
    let mut tactics = vec![];
    find_all_info(
        t,
        None,
        &|i| match i.view() {
            InfoView::OfTacticInfo { i } => {
                is_sorry_tactic(i.to_elab_info().stx()) && !i.goals_before().is_nil()
            }
            _ => false,
        },
        &|_| false,
        &mut tactics,
    );
    for (info, ctx) in tactics {
        if let (InfoView::OfTacticInfo { i }, Some(ctx)) = (info.view(), ctx) {
            let cci = ctx.to_command_context_info().clone();
            let ngen = slean_init::core_data::init::meta::defs::name_generator_mk_child(
                cci.ngen().clone(),
            )
            .fst()
            .clone();
            let range = stx_range(cci.file_map(), i.to_elab_info().stx());
            let cci = cci.with_mctx(i.mctx_before().clone()).with_ngen(ngen);
            let goal = i
                .goals_before()
                .iter()
                .next()
                .cloned()
                .expect("goalsBefore is not empty");
            out.push(FoundSorry {
                ctx: ctx.with_to_command_context_info(cci),
                kind: SorryType::Tactic(goal),
                pos: range.0,
                end_pos: range.1,
            });
        }
    }
    let mut terms = vec![];
    find_all_info(
        t,
        None,
        &|i| match i.view() {
            InfoView::OfTermInfo { i } => is_sorry_term(i.to_elab_info().stx()),
            _ => false,
        },
        &|i| match i.view() {
            InfoView::OfTacticInfo { i } => is_sorry_tactic(i.to_elab_info().stx()),
            _ => false,
        },
        &mut terms,
    );
    for (info, ctx) in terms {
        if let (InfoView::OfTermInfo { i }, Some(ctx)) = (info.view(), ctx) {
            let range = stx_range(
                ctx.to_command_context_info().file_map(),
                i.to_elab_info().stx(),
            );
            out.push(FoundSorry {
                ctx,
                kind: SorryType::Term(i.lctx().clone(), i.expected_type_q().get().cloned()),
                pos: range.0,
                end_pos: range.1,
            });
        }
    }
    out
}

/// `toString mvarId` (`instToStringMVarId`: its name).
pub fn mvar_string(g: &MVarId) -> String {
    use lean_types::lean::expr::MVarIdApi as _;
    slean_init::core_data::init::data::to_string::name::name_to_string(g.name().clone(), true)
        .as_str()
        .to_string()
}

/// `Info.isOriginal`: the info's syntax starts with original source (or it has none).
pub fn info_is_original(i: &Info) -> bool {
    if matches!(i.view(), InfoView::OfFVarAliasInfo { .. }) {
        return true;
    }
    let stx = slean_lean::elab::info_tree::basic::info_stx(i);
    matches!(
        slean_init::core_data::init::prelude::syntax_get_head_info(&stx).view(),
        lean_types::init::prelude::SourceInfoView::Original { .. }
    )
}

/// `TacticInfo.name?`: the kind of the tactic's outermost node.
pub fn tactic_name(stx: &Syntax) -> Option<Name> {
    match stx.view() {
        lean_types::init::prelude::SyntaxView::Node { kind, .. } => Some(kind.clone()),
        _ => None,
    }
}

/// `TacticInfo.isSubstantive`: not a combinator or structuring tactic.
pub fn is_substantive(stx: &Syntax) -> bool {
    match tactic_name(stx) {
        None => false,
        Some(n) => !matches!(
            slean_init::core_data::init::data::to_string::name::name_to_string(n, false).as_str(),
            "null"
                | "Lean.cdot"
                | "Lean.cdotTk"
                | "Lean.Parser.Term.byTactic"
                | "Lean.Parser.Tactic.tacticSeq"
                | "Lean.Parser.Tactic.tacticSeq1Indented"
                | "Lean.Parser.Tactic.tactic_<;>_"
                | "Lean.Parser.Tactic.paren"
        ),
    }
}

fn merge_ctx(
    i: &lean_types::lean::elab::info_tree::types::PartialContextInfo,
    ctx: Option<ContextInfo>,
) -> Option<ContextInfo> {
    slean_lean::elab::info_tree::basic::merge_into_outer_q(
        i.clone(),
        match ctx {
            Some(c) => lean_types::Option::some(c),
            None => lean_types::Option::none(),
        },
    )
    .get()
    .cloned()
}

/// `InfoTree.findAllInfoTactics t ctx? rootGoals`: the original substantive tactics with their
/// contexts and root goals (the given ones, else the tactic's goals before it).
fn find_all_info_tactics(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    root_goals: &[MVarId],
    out: &mut Vec<(
        lean_types::lean::elab::info_tree::types::TacticInfo,
        Option<ContextInfo>,
        Vec<MVarId>,
    )>,
) {
    match t.view() {
        InfoTreeView::Context { i, t } => {
            find_all_info_tactics(t, merge_ctx(i, ctx), root_goals, out)
        }
        InfoTreeView::Node { i, children } => {
            if let InfoView::OfTacticInfo { i: ti } = i.view() {
                if info_is_original(i) && is_substantive(ti.to_elab_info().stx()) {
                    let rg = if root_goals.is_empty() {
                        ti.goals_before().iter().cloned().collect()
                    } else {
                        root_goals.to_vec()
                    };
                    out.push((ti.clone(), ctx.clone(), rg));
                }
            }
            for c in slean_lean::data::data::persistent_array::to_list(children).iter() {
                find_all_info_tactics(c, ctx.clone(), root_goals, out);
            }
        }
        _ => {}
    }
}

/// `{ ctx with mctx := i.mctxBefore, ngen := ctx.ngen.mkChild.1 }`.
fn ctx_before(
    ctx: &ContextInfo,
    i: &lean_types::lean::elab::info_tree::types::TacticInfo,
) -> ContextInfo {
    let cci = ctx.to_command_context_info().clone();
    let ngen = slean_init::core_data::init::meta::defs::name_generator_mk_child(cci.ngen().clone())
        .fst()
        .clone();
    let cci = cci.with_mctx(i.mctx_before().clone()).with_ngen(ngen);
    ctx.clone().with_to_command_context_info(cci)
}

/// A tactic found in an info tree (`InfoTree.tactics`): its context before it, syntax, root
/// goals, goals, range and the constants its proof uses.
pub struct FoundTactic {
    pub ctx: ContextInfo,
    pub stx: Syntax,
    pub root_goals: Vec<MVarId>,
    pub goals: Vec<MVarId>,
    pub pos: Position,
    pub end_pos: Position,
    pub used_constants: Vec<Name>,
}

/// `InfoTree.tactics t`.
pub fn tactics(t: &InfoTree) -> Vec<FoundTactic> {
    let mut found = vec![];
    find_all_info_tactics(t, None, &[], &mut found);
    found
        .into_iter()
        .filter_map(|(i, ctx, root_goals)| {
            let ctx = ctx?;
            let stx = i.to_elab_info().stx().clone();
            let (pos, end_pos) = stx_range(ctx.to_command_context_info().file_map(), &stx);
            Some(FoundTactic {
                ctx: ctx_before(&ctx, &i),
                used_constants: used_constants(&i),
                goals: i.goals_before().iter().cloned().collect(),
                stx,
                root_goals,
                pos,
                end_pos,
            })
        })
        .collect()
}

/// `InfoTree.findRootGoals t ctx?`: the outermost tactics with a context, and their goals.
fn find_root_goals(
    t: &InfoTree,
    ctx: Option<ContextInfo>,
    out: &mut Vec<(
        lean_types::lean::elab::info_tree::types::TacticInfo,
        ContextInfo,
        Vec<MVarId>,
    )>,
) {
    match t.view() {
        InfoTreeView::Context { i, t } => find_root_goals(t, merge_ctx(i, ctx), out),
        InfoTreeView::Node { i, children } => match i.view() {
            InfoView::OfTacticInfo { i: ti } => {
                if let Some(ctx) = ctx {
                    out.push((ti.clone(), ctx, ti.goals_before().iter().cloned().collect()));
                }
            }
            _ => {
                for c in slean_lean::data::data::persistent_array::to_list(children).iter() {
                    find_root_goals(c, ctx.clone(), out);
                }
            }
        },
        _ => {}
    }
}

/// `InfoTree.rootGoals t`: each outermost tactic's context before it, goals and start.
pub fn root_goals(t: &InfoTree) -> Vec<(ContextInfo, Vec<MVarId>, Position)> {
    let mut found = vec![];
    find_root_goals(t, None, &mut found);
    found
        .into_iter()
        .map(|(i, ctx, goals)| {
            let (pos, _) = stx_range(
                ctx.to_command_context_info().file_map(),
                i.to_elab_info().stx(),
            );
            (ctx_before(&ctx, &i), goals, pos)
        })
        .collect()
}

/// The constants `e` mentions (`Expr.getUsedConstantsAsSet`, as a list).
fn constants_of(e: &Expr, out: &mut Vec<Name>) {
    use lean_types::lean::expr::ExprView;
    match e.view() {
        ExprView::Const { decl_name, .. } => out.push(decl_name.clone()),
        ExprView::App { r#fn, arg } => {
            constants_of(r#fn, out);
            constants_of(arg, out);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            constants_of(binder_type, out);
            constants_of(body, out);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            constants_of(r#type, out);
            constants_of(value, out);
            constants_of(body, out);
        }
        ExprView::Mdata { expr, .. } => constants_of(expr, out),
        ExprView::Proj { r#struct, .. } => constants_of(r#struct, out),
        _ => {}
    }
}

/// `TacticInfo.getUsedConstantsAsSet.toArray`: the constants of the assignments of the goals
/// before the tactic, and of the metavariables those mention, transitively (in the metavariable
/// context after it), in `NameSet` order (`Name.quickCmp`).
pub fn used_constants(i: &lean_types::lean::elab::info_tree::types::TacticInfo) -> Vec<Name> {
    let mctx = i.mctx_after().clone();
    let mut mvars: Vec<MVarId> = i.goals_before().iter().cloned().collect();
    let mut acc: Vec<Name> = vec![];
    loop {
        let assignments: Vec<Expr> = mvars
            .iter()
            .filter_map(|g| {
                slean_lean::data::vocab::metavar_context::get_expr_assignment_core_q(&mctx, g)
                    .get()
                    .cloned()
            })
            .collect();
        if assignments.is_empty() {
            break;
        }
        for a in &assignments {
            constants_of(a, &mut acc);
        }
        mvars = assignments
            .iter()
            .flat_map(|a| {
                use lean_types::lean::util::collect_m_vars::StateApi as _;
                let s = slean_lean::data::util::collect_mvars::collect_mvars(
                    slean_lean::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
                        .get()
                        .default()
                        .clone(),
                    a.clone(),
                );
                s.result().iter().cloned().collect::<Vec<_>>()
            })
            .collect();
    }
    acc.sort_by(slean_rt::containers::name::quick_cmp);
    acc.dedup_by(|a, b| slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal);
    acc
}
