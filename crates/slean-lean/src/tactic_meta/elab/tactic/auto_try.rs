//! `Lean.Elab.Tactic.AutoTry` (`Lean/Elab/Tactic/AutoTry.lean`): auto-`try?`, which runs `try?`
//! after a command at empty proofs, unsolved goals and `sorry` tactics (each behind its option).
//!
//! Ported: the syntax and message helpers (`isSorryTactic`, `computeAppendSep`, the synthetic
//! range atoms, `collectGoalsAndCtxFromMessage`, `findTacticSeqBody`) and
//! `singleGoalAtInsertPos`. Stay compiled: the `CommandElabM` drivers (`runMetaMInScope`,
//! `collectTriggerPoints`, `collectSuggestionsForGoal`, `emitAppendSuggestions`,
//! `runReplaceTryOnGoal`, `hasNonUnsolvedGoalError`), the hook and the initializers.

use crate::tactic::syntax;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{PosRaw, PosRawApi, SourceInfo, SourceInfoApi, Syntax, SyntaxApi};
use lean_types::lean::data::position::{FileMap, PositionApi};
use lean_types::lean::elab::info_tree::types::{InfoTree, TacticInfoApi};
use lean_types::lean::elab::info_tree::util::GoalsAtResultApi;
use lean_types::lean::elab::tactic::auto_try::{Candidate, CandidateApi, TriggerKindView};
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::{MessageData, MessageDataView};
use lean_types::lean::syntax::{Range, RangeApi};
use lean_types::prelude::*;
use lean_types::{List, Prod};

crate::name! {
    TACTIC_SORRY = "Lean.Parser.Tactic.tacticSorry",
    TACTIC_ADMIT = "Lean.Parser.Tactic.tacticAdmit",
    TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    TACTIC_SEQ_BRACKETED = "Lean.Parser.Tactic.tacticSeqBracketed",
}

fn get_pos_q(stx: &Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
}

fn get_tail_pos_q(stx: &Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_tail_pos_q(stx, false)
        .get()
        .cloned()
}

/// `isSorryTactic stx`: `sorry` or `admit`.
pub fn is_sorry_tactic(stx: &Syntax) -> bool {
    let k = syntax::kind(stx);
    crate::tactic::calls::name_beq(&k, TACTIC_SORRY.get())
        || crate::tactic::calls::name_beq(&k, TACTIC_ADMIT.get())
}

/// `computeAppendSep tacticSeq fileMap`: the separator before a tactic appended to `tacticSeq`:
/// `" "` for an empty one, `"; "` on one line, else a newline and the first tactic's column.
pub fn compute_append_sep(tactic_seq: &Syntax, file_map: &FileMap) -> LString {
    let Some(body_start) = get_pos_q(tactic_seq) else {
        return LString::new(" ");
    };
    let Some(body_end) = get_tail_pos_q(tactic_seq) else {
        return LString::new(" ");
    };
    let start_pos = crate::data::data::position::to_position(file_map.clone(), &body_start);
    let end_pos = crate::data::data::position::to_position(file_map.clone(), &body_end);
    if start_pos.line() == end_pos.line() {
        return LString::new("; ");
    }
    let column = crate::tactic::calls::nat_to_usize(start_pos.column());
    let mut s = String::from("\n");
    s.extend(std::iter::repeat_n(' ', column));
    LString::new(&s)
}

/// `"".toRawSubstring`.
fn empty_substring() -> lean_types::init::prelude::SubstringRaw {
    slean_init::core_data::init::prelude::string_to_raw_substring(LString::new(""))
}

/// `mkEmptyRangeStx p`: an atom with no text whose range is `[p, p)`.
pub fn mk_empty_range_stx(p: &PosRaw) -> Syntax {
    Syntax::atom(
        SourceInfo::original(empty_substring(), p.clone(), empty_substring(), p.clone()),
        LString::new(""),
    )
}

/// `mkRangeStx range`: an atom with no text whose range is `range`.
pub fn mk_range_stx(range: &Range) -> Syntax {
    Syntax::atom(
        SourceInfo::original(
            empty_substring(),
            range.start().clone(),
            empty_substring(),
            range.stop().clone(),
        ),
        LString::new(""),
    )
}

/// The `MessageDataContext × NamingContext × MVarId` triples a message holds.
type GoalCtx = Prod<
    lean_types::lean::message::MessageDataContext,
    Prod<lean_types::lean::message::NamingContext, MVarId>,
>;

/// `collectGoalsAndCtxFromMessage msg`: each goal of `msg` with the innermost message and
/// naming contexts around it.
pub fn collect_goals_and_ctx_from_message(msg: &MessageData) -> Vec<GoalCtx> {
    let mut acc = Vec::new();
    collect_goals_and_ctx_from_message_go(None, None, msg, &mut acc);
    acc
}

/// `collectGoalsAndCtxFromMessage.go mc? nc? msg acc`.
fn collect_goals_and_ctx_from_message_go(
    mc: Option<&lean_types::lean::message::MessageDataContext>,
    nc: Option<&lean_types::lean::message::NamingContext>,
    msg: &MessageData,
    acc: &mut Vec<GoalCtx>,
) {
    match msg.view() {
        MessageDataView::WithContext { a0, a1 } => {
            collect_goals_and_ctx_from_message_go(Some(a0), nc, a1, acc)
        }
        MessageDataView::WithNamingContext { a0, a1 } => {
            collect_goals_and_ctx_from_message_go(mc, Some(a0), a1, acc)
        }
        MessageDataView::Nest { a1, .. } => collect_goals_and_ctx_from_message_go(mc, nc, a1, acc),
        MessageDataView::Group { a0 } => collect_goals_and_ctx_from_message_go(mc, nc, a0, acc),
        MessageDataView::Tagged { a1, .. } => {
            collect_goals_and_ctx_from_message_go(mc, nc, a1, acc)
        }
        MessageDataView::Compose { a0, a1 } => {
            collect_goals_and_ctx_from_message_go(mc, nc, a0, acc);
            collect_goals_and_ctx_from_message_go(mc, nc, a1, acc);
        }
        MessageDataView::OfWidget { a1, .. } => {
            collect_goals_and_ctx_from_message_go(mc, nc, a1, acc)
        }
        MessageDataView::Trace { msg, children, .. } => {
            collect_goals_and_ctx_from_message_go(mc, nc, msg, acc);
            for m in children.iter() {
                collect_goals_and_ctx_from_message_go(mc, nc, m, acc);
            }
        }
        MessageDataView::OfGoal { a0 } => {
            if let (Some(mc), Some(nc)) = (mc, nc) {
                acc.push(Prod::new(mc.clone(), Prod::new(nc.clone(), a0.clone())));
            }
        }
        _ => {}
    }
}

/// `findTacticSeqBody cmd range`: the tactic-sequence body of `cmd` responsible for an
/// "unsolved goals" error at `range` (its tactics' null node) and where to append a tactic.
pub fn find_tactic_seq_body(cmd: &Syntax, range: &Range) -> Option<(Syntax, PosRaw)> {
    walk_and_find(cmd, range)
}

/// `findTacticSeqBody.seqBodyAndInsertPos? stx`.
fn seq_body_and_insert_pos_q(stx: &Syntax, range: &Range) -> Option<(Syntax, PosRaw)> {
    let k = syntax::kind(stx);
    if crate::tactic::calls::name_beq(&k, TACTIC_SEQ1_INDENTED.get()) {
        let body = syntax::arg(stx, 0);
        let pos = get_tail_pos_q(&body).unwrap_or_else(|| range.stop().clone());
        Some((body, pos))
    } else if crate::tactic::calls::name_beq(&k, TACTIC_SEQ_BRACKETED.get()) {
        let body = syntax::arg(stx, 1);
        let pos = get_tail_pos_q(&body).unwrap_or_else(|| {
            get_pos_q(&syntax::arg(stx, 2)).unwrap_or_else(|| range.stop().clone())
        });
        Some((body, pos))
    } else {
        None
    }
}

/// `findTacticSeqBody.walkAndFind stx`: down the nodes whose range contains `range`.
fn walk_and_find(stx: &Syntax, range: &Range) -> Option<(Syntax, PosRaw)> {
    let r = crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()?;
    if !crate::data::vocab::syntax::range_includes(&r, range, false, false) {
        return None;
    }
    for child in syntax::args(stx).iter() {
        if let Some(result) = walk_and_find(child, range) {
            return Some(result);
        }
    }
    outermost_seq_in_subtree(stx, range)
}

/// `findTacticSeqBody.outermostSeqInSubtree stx`.
fn outermost_seq_in_subtree(stx: &Syntax, range: &Range) -> Option<(Syntax, PosRaw)> {
    if let Some(result) = seq_body_and_insert_pos_q(stx, range) {
        return Some(result);
    }
    for child in syntax::args(stx).iter() {
        if let Some(result) = outermost_seq_in_subtree(child, range) {
            return Some(result);
        }
    }
    None
}

/// `singleGoalAtInsertPos tree fileMap c`: whether the position the suggestion goes to was
/// elaborated against exactly one proof state with exactly one goal (so a single suggestion can
/// replay there).
pub fn single_goal_at_insert_pos(tree: &InfoTree, file_map: &FileMap, c: &Candidate) -> bool {
    let hover_pos = match c.kind().view() {
        TriggerKindView::UnsolvedGoal { insert_pos, .. } => insert_pos.clone(),
        _ => get_pos_q(c.r#ref()).unwrap_or_else(|| PosRaw::mk(Nat::small(0))),
    };
    let rs = crate::elab::info_tree::util::goals_at_q(file_map.clone(), tree.clone(), hover_pos);
    let rs: Vec<_> = rs.iter().cloned().collect();
    let [r] = rs.as_slice() else {
        return false;
    };
    let target_goals: List<MVarId> = match c.kind().view() {
        TriggerKindView::UnsolvedGoal { tactic_seq, .. } => {
            if get_pos_q(tactic_seq).is_some() {
                r.tactic_info().goals_after().clone()
            } else {
                r.tactic_info().goals_before().clone()
            }
        }
        _ => r.tactic_info().goals_before().clone(),
    };
    target_goals.iter().count() == 1
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.isSorryTactic",
        boxed
    )]
    pub fn is_sorry_tactic(stx: Syntax) -> bool {
        crate::tactic_meta::init_ports();
        super::is_sorry_tactic(&stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.computeAppendSep",
        boxed
    )]
    pub fn compute_append_sep(tactic_seq: &Syntax, file_map: FileMap) -> LString {
        crate::tactic_meta::init_ports();
        super::compute_append_sep(tactic_seq, &file_map)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.mkEmptyRangeStx"
    )]
    pub fn mk_empty_range_stx(p: PosRaw) -> Syntax {
        crate::tactic_meta::init_ports();
        super::mk_empty_range_stx(&p)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.mkRangeStx"
    )]
    pub fn mk_range_stx(range: Range) -> Syntax {
        crate::tactic_meta::init_ports();
        super::mk_range_stx(&range)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.collectGoalsAndCtxFromMessage",
        boxed
    )]
    pub fn collect_goals_and_ctx_from_message(msg: &MessageData) -> LArray<GoalCtx> {
        crate::tactic_meta::init_ports();
        LArray::from_vec(super::collect_goals_and_ctx_from_message(msg))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.findTacticSeqBody"
    )]
    pub fn find_tactic_seq_body(
        cmd: Syntax,
        range: Range,
    ) -> lean_types::Option<Prod<Syntax, PosRaw>> {
        crate::tactic_meta::init_ports();
        lean_types::Option::from_option(
            super::find_tactic_seq_body(&cmd, &range).map(|(a, b)| Prod::new(a, b)),
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.singleGoalAtInsertPos",
        boxed
    )]
    pub fn single_goal_at_insert_pos(tree: InfoTree, file_map: FileMap, c: Candidate) -> bool {
        crate::tactic_meta::init_ports();
        super::single_goal_at_insert_pos(&tree, &file_map, &c)
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.computeAppendSep._boxed_const_1", module = "Lean.Elab.Tactic.AutoTry")] pub c_l_private_lean_elab_tactic_autotry_0_lean_elab_tactic_autotry_computeappendsep_boxed_const_1 "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.computeAppendSep._boxed_const_1" = {
        let x_1 = 32u32;
        boxed(x_1 as usize)
    } }
}
