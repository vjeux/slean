//! Port of Lean v4.36.0's `src/Lean/Elab/Do/InferControlInfo.lean` (Copyright (c) 2026 Lean FRO
//! LLC, Apache 2.0; author Sebastian Graf): the control effects (`break`, `continue`, early
//! `return`, reassignments, regular exits) of a `do` block. `ofElem` and `ofLetOrReassignArrow`
//! are syntax-quotation matches (alternatives that parse as `choice` nodes included) and stay
//! compiled, as do the `ControlInfo` constants, its instances and its attribute.

use crate::dm::R;
use lean_calls::lean::data::name_map::basic as name_set;
use lean_calls::lean::elab::r#do::infer_control_info as orig;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::TSyntax;
use lean_types::lean::elab::r#do::infer_control_info::{ControlInfo, ControlInfoApi};
use lean_types::monad::TermM;
use lean_types::{Option as LOption, OptionApi};

/// `{ : ControlInfo }`.
fn default_info() -> ControlInfo {
    orig::PURE.get().clone()
}

/// `ControlInfo.sequence a b`: the info of `a; b`.
pub fn control_info_sequence(a: ControlInfo, b: ControlInfo) -> ControlInfo {
    ControlInfo::mk(
        a.breaks() || b.breaks(),
        a.continues() || b.continues(),
        a.returns_early() || b.returns_early(),
        b.num_regular_exits().clone(),
        a.no_fallthrough() || b.no_fallthrough(),
        name_set::append(a.reassigns().clone(), b.reassigns().clone()),
    )
}

/// `ControlInfo.alternative a b`: the info of the branches `a | b`.
pub fn control_info_alternative(a: ControlInfo, b: ControlInfo) -> ControlInfo {
    ControlInfo::mk(
        a.breaks() || b.breaks(),
        a.continues() || b.continues(),
        a.returns_early() || b.returns_early(),
        Nat::add(a.num_regular_exits(), b.num_regular_exits()),
        a.no_fallthrough() && b.no_fallthrough(),
        name_set::append(a.reassigns().clone(), b.reassigns().clone()),
    )
}

/// `InferControlInfo.ofLetOrReassign reassigned rhs? otherwise? body?`.
pub fn of_let_or_reassign(
    m: &mut TermM<'_>,
    reassigned: LArray<TSyntax>,
    rhs_q: LOption<TSyntax>,
    otherwise_q: LOption<TSyntax>,
    body_q: LOption<TSyntax>,
) -> R<ControlInfo> {
    let rhs = match rhs_q.get() {
        None => default_info(),
        Some(rhs) => orig::of_elem(m, rhs.clone())?,
    };
    let otherwise = match otherwise_q.get() {
        None => default_info(),
        Some(otherwise) => of_seq(m, otherwise.clone())?,
    };
    let body = match body_q.get() {
        None => default_info(),
        Some(body) => of_seq(m, body.clone())?,
    };
    let info = control_info_sequence(rhs, control_info_alternative(body, otherwise));
    let reassigns = reassigned.iter().fold(info.reassigns().clone(), |s, x| {
        name_set::name_set_insert(s, crate::do_::basic::get_id(x))
    });
    Ok(info.with_reassigns(reassigns))
}

/// `InferControlInfo.ofSeq stx`.
pub fn of_seq(m: &mut TermM<'_>, stx: TSyntax) -> R<ControlInfo> {
    let mut info = default_info();
    for elem in lean_calls::lean::parser::r#do::get_do_elems(stx).iter() {
        let e = orig::of_elem(m, elem.clone())?;
        info = control_info_sequence(info, e);
    }
    Ok(info)
}

/// `InferControlInfo.ofOptionSeq stx?`.
pub fn of_option_seq(m: &mut TermM<'_>, stx_q: LOption<TSyntax>) -> R<ControlInfo> {
    match stx_q.get() {
        None => Ok(default_info()),
        Some(stx) => of_seq(m, stx.clone()),
    }
}

/// `inferControlInfoSeq doSeq`.
pub fn infer_control_info_seq(m: &mut TermM<'_>, do_seq: TSyntax) -> R<ControlInfo> {
    of_seq(m, do_seq)
}

/// `inferControlInfoElem doElem`.
pub fn infer_control_info_elem(m: &mut TermM<'_>, do_elem: TSyntax) -> R<ControlInfo> {
    orig::of_elem(m, do_elem)
}
