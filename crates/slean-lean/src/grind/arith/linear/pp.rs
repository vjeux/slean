//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/PP.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): linarith's part of `grind`'s failure
//! diagnostics, each structure's model as `x := v` trace nodes.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::handles::Res;
use crate::grind::main_result::trace_node;
use crate::m;
use crate::name;
use lean_types::ProdApi;
use lean_types::init::data::rat::basic::{Rat, RatApi};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    State, StateApi, Struct, StructApi,
};
use lean_types::lean::meta::tactic::grind::types::{
    Goal, GoalApi, GoalStateApi, SolverExtensionApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    CLS_ASSIGN = "assign",
    CLS_LINARITH = "linarith",
}

/// A rational as `toString` prints it: `num`, or `num/den`.
pub(crate) fn rat_string(v: &Rat) -> String {
    if *v.den() == lean_obj::Nat::small(1) {
        v.num().to_string()
    } else {
        format!("{}/{}", v.num(), v.den())
    }
}

/// `ppStruct? goal s`: the structure's model (none when empty) as one `assign` node per value
/// under a `Linarith assignment for` node.
pub fn pp_struct_q(m: &mut MetaM<'_>, goal: &Goal, s: &Struct) -> Res<Option<MessageData>> {
    let model = crate::grind::arith::linear::model::mk_model(m, goal, s.id())?;
    if model.is_empty() {
        return Ok(None);
    }
    let mut ms = Vec::new();
    for p in model.iter() {
        let (e, v) = (p.fst().clone(), p.snd().clone());
        let msg = m!(
            crate::grind::arith::util::quote_if_arith_term(e),
            " := ",
            rat_string(&v)
        );
        ms.push(trace_node(CLS_ASSIGN.get(), msg, Vec::new()));
    }
    let header = m!("Linarith assignment for `", s.r#type().clone(), "`");
    Ok(Some(trace_node(CLS_LINARITH.get(), header, ms)))
}

/// `pp? goal`: linarith's diagnostics, one node per structure with a model (alone, or under a
/// `Linarith` node).
pub fn pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<Option<MessageData>> {
    let ext =
        crate::lean_globals::lean::meta::tactic::grind::arith::linear::types::LINEAR_EXT.get();
    // `linearExt.getStateCore goal`: `goal.sstates[ext.id]!`.
    let Some(st) = ext
        .id()
        .to_small()
        .and_then(|i| goal.to_goal_state().sstates().get(i).cloned())
    else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let st = State::from_obj(st);
    let structs: Vec<Struct> = st.structs().iter().cloned().collect();
    let mut msgs = Vec::new();
    for s in structs.iter() {
        if let Some(msg) = pp_struct_q(m, goal, s)? {
            msgs.push(msg);
        }
    }
    match msgs.len() {
        0 => Ok(None),
        1 => Ok(msgs.pop()),
        _ => Ok(Some(trace_node(CLS_LINARITH.get(), m!("Linarith"), msgs))),
    }
}

/// `ppStruct?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.ppStruct?", boxed)]
pub fn entry_pp_struct_q(
    m: &mut MetaM<'_>,
    goal: &Goal,
    s: Struct,
) -> Res<lean_types::Option<MessageData>> {
    let s = &s;
    Ok(lean_types::Option::from_option(pp_struct_q(m, goal, s)?))
}

/// `pp?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.pp?", boxed)]
pub fn entry_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<lean_types::Option<MessageData>> {
    Ok(lean_types::Option::from_option(pp_q(m, goal)?))
}
