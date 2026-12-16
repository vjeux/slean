//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/PP.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the AC procedure's part of `grind`'s failure diagnostics (each
//! operator's basis, disequalities and properties).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::ac::eq::struct_var;
use crate::grind::handles::{Res, panic_m};
use crate::grind::main_result::trace_node;
use crate::m;
use crate::name;
use lean_containers::PersistentArrayExt;
use lean_obj::Value;
use lean_types::List;
use lean_types::init::grind::ac::{Seq, SeqView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr, DiseqCnstrApi, EqCnstr, EqCnstrApi, State, StateApi, Struct, StructApi,
};
use lean_types::lean::meta::tactic::grind::types::{
    Goal, GoalApi, GoalStateApi, SolverExtensionApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    CLS_ELEM = "_",
    CLS_BASIS = "basis",
    CLS_DISEQS = "diseqs",
    CLS_PROPERTIES = "properties",
    CLS_ASSOC = "assoc",
    PP_EQ = "Eq",
    PP_NE = "Ne",
}

/// `toTraceElem e` (`cls := _`).
fn elem(msg: MessageData) -> MessageData {
    trace_node(CLS_ELEM.get(), msg, Vec::new())
}

/// `toOption cls header msgs` (private).
fn to_option(
    cls: &Name,
    header: impl FnOnce() -> MessageData,
    msgs: Vec<MessageData>,
) -> Option<MessageData> {
    if msgs.is_empty() {
        None
    } else {
        Some(trace_node(cls, header(), msgs))
    }
}

/// `Seq.denoteExpr` over the structure `s`.
fn seq_denote(s: &Struct, q: &Seq) -> Res<Expr> {
    match q.view() {
        SeqView::Var { x } => struct_var(s, x),
        SeqView::Cons { x, s: rest } => {
            let v = struct_var(s, x)?;
            let r = seq_denote(s, rest)?;
            Ok(Expr::app(Expr::app(s.op().clone(), v), r))
        }
        _ => panic_m("Seq: no other constructor"),
    }
}

fn rel_denote(s: &Struct, rel: &Name, lhs: &Seq, rhs: &Seq) -> Res<Expr> {
    let l = seq_denote(s, lhs)?;
    let r = seq_denote(s, rhs)?;
    let head = Expr::r#const(rel.clone(), List::from_vec(vec![s.u().clone()]));
    Ok([s.r#type().clone(), l, r].into_iter().fold(head, Expr::app))
}

/// `ppBasis?` (private).
fn pp_basis_q(s: &Struct) -> Res<Option<MessageData>> {
    let mut basis = Vec::new();
    let cs: Vec<EqCnstr> = s.basis().iter().cloned().collect();
    for c in cs {
        basis.push(elem(m!(rel_denote(s, PP_EQ.get(), c.lhs(), c.rhs())?)));
    }
    Ok(to_option(CLS_BASIS.get(), || m!("Basis"), basis))
}

/// `ppDiseqs?` (private).
fn pp_diseqs_q(s: &Struct) -> Res<Option<MessageData>> {
    let mut diseqs = Vec::new();
    let ds: Vec<DiseqCnstr> =
        PersistentArray::<DiseqCnstr>::cast_ref(s.diseqs()).foldl(Vec::new(), |mut v, d| {
            v.push(d.clone());
            v
        });
    for d in ds {
        diseqs.push(elem(m!(rel_denote(s, PP_NE.get(), d.lhs(), d.rhs())?)));
    }
    Ok(to_option(CLS_DISEQS.get(), || m!("Disequalities"), diseqs))
}

/// `ppStruct?` (private): the operator's basis, disequalities and (when either is nonempty) its
/// properties.
fn pp_struct_q(s: &Struct) -> Res<Option<MessageData>> {
    let mut msgs = Vec::new();
    msgs.extend(pp_basis_q(s)?);
    msgs.extend(pp_diseqs_q(s)?);
    if !msgs.is_empty() {
        let mut info = Vec::new();
        if s.comm_inst_q().get().is_some() {
            info.push(elem(m!("commutative")));
        }
        if s.idempotent_inst_q().get().is_some() {
            info.push(elem(m!("idempotent")));
        }
        if let Some(u) = s.neutral_q().get() {
            info.push(elem(m!("identity: `", u.clone(), "`")));
        }
        msgs.extend(to_option(CLS_PROPERTIES.get(), || m!("Properties"), info));
    }
    let op = s.op().clone();
    Ok(to_option(
        CLS_ASSOC.get(),
        || m!("Operator `", op, "`"),
        msgs,
    ))
}

/// `pp? goal`: the AC diagnostics, one node per operator with content (alone, or under an
/// `Operators` node).
pub fn pp_q(_m: &mut MetaM<'_>, goal: &Goal) -> Res<Option<MessageData>> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::ac::types::AC_EXT.get();
    // `acExt.getStateCore goal`: `goal.sstates[ext.id]!`.
    let Some(st) = ext
        .id()
        .to_small()
        .and_then(|i| goal.to_goal_state().sstates().get(i).cloned())
    else {
        return panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds");
    };
    let st = State::from_obj(st);
    let structs: Vec<Struct> = st.structs().iter().cloned().collect();
    let mut msgs = Vec::new();
    for s in structs.iter() {
        if let Some(msg) = pp_struct_q(s)? {
            msgs.push(msg);
        }
    }
    match msgs.len() {
        0 => Ok(None),
        1 => Ok(msgs.pop()),
        _ => Ok(Some(trace_node(CLS_ASSOC.get(), m!("Operators"), msgs))),
    }
}

/// `pp?`'s C entry signature.
pub fn entry_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<lean_types::Option<MessageData>> {
    Ok(lean_types::Option::from_option(pp_q(m, goal)?))
}

/// `push msgs msg?` (private, `AC/PP.lean`): `msgs` with `msg?`'s message, if any.
pub fn push(
    msgs: lean_obj::LArray<lean_types::lean::message::MessageData>,
    msg_q: lean_types::Option<lean_types::lean::message::MessageData>,
) -> lean_obj::LArray<lean_types::lean::message::MessageData> {
    match msg_q.get() {
        Some(msg) => msgs.push(msg.clone()),
        None => msgs,
    }
}
