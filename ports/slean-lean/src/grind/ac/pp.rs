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
use slean_rt::containers::PersistentArrayExt;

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
#[lean_obj::lean_export("Lean.Meta.Grind.AC.pp?", boxed)]
pub fn entry_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<lean_types::Option<MessageData>> {
    Ok(lean_types::Option::from_option(pp_q(m, goal)?))
}

/// `push msgs msg?` (private, `AC/PP.lean`): `msgs` with `msg?`'s message, if any.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.PP.0.Lean.Meta.Grind.AC.push")]
pub fn push(
    msgs: lean_obj::LArray<lean_types::lean::message::MessageData>,
    msg_q: lean_types::Option<lean_types::lean::message::MessageData>,
) -> lean_obj::LArray<lean_types::lean::message::MessageData> {
    match msg_q.get() {
        Some(msg) => msgs.push(msg.clone()),
        None => msgs,
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio(x_1: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadEIO";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__0___boxed" / 7;
        pap fn p_l_lean_meta_instmonadmetam_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instMonadMetaM___lam__1___boxed" / 9;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.PP.0.Lean.Meta.Grind.AC.instMonadGetStructM", module = "Lean.Meta.Tactic.Grind.AC.PP")] pub c_l_private_lean_meta_tactic_grind_ac_pp_0_lean_meta_grind_ac_instmonadgetstructm "_private.Lean.Meta.Tactic.Grind.AC.PP.0.Lean.Meta.Grind.AC.instMonadGetStructM" = {
        let v2153_x_1 = f_l_instmonadeio(boxed(0));
        let x_1 = f_l_statereft_x27_instmonad_redarg(v2153_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_meta_instmonadmetam_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_meta_instmonadmetam_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_39 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_39.clone();
        let x_38 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_38.clone();
        obj(p_l_statet_get_3(boxed(0), boxed(0), x_36.clone()))
    } }
}
