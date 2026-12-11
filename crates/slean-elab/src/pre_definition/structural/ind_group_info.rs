//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/IndGroupInfo.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): mutual inductive groups and their instances.
//! `IndGroupInst.isDefEq` and `nestedTypeFormers` (MetaM over closures) stay compiled.

use lean_calls::init::meta::defs::append_index_after;
use lean_calls::lean::aux_recursor::mk_b_rec_on_name;
use lean_calls::lean::expr::{mk_app_n, mk_const};
use lean_calls::lean::message::of_expr;
use lean_obj::{HashEq, LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{InductiveVal, InductiveValApi};
use lean_types::lean::elab::pre_definition::structural::ind_group_info::{
    IndGroupInfo, IndGroupInfoApi, IndGroupInst, IndGroupInstApi,
};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::{List, ListApi};

/// `IndGroupInfo.ofInductiveVal indInfo`: the group of `indInfo`'s mutual inductives.
pub fn of_inductive_val(ind_info: InductiveVal) -> IndGroupInfo {
    IndGroupInfo::mk(
        LArray::from_vec(ind_info.all().iter().cloned().collect()),
        ind_info.num_nested().clone(),
    )
}

/// `IndGroupInfo.numMotives group`: one motive per inductive, nested ones included.
pub fn num_motives(group: &IndGroupInfo) -> Nat {
    Nat::from_u64(group.all().len() as u64).add(group.num_nested())
}

/// `IndGroupInfo.brecOnName info idx`: the `brecOn` of the group's `idx`th motive (the nested
/// ones numbered after the first inductive's).
pub fn brec_on_name(info: &IndGroupInfo, idx: &Nat) -> Name {
    if let Some(n) = idx.to_u64().and_then(|i| info.all().get(i as usize)) {
        return mk_b_rec_on_name(n.clone());
    }
    let j = idx
        .sub(&Nat::from_u64(info.all().len() as u64))
        .add(&Nat::from_u64(1));
    append_index_after(brec_on_name(info, &Nat::from_u64(0)), j)
}

/// The derived `BEq IndGroupInfo`.
pub fn ind_group_info_beq(a: &IndGroupInfo, b: &IndGroupInfo) -> bool {
    let name_beq = |x: &Name, y: &Name| {
        <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(x.as_obj(), y.as_obj())
    };
    a.all().len() == b.all().len()
        && a.all()
            .iter()
            .zip(b.all().iter())
            .all(|(x, y)| name_beq(x, y))
        && a.num_nested() == b.num_nested()
}

/// The group's first inductive applied to the instance's levels and parameters.
fn head(igi: &IndGroupInst, n: Name, us: List<Level>) -> Expr {
    mk_app_n(mk_const(n, us), igi.params())
}

/// `IndGroupInst.toMessageData igi`: the instance as `T.{us} params`.
pub fn ind_group_inst_to_message_data(igi: IndGroupInst) -> MessageData {
    let n = igi
        .to_ind_group_info()
        .all()
        .get(0)
        .cloned()
        .expect("index out of bounds");
    of_expr(head(&igi, n, igi.levels().clone()))
}

/// `IndGroupInst.brecOn group lvl idx`: the instance's `idx`th `brecOn` at motive level `lvl`.
pub fn ind_group_inst_brec_on(group: &IndGroupInst, lvl: Level, idx: &Nat) -> Expr {
    let n = brec_on_name(group.to_ind_group_info(), idx);
    head(group, n, List::cons(lvl, group.levels().clone()))
}

lean_obj::import! {
    pap fn ind_group_inst_to_message_data_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_Structural_IndGroupInst_toMessageData" / 1;
}

static INST_TO_MESSAGE_DATA_IND_GROUP_INST: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| ind_group_inst_to_message_data_pap().into_obj());

/// `instToMessageDataIndGroupInst`: `IndGroupInst.toMessageData` as a closure.
pub fn inst_to_message_data_ind_group_inst() -> lean_obj::Obj {
    INST_TO_MESSAGE_DATA_IND_GROUP_INST.get().clone()
}
