//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/Structural/IndGroupInfo.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): mutual inductive groups and their instances.
//! `IndGroupInst.isDefEq` and `nestedTypeFormers` (MetaM over closures) stay compiled.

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
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInfo.ofInductiveVal")]
pub fn of_inductive_val(ind_info: InductiveVal) -> IndGroupInfo {
    IndGroupInfo::mk(
        LArray::from_vec(ind_info.all().iter().cloned().collect()),
        ind_info.num_nested().clone(),
    )
}

/// `IndGroupInfo.numMotives group`: one motive per inductive, nested ones included.
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInfo.numMotives", boxed)]
pub fn num_motives(group: &IndGroupInfo) -> Nat {
    Nat::from_u64(group.all().len() as u64).add(group.num_nested())
}

/// `IndGroupInfo.brecOnName info idx`: the `brecOn` of the group's `idx`th motive (the nested
/// ones numbered after the first inductive's).
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInfo.brecOnName", boxed)]
pub fn brec_on_name(info: &IndGroupInfo, idx: &Nat) -> Name {
    if let Some(n) = idx.to_u64().and_then(|i| info.all().get(i as usize)) {
        return crate::core::aux_recursor::mk_b_rec_on_name(n.clone());
    }
    let j = idx
        .sub(&Nat::from_u64(info.all().len() as u64))
        .add(&Nat::from_u64(1));
    slean_init::core_data::init::meta::defs::name_append_index_after(
        brec_on_name(info, &Nat::from_u64(0)),
        j,
    )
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
    crate::data::vocab::expr::mk_app_n(crate::data::vocab::expr::mk_const(n, us), igi.params())
}

/// `IndGroupInst.toMessageData igi`: the instance as `T.{us} params`.
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInst.toMessageData")]
pub fn ind_group_inst_to_message_data(igi: IndGroupInst) -> MessageData {
    let n = igi
        .to_ind_group_info()
        .all()
        .get(0)
        .cloned()
        .expect("index out of bounds");
    crate::data::vocab::message_format::of_expr_port(head(&igi, n, igi.levels().clone()))
}

/// `IndGroupInst.brecOn group lvl idx`: the instance's `idx`th `brecOn` at motive level `lvl`.
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInst.brecOn", boxed)]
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
#[lean_obj::lean_export(
    "Lean.Elab.Structural.instToMessageDataIndGroupInst",
    module = "Lean.Elab.PreDefinition.Structural.IndGroupInfo"
)]
pub fn inst_to_message_data_ind_group_inst() -> lean_obj::Obj {
    INST_TO_MESSAGE_DATA_IND_GROUP_INST.get().clone()
}

type MetaResult<T> = Result<T, lean_types::lean::exception::Exception>;

/// `IndGroupInst.isDefEq igi1 igi2`: the same group, equivalent levels and definitionally equal
/// parameters (`isDefEqGuarded`, stopping at the first pair that is not).
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInst.isDefEq", boxed)]
pub fn ind_group_inst_is_def_eq(
    m: &mut lean_types::monad::MetaM<'_>,
    igi1: IndGroupInst,
    igi2: IndGroupInst,
) -> MetaResult<bool> {
    use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi as _;
    if !ind_group_info_beq(igi1.to_ind_group_info(), igi2.to_ind_group_info()) {
        return Ok(false);
    }
    let (l1, l2): (Vec<Level>, Vec<Level>) = (
        igi1.levels().iter().cloned().collect(),
        igi2.levels().iter().cloned().collect(),
    );
    if l1.len() != l2.len() {
        return Ok(false);
    }
    if !l1
        .iter()
        .zip(l2.iter())
        .all(|(a, b)| crate::data::vocab::level::is_equiv(a, b))
    {
        return Ok(false);
    }
    if igi1.params().len() != igi2.params().len() {
        return Ok(false);
    }
    for (e1, e2) in igi1.params().iter().zip(igi2.params().iter()) {
        if !crate::meta::basic_misc::exports::is_def_eq_guarded(m, e1.clone(), e2.clone())? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `IndGroupInst.nestedTypeFormers igi`: the nested type formers of the group with its
/// parameters, from the recursor's auxiliary motives (each without its last argument, over that
/// argument's type).
#[lean_obj::lean_export("Lean.Elab.Structural.IndGroupInst.nestedTypeFormers", boxed)]
pub fn ind_group_inst_nested_type_formers(
    m: &mut lean_types::monad::MetaM<'_>,
    igi: IndGroupInst,
) -> MetaResult<LArray<Expr>> {
    use crate::meta::basic::MetaOps;
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, RecursorValApi as _,
    };
    use lean_types::lean::elab::pre_definition::structural::ind_group_info::{
        IndGroupInfoApi as _, IndGroupInstApi as _,
    };
    use lean_types::lean::level::LevelApi as _;
    let info = igi.to_ind_group_info().clone();
    let info = &info;
    if info.num_nested().is_zero() {
        return Ok(LArray::new());
    }
    let first = info.all().get(0).cloned().unwrap_or_else(Name::anonymous);
    let rec_name = Name::str(first, lean_obj::LString::new("rec"));
    // `getConstInfoRec recName`
    let env = {
        use crate::core::rt::CoreOps;
        m.inner().env()
    };
    let found = crate::env::environment::find_q(env, rec_name.clone(), false);
    let rec_val = match found.get().map(|c| c.view()) {
        Some(ConstantInfoView::RecInfo { val }) => val.clone(),
        _ => {
            let msg = crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(rec_name, false),
                "` is not a recursor"
            );
            return crate::elab::port_util::throw_error(m, msg);
        }
    };
    if rec_val.num_motives() != &num_motives(info) {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.Elab.Structural.IndGroupInst.nestedTypeFormers",
            "Lean.Elab.PreDefinition.Structural.IndGroupInfo",
            104,
            2,
            "assertion violation: recInfo.numMotives = igi.numMotives\n  ",
        );
    }
    let lvls =
        if igi.levels().iter().count() == rec_val.to_constant_val().level_params().iter().count() {
            igi.levels().clone()
        } else {
            List::cons(Level::zero(), igi.levels().clone())
        };
    let aux = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(rec_name, lvls),
        igi.params(),
    );
    let motives = crate::meta::infer_type::exports::infer_argument_types_n(
        m,
        rec_val.num_motives().clone(),
        aux,
    )?;
    let n_all = info.all().len();
    let mut out = Vec::new();
    for motive in motives.iter().skip(n_all) {
        let t = m.forall_telescope_reducing(motive.clone(), false, true, |m, xs, _| {
            let Some(last) = xs.last().cloned() else {
                return crate::meta::imports::panic_meta(
                    m,
                    "Lean.Elab.Structural.IndGroupInst.nestedTypeFormers",
                    "Lean.Elab.PreDefinition.Structural.IndGroupInfo",
                    113,
                    6,
                    "assertion violation: xs.size > 0\n      ",
                );
            };
            let ty = crate::meta::infer_type::exports::infer_type_imp(m, last)?;
            let init = LArray::from_vec(xs[..xs.len() - 1].to_vec());
            crate::meta::binding::exports::mk_forall_fvars(
                m,
                &init,
                ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })?;
        out.push(t);
    }
    Ok(LArray::from_vec(out))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ind_group_info/derived.rs"]
pub mod derived;
