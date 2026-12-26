//! `Lean.Meta.Match.CaseValues` (`Lean/Meta/Match/CaseValues.lean`): splitting a goal on the
//! values of a variable of a type with decidable equality.

use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, FVarId, MVarId};
use lean_types::lean::meta::r#match::case_values::{CaseValuesSubgoal, CaseValuesSubgoalApi};
use lean_types::prelude::*;

names! {
    CASE_VALUE = "caseValue";
    CASE_VALUES = "caseValues";
    NOT = "Not";
    DITE = "dite";
    CASE = "case";
    H = "h";
}

/// `caseValue mvarId fvarId value hName`: splits the goal `... |- C x` (`x` is `fvarId`) into
/// `..., |- (h : x = value) → C x` and `..., |- (h : x ≠ value) → C x`.
pub fn case_value(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    value: &Expr,
    h_name: &Name,
) -> R<(MVarId, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let tag = get_tag(m, mvar_id)?;
        crate::meta::tactic_util::exports::check_not_assigned(
            m,
            mvar_id.clone(),
            CASE_VALUE.get().clone(),
        )?;
        let target = get_mvar_type(m, mvar_id)?;
        let v = crate::meta::lit_values::exports::norm_lit_value(m, value.clone())?;
        let x_eq_value = mk_eq(m, mk_fvar(fvar_id), v)?;
        let x_neq_value = Expr::app(mk_const0(NOT.get()), x_eq_value.clone());
        let then_target = Expr::forall_e(
            h_name.clone(),
            x_eq_value.clone(),
            target.clone(),
            BinderInfo::Default,
        );
        let else_target = Expr::forall_e(h_name.clone(), x_neq_value, target, BinderInfo::Default);
        let then_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, then_target, tag.clone())?;
        let else_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, else_target, tag)?;
        let none = lean_types::Option::none;
        let some = lean_types::Option::some;
        let args = LArray::from_vec(vec![
            none(),
            some(x_eq_value),
            none(),
            some(then_mvar.clone()),
            some(else_mvar.clone()),
        ]);
        let val = crate::meta::app_builder::exports::mk_app_opt_m(m, DITE.get().clone(), args)?;
        assign(m, mvar_id, val);
        Ok((mvar_id_of(&then_mvar), mvar_id_of(&else_mvar)))
    })
}

/// `caseValues mvarId fvarId values hNamePrefix needHyps`: splits the goal `... |- C x` into
/// `values.size + 1` subgoals, one per value (`x` substituted by it) and the "else" case.
pub fn case_values(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    values: &[Expr],
    h_name_prefix: &Name,
    need_hyps: bool,
) -> R<Vec<CaseValuesSubgoal>> {
    case_values_loop(
        m,
        fvar_id,
        h_name_prefix,
        need_hyps,
        Nat::small(1),
        mvar_id.clone(),
        values,
        Vec::new(),
        Vec::new(),
    )
}

/// `n.appendIndexAfter i`
fn after(n: &Name, i: &Nat) -> Name {
    slean_init::core_data::init::meta::defs::name_append_index_after(n.clone(), i.clone())
}

/// `caseValues.loop i mvarId values hs subgoals`.
#[allow(clippy::too_many_arguments)]
fn case_values_loop(
    m: &mut MetaM<'_>,
    fvar_id: &FVarId,
    h_name_prefix: &Name,
    need_hyps: bool,
    i: Nat,
    mvar_id: MVarId,
    values: &[Expr],
    hs: Vec<FVarId>,
    subgoals: Vec<CaseValuesSubgoal>,
) -> R<Vec<CaseValuesSubgoal>> {
    let (mut i, mut mvar_id, mut hs, mut subgoals) = (i, mvar_id, hs, subgoals);
    let mut vs = values.iter().peekable();
    loop {
        let Some(v) = vs.next() else {
            return throw_tactic_ex(
                m,
                CASE_VALUES.get(),
                &mvar_id,
                Some(m!("list of values must not be empty")),
            );
        };
        let (then_mvar_id, else_mvar_id) =
            case_value(m, &mvar_id, fvar_id, v, &after(h_name_prefix, &i))?;
        crate::meta::tactic_util::exports::append_tag_suffix(
            m,
            then_mvar_id.clone(),
            &after(CASE.get(), &i),
        )?;
        let then_mvar_id = crate::meta::meta_tactic::clear::exports::try_clear_many(
            m,
            then_mvar_id,
            &larray(&hs),
        )?;
        let r = crate::meta::meta_tactic::subst::exports::intro_subst_eq(m, then_mvar_id, true)?;
        let (s, then_mvar_id) = (r.fst().clone(), r.snd().clone());
        subgoals.push(CaseValuesSubgoal::mk(
            then_mvar_id,
            LArray::from_vec(vec![]),
            s,
        ));
        let else_mvar_id = if need_hyps {
            let r = crate::meta::meta_tactic::intro::exports::intro1p(m, else_mvar_id)?;
            hs.push(r.fst().clone());
            r.snd().clone()
        } else {
            crate::meta::meta_tactic::intro::exports::intro1_underscore(m, else_mvar_id)?
        };
        if vs.peek().is_none() {
            crate::meta::tactic_util::exports::append_tag_suffix(
                m,
                else_mvar_id.clone(),
                &after(CASE.get(), &i.add(&Nat::small(1))),
            )?;
            subgoals.push(CaseValuesSubgoal::mk(
                else_mvar_id,
                larray(&hs),
                subst_empty(),
            ));
            return Ok(subgoals);
        }
        i = i.add(&Nat::small(1));
        mvar_id = else_mvar_id;
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.caseValues", boxed)]
    pub fn case_values(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        values: LArray<Expr>,
        h_name_prefix: Name,
        need_hyps: bool,
    ) -> R<LArray<CaseValuesSubgoal>> {
        let values = vec_of_array(&values);
        let r = super::case_values(m, &mvar_id, &fvar_id, &values, &h_name_prefix, need_hyps)?;
        Ok(LArray::from_vec(r))
    }

    /// `caseValues.loop fvarId hNamePrefix needHyps i mvarId values hs subgoals` (private).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.CaseValues.0.Lean.Meta.caseValues.loop",
        boxed
    )]
    pub fn case_values_loop(
        m: &mut MetaM<'_>,
        fvar_id: FVarId,
        h_name_prefix: Name,
        need_hyps: bool,
        i: Nat,
        mvar_id: MVarId,
        values: lean_types::List<Expr>,
        hs: LArray<FVarId>,
        subgoals: LArray<CaseValuesSubgoal>,
    ) -> R<LArray<CaseValuesSubgoal>> {
        let values = vec_of(&values);
        let r = super::case_values_loop(
            m,
            &fvar_id,
            &h_name_prefix,
            need_hyps,
            i,
            mvar_id,
            &values,
            hs.iter().cloned().collect(),
            subgoals.iter().cloned().collect(),
        )?;
        Ok(LArray::from_vec(r))
    }

    /// `caseValue` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Match.CaseValues.0.Lean.Meta.caseValue", boxed)]
    pub fn case_value(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        value: Expr,
        h_name: Name,
    ) -> R<lean_types::Prod<MVarId, MVarId>> {
        let (a, b) = super::case_value(m, &mvar_id, &fvar_id, &value, &h_name)?;
        Ok(pair(a, b))
    }
}

/// `h`, `caseValues`' default prefix.
pub fn default_h_name_prefix() -> &'static Name {
    H.get()
}
