//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Structural/RecArgInfo.lean` (Copyright (c)
//! 2021 Microsoft Corporation, Apache 2.0): the recursive argument's positions.

use crate::sym::elab::pre_definition::util::NatExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi;
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `FixedParamPerm.isFixed perm i`: `perm[i]?` is `some (some _)`.
pub(crate) fn perm_is_fixed(perm: &LArray<lean_types::Option<Nat>>, i: usize) -> bool {
    matches!(perm.get(i).map(|o| o.get().is_some()), Some(true))
}

/// `FixedParamPerm.numFixed perm`: the number of fixed parameters.
pub(crate) fn perm_num_fixed(perm: &LArray<lean_types::Option<Nat>>) -> usize {
    perm.iter().filter(|o| o.get().is_some()).count()
}

/// `RecArgInfo.indicesAndRecArgPos info`.
pub fn indices_and_rec_arg_pos(info: &RecArgInfo) -> LArray<Nat> {
    info.indices_pos().clone().push(info.rec_arg_pos().clone())
}

/// `RecArgInfo.pickIndicesMajor info xs`: the indices and the major argument (in
/// `indicesPos ++ [recArgPos]` order), and the other varying arguments (in their order).
pub fn pick_indices_major(info: &RecArgInfo, xs: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    let perm = info.fixed_param_perm();
    // `buildArgs` with `numFixed` dummies (`Sort 0`) where the fixed parameters are.
    let dummies = LArray::from_vec(vec![
        Expr::sort(lean_types::lean::level::Level::zero());
        perm_num_fixed(perm)
    ]);
    let all = crate::meta::fixed_params::perm_build_args_as::<Expr>(
        perm.clone(),
        &dummies,
        LArray::from_vec(xs.to_vec()),
    );
    let all: Vec<Expr> = all.iter().cloned().collect();
    let index_major_pos: Vec<usize> = indices_and_rec_arg_pos(info)
        .iter()
        .map(|n| n.to_usize().unwrap_or(usize::MAX))
        .collect();
    let mut index_major = Vec::with_capacity(index_major_pos.len());
    for &j in &index_major_pos {
        index_major.push(get_bang(&all, j));
    }
    let mut others = Vec::new();
    for (i, x) in all.iter().enumerate() {
        if !index_major_pos.contains(&i) && !perm_is_fixed(perm, i) {
            others.push(x.clone());
        }
    }
    (index_major, others)
}

pub(crate) use crate::sym::elab::pre_definition::util::get_bang;

/// `RecArgInfo.indName! info`.
pub fn ind_name_bang(info: &RecArgInfo) -> Name {
    let all = info.ind_group_inst().to_ind_group_info().all().clone();
    match info.ind_idx().to_usize().and_then(|i| all.get(i).cloned()) {
        Some(n) => n,
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `RecArgInfo.indicesAndRecArgPos info`.
#[lean_obj::lean_export("Lean.Elab.Structural.RecArgInfo.indicesAndRecArgPos")]
pub fn entry_indices_and_rec_arg_pos(info: RecArgInfo) -> LArray<Nat> {
    indices_and_rec_arg_pos(&info)
}

/// `RecArgInfo.pickIndicesMajor info xs`.
#[lean_obj::lean_export("Lean.Elab.Structural.RecArgInfo.pickIndicesMajor")]
pub fn entry_pick_indices_major(
    info: RecArgInfo,
    xs: LArray<Expr>,
) -> lean_types::Prod<LArray<Expr>, LArray<Expr>> {
    let v: Vec<Expr> = xs.iter().cloned().collect();
    let (a, b) = pick_indices_major(&info, &v);
    lean_types::Prod::new(LArray::from_vec(a), LArray::from_vec(b))
}

/// `RecArgInfo.indName! info`.
#[lean_obj::lean_export("Lean.Elab.Structural.RecArgInfo.indName!", boxed)]
pub fn entry_ind_name_bang(info: &RecArgInfo) -> Name {
    ind_name_bang(info)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "rec_arg_info/derived.rs"]
pub mod derived;
