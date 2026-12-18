//! Port of Lean v4.33.1's `src/Lean/Meta/Tactic/BVDecide/Normalize/IntToBitVec.lean`
//! (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the pre processing pass that reduces
//! `UIntX`/`IntX` to `BitVec` with the `int_toBitVec` simp set, discharging the side conditions on
//! `System.Platform.numBits` with a hypothesis that fixes it, if there is one. (`SizeState`'s
//! `M.addSizeTerm` and `M.addSizeHyp` are unused in Lean as well.)

use crate::core::rt::trace::MetaStack;
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::{MetaM, PreProcessM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    EQ = "Eq",
    EQ_SYMM = "Eq.symm",
    NUM_BITS = "System.Platform.numBits",
}

/// `let_expr Eq α lhs rhs := e` (also a `do` block's `match_expr e with | Eq eqTyp lhs rhs`):
/// the type and sides of an equality.
fn match_eq(m: &mut MetaM<'_>, e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let mut args = crate::meta::expr_match::safe::app_args_m(m, e, EQ.get(), 3)?.into_iter();
    Some((args.next()?, args.next()?, args.next()?))
}

/// `intToBitVecPass.run' goal`: the non-dependent propositional hypotheses simplified with the
/// `int_toBitVec` theorems; `none` once the goal is closed.
pub fn int_to_bit_vec_run(m: &mut PreProcessM<'_>, goal: MVarId) -> Res<Option<MVarId>> {
    use lean_types::init::meta_types::SimpConfigApi as _;
    use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi as _;
    let int_to_bv_thms = crate::simp::simp_theorems::exports::simp_extension_get_theorems(
        m.meta_m_mut().inner_mut(),
        crate::lean_globals::lean::meta::tactic::bv_decide::attr::META_INT_TO_BIT_VEC_EXT.get(),
    )?;
    let cfg = super::basic::get_config(m);
    let config = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone()
        .with_fail_if_unchanged(false)
        .with_zeta_delta(true)
        // leanprover/lean4/pull/7509
        .with_implicit_def_eq_proofs(false)
        .with_max_steps(cfg.max_steps().clone())
        .with_instances(true);
    let congr_theorems = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
        m.meta_m_mut().inner_mut(),
    )?;
    let simp_ctx = crate::simp::types::mk_context(
        m.meta_m_mut(),
        config,
        LArray::new().push(int_to_bv_thms),
        congr_theorems,
        crate::data::data::options::empty(),
    );
    let num_bits_eq = find_num_bits_eq(m.meta_m_mut(), &goal)?;
    let discharge = match num_bits_eq {
        Some((width, proof)) => {
            lean_types::Option::some(discharge_pap(width.into_obj(), proof.into_obj()).into_obj())
        }
        None => lean_types::Option::none(),
    };
    let hyps = crate::meta::tactic_util::get_nondep_prop_hyps(m.meta_m_mut(), &goal)?;
    let (result, _) = crate::simp::main::simp_goal(
        m.meta_m_mut(),
        goal,
        simp_ctx,
        LArray::new(),
        discharge,
        true,
        LArray::from_vec(hyps),
        crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
            .get()
            .clone(),
    )?;
    Ok(result.map(|(_, goal)| goal))
}

/// `intToBitVecPass`' discharger (`intToBitVecPass._lam_0`, the width and proof of
/// `numBits = width` captured): `proof` for the proposition `numBits = width`.
fn num_bits_discharge(
    m: &mut lean_types::monad::MetaSimpM<'_>,
    width: &Nat,
    proof: Expr,
    prop: Expr,
) -> Res<Option<Expr>> {
    let mm = m.meta_m_mut();
    let prop = mm.instantiate_mvars(prop);
    let Some((_, lhs, rhs)) = match_eq(mm, &prop) else {
        return Ok(None);
    };
    if !crate::data::vocab::expr::is_const_of(&lhs, NUM_BITS.get()) {
        return Ok(None);
    }
    let Some(val) = crate::meta::lit_values::exports::get_nat_value_q(mm, &rhs)?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    if *width != val {
        return Ok(None);
    }
    Ok(Some(proof))
}

/// `intToBitVecPass.findNumBitsEq goal`: `System.Platform.numBits = const` and its proof, from
/// the first hypothesis of the goal's context that equates `numBits` with something, if that is a
/// numeral.
fn find_num_bits_eq(m: &mut MetaM<'_>, goal: &MVarId) -> Res<Option<(Nat, Expr)>> {
    m.with_mvar_context(goal, find_num_bits_eq_body)
}

/// `intToBitVecPass.findNumBitsEq`'s body (`findNumBitsEq._lam_0`), in the goal's context.
fn find_num_bits_eq_body(m: &mut MetaM<'_>) -> Res<Option<(Nat, Expr)>> {
    for hyp in crate::meta::tactic_util::get_prop_hyps(m)? {
        let ty = crate::meta::meta_basic::exports::fvar_id_get_type(m, hyp.clone())?;
        let ty = m.instantiate_mvars(ty);
        let Some((eq_typ, lhs, rhs)) = match_eq(m, &ty) else {
            continue;
        };
        let num_bits = NUM_BITS.get();
        if crate::data::vocab::expr::is_const_of(&lhs, num_bits) {
            let Some(val) = crate::meta::lit_values::exports::get_nat_value_q(m, &rhs)?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            return Ok(Some((val, Expr::fvar(hyp))));
        } else if crate::data::vocab::expr::is_const_of(&rhs, num_bits) {
            let Some(val) = crate::meta::lit_values::exports::get_nat_value_q(m, &lhs)?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            let symm = Expr::r#const(
                EQ_SYMM.get().clone(),
                lean_types::List::cons(Level::succ(Level::zero()), lean_types::List::nil()),
            );
            let proof = crate::data::vocab::expr::mk_app_n(
                symm,
                &LArray::from_vec(vec![eq_typ, lhs, rhs, Expr::fvar(hyp)]),
            );
            return Ok(Some((val, proof)));
        }
    }
    Ok(None)
}

lean_obj::import! {
    /// `intToBitVecPass._lam_0 width proof`: the discharger, a `Simp.Discharge`.
    pap fn discharge_pap(width: lean_obj::Obj, proof: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass___lam__0___boxed" / 11;
}

// ----- C entries (the compiled signatures' argument forms)

/// `intToBitVecPass._lam_1`: `intToBitVecPass.run'`, the function its constant's closure runs.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass._lam_1",
    via = "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessM",
    boxed
)]
pub fn entry_int_to_bit_vec_run(
    m: &mut PreProcessM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<MVarId>> {
    Ok(lean_types::Option::from_option(int_to_bit_vec_run(
        m, goal,
    )?))
}

/// `intToBitVecPass._lam_0 width proof prop`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass._lam_0",
    via = "Lean.Meta.Simp.SimpM",
    boxed
)]
pub fn entry_num_bits_discharge(
    m: &mut lean_types::monad::MetaSimpM<'_>,
    width: &Nat,
    proof: Expr,
    prop: Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(num_bits_discharge(
        m, width, proof, prop,
    )?))
}

/// `intToBitVecPass.findNumBitsEq goal`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec.0.Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass.findNumBitsEq",
    boxed
)]
pub fn entry_find_num_bits_eq(
    m: &mut MetaM<'_>,
    goal: MVarId,
) -> Res<lean_types::Option<lean_types::Prod<Nat, Expr>>> {
    Ok(lean_types::Option::from_option(
        find_num_bits_eq(m, &goal)?.map(|(w, p)| lean_types::Prod::new(w, p)),
    ))
}

/// `intToBitVecPass.findNumBitsEq._lam_0`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec.0.Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass.findNumBitsEq._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_find_num_bits_eq_body(
    m: &mut MetaM<'_>,
) -> Res<lean_types::Option<lean_types::Prod<Nat, Expr>>> {
    Ok(lean_types::Option::from_option(
        find_num_bits_eq_body(m)?.map(|(w, p)| lean_types::Prod::new(w, p)),
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass___lam__1___boxed" / 8;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass", module = "Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec")] pub c_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass "Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass" = {
        let v_x_1 = obj(p_l_lean_meta_tactic_bvdecide_normalize_inttobitvecpass_lam_1_boxed_0());
        let v_name = s("intToBitVec");
        let v_x_2 = f_l_lean_name_mkstr1(v_name.clone());
        ctor(0, [v_x_2.clone(), v_x_1.clone()], 0).finish()
    } }
}
