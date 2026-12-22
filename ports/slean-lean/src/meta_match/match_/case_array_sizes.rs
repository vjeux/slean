//! `Lean.Meta.Match.CaseArraySizes` (`Lean/Meta/Match/CaseArraySizes.lean`): splitting a goal
//! on the size of an array, for array literal patterns.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::match_::case_values::case_values;
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId, Literal, MVarId};
use lean_types::lean::meta::r#match::case_array_sizes::{
    CaseArraySizesSubgoal, CaseArraySizesSubgoalApi,
};
use lean_types::lean::meta::r#match::case_values::CaseValuesSubgoalApi;
use lean_types::prelude::*;

crate::meta_match_name! {
    ARRAY = "Array",
    ARRAY_GET_LIT = "Array.getLit",
    ARRAY_TO_ARRAY_LIT_EQ = "Array.toArrayLit_eq",
    ARRAY_SIZE = "Array.size",
    H_EQ_A_LIT = "hEqALit",
    A_SIZE = "aSize",
    NAT = "Nat",
    X = "x",
    H = "h",
}

fn mk_raw_nat_lit(n: usize) -> Expr {
    Expr::lit(Literal::nat_val(Nat::small(n)))
}

/// `getArrayArgType a`.
pub fn get_array_arg_type(m: &mut MetaM<'_>, a: &Expr) -> R<Expr> {
    let a_type = infer_type(m, a)?;
    let a_type = whnf_d(m, &a_type)?;
    if !is_app_of_arity(&a_type, ARRAY.get(), 1) {
        return throw_error(m, m!("array expected", indent_expr(a)));
    }
    Ok(app_arg(&a_type))
}

/// `mkArrayGetLit a i n h`.
fn mk_array_get_lit(m: &mut MetaM<'_>, a: &Expr, i: usize, n: usize, h: &Expr) -> R<Expr> {
    let lt = crate::meta::app_builder::exports::mk_lt(m, mk_raw_nat_lit(i), mk_raw_nat_lit(n))?;
    let lt_prf = crate::meta::app_builder::exports::mk_decide_proof(m, lt)?;
    mk_app_m(
        m,
        ARRAY_GET_LIT.get(),
        &[a.clone(), mk_raw_nat_lit(i), h.clone(), lt_prf],
    )
}

/// `introArrayLit.loop i xs args`.
#[allow(clippy::too_many_arguments)]
fn intro_array_lit_loop(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    a: &Expr,
    n: usize,
    x_name_prefix: &Name,
    a_size_eq_n: &Expr,
    alpha: &Expr,
    i: usize,
    xs: Vec<Expr>,
    args: Vec<Expr>,
) -> R<(Expr, Vec<Expr>)> {
    if i < n {
        with_local_decl_d(
            m,
            append_index_after(x_name_prefix, i + 1),
            alpha.clone(),
            |m, xi| {
                let mut xs = xs;
                xs.push(xi);
                let ai = mk_array_get_lit(m, a, i, n, a_size_eq_n)?;
                let mut args = args;
                args.push(ai);
                intro_array_lit_loop(
                    m,
                    mvar_id,
                    a,
                    n,
                    x_name_prefix,
                    a_size_eq_n,
                    alpha,
                    i + 1,
                    xs,
                    args,
                )
            },
        )
    } else {
        let xs_lit =
            crate::meta::app_builder::exports::mk_array_lit(m, alpha.clone(), list(xs.clone()))?;
        let a_eq_xs_lit = mk_eq(m, a.clone(), xs_lit)?;
        let a_eq_lit_prf = mk_app_m(
            m,
            ARRAY_TO_ARRAY_LIT_EQ.get(),
            &[a.clone(), mk_raw_nat_lit(n), a_size_eq_n.clone()],
        )?;
        with_local_decl_d(m, H_EQ_A_LIT.get().clone(), a_eq_xs_lit, |m, heq| {
            let target = get_mvar_type(m, mvar_id)?;
            let mut ys = xs;
            ys.push(heq);
            let new_target = mk_forall_fvars(m, &ys, target)?;
            let mut args = args;
            args.push(a_eq_lit_prf);
            Ok((new_target, args))
        })
    }
}

/// `introArrayLit mvarId a n xNamePrefix aSizeEqN`.
fn intro_array_lit(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    a: &Expr,
    n: usize,
    x_name_prefix: &Name,
    a_size_eq_n: &Expr,
) -> R<MVarId> {
    let alpha = get_array_arg_type(m, a)?;
    let (new_target, args) = intro_array_lit_loop(
        m,
        mvar_id,
        a,
        n,
        x_name_prefix,
        a_size_eq_n,
        &alpha,
        0,
        Vec::new(),
        Vec::new(),
    )?;
    let tag = get_tag(m, mvar_id)?;
    let new_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, new_target, tag)?;
    assign(m, mvar_id, mk_app_n(new_mvar.clone(), &args));
    Ok(mvar_id_of(&new_mvar))
}

/// `caseArraySizes mvarId fvarId sizes xNamePrefix hNamePrefix`: splits the goal `... |- C a`
/// into `sizes.size + 1` subgoals, one per size (`a` replaced by a literal of fresh elements)
/// and one with the disequalities.
pub fn case_array_sizes(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    sizes: &[usize],
    x_name_prefix: &Name,
    h_name_prefix: &Name,
) -> R<Vec<CaseArraySizesSubgoal>> {
    m.with_mvar_context(mvar_id, |m| {
        let a = mk_fvar(fvar_id);
        let a_size = mk_app_m(m, ARRAY_SIZE.get(), std::slice::from_ref(&a))?;
        let mvar_id = crate::meta::meta_tactic::assert::exports::assert_ext(
            m,
            mvar_id.clone(),
            A_SIZE.get().clone(),
            mk_const0(NAT.get()),
            a_size,
            H.get().clone(),
        )?;
        let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
        let (a_size_fvar_id, mvar_id) = (r.fst().clone(), r.snd().clone());
        let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
        let (h_eq, mvar_id) = (r.fst().clone(), r.snd().clone());
        let values: Vec<Expr> = sizes.iter().map(|n| mk_raw_nat_lit(*n)).collect();
        let subgoals = case_values(m, &mvar_id, &a_size_fvar_id, &values, h_name_prefix, true)?;
        let mut out = Vec::with_capacity(subgoals.len());
        for (i, subgoal) in subgoals.iter().enumerate() {
            let s = subgoal.subst().clone();
            let mvar_id = subgoal.mvar_id().clone();
            if i < sizes.len() {
                let h_eq_sz = fvar_id_of(&subst_get(&s, &h_eq));
                let n = sizes[i];
                out.push(m.with_mvar_context(&mvar_id, |m| {
                    let h_eq_sz_symm = mk_eq_symm(m, mk_fvar(&h_eq_sz))?;
                    let mvar_id =
                        intro_array_lit(m, &mvar_id, &a, n, x_name_prefix, &h_eq_sz_symm)?;
                    let r = crate::meta::meta_tactic::intro::exports::intro_n(
                        m,
                        mvar_id,
                        Nat::small(n),
                        lean_types::List::nil(),
                        false,
                    )?;
                    let (xs, mvar_id) = (r.fst().clone(), r.snd().clone());
                    let r = crate::meta::meta_tactic::intro::exports::intro1(m, mvar_id)?;
                    let (h_eq_lit, mvar_id) = (r.fst().clone(), r.snd().clone());
                    let mvar_id = crate::meta::meta_tactic::clear::exports::clear(
                        m,
                        mvar_id,
                        h_eq_sz.clone(),
                    )?;
                    let r = crate::meta::meta_tactic::subst::exports::subst_core(
                        m,
                        mvar_id,
                        h_eq_lit,
                        false,
                        s.clone(),
                        true,
                        false,
                    )?;
                    let (s, mvar_id) = (r.fst().clone(), r.snd().clone());
                    Ok(CaseArraySizesSubgoal::mk(
                        mvar_id,
                        xs,
                        LArray::from_vec(vec![]),
                        s,
                    ))
                })?);
            } else {
                let r = crate::meta::meta_tactic::subst::exports::subst_core(
                    m,
                    mvar_id,
                    h_eq.clone(),
                    false,
                    s,
                    true,
                    false,
                )?;
                let (s, mvar_id) = (r.fst().clone(), r.snd().clone());
                let diseqs: Vec<FVarId> = subgoal
                    .new_hs()
                    .iter()
                    .map(|id| fvar_id_of(&subst_get(&s, id)))
                    .collect();
                out.push(CaseArraySizesSubgoal::mk(
                    mvar_id,
                    LArray::from_vec(vec![]),
                    LArray::from_vec(diseqs),
                    s,
                ));
            }
        }
        Ok(out)
    })
}

/// The default name prefixes of `caseArraySizes`: `x` and `h`.
pub fn default_prefixes() -> (&'static Name, &'static Name) {
    (X.get(), H.get())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getArrayArgType", boxed)]
    pub fn get_array_arg_type(m: &mut MetaM<'_>, a: Expr) -> R<Expr> {
        super::get_array_arg_type(m, &a)
    }

    #[lean_obj::lean_export("Lean.Meta.caseArraySizes", boxed)]
    pub fn case_array_sizes(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        sizes: LArray<Nat>,
        x_name_prefix: Name,
        h_name_prefix: Name,
    ) -> R<LArray<CaseArraySizesSubgoal>> {
        let sizes: Vec<usize> = sizes.iter().map(small).collect();
        let r = super::case_array_sizes(
            m,
            &mvar_id,
            &fvar_id,
            &sizes,
            &x_name_prefix,
            &h_name_prefix,
        )?;
        Ok(LArray::from_vec(r))
    }
}

/// The private helpers' compiled entries (Lean/Meta/Match/CaseArraySizes.lean).
pub mod private_entries {
    use super::*;

    fn usize_of(n: &lean_obj::Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }

    /// `mkArrayGetLit a i n h`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.CaseArraySizes.0.Lean.Meta.mkArrayGetLit",
        boxed
    )]
    pub fn mk_array_get_lit(
        m: &mut MetaM<'_>,
        a: Expr,
        i: lean_obj::Nat,
        n: lean_obj::Nat,
        h: Expr,
    ) -> R<Expr> {
        super::mk_array_get_lit(m, &a, usize_of(&i), usize_of(&n), &h)
    }
    /// `introArrayLit mvarId a n xNamePrefix aSizeEqN`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.CaseArraySizes.0.Lean.Meta.introArrayLit",
        boxed
    )]
    pub fn intro_array_lit(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        a: Expr,
        n: lean_obj::Nat,
        x_name_prefix: Name,
        a_size_eq_n: Expr,
    ) -> R<MVarId> {
        super::intro_array_lit(m, &mvar_id, &a, usize_of(&n), &x_name_prefix, &a_size_eq_n)
    }
    /// `introArrayLit.loop mvarId a n xNamePrefix aSizeEqN α i xs args`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.CaseArraySizes.0.Lean.Meta.introArrayLit.loop",
        boxed
    )]
    pub fn intro_array_lit_loop_e(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        a: Expr,
        n: lean_obj::Nat,
        x_name_prefix: Name,
        a_size_eq_n: Expr,
        alpha: Expr,
        i: lean_obj::Nat,
        xs: LArray<Expr>,
        args: LArray<Expr>,
    ) -> R<lean_types::Prod<Expr, LArray<Expr>>> {
        let (t, args) = super::intro_array_lit_loop(
            m,
            &mvar_id,
            &a,
            usize_of(&n),
            &x_name_prefix,
            &a_size_eq_n,
            &alpha,
            usize_of(&i),
            xs.iter().cloned().collect(),
            args.iter().cloned().collect(),
        )?;
        Ok(lean_types::Prod::new(t, LArray::from_vec(args)))
    }
}
