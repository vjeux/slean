//! `Lean.Elab.Tactic.Do.ConjunctivePre` (`Lean/Elab/Tactic/Do/ConjunctivePre.lean`): whether a
//! `@[spec]` theorem's precondition is conjunctive in its schematic postconditions, so `vcgen`
//! applies it directly, without frame inference.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do::util::name_eq;
use crate::tactic_do_name;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    WP = "Std.WP.WP.wp",
    TRIPLE = "Std.WP.Triple",
    MEET = "Lean.Order.meet",
    AND = "And",
    IINF = "Lean.Order.iInf",
    HIMP = "Lean.Order.himp",
    PROD_FST = "Prod.fst",
    PROD_SND = "Prod.snd",
    PROD_MK = "Prod.mk",
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
    BINDER_NAME_HINT = "binderNameHint",
}

/// `match_expr e with | c a₁ … aₙ => …`: the `n` arguments of an application of the constant `c`,
/// annotations cleaned up at each step (`cleanupAnnotations`, `appFnCleanup`).
pub fn match_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let mut e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut args = Vec::with_capacity(n);
    for _ in 0..n {
        let (f, a) = match e.view() {
            ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
            _ => return None,
        };
        args.push(a);
        e = crate::data::vocab::expr2::cleanup_annotations(f);
    }
    if !matches!(e.view(), ExprView::Const { decl_name, .. } if name_eq(decl_name, c)) {
        return None;
    }
    args.reverse();
    Some(args)
}

/// `specComponents? concl`: the precondition, program, postcondition and exception
/// postcondition of a `Triple` or `pre ⊑ wp …` conclusion.
pub fn spec_components_q(concl: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    if let Some(args) = match_expr(concl, PARTIAL_ORDER_REL.get(), 4) {
        let (pre, rhs) = (&args[2], &args[3]);
        return match_expr(rhs, WP.get(), 10)
            .map(|w| (pre.clone(), w[7].clone(), w[8].clone(), w[9].clone()));
    }
    if let Some(args) = match_expr(concl, TRIPLE.get(), 11) {
        return Some((
            args[8].clone(),
            args[6].clone(),
            args[9].clone(),
            args[10].clone(),
        ));
    }
    None
}

/// `occursMVar mvarIds e`: whether a metavariable of `mvarIds` occurs in `e`.
pub fn occurs_mvar(mvar_ids: &[MVarId], e: &Expr) -> bool {
    fn go(ids: &[MVarId], e: &Expr) -> bool {
        if !e.has_expr_mvar() {
            return false;
        }
        match e.view() {
            ExprView::Mvar { mvar_id } => ids.iter().any(|m| m == mvar_id),
            ExprView::App { r#fn, arg } => go(ids, r#fn) || go(ids, arg),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(ids, binder_type) || go(ids, body),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(ids, r#type) || go(ids, value) || go(ids, body),
            ExprView::Mdata { expr, .. } => go(ids, expr),
            ExprView::Proj { r#struct, .. } => go(ids, r#struct),
            _ => false,
        }
    }
    go(mvar_ids, e)
}

/// `conjunctiveArgs? env c`: the arity of a conjunctive head and the positions of its
/// conjunctive arguments.
pub fn conjunctive_args_q(env: &LeanEnvironment, c: &Name) -> Option<(usize, Vec<usize>)> {
    conjunctive_args_opt_env_q(Some(env), c)
}

pub fn conjunctive_args_opt_env_q(
    env: Option<&LeanEnvironment>,
    c: &Name,
) -> Option<(usize, Vec<usize>)> {
    let table: [(&Name, usize, &[usize]); 12] = [
        (MEET.get(), 4, &[2, 3]),
        (AND.get(), 2, &[0, 1]),
        (IINF.get(), 4, &[3]),
        (HIMP.get(), 4, &[3]),
        (WP.get(), 10, &[8, 9]),
        (PROD_FST.get(), 3, &[2]),
        (PROD_SND.get(), 3, &[2]),
        (PROD_MK.get(), 4, &[2, 3]),
        (ITE.get(), 5, &[3, 4]),
        (DITE.get(), 5, &[3, 4]),
        (COND.get(), 4, &[2, 3]),
        // `binderNameHint v b e` is definitionally `e`.
        (BINDER_NAME_HINT.get(), 6, &[5]),
    ];
    for (n, arity, conj) in table.iter() {
        if name_eq(n, c) {
            return Some((*arity, conj.to_vec()));
        }
    }
    let env = env?;
    let info = crate::meta_match::match_::matcher_info::env_entries::get_matcher_info_core_q(
        env.clone(),
        c.clone(),
    );
    let info = info.get()?;
    let num_params = nat_usize(info.num_params());
    let num_discrs = nat_usize(info.num_discrs());
    let num_alts = info.alt_infos().len();
    let first_alt = num_params + 1 + num_discrs;
    Some((
        num_params + 1 + num_discrs + num_alts,
        (first_alt..first_alt + num_alts).collect(),
    ))
}

fn nat_usize(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `isConjunctiveIn env qs e`: whether every occurrence of `qs` in `e` lies in a conjunctive
/// context.
pub fn is_conjunctive_in(env: &LeanEnvironment, qs: &[MVarId], e: &Expr) -> bool {
    is_conjunctive_in_opt_env(Some(env), qs, e)
}

pub fn is_conjunctive_in_opt_env(env: Option<&LeanEnvironment>, qs: &[MVarId], e: &Expr) -> bool {
    if !occurs_mvar(qs, e) {
        return true;
    }
    match e.view() {
        ExprView::Mdata { expr, .. } => is_conjunctive_in_opt_env(env, qs, expr),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => !occurs_mvar(qs, binder_type) && is_conjunctive_in_opt_env(env, qs, body),
        _ => {
            let args = crate::tactic_do::util::get_app_args(e);
            match crate::tactic_do::util::get_app_fn(e).view() {
                ExprView::Mvar { mvar_id } => {
                    qs.iter().any(|m| m == mvar_id) && args.iter().all(|a| !occurs_mvar(qs, a))
                }
                ExprView::Const { decl_name, .. } => {
                    match conjunctive_args_opt_env_q(env, decl_name) {
                        Some((arity, conj)) => {
                            arity <= args.len()
                                && (0..args.len()).all(|i| {
                                    if conj.contains(&i) {
                                        is_conjunctive_in_opt_env(env, qs, &args[i])
                                    } else {
                                        !occurs_mvar(qs, &args[i])
                                    }
                                })
                        }
                        None => false,
                    }
                }
                _ => false,
            }
        }
    }
}

/// `isConjunctiveInPosts concl binders`: whether the precondition of the spec
/// `∀ binders, concl` is conjunctive in its schematic postconditions.
pub fn is_conjunctive_in_posts(
    m: &mut MetaM<'_>,
    concl: &Expr,
    binders: &[Expr],
) -> MetaResult<bool> {
    let Some((pre, prog, post, eposts)) = spec_components_q(concl) else {
        return Ok(false);
    };
    let qs: Vec<MVarId> = [post, eposts]
        .iter()
        .filter_map(|e| match crate::data::vocab::expr3::eta(e.clone()).view() {
            ExprView::Mvar { mvar_id } => Some(mvar_id.clone()),
            _ => None,
        })
        .collect();
    if qs.is_empty() {
        return Ok(false);
    }
    if occurs_mvar(&qs, &prog) {
        return Ok(false);
    }
    for b in binders {
        let ty = m.infer_type(b.clone())?;
        if occurs_mvar(&qs, &ty) {
            return Ok(false);
        }
    }
    let env = m.env();
    Ok(is_conjunctive_in(&env, &qs, &pre))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_obj::LArray;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.specComponents?",
        boxed
    )]
    pub fn spec_components_q(
        concl: &Expr,
    ) -> lean_types::Option<
        lean_types::Prod<Expr, lean_types::Prod<Expr, lean_types::Prod<Expr, Expr>>>,
    > {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        lean_types::Option::from_option(super::spec_components_q(concl).map(
            |(pre, prog, post, eposts)| {
                lean_types::Prod::new(
                    pre,
                    lean_types::Prod::new(prog, lean_types::Prod::new(post, eposts)),
                )
            },
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.occursMVar",
        boxed
    )]
    pub fn occurs_mvar(mvar_ids: LArray<MVarId>, e: &Expr) -> bool {
        crate::tactic_do::util::init();
        let ids: Vec<MVarId> = mvar_ids.iter().cloned().collect();
        super::occurs_mvar(&ids, e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.conjunctiveArgs?"
    )]
    pub fn conjunctive_args_q(
        env: LeanEnvironment,
        c: Name,
    ) -> lean_types::Option<lean_types::Prod<Nat, lean_types::List<Nat>>> {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        lean_types::Option::from_option(super::conjunctive_args_q(&env, &c).map(|(arity, conj)| {
            lean_types::Prod::new(
                Nat::small(arity),
                lean_types::List::from_vec(conj.into_iter().map(Nat::small).collect()),
            )
        }))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.isConjunctiveIn",
        boxed
    )]
    pub fn is_conjunctive_in(env: LeanEnvironment, qs: LArray<MVarId>, e: Expr) -> bool {
        crate::tactic_do::util::init();
        let qs: Vec<MVarId> = qs.iter().cloned().collect();
        super::is_conjunctive_in(&env, &qs, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.isConjunctiveInPosts", boxed)]
    pub fn is_conjunctive_in_posts(
        m: &mut MetaM<'_>,
        concl: &Expr,
        binders: &LArray<Expr>,
    ) -> MetaResult<bool> {
        let binders: Vec<Expr> = binders.iter().cloned().collect();
        super::is_conjunctive_in_posts(m, concl, &binders)
    }
}
