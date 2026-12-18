//! Port of Lean v4.35.0's `Lean.Elab.Tactic.Do.ConjunctivePre`
//! (`Lean/Elab/Tactic/Do/ConjunctivePre.lean`): whether a `@[spec]` theorem's precondition is
//! conjunctive in its schematic postconditions, so `vcgen` applies it directly, without frame
//! inference.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic_do::util::name_eq;
use crate::tactic_do_name;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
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

/// `isConjunctiveIn qs e` (v4.35.0): whether `e` is conjunctive in the metavariables `qs`, as a
/// sufficient syntactic condition: every occurrence lies in a `wp` postcondition or exception
/// postcondition, a `⊓`/`∧`/`⨅` operand, a `⇨` consequent, a `Prod.fst` projection, an
/// application `Q a⋯` (`qs`-free arguments), or under a `λ` (`qs`-free binder type).
pub fn is_conjunctive_in(qs: &[MVarId], e: &Expr) -> bool {
    if !occurs_mvar(qs, e) {
        return true;
    }
    match e.view() {
        ExprView::Mdata { expr, .. } => is_conjunctive_in(qs, expr),
        ExprView::Lam {
            binder_type, body, ..
        } => !occurs_mvar(qs, binder_type) && is_conjunctive_in(qs, body),
        _ => match crate::tactic_do::util::get_app_fn(e).view() {
            ExprView::Mvar { mvar_id } => {
                qs.iter().any(|m| m == mvar_id)
                    && crate::tactic_do::util::get_app_args(e)
                        .iter()
                        .all(|a| !occurs_mvar(qs, a))
            }
            // `binderNameHint v b e` is definitionally `e` (`e.getArg! 5`).
            ExprView::Const { decl_name, .. } if name_eq(decl_name, BINDER_NAME_HINT.get()) => {
                let n = crate::tactic_do::util::get_app_args(e).len();
                let body =
                    crate::data::vocab::expr_odb::get_arg_bang(e, &Nat::small(5), &Nat::small(n));
                is_conjunctive_in(qs, &body)
            }
            // `Prod.fst` is a `⊓`-morphism: its exception-stack argument stays in a `⊓`-context,
            // the rest must be `qs`-free.
            ExprView::Const { decl_name, .. } if name_eq(decl_name, PROD_FST.get()) => {
                let args = crate::tactic_do::util::get_app_args(e);
                match args.get(2) {
                    Some(s) => {
                        is_conjunctive_in(qs, s)
                            && (0..args.len()).all(|i| i == 2 || !occurs_mvar(qs, &args[i]))
                    }
                    None => false,
                }
            }
            _ => {
                if let Some(a) = match_expr(e, MEET.get(), 4) {
                    is_conjunctive_in(qs, &a[2]) && is_conjunctive_in(qs, &a[3])
                } else if let Some(a) = match_expr(e, IINF.get(), 4) {
                    is_conjunctive_in(qs, &a[3])
                } else if let Some(a) = match_expr(e, AND.get(), 2) {
                    is_conjunctive_in(qs, &a[0]) && is_conjunctive_in(qs, &a[1])
                } else if let Some(a) = match_expr(e, HIMP.get(), 4) {
                    !occurs_mvar(qs, &a[2]) && is_conjunctive_in(qs, &a[3])
                } else if let Some(a) = match_expr(e, WP.get(), 10) {
                    !occurs_mvar(qs, &a[7])
                        && is_conjunctive_in(qs, &a[8])
                        && is_conjunctive_in(qs, &a[9])
                } else {
                    false
                }
            }
        },
    }
}

/// `isConjunctiveInPosts concl binders`: whether the spec's precondition is conjunctive in its
/// schematic postconditions (`Q` and/or `E`): each occurs only in conjunctive contexts, and in no
/// premise nor in the program.
pub fn is_conjunctive_in_posts(
    m: &mut MetaM<'_>,
    concl: &Expr,
    binders: &[Expr],
) -> MetaResult<bool> {
    let Some((pre, prog, post, epost)) = spec_components_q(concl) else {
        return Ok(false);
    };
    let qs: Vec<MVarId> = [post, epost]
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
    Ok(is_conjunctive_in(&qs, &pre))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_obj::LArray;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.specComponents?"
    )]
    pub fn spec_components_q(
        concl: Expr,
    ) -> lean_types::Option<
        lean_types::Prod<Expr, lean_types::Prod<Expr, lean_types::Prod<Expr, Expr>>>,
    > {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        lean_types::Option::from_option(super::spec_components_q(&concl).map(
            |(pre, prog, post, epost)| {
                lean_types::Prod::new(
                    pre,
                    lean_types::Prod::new(prog, lean_types::Prod::new(post, epost)),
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
        "_private.Lean.Elab.Tactic.Do.ConjunctivePre.0.Lean.Elab.Tactic.VCGen.SpecAttr.isConjunctiveIn",
        boxed
    )]
    pub fn is_conjunctive_in(qs: LArray<MVarId>, e: Expr) -> bool {
        crate::tactic_do::util::init();
        let qs: Vec<MVarId> = qs.iter().cloned().collect();
        super::is_conjunctive_in(&qs, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.SpecAttr.isConjunctiveInPosts", boxed)]
    pub fn is_conjunctive_in_posts(
        m: &mut MetaM<'_>,
        concl: Expr,
        binders: &LArray<Expr>,
    ) -> MetaResult<bool> {
        let binders: Vec<Expr> = binders.iter().cloned().collect();
        super::is_conjunctive_in_posts(m, &concl, &binders)
    }
}
