//! `Lean.Elab.Tactic.Do.Internal.VCGen.EPost` (`Lean/Elab/Tactic/Do/Internal/VCGen/EPost.lean`,
//! Copyright Lean FRO LLC, Apache 2.0): the helpers that decompose exception-postcondition
//! (`EPost`) goals, reducing an `EPost.Cons.head` projection on the right of an entailment to the
//! component it selects: `mkEPostAtIndex`/`peelEPostTailChain` for a concrete `epost⟨…⟩`, and
//! `replaceEPostHeadBot?` for `⊥`, which rewrites `pre ⊑ ⊥.head x₁ … xₙ` to `pre ⊑ ⊥`.

use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{const_levels, mk_app_n};
use crate::tactic_do::util::{consume_mdata, get_app_args, get_app_fn, is_app_of, is_const_of};
use crate::tactic_do_name;
use lean_obj::Nat;
use lean_types::List;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::SymM;
use lean_types::prelude::*;

tactic_do_name! {
    EPOST_CONS_MK = "Std.Internal.Do.EPost.Cons.mk",
    EPOST_CONS_TAIL = "Std.Internal.Do.EPost.Cons.tail",
    EPOST_CONS_HEAD_BOT = "Std.Internal.Do.EPost.Cons.head_bot",
    BOT = "Lean.Order.bot",
    BOT_APPLY = "Lean.Order.bot_apply",
    INST_COMPLETE_LATTICE_PI = "Lean.Order.instCompleteLatticePi",
    CONGR_FUN = "congrFun",
    CONGR_ARG = "congrArg",
    EQ_TRANS = "Eq.trans",
    X = "x",
}

/// `mkEPostAtIndex target index`: the `index`-th component of the `EPost` value `target`
/// (`EPost.Cons.mk _ _ head tail` chains); `none` when `target` has fewer components.
pub fn mk_epost_at_index(target: &Expr, index: usize) -> Option<Expr> {
    let mut curr = target.clone();
    for _ in 0..index {
        // `let_expr EPost.Cons.mk _ _ _ tail := curr | return none`
        let args = match_expr(&curr, EPOST_CONS_MK.get(), 4)?;
        curr = args[3].clone();
    }
    // `let_expr EPost.Cons.mk _ _ head _ := curr | return none`
    let args = match_expr(&curr, EPOST_CONS_MK.get(), 4)?;
    Some(args[2].clone())
}

/// `peelEPostTailChain curr idx`: a chain of `.tail` projections peeled, the base `EPost` and the
/// number of tails.
pub fn peel_epost_tail_chain(curr: &Expr, idx: usize) -> (Expr, usize) {
    let mut curr = curr.clone();
    let mut idx = idx;
    loop {
        let e = consume_mdata(&curr);
        let args = get_app_args(&e);
        if is_const_of(get_app_fn(&e), EPOST_CONS_TAIL.get()) && !args.is_empty() {
            curr = args[args.len() - 1].clone();
            idx += 1;
        } else {
            return (curr, idx);
        }
    }
}

fn dec_level(s: &mut SymM<'_>, u: Level) -> MetaResult<Level> {
    crate::meta::dec_level::exports::dec_level(s.inner_mut(), u)
}

/// `e.appArg!`.
fn app_arg(e: &Expr) -> Option<Expr> {
    match e.view() {
        ExprView::App { arg, .. } => Some(arg.clone()),
        _ => None,
    }
}

/// `replaceEPostHeadBot? goal target head args`: with `rhs = EPost.Cons.head eh et ⊥ x₁ … xₙ`
/// (`head`/`args` from `rhs.withApp`) and `target` the entailment `pre ⊑ rhs`, the goal rewritten
/// to `pre ⊑ ⊥` through `EPost.Cons.head_bot` and one `bot_apply` per excess argument, the proof
/// built directly from the goal's instances; `none` when `args[2]` is not `⊥` or the lattice
/// instances do not have the expected shape.
pub fn replace_epost_head_bot_q(
    s: &mut SymM<'_>,
    goal: &MVarId,
    target: &Expr,
    head: &Expr,
    args: &[Expr],
) -> MetaResult<Option<MVarId>> {
    let (Some(eh), Some(et), Some(epost_arg)) = (args.first(), args.get(1), args.get(2)) else {
        return Ok(None);
    };
    // `epostArg = @bot (EPost.Cons eh et) (scopedCCPO (instCompleteLattice eh et chInst ctInst))`
    let Some(bot_args) = match_expr(epost_arg, BOT.get(), 2) else {
        return Ok(None);
    };
    let bot_ccpo_inst = &bot_args[1];
    let Some(cl) = app_arg(bot_ccpo_inst) else {
        return Ok(None);
    };
    let cl_args = get_app_args(&cl);
    if cl_args.len() < 2 {
        return Ok(None);
    }
    let ch_inst = cl_args[cl_args.len() - 2].clone();
    let ct_inst = cl_args[cl_args.len() - 1].clone();
    let levels: Vec<Level> = const_levels(head).iter().cloned().collect();
    let [u, v] = levels.as_slice() else {
        return Ok(None);
    };
    // `p0 : EPost.Cons.head ⊥ = (⊥ : eh)`
    let head_bot = mk_app_n(head.clone(), &[eh.clone(), et.clone(), epost_arg.clone()]);
    let p0 = mk_app_n(
        Expr::r#const(
            EPOST_CONS_HEAD_BOT.get().clone(),
            List::cons(u.clone(), List::cons(v.clone(), List::nil())),
        ),
        &[eh.clone(), et.clone(), ch_inst.clone(), ct_inst],
    );
    let p0_ty = crate::sym::infer_type::infer_type(s, p0.clone())?;
    let Some((_, _, b0)) = calls::eq_q(&p0_ty) else {
        return Ok(None);
    };
    // Fold `bot_apply` over the excess arguments: `acc : EPost.Cons.head ⊥ x₁ … xᵢ = ⊥`.
    let mut acc = p0;
    let mut cur_head = head_bot;
    let mut cur_bot = b0;
    let mut cur_ty = eh.clone();
    let mut cur_cl = ch_inst;
    for x in &args[3.min(args.len())..] {
        let ExprView::ForallE {
            binder_type: sigma,
            body: tau,
            ..
        } = cur_ty.view()
        else {
            return Ok(None);
        };
        let (sigma, tau) = (sigma.clone(), tau.clone());
        if crate::data::vocab::expr::has_loose_bvars(&tau) {
            return Ok(None);
        }
        if !is_app_of(&cur_cl, INST_COMPLETE_LATTICE_PI.get()) {
            return Ok(None);
        }
        let Some(cl_arg) = app_arg(&cur_cl) else {
            return Ok(None);
        };
        let ExprView::Lam { body: tau_cl, .. } = cl_arg.view() else {
            return Ok(None);
        };
        let tau_cl = tau_cl.clone();
        let u_sigma = crate::sym::infer_type::get_level(s, sigma.clone())?;
        let u_tau = crate::sym::infer_type::get_level(s, tau.clone())?;
        // `bfa : (⊥ : σ → τ) x = (⊥ : τ)`
        let l1 = dec_level(s, u_sigma.clone())?;
        let l2 = dec_level(s, u_tau.clone())?;
        let bfa = mk_app_n(
            Expr::r#const(
                BOT_APPLY.get().clone(),
                List::cons(l1, List::cons(l2, List::nil())),
            ),
            &[sigma.clone(), tau.clone(), tau_cl.clone(), x.clone()],
        );
        let bfa_ty = crate::sym::infer_type::infer_type(s, bfa.clone())?;
        let Some((_, _, new_bot)) = calls::eq_q(&bfa_ty) else {
            return Ok(None);
        };
        // `Eq.trans (congrFun acc x) bfa : curHead x = ⊥`
        let cf = mk_app_n(
            Expr::r#const(
                CONGR_FUN.get().clone(),
                List::cons(u_sigma.clone(), List::cons(u_tau.clone(), List::nil())),
            ),
            &[
                sigma.clone(),
                Expr::lam(
                    X.get().clone(),
                    sigma.clone(),
                    tau.clone(),
                    BinderInfo::Default,
                ),
                cur_head.clone(),
                cur_bot.clone(),
                acc,
                x.clone(),
            ],
        );
        acc = mk_app_n(
            Expr::r#const(EQ_TRANS.get().clone(), List::cons(u_tau, List::nil())),
            &[
                tau.clone(),
                Expr::app(cur_head.clone(), x.clone()),
                Expr::app(cur_bot.clone(), x.clone()),
                new_bot.clone(),
                cf,
                bfa,
            ],
        );
        cur_head = Expr::app(cur_head, x.clone());
        cur_bot = new_bot;
        cur_ty = tau;
        cur_cl = tau_cl;
    }
    // `acc : rhs = ⊥`; lift through `pre ⊑ ·` and replace the target.
    let rel_args = get_app_args(target);
    let (Some(alpha), Some(inst), Some(pre)) = (rel_args.first(), rel_args.get(1), rel_args.get(2))
    else {
        return Ok(None);
    };
    let rel_pre = mk_app_n(
        get_app_fn(target).clone(),
        &[alpha.clone(), inst.clone(), pre.clone()],
    );
    let u_alpha = crate::sym::infer_type::get_level(s, alpha.clone())?;
    let eq_proof = mk_app_n(
        Expr::r#const(
            CONGR_ARG.get().clone(),
            List::cons(u_alpha, List::cons(Level::succ(Level::zero()), List::nil())),
        ),
        &[
            alpha.clone(),
            Expr::sort(Level::zero()),
            mk_app_n(head.clone(), args),
            cur_bot.clone(),
            rel_pre.clone(),
            acc,
        ],
    );
    let g = crate::tactic::meta::tactic::replace::exports::replace_target_eq(
        s.inner_mut(),
        goal.clone(),
        Expr::app(rel_pre, cur_bot),
        eq_proof,
    )?;
    Ok(Some(g))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    use lean_types::Option as LOption;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkEPostAtIndex", boxed)]
    pub fn mk_epost_at_index(
        _s: &mut SymM<'_>,
        target: Expr,
        index: Nat,
    ) -> MetaResult<LOption<Expr>> {
        // an index past the platform's word is past every component as well
        Ok(LOption::from_option(
            index
                .to_small()
                .and_then(|i| super::mk_epost_at_index(&target, i)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.peelEPostTailChain")]
    pub fn peel_epost_tail_chain(curr: Expr, idx: Nat) -> Prod<Expr, Nat> {
        let (e, n) = super::peel_epost_tail_chain(&curr, 0);
        Prod::new(e, idx.add(&Nat::small(n)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.replaceEPostHeadBot?", boxed)]
    pub fn replace_epost_head_bot_q(
        s: &mut SymM<'_>,
        goal: MVarId,
        target: Expr,
        head: Expr,
        args: &LArray<Expr>,
    ) -> MetaResult<LOption<MVarId>> {
        let args: Vec<Expr> = args.iter().cloned().collect();
        Ok(LOption::from_option(super::replace_epost_head_bot_q(
            s, &goal, &target, &head, &args,
        )?))
    }
}
