//! `Lean.Elab.Tactic.VCGen.LatticeOp` (`Lean/Elab/Tactic/VCGen/LatticeOp.lean`): the lattice
//! connective splits of `vcgen`.
//!
//! Stays compiled: the `LatticeOp` constants and tables (closed terms), `mkLatticeTerminals`
//! (over a `Std.HashMap`), `saturateLatticeOp` (`Sym.Simp` rewriting) and `mkLatticeOpRule`.

use super::excess_args_frame as eaf;
use crate::name;
use crate::util::{get_app_args, get_app_fn, is_app_of, mk_app_n};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::throw_error;

name! {
    BOT = "Lean.Order.bot",
    TOP = "Lean.Order.top",
    FRAME_OP_PROD = "Lean.Order.FrameOp.prod",
    UPPER_ADJOINT = "Lean.Order.PreservesSup.upperAdjoint",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
}

/// `projectsRewritableOperand rhs`: whether the `fst`/`snd` rewrites decompose the projected
/// operand.
pub fn projects_rewritable_operand(rhs: &Expr) -> bool {
    let Some(eposts) = get_app_args(rhs).get(2).cloned() else {
        return false;
    };
    match get_app_fn(&eposts).view() {
        ExprView::Const { decl_name, .. } => {
            let n = decl_name;
            if crate::util::name_eq(n, BOT.get())
                || crate::util::name_eq(n, TOP.get())
                || crate::util::name_eq(n, FRAME_OP_PROD.get())
            {
                true
            } else if crate::util::name_eq(n, UPPER_ADJOINT.get()) {
                get_app_args(&eposts)
                    .get(2)
                    .is_some_and(|a| is_app_of(a, FRAME_OP_PROD.get()))
            } else {
                false
            }
        }
        _ => false,
    }
}

/// `mkExcessArgsFrameApply introThm opAs pre ss`: the terminal `introThm` applied to
/// `frame ⊑ opAs`, turned into a proof of `pre ⊑ opAs s₁ … sₙ`.
pub fn mk_excess_args_frame_apply(
    m: &mut MetaM<'_>,
    intro_thm: &Name,
    op_as: &Expr,
    pre: &Expr,
    ss: &[Expr],
) -> MetaResult<Expr> {
    let info = eaf::new(m, pre, ss)?;
    let intro_rule = calls::mk_const_with_fresh_mvar_levels(m, intro_thm.clone())?;
    let ty = m.infer_type(intro_rule.clone())?;
    let (xs, _, body) = calls::forall_meta_telescope(m, ty)?;
    let target = calls::mk_app_m(
        m,
        PARTIAL_ORDER_REL.get(),
        &[eaf::frame(&info), op_as.clone()],
    )?;
    if !m.is_def_eq(body, target.clone())? {
        return throw_error(
            m,
            m!(
                "lattice terminal ",
                intro_thm.clone(),
                " does not conclude ",
                target
            ),
        );
    }
    eaf::instantiate(m, &info, op_as, ss, &mk_app_n(intro_rule, &xs))
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn projects_rewritable_operand(rhs: Expr) -> bool {
        super::projects_rewritable_operand(&rhs)
    }

    pub fn mk_excess_args_frame_apply(
        m: &mut MetaM<'_>,
        intro_thm: Name,
        op_as: Expr,
        pre: Expr,
        ss: lean_types::List<Expr>,
    ) -> MetaResult<Expr> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        super::mk_excess_args_frame_apply(m, &intro_thm, &op_as, &pre, &ss)
    }
}
