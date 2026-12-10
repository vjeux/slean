//! `Lean.Elab.Tactic.VCGen.Frontend` (`Lean/Elab/Tactic/VCGen/Frontend.lean`): the `vcgen`
//! tactic's frontend.
//!
//! Stays compiled: the elaborators and argument parsing (built from syntax quotations or over
//! `TermElabM` state: `runTacticM`, `mkContext`, `parseInvariantMap`, `elabFrameDB`,
//! `elabUntilPattern`, `elabVCGen`, …) and the `Sym.Simp` method builders.

use super::util::synth_instance_opt_q;
use super::wp_app::{is_wp_app_q, prog_ty};
use crate::name;
use crate::util::{app_q4, consume_mdata, get_app_args, get_app_fn, is_const_of};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

name! {
    WP_MONAD = "Std.WP.WPMonad",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TRIPLE = "Std.WP.Triple",
}

/// `isWPMonad m`: whether `m` carries a `WPMonad m _ _` instance.
pub fn is_wp_monad(m: &mut MetaM<'_>, mo: &Expr) -> MetaResult<bool> {
    m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |m| {
            lean_obj::except::try_catch(
                m,
                |m| Ok(synth_instance_opt_q(m, WP_MONAD.get(), &[Some(mo.clone())])?.is_some()),
                |_, _| Ok(false),
            )
        },
    )
}

/// `inferProgType? goalType`: the program type of a `vcgen` goal (its monad when it is a
/// `WPMonad`).
pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: &Expr) -> MetaResult<Option<Expr>> {
    m.with_reducible(|m| {
        m.forall_telescope_reducing(goal_type.clone(), false, false, |m, _, body| {
            let body = consume_mdata(&body);
            let prog_ty_q = if let Some(info) = is_wp_app_q(&body) {
                Some(prog_ty(&info))
            } else if let Some((_, _, _, rhs)) = app_q4(&body, PARTIAL_ORDER_REL.get()) {
                is_wp_app_q(&rhs).map(|i| prog_ty(&i))
            } else {
                let args = get_app_args(&body);
                if is_const_of(get_app_fn(&body), TRIPLE.get()) && args.len() >= 3 {
                    Some(args[2].clone())
                } else {
                    None
                }
            };
            let Some(pt) = prog_ty_q else {
                return Ok(None);
            };
            let pt = m.whnf(pt)?;
            if let ExprView::App { r#fn, .. } = pt.view() {
                let f = r#fn.clone();
                if is_wp_monad(m, &f)? {
                    return Ok(Some(f));
                }
            }
            Ok(Some(pt))
        })
    })
}

/// `warnIgnoredConfig config`: a warning for each config option the parser accepts but `vcgen`
/// ignores (`leave` and `trivial` away from their defaults, both `true`).
pub fn warn_ignored_config(
    m: &mut MetaM<'_>,
    config: &lean_types::lean_std::tactic::r#do::syntax::Config,
) -> MetaResult<()> {
    let v = config.view();
    if !v.leave {
        lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(
            m,
            slean_core::rt::message::of_text(
                "vcgen: the `leave` config option is currently ignored.",
            ),
        )?;
    }
    if !v.trivial {
        lean_calls::lean::meta::tactic::simp::simp_theorems::log_warning_meta(
            m,
            slean_core::rt::message::of_text(
                "vcgen: the `trivial` config option is currently ignored.",
            ),
        )?;
    }
    Ok(())
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    pub fn is_wp_monad(m: &mut MetaM<'_>, mo: Expr) -> MetaResult<bool> {
        super::is_wp_monad(m, &mo)
    }

    pub fn warn_ignored_config(
        m: &mut MetaM<'_>,
        config: &lean_types::lean_std::tactic::r#do::syntax::Config,
    ) -> MetaResult<()> {
        super::warn_ignored_config(m, config)
    }

    pub fn infer_prog_type_q(m: &mut MetaM<'_>, goal_type: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::infer_prog_type_q(
            m, &goal_type,
        )?))
    }
}
