//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.Normalizer`
//! (Lean/Meta/Tactic/Grind/Normalizer.lean): the `grind` normalizer at attribute time
//! (`lean_grind_normalize`), the legacy `simp` one or the `Sym.simp` one by
//! `backward.grind.normalizer`.

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
#![cfg_attr(slean_non_default_abi, allow(unused_imports, dead_code))]
use crate::grind::handles::Res;
use lean_obj::{Nat, Obj};
use lean_types::init::grind::config::Config;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::simp::simp_m::{Config as SymSimpConfig, ConfigApi, ResultView};
use lean_types::lean::meta::tactic::simp::types::ResultApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

slean_version::if_lt_4_37! {
/// `normalizeImp e config`: `e` normalized for E-matching patterns.
pub fn normalize_imp(m: &mut MetaM<'_>, e: Expr, config: Config) -> Res<Expr> {
    let use_legacy = slean_version::if_else_ge_4_36!({
        crate::grind::simp::is_legacy_normalizer(m.inner_mut())?
    } else {
        true
    });
    if use_legacy {
        let ctx = crate::grind::simp_util::get_simp_context(m, &config)?;
        let simprocs = crate::grind::simp_util::get_simprocs(m)?;
        let stats =
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get();
        let r = crate::simp::main::exports::meta_simp(
            m,
            e,
            ctx,
            simprocs,
            lean_types::Option::<Obj>::none(),
            stats,
        )?;
        return Ok(r.fst().expr().clone());
    }
    slean_version::if_else_ge_4_36!({
        crate::sym::sym_m::sym_m_run(m, |s| {
            let e = crate::sym::util::preprocess_expr(s, e)?;
            let thms = crate::grind::norm_sym::mk_norm_sym_theorems(s.inner_mut())?;
            let methods = crate::grind::norm_sym::mk_norm_sym_methods(&config, thms);
            // `{ maxSteps := 100000, maxDischargeDepth := 2 }`, the defaults.
            let sym_config = SymSimpConfig::mk(Nat::small(100000), Nat::small(2));
            let target = e.clone();
            let r = crate::sym::simp::simp_m::simp_m_run_prime(s, &methods, sym_config, move |d| {
                crate::sym::simp::main::simp_impl(d, target)
            })?;
            Ok(match r.view() {
                ResultView::Step { e_prime, .. } => e_prime.clone(),
                _ => e,
            })
        })
    } else {
        unreachable!()
    })
}
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        fn normalize_imp_c(m: &mut MetaM<'_>, e0: Expr, config1: Config) -> core::result::Result<Expr, lean_types::lean::exception::Exception> = "lean_grind_normalize"(e0, config1, m..4 owned(0, 1, 2, 3));
    }

    /// `normalizeImp e config` on v4.37: its compiled original (NormSym was reworked there, spec 036 FR4).
    pub fn normalize_imp(m: &mut MetaM<'_>, e: Expr, config: Config) -> Res<Expr> {
        normalize_imp_c(m, e, config)
    }
}
