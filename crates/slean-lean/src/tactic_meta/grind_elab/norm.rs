//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Norm.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `grind_norm` debugging tactic (the legacy and `Sym.simp`
//! normalizers on the goal, or both compared).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::tactic::syntax::arg;
use crate::tactic_meta::grind_elab::runtime::Res;
use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::init::prelude::Syntax;
use lean_types::lean::data::options::Options;
use lean_types::lean::expr::Expr;
use lean_types::monad::{GrindFamily, GrindM, MetaM, TacticM};
use lean_types::prelude::*;

crate::name! {
    PP_MATCH = "pp.match",
    PP_FUN_BINDER_TYPES = "pp.funBinderTypes",
    PP_EXPLICIT = "pp.explicit",
}

/// `NormMode`: which normalizer `grind_norm` runs.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NormMode {
    Legacy,
    Sym,
    Check,
}

/// `withOptions f x` at `MetaM` (`MonadWithOptions CoreM`, lifted): inside a computation
/// recording its dependencies the call is reported and the options kept.
fn meta_with_options<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(Options) -> Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R,
) -> R {
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::core_m::ContextApi;
            if m.inner().ctx().is_recording_deps() {
                crate::meta::synth_instance::with_options_unrestricted_meta(
                    m,
                    crate::env::globals::core_report_violation,
                    k,
                )
            } else {
                crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
            }
        }
    } else {
        crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
    })
}

/// `Meta.Grind.withGTransparency k` at `GrindM`: reducible transparency when the configuration
/// asks for it, default otherwise (`withTransparency`: unchanged when already in effect).
fn with_g_transparency<R>(g: &mut GrindM<'_>, k: impl FnOnce(&mut GrindM<'_>) -> R) -> R {
    use lean_types::init::grind::config::ConfigApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::meta::tactic::grind::types::ContextApi;
    let mode = if g.inner().ctx().config().reducible() {
        TransparencyMode::Reducible
    } else {
        TransparencyMode::Default
    };
    let meta = g.inner().inner().inner();
    if meta.transparency() == mode {
        return k(g);
    }
    let keyed = crate::meta::basic_state::exports::config_with_key_set_transparency(
        lean_types::init::meta_types::TransparencyMode::from_repr(mode as u8),
        meta.ctx().keyed_config().clone(),
    );
    let ctx = crate::core::rt::core_m::copy_of(meta.ctx()).with_keyed_config(keyed);
    let mut g2 = g.map_inner(|l| l.map_inner(|s| s.map_inner(|meta| meta.rebind(&ctx))));
    k(&mut g2)
}

/// `(← ppExpr e₁).pretty == (← ppExpr e₂).pretty`.
fn same_pp(m: &mut MetaM<'_>, e1: &Expr, e2: &Expr) -> Res<bool> {
    let f1 = crate::meta::basic_misc::exports::pp_expr(m, e1.clone())?;
    let f2 = crate::meta::basic_misc::exports::pp_expr(m, e2.clone())?;
    let w = lean_obj::Nat::small(120);
    let p1 = slean_init::core_data::init::data::format::basic::pretty(
        f1,
        &w,
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
    );
    let p2 = slean_init::core_data::init::data::format::basic::pretty(
        f2,
        &w,
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
    );
    Ok(p1.as_str() == p2.as_str())
}

/// The `grind_norm` discrepancy error (`report hidden`).
fn report<T>(m: &mut MetaM<'_>, hidden: bool, e1: &Expr, e2: &Expr) -> Res<T> {
    let hidden = if hidden { " (in hidden arguments)" } else { "" };
    crate::meta::synth_instance::throw_error(
        m,
        m!(
            "`grind_norm` discrepancy",
            crate::tactic::calls::string_to_message_data(hidden),
            "\nlegacy:",
            crate::core::rt::message::indent_expr(e1),
            "\nsym:",
            crate::core::rt::message::indent_expr(e2)
        ),
    )
}

/// The normalizer run of `evalGrindNorm` (under `withGTransparency`).
fn norm(
    g: &mut GrindM<'_>,
    mode: NormMode,
    target: Expr,
) -> Res<lean_types::lean::meta::tactic::simp::types::Result> {
    slean_version::if_else_ge_4_36!({
        {
            use lean_types::lean::meta::tactic::simp::types::ResultApi;
            match mode {
                NormMode::Legacy => crate::grind::simp::norm_legacy(g, target),
                NormMode::Sym => crate::grind::simp::norm_sym(g, target),
                NormMode::Check => {
                    let r1 = crate::grind::simp::norm_legacy(g, target.clone())?;
                    let r2 = crate::grind::simp::norm_sym(g, target)?;
                    let e1 = crate::sym::sym_m::share_common(
                        g.inner_mut().inner_mut(),
                        r1.expr().clone(),
                    )?;
                    let e2 = crate::sym::sym_m::share_common(
                        g.inner_mut().inner_mut(),
                        r2.expr().clone(),
                    )?;
                    if !e1.ptr_eq(&e2) {
                        let m = g.inner_mut().inner_mut().inner_mut();
                        if !same_pp(m, &e1, &e2)? {
                            return report(m, false, &e1, &e2);
                        }
                        let binders = |o: Options| {
                            let o = crate::data::data::options::set_bool(
                                o,
                                PP_FUN_BINDER_TYPES.get().clone(),
                                true,
                            );
                            crate::data::data::options::set_bool(o, PP_MATCH.get().clone(), false)
                        };
                        let explicit = |o: Options| {
                            crate::data::data::options::set_bool(o, PP_EXPLICIT.get().clone(), true)
                        };
                        let set_opts: [&dyn Fn(Options) -> Options; 3] =
                            [&binders, &explicit, &|o: Options| binders(explicit(o))];
                        for set in set_opts {
                            let r = meta_with_options(m, set, &|m: &mut MetaM<'_>| -> Res<()> {
                                if !same_pp(m, &e1, &e2)? {
                                    return report(m, true, &e1, &e2);
                                }
                                Ok(())
                            });
                            r?;
                        }
                        return report(m, true, &e1, &e2);
                    }
                    Ok(r1)
                }
            }
        }
    } else {
        {
            let _ = mode;
            crate::grind::simp::simp_core(g, target)
        }
    })
}

/// `evalGrindNorm`: `grind_norm config (sym | check)?`, the goal's target normalized.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.grindNorm",
    decl = "_private.Lean.Elab.Tactic.Grind.Norm.0.Lean.Elab.Tactic.evalGrindNorm",
    lean_src = "Lean/Elab/Tactic/Grind/Norm.lean:28"
)]
pub fn eval_grind_norm(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    let stx = stx.clone();
    crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        let config = crate::tactic_meta::grind_elab::config::elab_grind_config(
            t,
            arg(&stx, 1),
            crate::tactic_meta::grind_elab::main_::default_config(),
            true,
        )?;
        // `stx[2].getOptional?`
        let opt = arg(&stx, 2);
        let mode = match slean_init::core_data::init::prelude::syntax_get_optional_q(&opt).get() {
            None => NormMode::Legacy,
            Some(s) => {
                if crate::data::vocab::syntax::get_atom_val(&arg(s, 0)).as_str() == "sym" {
                    NormMode::Sym
                } else {
                    NormMode::Check
                }
            }
        };
        let mvar_id = crate::tactic::elab::tactic::basic::exports::get_main_goal(t)?;
        let ty = crate::tactic::meta::tactic::util::exports::get_type(
            t.inner_mut().inner_mut(),
            mvar_id.clone(),
        )?;
        let target = t.inner_mut().inner_mut().instantiate_mvars(ty);
        let params = crate::grind::main_driver::exports::mk_default_params(
            t.inner_mut().inner_mut(),
            config,
        )?;
        let body = Closure::from_monadic_fn_with::<GrindFamily>(
            vec![target.clone().into_obj()],
            0,
            move |g, caps, _| {
                let tgt = Expr::from_obj(caps[0].clone());
                with_g_transparency(g, move |g| norm(g, mode, tgt))
                    .map(|r| r.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        let r: lean_types::lean::meta::tactic::simp::types::Result =
            ::lean_obj::retype(crate::grind::main_run::entry_grind_m_run(
                t.inner_mut().inner_mut(),
                body.into_obj(),
                params,
                lean_types::Option::none(),
            )?);
        let mvar_id2 = crate::simp::main::exports::apply_simp_result_to_target(
            t.inner_mut().inner_mut(),
            mvar_id,
            &target,
            r,
        )?;
        crate::tactic::elab::tactic::basic::exports::replace_main_goal(
            t,
            lean_types::List::cons(mvar_id2, lean_types::List::nil()),
        )
        .map(drop)
    })
}
