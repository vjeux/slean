//! `Lean.Elab.Tactic.NormCast` (`Lean/Elab/Tactic/NormCast.lean`): the `norm_cast` heuristics
//! that run in `MetaM` (`mkCoe`, `isCoeOf?`, `isNumeral?`, `splittingProcedure`, `numeralToCoe`).
//! The `SimpM` steps of the squash phase (`prove`, `upwardAndElim`), `derive` (numerals, then
//! casts moved upwards and eliminated, then squashed), and the tactics over it (`norm_cast0` at a
//! location, `norm_cast` in `conv`, `push_cast`).

use crate::core::rt::trace::with_trace_node;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_option::LOptionView;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, LiteralView};
use lean_types::lean::meta::coe_attr::CoeFnInfoApi;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_NAT: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_ZERO: LeanStatic<Name> = LeanStatic::new();
static NAME_OF_NAT: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_CAST: LeanStatic<Name> = LeanStatic::new();
static TRACE_NORM_CAST: LeanStatic<Name> = LeanStatic::new();
static K_NORM_CAST0: LeanStatic<Name> = LeanStatic::new();
static K_MOD_CAST: LeanStatic<Name> = LeanStatic::new();
static K_NORM_CAST_ADD_ELIM: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_NAT.set(names::simple("Nat"));
    NAME_NAT_ZERO.set(dotted(&["Nat", "zero"]));
    NAME_OF_NAT.set(dotted(&["OfNat", "ofNat"]));
    NAME_NAT_CAST.set(dotted(&["Nat", "cast"]));
    TRACE_NORM_CAST.set(dotted(&["Tactic", "norm_cast"]));
    K_NORM_CAST0.set(dotted(&["Lean", "Parser", "Tactic", "normCast0"]));
    K_MOD_CAST.set(dotted(&["Lean", "modCast"]));
    K_NORM_CAST_ADD_ELIM.set(dotted(&["Lean", "Parser", "Tactic", "normCastAddElim"]));
}

fn failed<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    throw_error(m, calls::string_to_message_data("failed"))
}

fn result_of(e: Expr) -> SimpResult {
    SimpResult::mk(e, lean_types::Option::none(), true)
}

/// `mkCoe e ty`: `(e : ty)`.
pub fn mk_coe(m: &mut MetaM<'_>, e: &Expr, ty: &Expr) -> MetaResult<Expr> {
    let r = crate::meta::coe::exports::coerce_q(m, e.clone(), ty.clone())?;
    match r.view() {
        LOptionView::Some { a0 } => Ok(a0.clone()),
        _ => failed(m),
    }
}

/// `isCoeOf? e`: the coerced expression, when `e` is a fully applied coercion.
pub fn is_coe_of(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    if let ExprView::Const { decl_name, .. } = e.get_app_fn().view() {
        let info = crate::meta::coe_attr::exports::get_coe_fn_info_q(m.inner_mut(), decl_name)?
            .get()
            .cloned();
        if let Some(info) = info {
            let args = e.get_app_args();
            if args.len() == calls::nat_to_usize(info.num_args()) {
                return Ok(args.get(calls::nat_to_usize(info.coercee())).cloned());
            }
        }
    }
    Ok(None)
}

/// `isNumeral? e`: the type and value of a numeral.
pub fn is_numeral(e: &Expr) -> Option<(Expr, Nat)> {
    if matches!(e.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_NAT_ZERO.get()))
    {
        return Some((
            Expr::r#const(NAME_NAT.get().clone(), lean_types::List::nil()),
            Nat::from_u64(0),
        ));
    }
    // `OfNat.ofNat α (lit n) ..` (under metadata), with at least the three arguments.
    let e = crate::data::vocab::expr::consume_mdata(e);
    let ExprView::App { r#fn: f1, .. } = e.view() else {
        return None;
    };
    let ExprView::App {
        r#fn: f2, arg: lit, ..
    } = f1.view()
    else {
        return None;
    };
    let ExprView::App {
        r#fn: f3,
        arg: alpha,
        ..
    } = f2.view()
    else {
        return None;
    };
    let ExprView::Const { decl_name, .. } = f3.view() else {
        return None;
    };
    if !calls::name_beq(decl_name, NAME_OF_NAT.get()) {
        return None;
    }
    match lit.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some((alpha.clone(), val.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// `proveEqUsing s a b`: `a = b` when `simp` with the theorems `s` (reducible transparency, the
/// default methods) brings both sides to definitionally equal terms. The `SimpM` action runs on
/// fresh methods, context and state, without `SimpM.run`'s `withSimpContext`.
fn prove_eq_using(
    m: &mut MetaM<'_>,
    s: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    a: &Expr,
    b: &Expr,
) -> MetaResult<Option<SimpResult>> {
    use lean_obj::monad::MonadHandle as _;
    m.with_reducible(|m| {
        let congr =
            crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
        let ctx = crate::simp::types::mk_context(
            m,
            super::simp::default_simp_config(false),
            lean_obj::LArray::from_vec(vec![s]),
            congr,
            crate::data::data::options::empty(),
        );
        let methods = crate::simp::rewrite::mk_default_methods(m.inner_mut())?;
        // `{}`: empty caches, no used theorems, no steps.
        let state = crate::simp::main::state_of_stats(
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get(),
        );
        let (r, _) = lean_obj::monad::Layer::run(&ctx, state, m.reborrow(), |layer| {
            let mut sm = lean_obj::monad::ReaderLayer::new(&methods, layer.reborrow());
            let sm = &mut sm;
            let a2 = crate::simp::types::simp(sm, a.clone())?;
            let b2 = crate::simp::types::simp(sm, b.clone())?;
            let mm = sm.inner_mut().inner_mut();
            if !mm.is_def_eq(a2.expr().clone(), b2.expr().clone())? {
                return Ok(None);
            }
            let b_symm = crate::simp::types::result_mk_eq_symm(mm, b.clone(), b2)?;
            Ok(Some(crate::simp::types::result_mk_eq_trans(
                mm, &a2, b_symm,
            )?))
        });
        r
    })
}

/// `proveEqUsingDown a b`: `proveEqUsing` with the `down` lemmas (move and squash), in a
/// `Tactic.norm_cast` trace node.
fn prove_eq_using_down(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<SimpResult>> {
    use lean_types::lean::meta::tactic::norm_cast::NormCastExtensionApi as _;
    let (a2, b2) = (a.clone(), b.clone());
    with_trace_node(
        m,
        TRACE_NORM_CAST.get(),
        crate::core::rt::trace::default_trace_result,
        move |m, _r: &MetaResult<Option<SimpResult>>| {
            let eq = crate::meta::app_builder::mk_eq(m, a2, b2)?;
            Ok(m!("proving: ", eq))
        },
        |m| {
            let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
            let s = crate::simp::simp_theorems::simp_extension_state(ext.down(), {
                use crate::core::rt::core_m::CoreOps as _;
                m.inner().env()
            });
            prove_eq_using(m, s, a, b)
        },
        true,
        "",
    )
}

/// `splittingProcedure expr`: `op ↑x ↑y` with an extra cast on one side, when a squash lemma proves
/// it equal.
pub fn splitting_procedure(m: &mut MetaM<'_>, expr: &Expr) -> MetaResult<SimpResult> {
    let ExprView::App { r#fn: f1, arg: y } = expr.view() else {
        return Ok(result_of(expr.clone()));
    };
    let ExprView::App { r#fn: op, arg: x } = f1.view() else {
        return Ok(result_of(expr.clone()));
    };
    let (op, x, y) = (op.clone(), x.clone(), y.clone());
    let op_ty = m.infer_type(op.clone())?;
    let ExprView::ForallE {
        binder_type: gamma,
        body: b1,
        ..
    } = op_ty.view()
    else {
        return Ok(result_of(expr.clone()));
    };
    let ExprView::ForallE {
        binder_type: gamma2,
        body: ty,
        ..
    } = b1.view()
    else {
        return Ok(result_of(expr.clone()));
    };
    if gamma2.loose_bvar_range() > 0 || ty.loose_bvar_range() > 0 {
        return Ok(result_of(expr.clone()));
    }
    let (gamma, gamma2) = (gamma.clone(), gamma2.clone());
    if !m.is_def_eq(gamma.clone(), gamma2)? {
        return Ok(result_of(expr.clone()));
    }
    let msg = m!("splitting ", expr.clone());
    let expr2 = expr.clone();
    with_trace_node(
        m,
        TRACE_NORM_CAST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, r: &MetaResult<SimpResult>| {
            Ok(match r {
                Ok(r) if !calls::expr_eqv(r.expr(), &expr2) => {
                    m!(msg.clone(), " to ", r.expr().clone())
                }
                _ => msg,
            })
        },
        |m| splitting_attempts(m, expr, &op, &x, &y, &gamma),
        true,
        "",
    )
}

fn catching<T>(
    m: &mut MetaM<'_>,
    a: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    b: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    lean_obj::except::try_catch(m, a, |m, _| b(m))
}

fn splitting_attempts(
    m: &mut MetaM<'_>,
    expr: &Expr,
    op: &Expr,
    x: &Expr,
    y: &Expr,
    gamma: &Expr,
) -> MetaResult<SimpResult> {
    catching(
        m,
        |m| {
            let Some(x1) = is_coe_of(m, x)? else {
                return failed(m);
            };
            let Some(y1) = is_coe_of(m, y)? else {
                return failed(m);
            };
            let alpha = m.infer_type(x1.clone())?;
            let beta = m.infer_type(y1.clone())?;
            catching(
                m,
                |m| {
                    let inner = mk_coe(m, &x1, &beta)?;
                    let x2 = mk_coe(m, &inner, gamma)?;
                    let Some(x_x2) = prove_eq_using_down(m, x, &x2)? else {
                        return failed(m);
                    };
                    let c = crate::simp::types::exports::mk_congr(m, result_of(op.clone()), x_x2)?;
                    crate::simp::types::exports::mk_congr_fun(m, c, y.clone())
                },
                |m| {
                    let inner = mk_coe(m, &y1, &alpha)?;
                    let y2 = mk_coe(m, &inner, gamma)?;
                    let Some(y_y2) = prove_eq_using_down(m, y, &y2)? else {
                        return failed(m);
                    };
                    crate::simp::types::exports::mk_congr(
                        m,
                        result_of(Expr::app(op.clone(), x.clone())),
                        y_y2,
                    )
                },
            )
        },
        |m| {
            catching(
                m,
                |m| {
                    let Some((_, n)) = is_numeral(y) else {
                        return failed(m);
                    };
                    let Some(x1) = is_coe_of(m, x)? else {
                        return failed(m);
                    };
                    let alpha = m.infer_type(x1)?;
                    let num = crate::meta::app_builder::exports::mk_numeral(m, alpha, n)?;
                    let y2 = mk_coe(m, &num, gamma)?;
                    let Some(y_y2) = prove_eq_using_down(m, y, &y2)? else {
                        return failed(m);
                    };
                    crate::simp::types::exports::mk_congr(
                        m,
                        result_of(Expr::app(op.clone(), x.clone())),
                        y_y2,
                    )
                },
                |m| {
                    catching(
                        m,
                        |m| {
                            let Some((_, n)) = is_numeral(x) else {
                                return failed(m);
                            };
                            let Some(y1) = is_coe_of(m, y)? else {
                                return failed(m);
                            };
                            let beta = m.infer_type(y1)?;
                            let num = crate::meta::app_builder::exports::mk_numeral(m, beta, n)?;
                            let x2 = mk_coe(m, &num, gamma)?;
                            let Some(x_x2) = prove_eq_using_down(m, x, &x2)? else {
                                return failed(m);
                            };
                            let c = crate::simp::types::exports::mk_congr(
                                m,
                                result_of(op.clone()),
                                x_x2,
                            )?;
                            crate::simp::types::exports::mk_congr_fun(m, c, y.clone())
                        },
                        |_| Ok(result_of(expr.clone())),
                    )
                },
            )
        },
    )
}

/// `numeralToCoe e`: `(n : α)` rewritten to `((n : ℕ) : α)` for a numeral `n` and `α ≠ ℕ`.
pub fn numeral_to_coe(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<SimpResult> {
    let Some((alpha, n)) = is_numeral(e) else {
        return failed(m);
    };
    let alpha_whnf = m.whnf(alpha.clone())?;
    if matches!(alpha_whnf.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_NAT.get()))
    {
        return failed(m);
    }
    let args = vec![
        lean_types::Option::some(alpha),
        lean_types::Option::none(),
        lean_types::Option::some(crate::data::vocab::expr::mk_nat_lit(n)),
    ];
    let new_e = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        NAME_NAT_CAST.get().clone(),
        LArray::from_vec(args),
    )?;
    let Some(pr) = prove_eq_using_down(m, e, &new_e)? else {
        return failed(m);
    };
    Ok(pr)
}

type SimpM<'a> = lean_types::monad::MetaSimpM<'a>;
type Step = lean_types::lean::meta::tactic::simp::types::Step;

/// `bombEmoji` (Lean/Util/Trace.lean).
const BOMB_EMOJI: &str = "\u{1F4A5}\u{FE0F}";

/// `prove e` (the squash step's discharger): a local hypothesis of type `e`.
fn prove(sm: &mut SimpM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let e2 = e.clone();
    let m = sm.inner_mut().inner_mut();
    with_trace_node(
        m,
        TRACE_NORM_CAST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _r: &MetaResult<Option<Expr>>| Ok(m!("discharging: ", e2)),
        |m| {
            Ok(
                crate::tactic::meta::tactic::assumption::find_local_decl_with_type(m, e)?
                    .map(Expr::fvar),
            )
        },
        true,
        "",
    )
}

/// `upwardAndElim up e`: `e` rewritten by the elim and move lemmas (with `prove` as the
/// discharger, `wellBehavedDischarge := false`), then the splitting procedure.
fn upward_and_elim(
    sm: &mut SimpM<'_>,
    up: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
    e: &Expr,
) -> MetaResult<Step> {
    use crate::simp::runtime::SimpOps as _;
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremsApi as _;
    use lean_types::lean::meta::tactic::simp::types::{MethodsApi as _, StepApi as _};
    let prove_closure =
        Closure::from_monadic_fn_local::<lean_types::monad::MetaSimpFamily>(1, |sm, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            prove(sm, &e)
                .map(|r| lean_types::Option::from_option(r).into_obj())
                .map_err(Value::into_obj)
        });
    let (post, erased) = (up.post().clone(), up.erased().clone());
    let r = crate::simp::main::with_fresh_cache(sm, |sm| {
        let methods = sm
            .methods()
            .clone()
            // `Methods.discharge?` is the discharger itself (`Expr → SimpM (Option Expr)`).
            .with_discharge_q(prove_closure.into_obj())
            .with_well_behaved_discharge(false);
        sm.with_methods(&methods, |sm| {
            crate::simp::rewrite::rewrite_q(sm, e, &post, &erased, "squash", false)
        })
    })?;
    let r = r.unwrap_or_else(|| result_of(e.clone()));
    let m = sm.inner_mut().inner_mut();
    let split = splitting_procedure(m, r.expr())?;
    let r = crate::simp::types::result_mk_eq_trans(m, &r, split)?;
    if calls::expr_eqv(r.expr(), e) {
        return Ok(Step::done(result_of(e.clone())));
    }
    Ok(Step::visit(r))
}

/// `NormCastConfig`'s defaults: `Simp.Config`'s with `zeta`, `beta`, `eta`, `proj` and `iota`
/// off.
pub fn default_norm_cast_config() -> lean_types::init::meta_types::NormCastConfig {
    use lean_types::init::meta_types::{NormCastConfigApi as _, SimpConfigApi as _};
    let c = slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT
        .get()
        .clone()
        .with_zeta(false)
        .with_beta(false)
        .with_eta(false)
        .with_proj(false)
        .with_iota(false);
    lean_types::init::meta_types::NormCastConfig::mk(c)
}

/// `withTrace phase k` (in `derive`): `k`'s result in a node naming the phase.
fn with_phase(
    m: &mut MetaM<'_>,
    phase: &'static str,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<SimpResult>,
) -> MetaResult<SimpResult> {
    with_trace_node(
        m,
        TRACE_NORM_CAST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, r: &MetaResult<SimpResult>| {
            Ok(match r {
                Ok(r) => m!(r.expr().clone(), " (after ", phase, ")"),
                Err(_) => m!(BOMB_EMOJI, " ", phase),
            })
        },
        k,
        true,
        "",
    )
}

/// `Simp.main e ctx (methods := { post })`'s result.
fn simp_main_post(
    m: &mut MetaM<'_>,
    e: Expr,
    ctx: lean_types::lean::meta::tactic::simp::types::Context,
    post: lean_obj::closure::Closure,
) -> MetaResult<SimpResult> {
    use lean_obj::Value;
    let methods = calls::simp_methods(None, Some(post.into_obj()));
    let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
        .get()
        .clone();
    let r = crate::simp::main::exports::main(m, e, ctx, stats, methods)?;
    Ok(r.fst().clone())
}

/// `derive e config`: `norm_cast`'s simplification of `e`, in three traced phases.
pub fn derive(
    m: &mut MetaM<'_>,
    e: &Expr,
    config: &lean_types::init::meta_types::NormCastConfig,
) -> MetaResult<SimpResult> {
    use lean_obj::Value;
    use lean_obj::closure::Closure;
    use lean_types::init::meta_types::NormCastConfigApi as _;
    use lean_types::lean::meta::tactic::norm_cast::NormCastExtensionApi as _;
    use lean_types::lean::meta::tactic::simp::types::StepApi as _;
    let e0 = e.clone();
    with_trace_node(
        m,
        TRACE_NORM_CAST.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _r: &MetaResult<SimpResult>| Ok(m!(e0)),
        |m| {
            let e = m.instantiate_mvars(e.clone());
            let config = config.to_config().clone();
            let congr = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(
                m.inner_mut(),
            )?;
            let r = result_of(e);
            let no_opts = crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone();
            // step 1: pre-processing of numerals
            let (c1, g1, o1) = (config.clone(), congr.clone(), no_opts.clone());
            let r = with_phase(m, "pre-processing numerals", move |m| {
                let post = Closure::from_monadic_fn_local::<lean_types::monad::MetaSimpFamily>(
                    1,
                    |sm, mut args| {
                        let e = Expr::from_obj(args.pop().expect("one argument"));
                        let m = sm.inner_mut().inner_mut();
                        let r = lean_obj::except::try_catch(
                            m,
                            |m| numeral_to_coe(m, &e),
                            |_, _| Ok(result_of(e.clone())),
                        )
                        .map_err(Value::into_obj)?;
                        Ok(Step::done(r).into_obj())
                    },
                );
                let ctx = crate::simp::types::mk_context(m, c1, lean_obj::LArray::new(), g1, o1);
                let r2 = simp_main_post(m, r.expr().clone(), ctx, post)?;
                crate::simp::types::result_mk_eq_trans(m, &r, r2)
            })?;
            // step 2: casts are moved upwards and eliminated
            let (c2, g2, o2) = (config.clone(), congr.clone(), no_opts.clone());
            let r = with_phase(m, "moving upward, splitting and eliminating", move |m| {
                let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
                let up = crate::simp::simp_theorems::simp_extension_state(ext.up(), {
                    use crate::core::rt::core_m::CoreOps as _;
                    m.inner().env()
                });
                let post = Closure::from_monadic_fn_local::<lean_types::monad::MetaSimpFamily>(
                    1,
                    move |sm, mut args| {
                        let e = Expr::from_obj(args.pop().expect("one argument"));
                        upward_and_elim(sm, &up, &e)
                            .map(Value::into_obj)
                            .map_err(Value::into_obj)
                    },
                );
                let ctx = crate::simp::types::mk_context(m, c2, lean_obj::LArray::new(), g2, o2);
                let r2 = simp_main_post(m, r.expr().clone(), ctx, post)?;
                crate::simp::types::result_mk_eq_trans(m, &r, r2)
            })?;
            let simprocs = crate::simp::simproc::simprocs_array_add(
                m.inner_mut(),
                lean_obj::LArray::new(),
                crate::tactic::names::simple("reduceCtorEq"),
                false,
            )?;
            // step 3: casts are squashed
            let r = with_phase(m, "squashing", move |m| {
                let ext = crate::lean_globals::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
                let squash = crate::simp::simp_theorems::simp_extension_state(ext.squash(), {
                    use crate::core::rt::core_m::CoreOps as _;
                    m.inner().env()
                });
                let ctx = crate::simp::types::mk_context(
                    m,
                    config,
                    lean_obj::LArray::from_vec(vec![squash]),
                    congr,
                    no_opts,
                );
                let stats =
                    crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                        .get()
                        .clone();
                let p = crate::simp::main::exports::meta_simp(
                    m,
                    r.expr().clone(),
                    ctx,
                    simprocs,
                    lean_types::Option::none(),
                    &stats,
                )?;
                crate::simp::types::result_mk_eq_trans(m, &r, p.fst().clone())
            })?;
            Ok(r)
        },
        true,
        "",
    )
}

/// `normCastTarget cfg`: `derive` on the main goal's target.
pub fn norm_cast_target(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: &lean_types::init::meta_types::NormCastConfig,
) -> crate::tactic::runtime::TacticResult<()> {
    crate::tactic::elab::tactic::basic::lift_meta_tactic1(t, |m, goal| {
        let ty = crate::tactic::meta::tactic::util::get_type(m, &goal)?;
        let tgt = m.instantiate_mvars(ty);
        let prf = derive(m, &tgt, cfg)?;
        crate::simp::main::apply_simp_result_to_target(m, goal, &tgt, &prf).map(Some)
    })
}

/// `normCastHyp cfg fvarId`: `derive` on a hypothesis.
pub fn norm_cast_hyp(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: &lean_types::init::meta_types::NormCastConfig,
    fvar_id: &lean_types::lean::expr::FVarId,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::meta::basic::LocalDeclExt as _;
    crate::tactic::elab::tactic::basic::lift_meta_tactic1(t, |m, goal| {
        let decl = m.get_fvar_local_decl(&Expr::fvar(fvar_id.clone()))?;
        let hyp = m.instantiate_mvars(decl.type_().clone());
        let prf = derive(m, &hyp, cfg)?;
        Ok(crate::simp::main::apply_simp_result_to_local_decl(
            m,
            goal,
            fvar_id.clone(),
            &prf,
            false,
        )?
        .map(|(_, g)| g))
    })
}

/// `evalNormCast0`: `norm_cast0 cfg (at loc)?`.
pub fn eval_norm_cast0(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::syntax;
    use lean_types::lean::elab::tactic::location::LocationView;
    if !syntax::is_of_kind(stx, K_NORM_CAST0.get()) || syntax::num_args(stx) != 3 {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let loc_opt = syntax::arg(stx, 2);
    let loc = if syntax::num_args(&loc_opt) == 1 {
        crate::tactic::elab::tactic::location::expand_location(&syntax::arg(&loc_opt, 0))
    } else {
        lean_types::lean::elab::tactic::location::Location::targets(LArray::new(), true)
    };
    let cfg = crate::tactic::elab::tactic::config_elabs::elab_norm_cast_config(
        t,
        syntax::arg(stx, 1),
        default_norm_cast_config(),
        true,
    )?;
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| match loc.view() {
        LocationView::Targets {
            hypotheses: hyps,
            r#type,
        } => {
            if r#type {
                norm_cast_target(t, &cfg)?;
            }
            let hyps: Vec<lean_types::init::prelude::Syntax> = hyps.iter().cloned().collect();
            for f in crate::tactic::elab::tactic::elab_term::get_fvar_ids(t, &hyps)? {
                norm_cast_hyp(t, &cfg, &f)?;
            }
            Ok(())
        }
        LocationView::Wildcard => {
            norm_cast_target(t, &cfg)?;
            let g = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
            let hyps = crate::tactic::meta::tactic::util::get_nondep_prop_hyps(
                t.inner_mut().inner_mut(),
                &g,
            )?;
            for f in hyps {
                norm_cast_hyp(t, &cfg, &f)?;
            }
            Ok(())
        }
    })
}

/// `evalConvNormCast`: `norm_cast` on the conv goal's left-hand side.
pub fn eval_conv_norm_cast(
    t: &mut lean_types::monad::TacticM<'_>,
    _stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let lhs = crate::tactic::elab::tactic::conv::basic::get_lhs(t)?;
        let r = derive(t.inner_mut().inner_mut(), &lhs, &default_norm_cast_config())?;
        crate::tactic::elab::tactic::conv::simp::apply_simp_result(t, &r)
    })
}

/// `evalPushCast`: `simp` with the push_cast lemmas (`failIfUnchanged := false`) at a location.
pub fn eval_push_cast(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi as _;
    let get_thms =
        lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |c, _| {
            // `pushCastExt.getTheorems`: the extension's state in the environment.
            use crate::core::rt::core_m::CoreOps as _;
            let ext = crate::lean_globals::lean::meta::tactic::norm_cast::PUSH_CAST_EXT.get();
            Ok::<_, lean_obj::Obj>(
                crate::simp::simp_theorems::simp_extension_state(ext, c.env()).into_obj(),
            )
        });
    let stx2 = stx.clone();
    let r = crate::tactic::elab::tactic::basic::with_main_context(t, move |t| {
        crate::tactic::elab::tactic::simp::exports::mk_simp_context(
            t,
            &stx2,
            false,
            lean_types::lean::elab::tactic::simp::SimpKind::Simp,
            false,
            get_thms.into_obj(),
        )
    })?;
    let ctx = crate::simp::types::exports::context_set_fail_if_unchanged(r.ctx().clone(), false);
    let simprocs = r.simprocs().clone();
    let loc = crate::tactic::elab::tactic::location::expand_opt_location(
        &crate::tactic::syntax::arg(stx, 5),
    );
    crate::tactic::elab::tactic::simp::discharge_wrapper_with(
        t,
        r.discharge_wrapper(),
        move |t, d| {
            crate::tactic::elab::tactic::simp::simp_location(t, &ctx, &simprocs, d, &loc).map(drop)
        },
    )
}

/// `elabModCast`: `mod_cast e`: `e` elaborated against the normalized expected type, its type
/// normalized too, and the two casts composed.
pub fn elab_mod_cast(
    t: &mut lean_types::monad::TermM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    expected: lean_types::Option<Expr>,
) -> MetaResult<Expr> {
    use crate::elab::term::term_elab_m::{try_postpone, try_postpone_if_none_or_mvar};
    use crate::tactic::syntax;
    if !syntax::is_node_of(stx, K_MOD_CAST.get(), 2) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let e_stx = syntax::arg(stx, 1);
    // `withExpectedType expectedType? fun expectedType => …`
    try_postpone_if_none_or_mvar(t, expected.clone())?;
    let Some(expected_type) = expected.get().cloned() else {
        let msg = calls::string_to_message_data("expected type must be known");
        return throw_error(t.inner_mut(), msg);
    };
    let m = t.inner_mut();
    if m.instantiate_mvars(expected_type.clone()).has_expr_mvar() {
        try_postpone(t)?;
    }
    let cfg = default_norm_cast_config();
    let expected2 = derive(t.inner_mut(), &expected_type, &cfg)?;
    let e = crate::elab::term::term_elab_m::elab_term(
        t,
        e_stx,
        lean_types::Option::some(expected2.expr().clone()),
        true,
        true,
    )?;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        t,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::Yes,
        false,
    )?;
    let m = t.inner_mut();
    let ty = m.infer_type(e.clone())?;
    let e_ty = m.instantiate_mvars(ty);
    if e_ty.has_expr_mvar() {
        try_postpone(t)?;
    }
    let e_ty2 = derive(t.inner_mut(), &e_ty, &cfg)?;
    let m = t.inner_mut();
    if !m.is_def_eq(e_ty2.expr().clone(), expected2.expr().clone())? {
        let header = lean_types::Option::some(calls::string_to_message_data("mod_cast"));
        crate::elab::term::term_elab_m::throw_type_mismatch_error(
            m,
            &header,
            expected2.expr().clone(),
            e_ty2.expr().clone(),
            e.clone(),
            lean_types::Option::none(),
            &lean_types::Option::none(),
        )?;
        unreachable!("throwTypeMismatchError returns no value");
    }
    let symm = crate::simp::types::result_mk_eq_symm(m, expected_type, expected2)?;
    let r = crate::simp::types::result_mk_eq_trans(m, &e_ty2, symm)?;
    crate::simp::types::result_mk_cast(m, &r, e)
}

/// `elabAddElim`: `norm_cast_add_elim id`: the constant added as an elim lemma (`liftCoreM` of
/// `MetaM.run'`).
pub fn elab_add_elim(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> MetaResult<()> {
    use crate::tactic::syntax;
    use lean_obj::Value;
    if !syntax::is_node_of(stx, K_NORM_CAST_ADD_ELIM.get(), 2)
        || !syntax::is_ident(&syntax::arg(stx, 1))
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let id = syntax::arg(stx, 1);
    let action = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![id.into_obj()],
        0,
        |core, caps, _| {
            use lean_obj::monad::MonadHandle as _;
            let id = lean_types::init::prelude::Syntax::cast_ref(&caps[0]).clone();
            let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
                .get()
                .clone();
            let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone();
            let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
                let mut m = m2.reborrow();
                let decl = crate::meta::reserved_name_action::realize_global_const_no_overload(
                    m.inner_mut(),
                    id.clone(),
                )?;
                {
                    use lean_types::lean::linter::deprecated::{
                        DeprecationHint, DeprecationHintApi as _,
                    };
                    crate::elab::linter::deprecated::check_deprecated_at(
                        &mut m,
                        &id,
                        &decl,
                        DeprecationHint::ident(),
                    )?;
                }
                crate::tactic::meta::tactic::norm_cast::add_elim(
                    &mut m,
                    &decl,
                    0,
                    &Nat::small(1000),
                )
            });
            r.map(|()| lean_obj::Obj::boxed(0)).map_err(Value::into_obj)
        },
    );
    crate::elab::command::lift_core_m(c, action.into_obj()).map(drop)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::builtin_term_elab(
        "Lean.modCast",
        decl = "Lean.Elab.Tactic.NormCast.elabModCast",
        lean_src = "Lean/Elab/Tactic/NormCast.lean:209",
        range = "209:29-224:31",
        selection = "209:33-209:44"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.elabModCast", boxed)]
    pub fn elab_mod_cast(
        t: &mut lean_types::monad::TermM<'_>,
        stx: lean_types::init::prelude::Syntax,
        expected: lean_types::Option<Expr>,
    ) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::elab_mod_cast(t, &stx, expected)
    }
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Tactic.normCastAddElim",
        decl = "Lean.Elab.Tactic.NormCast.elabAddElim",
        lean_src = "Lean/Elab/Tactic/NormCast.lean:269",
        range = "269:54-274:31",
        selection = "269:58-269:69"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.elabAddElim", boxed)]
    pub fn elab_add_elim(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::elab_add_elim(c, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.prove", boxed)]
    pub fn prove(
        sm: &mut lean_types::monad::MetaSimpM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        Ok(lean_types::Option::from_option(super::prove(sm, &e)?))
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.upwardAndElim", boxed)]
    pub fn upward_and_elim(
        sm: &mut lean_types::monad::MetaSimpM<'_>,
        up: &lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        crate::tactic::init_ports();
        super::upward_and_elim(sm, up, &e)
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.derive", boxed)]
    pub fn derive(
        m: &mut MetaM<'_>,
        e: Expr,
        config: lean_types::init::meta_types::NormCastConfig,
    ) -> MetaResult<SimpResult> {
        crate::tactic::init_ports();
        super::derive(m, &e, &config)
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.normCastTarget", boxed)]
    pub fn norm_cast_target(
        t: &mut lean_types::monad::TacticM<'_>,
        cfg: lean_types::init::meta_types::NormCastConfig,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::norm_cast_target(t, &cfg)
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.normCastHyp", boxed)]
    pub fn norm_cast_hyp(
        t: &mut lean_types::monad::TacticM<'_>,
        cfg: lean_types::init::meta_types::NormCastConfig,
        fvar_id: lean_types::lean::expr::FVarId,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::norm_cast_hyp(t, &cfg, &fvar_id)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.normCast0",
        decl = "Lean.Elab.Tactic.NormCast.evalNormCast0",
        lean_src = "Lean/Elab/Tactic/NormCast.lean:241",
        range = "241:0-253:31",
        selection = "241:4-241:17"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.evalNormCast0", boxed)]
    pub fn eval_norm_cast0(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_norm_cast0(t, &stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.normCast",
        decl = "Lean.Elab.Tactic.NormCast.evalConvNormCast",
        lean_src = "Lean/Elab/Tactic/NormCast.lean:256",
        range = "256:0-258:41",
        selection = "256:4-256:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.evalConvNormCast", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn eval_conv_norm_cast(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: &lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_conv_norm_cast(t, stx)
    }
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.pushCast",
        decl = "Lean.Elab.Tactic.NormCast.evalPushCast",
        lean_src = "Lean/Elab/Tactic/NormCast.lean:261",
        range = "261:0-266:78",
        selection = "261:4-261:16"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.evalPushCast", boxed)]
    pub fn eval_push_cast(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_push_cast(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.proveEqUsing", boxed)]
    pub fn prove_eq_using(
        m: &mut MetaM<'_>,
        s: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<SimpResult>> {
        crate::tactic::init_ports();
        Ok(lean_types::Option::from_option(super::prove_eq_using(
            m, s, &a, &b,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.proveEqUsingDown", boxed)]
    pub fn prove_eq_using_down(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<SimpResult>> {
        crate::tactic::init_ports();
        Ok(lean_types::Option::from_option(super::prove_eq_using_down(
            m, &a, &b,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.mkCoe", boxed)]
    pub fn mk_coe(m: &mut MetaM<'_>, e: Expr, ty: Expr) -> MetaResult<Expr> {
        crate::tactic::init_ports();
        super::mk_coe(m, &e, &ty)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.isCoeOf?", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_coe_of_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<lean_types::Option<Expr>> {
        crate::tactic::init_ports();
        Ok(match super::is_coe_of(m, e)? {
            Some(x) => lean_types::Option::some(x),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.splittingProcedure", boxed)]
    pub fn splitting_procedure(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SimpResult> {
        crate::tactic::init_ports();
        super::splitting_procedure(m, &e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.numeralToCoe", boxed)]
    pub fn numeral_to_coe(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SimpResult> {
        crate::tactic::init_ports();
        super::numeral_to_coe(m, &e)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_NormCast_0__Lean_Elab_Tactic_NormCast_instEvalExprConfig_evalExpr___boxed" / 6;
        pap fn p_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprnormcastconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_NormCast_0__Lean_Elab_Tactic_NormCast_instEvalExprNormCastConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_initfn_closed_5_00_x40_lean_elab_tactic_normcast_1508164376_hygctx_hyg_2 "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.initFn._closed_5._@.Lean.Elab.Tactic.NormCast.1508164376._hygCtx._hyg.2" = {
        s("Lean")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprConfig", module = "Lean.Elab.Tactic.NormCast")] pub c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprConfig" = {
        let v2050_x_1 = boxed(0);
        let v2054_x_1 = s("Config");
        let v2054_x_2 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_3();
        let v2054_x_3 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_2();
        let v2054_x_4 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_initfn_closed_5_00_x40_lean_elab_tactic_normcast_1508164376_hygctx_hyg_2();
        let v2050_x_2 = f_l_lean_name_mkstr4(v2054_x_4.clone(), v2054_x_3.clone(), v2054_x_2.clone(), v2054_x_1.clone());
        let v2051_x_1 = f_l_lean_expr_const_override(v2050_x_2.clone(), v2050_x_1.clone());
        let v2052_x_1 = ctor(1, [v2051_x_1.clone()], 0).finish();
        let v2052_x_2 = obj(p_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v2052_x_2.clone(), v2052_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_2 "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprConfig.evalExpr._closed_2" = {
        s("Meta")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_3 "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprConfig.evalExpr._closed_3" = {
        s("Simp")
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprNormCastConfig", module = "Lean.Elab.Tactic.NormCast")] pub c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprnormcastconfig "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprNormCastConfig" = {
        let v2056_x_1 = boxed(0);
        let v2060_x_1 = s("NormCastConfig");
        let v2060_x_2 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_3();
        let v2060_x_3 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprconfig_evalexpr_closed_2();
        let v2060_x_4 = c_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_initfn_closed_5_00_x40_lean_elab_tactic_normcast_1508164376_hygctx_hyg_2();
        let v2056_x_2 = f_l_lean_name_mkstr4(v2060_x_4.clone(), v2060_x_3.clone(), v2060_x_2.clone(), v2060_x_1.clone());
        let v2057_x_1 = f_l_lean_expr_const_override(v2056_x_2.clone(), v2056_x_1.clone());
        let v2058_x_1 = ctor(1, [v2057_x_1.clone()], 0).finish();
        let v2058_x_2 = obj(p_l_private_lean_elab_tactic_normcast_0_lean_elab_tactic_normcast_instevalexprnormcastconfig_evalexpr_boxed_0());
        ctor(0, [v2058_x_2.clone(), v2058_x_1.clone()], 0).finish()
    } }
}
