//! `Lean.Elab.Tactic.NormCast` (`Lean/Elab/Tactic/NormCast.lean`): the `norm_cast` heuristics
//! that run in `MetaM` (`mkCoe`, `isCoeOf?`, `isNumeral?`, `splittingProcedure`, `numeralToCoe`).
//!
//! Not ported (the compiled originals run): the `SimpM` steps (`prove`, `upwardAndElim`), `derive`,
//! `proveEqUsing(Down)`, the tactics, the `mod_cast` elaborator and the `norm_cast_add_elim`
//! command.

use crate::calls;
use crate::meta::tactic::util::throw_error;
use crate::names;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_option::LOptionView;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, LiteralView};
use lean_types::lean::meta::coe_attr::CoeFnInfoApi;
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::trace::with_trace_node;
use slean_core::rt::views::ExprExt;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;

static NAME_NAT: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_ZERO: LeanStatic<Name> = LeanStatic::new();
static NAME_OF_NAT: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_CAST: LeanStatic<Name> = LeanStatic::new();
static TRACE_NORM_CAST: LeanStatic<Name> = LeanStatic::new();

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
}

fn failed<T>(m: &mut MetaM<'_>) -> MetaResult<T> {
    throw_error(m, calls::string_to_message_data("failed"))
}

fn result_of(e: Expr) -> SimpResult {
    SimpResult::mk(e, lean_types::Option::none(), true)
}

/// `mkCoe e ty`: `(e : ty)`.
pub fn mk_coe(m: &mut MetaM<'_>, e: &Expr, ty: &Expr) -> MetaResult<Expr> {
    let r = lean_calls::lean::meta::coe::coerce_q(m, e.clone(), ty.clone())?;
    match r.view() {
        LOptionView::Some { a0 } => Ok(a0.clone()),
        _ => failed(m),
    }
}

/// `isCoeOf? e`: the coerced expression, when `e` is a fully applied coercion.
pub fn is_coe_of(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    if let ExprView::Const { decl_name, .. } = e.get_app_fn().view() {
        let info = lean_calls::lean::meta::coe_attr::get_coe_fn_info_q(m.inner_mut(), decl_name)?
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
    let e = lean_calls::lean::expr::consume_m_data(e);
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
            slean_simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
        let ctx = slean_simp::types::mk_context(
            m,
            super::simp::default_simp_config(false),
            lean_obj::LArray::from_vec(vec![s]),
            congr,
            slean_data::data::options::empty(),
        );
        let methods = slean_simp::rewrite::mk_default_methods(m.inner_mut())?;
        // `{}`: empty caches, no used theorems, no steps.
        let state = slean_simp::main::state_of_stats(
            lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT.get(),
        );
        let (r, _) = lean_obj::monad::Layer::run(&ctx, state, m.reborrow(), |layer| {
            let mut sm = lean_obj::monad::ReaderLayer::new(&methods, layer.reborrow());
            let sm = &mut sm;
            let a2 = slean_simp::types::simp(sm, a.clone())?;
            let b2 = slean_simp::types::simp(sm, b.clone())?;
            let mm = sm.inner_mut().inner_mut();
            if !mm.is_def_eq(a2.expr().clone(), b2.expr().clone())? {
                return Ok(None);
            }
            let b_symm = slean_simp::types::result_mk_eq_symm(mm, b.clone(), b2)?;
            Ok(Some(slean_simp::types::result_mk_eq_trans(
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
        slean_core::rt::trace::default_trace_result,
        move |m, _r: &MetaResult<Option<SimpResult>>| {
            let eq = slean_meta::app_builder::mk_eq(m, a2, b2)?;
            Ok(m!("proving: ", eq))
        },
        |m| {
            let ext = lean_calls::lean::meta::tactic::norm_cast::NORM_CAST_EXT.get();
            let s = slean_simp::simp_theorems::simp_extension_state(ext.down(), {
                use slean_core::rt::core_m::CoreOps as _;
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
        slean_core::rt::trace::default_trace_result,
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
    use lean_calls::lean::meta::tactic::simp::types::{mk_congr, mk_congr_fun};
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
                    let c = mk_congr(m, result_of(op.clone()), x_x2)?;
                    mk_congr_fun(m, c, y.clone())
                },
                |m| {
                    let inner = mk_coe(m, &y1, &alpha)?;
                    let y2 = mk_coe(m, &inner, gamma)?;
                    let Some(y_y2) = prove_eq_using_down(m, y, &y2)? else {
                        return failed(m);
                    };
                    mk_congr(m, result_of(Expr::app(op.clone(), x.clone())), y_y2)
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
                    let num = lean_calls::lean::meta::app_builder::mk_numeral(m, alpha, n)?;
                    let y2 = mk_coe(m, &num, gamma)?;
                    let Some(y_y2) = prove_eq_using_down(m, y, &y2)? else {
                        return failed(m);
                    };
                    mk_congr(m, result_of(Expr::app(op.clone(), x.clone())), y_y2)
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
                            let num = lean_calls::lean::meta::app_builder::mk_numeral(m, beta, n)?;
                            let x2 = mk_coe(m, &num, gamma)?;
                            let Some(x_x2) = prove_eq_using_down(m, x, &x2)? else {
                                return failed(m);
                            };
                            let c = mk_congr(m, result_of(op.clone()), x_x2)?;
                            mk_congr_fun(m, c, y.clone())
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
        lean_types::Option::some(lean_calls::lean::expr::mk_nat_lit(n)),
    ];
    let new_e = lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        NAME_NAT_CAST.get().clone(),
        LArray::from_vec(args),
    )?;
    let Some(pr) = prove_eq_using_down(m, e, &new_e)? else {
        return failed(m);
    };
    Ok(pr)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn prove_eq_using(
        m: &mut MetaM<'_>,
        s: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<SimpResult>> {
        crate::init_ports();
        Ok(lean_types::Option::from_option(super::prove_eq_using(
            m, s, &a, &b,
        )?))
    }

    pub fn prove_eq_using_down(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> MetaResult<lean_types::Option<SimpResult>> {
        crate::init_ports();
        Ok(lean_types::Option::from_option(super::prove_eq_using_down(
            m, &a, &b,
        )?))
    }

    pub fn mk_coe(m: &mut MetaM<'_>, e: Expr, ty: Expr) -> MetaResult<Expr> {
        crate::init_ports();
        super::mk_coe(m, &e, &ty)
    }

    pub fn is_coe_of_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<lean_types::Option<Expr>> {
        crate::init_ports();
        Ok(match super::is_coe_of(m, e)? {
            Some(x) => lean_types::Option::some(x),
            None => lean_types::Option::none(),
        })
    }

    pub fn splitting_procedure(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SimpResult> {
        crate::init_ports();
        super::splitting_procedure(m, &e)
    }

    pub fn numeral_to_coe(m: &mut MetaM<'_>, e: Expr) -> MetaResult<SimpResult> {
        crate::init_ports();
        super::numeral_to_coe(m, &e)
    }
}
