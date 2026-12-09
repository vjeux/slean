//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the reflection proof from an LRAT certificate, and the LRAT
//! checker prover.
//!
//! `lratBitblaster` stays Lean's: its bitblasting and CNF conversion are specializations of
//! Std's generic AIG functions to `BVBit` compiled into it, which a port would call through
//! their instance dictionaries. `mkAuxDecl` (its `withOptions`) stays Lean's too. Safe code over
//! lean-types handles, calling compiled Lean through lean-calls; its C entries are generated
//! (`ports.txt`, `gen/exports.rs`).

use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::native::NativeEqTrueResultView;
use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResult;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContext;
use lean_types::monad::{LemmaM, MetaM};
use lean_types::prelude::*;
use slean_core::rt::message::{MessageData, indent_expr, of_str, of_text};
use slean_core::rt::trace::{MetaStack, default_trace_result, with_trace_node};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_SAT = "Meta.Tactic.sat",
    BV_DECIDE = "bv_decide",
    BV_LOGICAL_EXPR = "Std.Tactic.BVDecide.BVLogicalExpr",
    STRING = "String",
    VERIFY_BV_EXPR = "Std.Tactic.BVDecide.Reflect.verifyBVExpr",
    UNSAT_OF_VERIFY = "Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true",
}

fn c0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `mkAuxDecl name value type` (`toReflectionProof`'s, compiled).
fn mk_aux_decl(m: &mut MetaM<'_>, name: &Name, value: Expr, ty: Expr) -> Res<()> {
    lean_calls::lean::meta::tactic::bv_decide::prover::bitblast::mk_aux_decl(
        m.inner_mut(),
        name.clone(),
        value,
        ty,
    )?;
    Ok(())
}

/// `LratCert.toReflectionProof cert ctx reflectionResult` (private): the expression and the
/// certificate as auxiliary definitions, and `unsat_of_verifyBVExpr_eq_true` over the native
/// evaluation of `verifyBVExpr`.
pub fn to_reflection_proof(
    m: &mut MetaM<'_>,
    cert: &LString,
    ctx: &TacticContext,
    rr: &ReflectionResult,
) -> Res<Expr> {
    with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Compiling expr term")),
        |m| {
            mk_aux_decl(
                m,
                ctx.expr_def(),
                rr.sat_expr().expr().clone(),
                c0(BV_LOGICAL_EXPR.get()),
            )
        },
        true,
        "",
    )?;
    with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Compiling proof certificate term")),
        |m| {
            mk_aux_decl(
                m,
                ctx.cert_def(),
                lean_calls::lean::expr::mk_str_lit(cert.clone()),
                c0(STRING.get()),
            )
        },
        true,
        "",
    )?;
    let reflected = c0(ctx.expr_def());
    let cert_expr = c0(ctx.cert_def());
    let term = Expr::app(
        Expr::app(c0(VERIFY_BV_EXPR.get()), reflected.clone()),
        cert_expr.clone(),
    );
    with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Compiling and evaluating reflection proof term")),
        |m| {
            use slean_core::rt::core_m::CoreOps;
            let r = lean_types::Option::some(m.inner().ref_());
            let res = lean_calls::lean::meta::native::native_eq_true(
                m,
                BV_DECIDE.get().clone(),
                term.clone(),
                &r,
            )?;
            match res.view() {
                NativeEqTrueResultView::NotTrue => {
                    let msg = MessageData::compose(
                        of_str(
                            "Tactic `bv_decide` failed: The LRAT certificate could not be verified; evaluating the following term returned `false`:",
                        ),
                        indent_expr(&term),
                    );
                    slean_meta::imports::throw_error_meta(m, msg)
                }
                NativeEqTrueResultView::Success { prf } => Ok(Expr::app(
                    Expr::app(
                        Expr::app(c0(UNSAT_OF_VERIFY.get()), reflected.clone()),
                        cert_expr.clone(),
                    ),
                    prf.clone(),
                )),
                NativeEqTrueResultView::_Phantom(..) => unreachable!(),
            }
        },
        true,
        "",
    )
}

/// `lratChecker ctx goal reflectionResult`: the goal closed by the certificate at the context's
/// LRAT path.
pub fn lrat_checker(
    m: &mut LemmaM<'_>,
    ctx: &TacticContext,
    goal: &lean_types::lean::expr::MVarId,
    rr: &ReflectionResult,
) -> Res<
    lean_types::init::prelude::Except<
        lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
        lean_obj::Obj,
    >,
> {
    use lean_types::init::prelude::{Except, ExceptApi};
    with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Preparing LRAT reflection term")),
        |m| {
            let trim = ctx.config().view().trim_proofs;
            let cert = crate::bv_decide::lrat::cert::of_file(
                m.meta_m_mut().inner_mut(),
                ctx.lrat_path(),
                trim,
            )?;
            let proof = to_reflection_proof(m.meta_m_mut(), &cert, ctx, rr)?;
            let prove_false =
                lean_calls::lean::meta::tactic::bv_decide::reflect::sat_at_bv_logical::prove_false(
                    m.inner_mut(),
                    rr.sat_expr().clone(),
                    proof,
                )?;
            slean_meta::imports::mvar_id_assign(m.meta_m_mut(), goal.clone(), prove_false)?;
            Ok(Except::ok(lean_obj::Obj::boxed(0)))
        },
        true,
        "",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `LratCert.toReflectionProof cert ctx reflectionResult`.
pub fn entry_to_reflection_proof(
    m: &mut MetaM<'_>,
    cert: LString,
    ctx: TacticContext,
    rr: ReflectionResult,
) -> Res<Expr> {
    to_reflection_proof(m, &cert, &ctx, &rr)
}

/// `lratChecker ctx goal reflectionResult`.
pub fn entry_lrat_checker(
    m: &mut LemmaM<'_>,
    ctx: TacticContext,
    goal: lean_types::lean::expr::MVarId,
    rr: ReflectionResult,
) -> Res<
    lean_types::init::prelude::Except<
        lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
        lean_obj::Obj,
    >,
> {
    lrat_checker(m, &ctx, &goal, &rr)
}
