//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the reflection proof from an LRAT certificate, the LRAT checker
//! prover, and the bitblasting prover (Std's AIG bitblasting, `relabelNat'` and CNF conversion,
//! then the external solver).
//!
//! Both provers are `UnsatProver`s (`prover::basic`): they return the UNSAT proof with their
//! certificate, or a counterexample, and leave the goal to `closeWithBVReflection`. Safe code over
//! lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::message::{MessageData, indent_expr, of_str, of_text};
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::sym::bv_decide::counterexample::{AtomsAssignment, BVBitOps};
use crate::sym::bv_decide::prover::basic::unsat_result;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::native::NativeEqTrueResultView;
use lean_types::lean::meta::tactic::bv_decide::counterexample::{
    CounterExample, CounterExampleApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
    ReflectionResult, ReflectionResultApi,
};
use lean_types::lean::meta::tactic::bv_decide::tactic_context::{TacticContext, TacticContextApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::hash_map::raw as hraw;

type Res<T> = Result<T, Exception>;

names! {
    META_TACTIC_SAT = "Meta.Tactic.sat";
    BV_DECIDE = "bv_decide";
    BV_LOGICAL_EXPR = "Std.Tactic.BVDecide.BVLogicalExpr";
    STRING = "String";
    VERIFY_BV_EXPR = "Std.Tactic.BVDecide.Reflect.verifyBVExpr";
    UNSAT_OF_VERIFY = "Std.Tactic.BVDecide.Reflect.unsat_of_verifyBVExpr_eq_true";
}

fn c0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `mkAuxDecl name value type` (`toReflectionProof`'s, private): `name := value : type` added and
/// compiled as an abbreviation, closed-term extraction off (`withOptions`).
fn mk_aux_decl(m: &mut MetaM<'_>, name: &Name, value: Expr, ty: Expr) -> Res<()> {
    mk_aux_decl_core(m.inner_mut(), name, value, ty)
}

names! { COMPILER_EXTRACT_CLOSED = "compiler.extract_closed"; }

/// `mkAuxDecl name value type` in `CoreM`.
fn mk_aux_decl_core(
    c: &mut lean_types::monad::CoreM<'_>,
    name: &Name,
    value: Expr,
    ty: Expr,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
        DefinitionValApi, ReducibilityHints, ReducibilityHintsApi,
    };
    c.with_options_unrestricted(
        |opts| {
            crate::data::data::options::set_bool(opts, COMPILER_EXTRACT_CLOSED.get().clone(), false)
        },
        |c| {
            let all = lean_types::ListApi::from_vec(vec![name.clone()]);
            let dval = DefinitionVal::mk(
                ConstantVal::mk(name.clone(), lean_types::List::nil(), ty),
                value,
                ReducibilityHints::abbrev(),
                DefinitionSafety::Safe,
                all,
            );
            crate::env::add_decl::add_and_compile(c, Declaration::defn_decl(dval), true, false)?;
            Ok(())
        },
    )
}

/// `mkAuxDecl name value type`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Bitblast.0.Lean.Meta.Tactic.BVDecide.LratCert.toReflectionProof.mkAuxDecl",
    boxed
)]
pub fn entry_mk_aux_decl(
    c: &mut lean_types::monad::CoreM<'_>,
    name: Name,
    value: Expr,
    ty: Expr,
) -> Res<()> {
    mk_aux_decl_core(c, &name, value, ty)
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
                rr.expr().clone(),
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
                crate::data::vocab::expr::mk_str_lit(cert.clone()),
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
            use crate::core::rt::core_m::CoreOps;
            let r = lean_types::Option::some(m.inner().ref_());
            let res = crate::meta::native::exports::native_eq_true(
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
                    crate::meta::imports::throw_error_meta(m, msg)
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

/// `lratChecker ctx _ reflectionResult _`: the reflection proof by the certificate at the
/// context's LRAT path (its certificate `()`).
pub fn lrat_checker(
    m: &mut MetaM<'_>,
    ctx: &TacticContext,
    rr: &ReflectionResult,
) -> Res<Except<CounterExample, Obj>> {
    with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Preparing LRAT reflection term")),
        |m| {
            let trim = ctx.config().view().trim_proofs;
            let cert =
                crate::sym::bv_decide::lrat::cert::of_file(m.inner_mut(), ctx.lrat_path(), trim)?;
            let proof = to_reflection_proof(m, &cert, ctx, rr)?;
            Ok(Except::ok(unsat_result(proof, Obj::boxed(0))))
        },
        true,
        "",
    )
}

// ----- C entries (the compiled signatures' argument forms)

/// `LratCert.toReflectionProof cert ctx reflectionResult`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.Prover.Bitblast.0.Lean.Meta.Tactic.BVDecide.LratCert.toReflectionProof",
    boxed
)]
pub fn entry_to_reflection_proof(
    m: &mut MetaM<'_>,
    cert: LString,
    ctx: TacticContext,
    rr: ReflectionResult,
) -> Res<Expr> {
    to_reflection_proof(m, &cert, &ctx, &rr)
}

/// `lratChecker ctx goal reflectionResult atomsAssignment`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.lratChecker", boxed, red_arg(x0, x2, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_lrat_checker(
    m: &mut MetaM<'_>,
    ctx: TacticContext,
    _goal: &MVarId,
    rr: ReflectionResult,
    _atoms: &AtomsAssignment,
) -> Res<Except<CounterExample, Obj>> {
    lrat_checker(m, &ctx, &rr)
}

// ----- `lratBitblaster`: bitblast, relabel, CNF, the external solver, then the proof or the
// counterexample.

names! { META_TACTIC_BV = "Meta.Tactic.bv"; }

/// `AIG.toGraphviz entry` at `BVBit`, as `lratBitblaster` calls it (slean-init's port; its
/// `DecidableEq` and `Hashable` instances are unused).
fn to_graphviz(entry: &LeanEntry) -> LString {
    use crate::sym::bv_decide::instances as inst;
    slean_init::sat::lean_std::sat::aig::basic::to_graphviz(
        &inst::dec_eq_bv_bit().into_obj(),
        lean_obj::retype(inst::to_string_bv_bit()),
        lean_obj::retype_ref(&inst::hashable_bv_bit()),
        lean_obj::retype(entry.clone()),
    )
}

type LeanEntry = lean_types::lean_std::sat::aig::basic::Entrypoint<
    lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
>;

/// `Entrypoint.relabelNat' entry`'s map at `BVBit`, a `Std.HashMap BVBit Nat`: the atoms numbered in the order of their first
/// declaration, as `Aig::atoms` has them.
fn flat_var2cnf(
    aig: &slean_sat::aig::Aig<slean_sat::bitblast::BvBit>,
    reader: &slean_sat_lean::bitblast::Reader,
) -> Obj {
    use lean_types::init::prelude::{Fin, FinApi};
    use lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::{BVBit, BVBitApi};
    let mut map = hraw::empty(8);
    for (n, (_, b)) in aig.atoms().iter().enumerate() {
        let bit = BVBit::mk(
            reader.number_of(b.var),
            Nat::from_u64(b.w),
            Fin::mk(Nat::from_u64(b.idx)),
        );
        map = hraw::insert(
            &BVBitOps,
            map,
            bit.into_obj(),
            Nat::from_u64(n as u64).into_obj(),
            true,
        );
    }
    map
}

/// The flat AIG's CNF as `Std.Sat.CNF.dimacs` writes it, charging a heartbeat per node and per
/// clause (spec 001 FR5).
fn flat_dimacs(aig: &impl slean_sat::aig::Nodes, out: slean_sat::aig::Fanin) -> Vec<u8> {
    let mut w = slean_sat::lrat::DimacsWriter::new();
    let mut clauses = 0u64;
    aig.to_cnf(out, |c| {
        clauses += 1;
        // Node indices stay far below `u64::MAX`.
        let ok = w.clause(c.iter().copied());
        debug_assert!(ok);
    });
    lean_obj::charge(aig.size() as u64 + clauses);
    w.finish()
}

/// `lratBitblaster ctx goal reflectionResult atomsAssignment`: the reflected expression
/// bitblasted to an AIG, relabeled and converted to CNF, and handed to the external solver; an
/// LRAT certificate gives the reflection proof, a satisfying assignment the counterexample.
///
/// The AIG and the CNF are slean-sat's (spec 028 FR9), node for node and clause for clause Std's. Lean's
/// own AIG is built only to be drawn (`graphviz`).
pub fn lrat_bitblaster(
    m: &mut MetaM<'_>,
    ctx: &TacticContext,
    goal: &MVarId,
    rr: &ReflectionResult,
    atoms: &AtomsAssignment,
) -> Res<Except<CounterExample, Obj>> {
    use slean_sat::aig::Nodes;
    with_trace_node(
        m,
        META_TACTIC_BV.get(),
        default_trace_result,
        |_, _| Ok(of_text("Preparing LRAT reflection term")),
        |m| {
            let bv_expr = rr.bv_expr().clone();
            let config = ctx.config().view();
            let (reader, aig, out) = with_trace_node(
                m,
                META_TACTIC_BV.get(),
                default_trace_result,
                |_, _| Ok(of_text("Bitblasting BVLogicalExpr to AIG")),
                |_m| {
                    let read = slean_sat_lean::bitblast::read(&bv_expr);
                    let (reader, root) =
                        read.unwrap_or_else(|| slean_sat_lean::bitblast::too_long());
                    let (aig, out) = slean_sat::bitblast::bitblast(reader.problem(), root);
                    Ok((reader, aig, out))
                },
                true,
                "",
            )?;
            crate::core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                of_str(&format!("AIG has {} nodes.", aig.size()))
            })?;
            if config.graphviz {
                let entry = slean_init::sat::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::bitblast(
                    bv_expr.clone(),
                );
                let path = slean_init::system::init::system::file_path::join(
                    lean_types::init::system::file_path::FilePath::mk(LString::new(".")),
                    lean_types::init::system::file_path::FilePath::mk(LString::new("aig.gv")),
                );
                let gv = to_graphviz(&entry);
                let r = slean_init::system::init::system::io::write_file(&path, &gv);
                lift_io(m, r)?;
            }
            let (cnf, map) = with_trace_node(
                m,
                META_TACTIC_SAT.get(),
                default_trace_result,
                |_, _| Ok(of_text("Converting AIG to CNF")),
                |_m| Ok((flat_dimacs(&aig, out), flat_var2cnf(&aig, &reader))),
                true,
                "",
            )?;
            let res = with_trace_node(
                m,
                META_TACTIC_SAT.get(),
                default_trace_result,
                |_, _| Ok(of_text("Obtaining external proof certificate")),
                |m| {
                    crate::sym::bv_decide::lrat::cert::run_external(
                        m.inner_mut(),
                        crate::sym::bv_decide::lrat::cert::CnfInput::Dimacs(cnf),
                        ctx.solver(),
                        ctx.lrat_path(),
                        config.trim_proofs,
                        config.timeout,
                        config.binary_proofs,
                        config.solver_mode,
                    )
                },
                true,
                "",
            )?;
            match res.view() {
                ExceptView::Ok { a0: cert } => {
                    crate::core::rt::trace::trace(m, META_TACTIC_SAT.get(), || {
                        of_str("SAT solver found a proof.")
                    })?;
                    let proof = to_reflection_proof(m, cert, ctx, rr)?;
                    Ok(Except::ok(unsat_result(proof, cert.clone().into_obj())))
                }
                ExceptView::Error { a0: assignment } => {
                    crate::core::rt::trace::trace(m, META_TACTIC_SAT.get(), || {
                        of_str("SAT solver found a counter example.")
                    })?;
                    let equations =
                        crate::sym::bv_decide::counterexample::reconstruct_counter_example(
                            &map,
                            assignment,
                            &Nat::from_u64(aig.size() as u64),
                            atoms,
                        );
                    Ok(Except::error(CounterExample::mk(
                        goal.clone(),
                        rr.unused_hypotheses().clone(),
                        equations,
                    )))
                }
                ExceptView::_Phantom(..) => unreachable!(),
            }
        },
        true,
        "",
    )
}

/// `MonadLift IO MetaM`: an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(
    m: &mut MetaM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        Exception::error(m.inner_mut().ref_(), of_text(s.as_str()))
    })
}

/// `lratBitblaster ctx goal reflectionResult atomsAssignment`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.lratBitblaster", boxed)]
pub fn entry_lrat_bitblaster(
    m: &mut MetaM<'_>,
    ctx: TacticContext,
    goal: MVarId,
    rr: ReflectionResult,
    atoms: &AtomsAssignment,
) -> Res<Except<CounterExample, Obj>> {
    lrat_bitblaster(m, &ctx, &goal, &rr, atoms)
}
