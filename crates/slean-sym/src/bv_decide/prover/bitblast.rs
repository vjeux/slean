//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean` (Copyright (c) 2024
//! Lean FRO, LLC, Apache 2.0): the reflection proof from an LRAT certificate, the LRAT checker
//! prover, and the bitblasting prover (Std's AIG bitblasting and CNF conversion called with the
//! `BVBit` instances, then the external solver).
//!
//! Safe code over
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

/// `mkAuxDecl name value type` (`toReflectionProof`'s, private): `name := value : type` added and
/// compiled as an abbreviation, closed-term extraction off (`withOptions`).
fn mk_aux_decl(m: &mut MetaM<'_>, name: &Name, value: Expr, ty: Expr) -> Res<()> {
    mk_aux_decl_core(m.inner_mut(), name, value, ty)
}

crate::name! {
    COMPILER_EXTRACT_CLOSED = "compiler.extract_closed",
}

/// `mkAuxDecl name value type` in `CoreM`.
fn mk_aux_decl_core(
    c: &mut lean_types::monad::CoreM<'_>,
    name: &Name,
    value: Expr,
    ty: Expr,
) -> Res<()> {
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionSafety, DefinitionVal,
        DefinitionValApi, ReducibilityHints, ReducibilityHintsApi,
    };
    use slean_core::rt::core_m::CoreOps;
    // `withOptions`: inside a recording computation, `reportViolation` keeps the options.
    let recording = lean_types::compat::core_ctx_is_recording_deps(c.ctx());
    c.with_options_unrestricted(
        |opts| {
            if recording {
                slean_core::rt::compat::report_violation(opts)
            } else {
                lean_calls::lean::data::options::set_bool(
                    opts,
                    COMPILER_EXTRACT_CLOSED.get().clone(),
                    false,
                )
            }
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
            lean_calls::lean::add_decl::add_and_compile(
                c,
                Declaration::defn_decl(dval),
                true,
                false,
            )?;
            Ok(())
        },
    )
}

/// `mkAuxDecl name value type`.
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
                slean_version::if_else_ge_4_36!({
                    rr.sat_expr().expr().clone()
                } else {
                    rr.expr().clone()
                }),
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
            slean_version::if_else_ge_4_36!({
                {
                    let prove_false =
                        lean_calls::lean::meta::tactic::bv_decide::reflect::sat_at_bv_logical::prove_false(
                            m.inner_mut(),
                            rr.sat_expr().clone(),
                            proof,
                        )?;
                    slean_meta::imports::mvar_id_assign(m.meta_m_mut(), goal.clone(), prove_false)?;
                    Ok(Except::ok(lean_obj::Obj::boxed(0)))
                }
            } else {
                {
                    let prove_false = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(
                        rr.prove_false().clone(),
                    )
                    .call(m.inner_mut(), vec![proof.into_obj()])
                    .map_err(Exception::from_obj)?;
                    slean_meta::imports::mvar_id_assign(
                        m.meta_m_mut(),
                        goal.clone(),
                        lean_types::lean::expr::Expr::from_obj(prove_false),
                    )?;
                    Ok(Except::ok(lean_obj::Obj::boxed(0)))
                }
            })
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

// ----- `lratBitblaster`: bitblast, CNF, the external solver, then the proof or the
// counterexample.

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

lean_obj::import! {
    /// `instDecidableEqBVBit` as the closure `AIG.toCNF` takes.
    pap fn dec_eq_bv_bit_pap() -> lean_obj::closure::Closure =
        "l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed" / 2;
    /// `Std.Sat.AIG.toGraphviz` (Std's compiled generic, `_redArg`: the `ToString` instance of
    /// the atoms, then the entrypoint).
    fn to_graphviz_generic(inst: lean_obj::Obj, entry: lean_obj::Obj) -> LString =
        "l_Std_Sat_AIG_toGraphviz___redArg"(inst, entry);
}

lean_obj::global! {
    /// `Std.Tactic.BVDecide.instToStringBVBit`.
    pub static INST_TO_STRING_BV_BIT: lean_obj::Obj = "l_Std_Tactic_BVDecide_instToStringBVBit";
}

/// `AIG.toGraphviz entry` at `BVBit`, as `lratBitblaster` calls it.
fn to_graphviz(entry: lean_obj::Obj) -> LString {
    to_graphviz_generic(INST_TO_STRING_BV_BIT.get().clone(), entry)
}

type BVLogicalExpr = lean_types::lean_std::tactic::bv_decide::bitblast::bool_expr::basic::BoolExpr<
    lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
>;
type LeanEntry = lean_types::lean_std::sat::aig::basic::Entrypoint<
    lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
>;

/// A bitblasted `BVLogicalExpr`: slean-sat's flat AIG and its output (spec 028 FR9), or Lean's
/// entrypoint.
enum Blasted {
    Flat(
        slean_sat::aig::Aig<slean_sat::bitblast::BvBit>,
        slean_sat::aig::Fanin,
    ),
    Lean(LeanEntry),
}

/// Its CNF: Lean's `CNF Nat`, or the flat AIG's as DIMACS text.
enum Cnf {
    Lean(lean_types::lean_std::sat::cnf::basic::CNF<lean_obj::Nat>),
    Dimacs(Vec<u8>),
}

/// `AIG.toCNF entry` by Std's compiled code.
fn lean_to_cnf(entry: &LeanEntry) -> lean_types::lean_std::sat::cnf::basic::CNF<lean_obj::Nat> {
    slean_version::if_else_ge_4_36!({
        {
            use lean_obj::Value;
            let hashable =
                lean_calls::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::INST_HASHABLE_BV_BIT
                    .get()
                    .clone();
            lean_calls::lean_std::sat::aig::cnf::to_cnf(
                &hashable,
                &dec_eq_bv_bit_pap().into_obj(),
                entry.clone(),
            )
        }
    } else {
        lean_calls::lean_std::sat::aig::cnf::to_cnf(lean_obj::Value::from_obj(
            entry.clone().into_obj(),
        ))
    })
}

/// The flat AIG's CNF as `Std.Sat.CNF.dimacs` writes it, charging a heartbeat per node and per
/// clause (spec 001 FR5).
fn flat_dimacs(
    aig: &slean_sat::aig::Aig<slean_sat::bitblast::BvBit>,
    out: slean_sat::aig::Fanin,
) -> Vec<u8> {
    let mut w = slean_sat::lrat::DimacsWriter::new();
    let mut clauses = 0u64;
    aig.to_cnf(out, |c| {
        clauses += 1;
        // Node indices stay far below `u64::MAX`.
        let ok = w.clause(c.iter().copied());
        debug_assert!(ok);
    });
    lean_obj::charge(aig.len() as u64 + clauses);
    w.finish()
}

/// `BVLogicalExpr.bitblast bvExpr`: the flat bitblaster's, unless it declines the expression or
/// Lean's AIG is wanted. `SLEAN_SAT_BITBLAST_LOG=<file>` also runs Std's compiled bitblaster and
/// `toCNF` and appends a JSON line comparing the two (spec 028 FR9's identity log).
fn blast(bv_expr: &BVLogicalExpr, graphviz: bool) -> Blasted {
    use lean_obj::Value;
    use lean_types::lean_std::sat::aig::basic::{AIGApi, EntrypointApi};
    if !graphviz
        && slean_sat_lean::bitblast::enabled()
        && let Some((p, root)) = slean_sat_lean::bitblast::read(bv_expr)
    {
        let (aig, out) = slean_sat::bitblast::bitblast(&p, root);
        if let Some(log) = std::env::var_os("SLEAN_SAT_BITBLAST_LOG") {
            let entry = lean_calls::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::bitblast(
                bv_expr.clone(),
            );
            let lean_cnf = lean_to_cnf(&entry);
            let lean_dimacs = crate::bv_decide::lrat::cert::dimacs_bytes(lean_cnf.as_obj());
            let ours = flat_dimacs(&aig, out);
            let line = format!(
                "{{\"nodes\":{},\"lean_nodes\":{},\"dimacs_bytes\":{},\"same_cnf\":{}}}\n",
                aig.len(),
                entry.aig().decls().len(),
                ours.len(),
                lean_dimacs.as_deref() == Some(&ours[..]),
            );
            use std::io::Write;
            if let Ok(mut f) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(log)
            {
                let _ = f.write_all(line.as_bytes());
            }
        }
        return Blasted::Flat(aig, out);
    }
    Blasted::Lean(
        lean_calls::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::substructure::bitblast(
            bv_expr.clone(),
        ),
    )
}

impl Blasted {
    /// `entry.aig.decls.size`.
    fn size(&self) -> usize {
        use lean_types::lean_std::sat::aig::basic::{AIGApi, EntrypointApi};
        match self {
            Blasted::Flat(aig, _) => aig.len(),
            Blasted::Lean(entry) => entry.aig().decls().len(),
        }
    }

    /// `AIG.toCNF entry`.
    fn cnf(&self) -> Cnf {
        match self {
            Blasted::Flat(aig, out) => Cnf::Dimacs(flat_dimacs(aig, *out)),
            Blasted::Lean(entry) => Cnf::Lean(lean_to_cnf(entry)),
        }
    }
}

/// `lratBitblaster ctx goal reflectionResult`: the reflected expression bitblasted to an AIG,
/// converted to CNF and handed to the external solver; an LRAT certificate closes the goal, a
/// satisfying assignment becomes the counterexample.
///
/// perf-sat (spec 028 FR9, agreed with tactics): the AIG and the CNF come from slean-sat's flat
/// bitblaster, node for node and clause for clause Std's, unless the expression has a number
/// beyond it or the AIG is to be drawn (`graphviz`).
pub fn lrat_bitblaster(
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
    use lean_obj::Value;
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
    use lean_types::lean::meta::tactic::bv_decide::counterexample::{
        CounterExample, CounterExampleApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResultApi;
    use lean_types::lean::meta::tactic::bv_decide::reflect::basic::SatAtBVLogicalApi;
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    use lean_types::lean_std::sat::aig::basic::EntrypointApi;
    with_trace_node(
        m,
        META_TACTIC_BV.get(),
        default_trace_result,
        |_, _| Ok(of_text("Preparing LRAT reflection term")),
        |m| {
            let bv_expr = slean_version::if_else_ge_4_36!({
                rr.sat_expr().bv_expr().clone()
            } else {
                rr.bv_expr().clone()
            });
            let config = ctx.config().view();
            let blasted = with_trace_node(
                m,
                META_TACTIC_BV.get(),
                default_trace_result,
                |_, _| Ok(of_text("Bitblasting BVLogicalExpr to AIG")),
                |_m| Ok(blast(&bv_expr, config.graphviz)),
                true,
                "",
            )?;
            let aig_size = blasted.size();
            slean_core::rt::trace::trace(m, META_TACTIC_BV.get(), || {
                of_str(&format!("AIG has {aig_size} nodes."))
            })?;
            if config.graphviz {
                let Blasted::Lean(entry) = &blasted else {
                    unreachable!("graphviz takes Lean's AIG")
                };
                let path = lean_calls::init::system::file_path::join(
                    lean_types::init::system::file_path::FilePath::mk(LString::new(".")),
                    lean_types::init::system::file_path::FilePath::mk(LString::new("aig.gv")),
                );
                let gv = to_graphviz(entry.clone().into_obj());
                let r = lean_calls::init::system::io::write_file(&path, &gv);
                lift_io_lemma(m, r)?;
            }
            let cnf = with_trace_node(
                m,
                META_TACTIC_SAT.get(),
                default_trace_result,
                |_, _| Ok(of_text("Converting AIG to CNF")),
                |_m| Ok(blasted.cnf()),
                true,
                "",
            )?;
            let res = with_trace_node(
                m,
                META_TACTIC_SAT.get(),
                default_trace_result,
                |_, _| Ok(of_text("Obtaining external proof certificate")),
                |m| {
                    // The buffer moves into the call: no copy of the DIMACS text.
                    let lean_cnf;
                    let input = match cnf {
                        Cnf::Lean(c) => {
                            lean_cnf = c;
                            crate::bv_decide::lrat::cert::CnfInput::Lean(lean_cnf.as_obj())
                        }
                        Cnf::Dimacs(bytes) => crate::bv_decide::lrat::cert::CnfInput::Dimacs(bytes),
                    };
                    crate::bv_decide::lrat::cert::run_external(
                        m.meta_m_mut().inner_mut(),
                        input,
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
                    slean_core::rt::trace::trace(m, META_TACTIC_SAT.get(), || {
                        of_str("SAT solver found a proof.")
                    })?;
                    let proof = to_reflection_proof(m.meta_m_mut(), cert, ctx, rr)?;
                    slean_version::if_else_ge_4_36!({
                        {
                            let prove_false =
                                lean_calls::lean::meta::tactic::bv_decide::reflect::sat_at_bv_logical::prove_false(
                                    m.inner_mut(),
                                    rr.sat_expr().clone(),
                                    proof,
                                )?;
                            slean_meta::imports::mvar_id_assign(
                                m.meta_m_mut(),
                                goal.clone(),
                                prove_false,
                            )?;
                            Ok(Except::ok(cert.clone().into_obj()))
                        }
                    } else {
                        {
                            let prove_false = <lean_obj::closure::Closure as Value>::from_obj(
                                rr.prove_false().clone(),
                            )
                            .call(m.inner_mut(), vec![proof.into_obj()])
                            .map_err(Exception::from_obj)?;
                            slean_meta::imports::mvar_id_assign(
                                m.meta_m_mut(),
                                goal.clone(),
                                lean_types::lean::expr::Expr::from_obj(prove_false),
                            )?;
                            Ok(Except::ok(cert.clone().into_obj()))
                        }
                    })
                }
                ExceptView::Error { a0: assignment } => {
                    slean_core::rt::trace::trace(m, META_TACTIC_SAT.get(), || {
                        of_str("SAT solver found a counter example.")
                    })?;
                    let atoms =
                        crate::bv_decide::reflect::basic::atoms_assignment_map(m.inner_mut());
                    let equations = match &blasted {
                        Blasted::Flat(aig, _) => {
                            crate::bv_decide::counterexample::reconstruct_counter_example_of_bits(
                                aig.decls
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(idx, d)| match *d {
                                        slean_sat::aig::Decl::Atom(a) => {
                                            let b = aig.atoms[a as usize];
                                            Some((
                                                idx,
                                                lean_obj::Nat::from_u64(b.var),
                                                lean_obj::Nat::from_u64(b.idx),
                                            ))
                                        }
                                        _ => None,
                                    }),
                                assignment,
                                &atoms,
                            )
                        }
                        Blasted::Lean(entry) => {
                            crate::bv_decide::counterexample::reconstruct_counter_example(
                                entry.aig(),
                                assignment,
                                &atoms,
                            )
                        }
                    };
                    let equations: Vec<_> = equations
                        .iter()
                        .filter(|p| !p.snd().fst().get())
                        .map(|p| lean_types::Prod::new(p.fst().clone(), p.snd().snd().clone()))
                        .collect();
                    Ok(Except::error(slean_version::if_else_ge_4_36!({
                        CounterExample::mk(
                            goal.clone(),
                            rr.unused_hypotheses().clone(),
                            lean_obj::LArray::from_vec(equations),
                            lean_obj::LArray::from_vec(Vec::new()),
                        )
                    } else {
                        CounterExample::mk(
                            goal.clone(),
                            rr.unused_hypotheses().clone(),
                            lean_obj::LArray::from_vec(equations),
                        )
                    })))
                }
                ExceptView::_Phantom(..) => unreachable!(),
            }
        },
        true,
        "",
    )
}

/// `MonadLift IO LemmaM`: an IO error becomes `Exception.error ref (toString e)`.
fn lift_io_lemma<T>(
    m: &mut LemmaM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use slean_core::rt::core_m::CoreOps;
    r.map_err(|e| {
        let s = lean_calls::init::system::io_error::to_string(e);
        Exception::error(m.meta_m_mut().inner_mut().ref_(), of_text(s.as_str()))
    })
}

/// `toReflectionProof` (`pub(crate)` for `compat_entries`).
pub(crate) fn to_reflection_proof_compat(
    m: &mut lean_types::monad::MetaM<'_>,
    cert: &LString,
    ctx: &TacticContext,
    rr: &ReflectionResult,
) -> Res<Expr> {
    to_reflection_proof(m, cert, ctx, rr)
}

/// `lratBitblaster` for <= v4.35 (`MetaM`, returning `Prover.Basic.Result LratCert`).
slean_version::if_lt_4_36! {
pub(crate) fn lrat_bitblaster_v35(
    m: &mut lean_types::monad::MetaM<'_>,
    ctx: &TacticContext,
    goal: &lean_types::lean::expr::MVarId,
    rr: &ReflectionResult,
    atoms: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        lean_types::Prod<
            lean_obj::Nat,
            lean_types::Prod<lean_types::lean::expr::Expr, lean_types::Boxed<bool>>,
        >,
    >,
) -> Res<
    lean_types::init::prelude::Except<
        lean_types::lean::meta::tactic::bv_decide::counterexample::CounterExample,
        lean_types::lean::meta::tactic::bv_decide::prover::basic::Result<LString>,
    >,
> {
    use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
    use lean_types::lean::meta::tactic::bv_decide::counterexample::{
        CounterExample, CounterExampleApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::prover::basic::{
        ReflectionResultApi, Result as ProverResult, ResultApi as ProverResultApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
    use lean_types::lean_std::sat::aig::basic::EntrypointApi;
    let bv_expr = rr.bv_expr().clone();
    let config = ctx.config().view();
    let blasted = blast(&bv_expr, config.graphviz);
    let cnf = blasted.cnf();
    let lean_cnf;
    let input = match cnf {
        Cnf::Lean(c) => {
            lean_cnf = c;
            crate::bv_decide::lrat::cert::CnfInput::Lean(lean_cnf.obj())
        }
        Cnf::Dimacs(bytes) => crate::bv_decide::lrat::cert::CnfInput::Dimacs(bytes),
    };
    let res = crate::bv_decide::lrat::cert::run_external(
        m.inner_mut(),
        input,
        ctx.solver(),
        ctx.lrat_path(),
        config.trim_proofs,
        config.timeout,
        config.binary_proofs,
        config.solver_mode,
    )?;
    match res.view() {
        ExceptView::Ok { a0: cert } => {
            let proof = to_reflection_proof(m, cert, ctx, rr)?;
            Ok(Except::ok(ProverResult::mk(proof, cert.clone())))
        }
        ExceptView::Error { a0: assignment } => {
            let equations = match &blasted {
                Blasted::Flat(aig, _) => {
                    crate::bv_decide::counterexample::reconstruct_counter_example_of_bits(
                        aig.decls.iter().enumerate().filter_map(|(idx, d)| match *d {
                            slean_sat::aig::Decl::Atom(a) => {
                                let b = aig.atoms[a as usize];
                                Some((
                                    idx,
                                    lean_obj::Nat::from_u64(b.var),
                                    lean_obj::Nat::from_u64(b.idx),
                                ))
                            }
                            _ => None,
                        }),
                        assignment,
                        atoms,
                    )
                }
                Blasted::Lean(entry) => {
                    crate::bv_decide::counterexample::reconstruct_counter_example(
                        entry.aig(),
                        assignment,
                        atoms,
                    )
                }
            };
            let equations: Vec<_> = equations
                .iter()
                .filter(|p| !p.snd().fst().get())
                .map(|p| lean_types::Prod::new(p.fst().clone(), p.snd().snd().clone()))
                .collect();
            Ok(Except::error(CounterExample::mk(
                goal.clone(),
                rr.unused_hypotheses().clone(),
                lean_obj::LArray::from_vec(equations),
            )))
        }
        ExceptView::_Phantom(..) => unreachable!(),
    }
}
}

/// `lratBitblaster ctx goal reflectionResult`.
pub fn entry_lrat_bitblaster(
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
    lrat_bitblaster(m, &ctx, &goal, &rr)
}
