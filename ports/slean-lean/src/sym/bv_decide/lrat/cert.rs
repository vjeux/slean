//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/BVDecide/LRAT/Cert.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): loading the SAT solver's LRAT certificate (parsed, optionally
//! trimmed) and printing it back.
//!
//! `runExternal` writes the problem to a temporary DIMACS file for the solver.
//! Safe code over lean-types handles; its C
//! entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{MessageData, of_str, of_text};
use crate::core::rt::trace::{TraceM, default_trace_result, trace, with_trace_node};
use crate::sym::bv_decide::lrat::trim::{IntAction, trim};
use lean_obj::{LArray, LString};
use lean_types::init::prelude::ExceptView;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

names! {
    META_TACTIC_SAT = "Meta.Tactic.sat";
}

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes
/// `Exception.error ref (MessageData.ofFormat (Format.text (toString e)))`.
fn lift_io<T>(m: &mut CoreM<'_>, r: Result<T, IoError>) -> Res<T> {
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        Exception::error(m.ref_(), of_text(s.as_str()))
    })
}

/// `throwError msg` in `CoreM`.
fn throw_error<T>(m: &mut CoreM<'_>, msg: MessageData) -> Res<T> {
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// The `LRAT proof has {n} steps {when}` trace.
fn trace_steps(m: &mut CoreM<'_>, n: usize, when: &str) -> Res<()> {
    trace(m, META_TACTIC_SAT.get(), || {
        of_text(&format!("LRAT proof has {n} steps {when}"))
    })
}

/// `LratCert.load lratPath trimProofs`: the certificate's steps, parsed from the file and,
/// with `trimProofs`, trimmed.
pub fn load(m: &mut CoreM<'_>, lrat_path: &FilePath, trim_proofs: bool) -> Res<LArray<IntAction>> {
    let input = slean_init::system::init::system::io::read_bin_file(lrat_path);
    let proof_input = lift_io(m, input)?;
    load_input(m, proof_input, trim_proofs)
}

/// `LratCert.load`'s body after reading the file.
fn load_input(
    m: &mut CoreM<'_>,
    proof_input: lean_types::ByteArray,
    trim_proofs: bool,
) -> Res<LArray<IntAction>> {
    let proof = with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Parsing LRAT file")),
        |m| match slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::parse_lrat_proof(
            proof_input,
        )
        .view()
        {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => {
                let err = a0.clone();
                throw_error(
                    m,
                    MessageData::compose(
                        of_str("SAT solver produced invalid LRAT: "),
                        of_str(err.as_str()),
                    ),
                )
            }
            ExceptView::_Phantom(..) => unreachable!(),
        },
        true,
        "",
    )?;
    trace_steps(m, proof.len(), "before trimming")?;
    let proof = if trim_proofs {
        with_trace_node(
            m,
            META_TACTIC_SAT.get(),
            default_trace_result,
            |_, _| Ok(of_text("Trimming LRAT proof")),
            |m| match trim(&proof) {
                Ok(v) => Ok(LArray::from_vec(v)),
                Err(e) => {
                    let err =
                        lean_types::init::system::io_error::Error::user_error(LString::new(&e));
                    lift_io(m, Err(err))
                }
            },
            true,
            "",
        )?
    } else {
        proof
    };
    trace_steps(m, proof.len(), "after trimming")?;
    Ok(proof)
}

/// `LratCert.ofFile lratPath trimProofs`: the loaded certificate, printed.
///
/// perf-sat (spec 028 FR4; an edit in kernel-perf's port, agreed with kernel-perf): slean-sat
/// parses, trims and prints solvers' proofs over flat buffers (`cert_of_lrat`, the same text as
/// Lean's `trim` and `lratProofToString`), computed before any trace so that `load`'s trace
/// nodes and messages then follow in their order around the work already done. Anything it does
/// not take (a proof Lean's `trim` would panic or fail on, numbers beyond 32 bits, a parse error)
/// goes through `load` and Lean's printer, which also give Lean's errors.
pub fn of_file(m: &mut CoreM<'_>, lrat_path: &FilePath, trim_proofs: bool) -> Res<LString> {
    let input = slean_init::system::init::system::io::read_bin_file(lrat_path);
    let proof_input = lift_io(m, input)?;
    let bytes =
        <lean_obj::LByteArray as lean_obj::Value>::cast_ref(lean_obj::Value::as_obj(&proof_input));
    if let Some(cert) = slean_sat::lrat::cert_of_lrat(bytes.as_slice(), trim_proofs) {
        // Heartbeats for the Rust loops (spec 001 FR5): one per action.
        lean_obj::charge(cert.before as u64);
        let done = |_: &mut CoreM<'_>| -> Res<()> { Ok(()) };
        with_trace_node(
            m,
            META_TACTIC_SAT.get(),
            default_trace_result,
            |_, _| Ok(of_text("Parsing LRAT file")),
            done,
            true,
            "",
        )?;
        trace_steps(m, cert.before, "before trimming")?;
        if trim_proofs {
            with_trace_node(
                m,
                META_TACTIC_SAT.get(),
                default_trace_result,
                |_, _| Ok(of_text("Trimming LRAT proof")),
                done,
                true,
                "",
            )?;
        }
        trace_steps(m, cert.after, "after trimming")?;
        return Ok(LString::new(&cert.text));
    }
    let proof = load_input(m, proof_input, trim_proofs)?;
    Ok(slean_init::sat::lean_std::tactic::bv_decide::lrat::parser::lrat_proof_to_string(&proof))
}

// ----- C entries (the compiled signatures' argument forms)

/// `LratCert.load lratPath trimProofs`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LratCert.load", boxed)]
pub fn entry_load(
    m: &mut CoreM<'_>,
    lrat_path: &FilePath,
    trim_proofs: bool,
) -> Res<LArray<IntAction>> {
    load(m, lrat_path, trim_proofs)
}

/// `LratCert.ofFile lratPath trimProofs`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.LratCert.ofFile", boxed)]
pub fn entry_of_file(m: &mut CoreM<'_>, lrat_path: &FilePath, trim_proofs: bool) -> Res<LString> {
    of_file(m, lrat_path, trim_proofs)
}

// ----- `instance : ToExpr LRAT.IntAction` (private): the action as the expression of its
// constructor applied to its fields, each field by its `ToExpr` instance (`Nat`: `mkNatLit`;
// `Int`: `instToExprInt`; `Bool`; `Array α`: `List.toArray` of the list; `α × β`: `Prod.mk`).

mod to_expr {
    use crate::sym::bv_decide::lrat::trim::IntAction;
    use lean_obj::{Int, LArray, Nat};
    use lean_types::lean::expr::Expr;
    use lean_types::lean::level::{Level, LevelApi};
    use lean_types::lean_std::tactic::bv_decide::lrat::actions::ActionView;
    use lean_types::prelude::*;
    use slean_base::names::NameLit;

    /// `mkConst n us` with every level `0`.
    fn c(n: NameLit, levels: usize) -> Expr {
        let us = (0..levels).fold(lean_types::List::nil(), |l, _| {
            lean_types::List::cons(Level::zero(), l)
        });
        crate::data::vocab::expr::mk_const(crate::data::names::of(n), us)
    }

    fn nat_ty() -> Expr {
        c(name!("Nat"), 0)
    }

    /// `toTypeExpr (Array α)`: `Array.{0} α`.
    fn array_ty(a: Expr) -> Expr {
        crate::data::vocab::expr::mk_app(c(name!("Array"), 1), a)
    }

    /// `instToExprInt.toExpr i`.
    fn int_to_expr(i: &Int) -> Expr {
        let mk_nat = |n: Nat| {
            let r = crate::data::vocab::expr::mk_raw_nat_lit(n);
            crate::data::vocab::expr::mk_app3(
                c(name!("OfNat.ofNat"), 1),
                c(name!("Int"), 0),
                r.clone(),
                crate::data::vocab::expr::mk_app(c(name!("instOfNat"), 0), r),
            )
        };
        if *i >= Int::from_i64(0) {
            mk_nat(i.to_nat())
        } else {
            crate::data::vocab::expr::mk_app3(
                c(name!("Neg.neg"), 1),
                c(name!("Int"), 0),
                c(name!("Int.instNegInt"), 0),
                mk_nat(i.nat_abs()),
            )
        }
    }

    /// `instToExprBool.toExpr b`.
    fn bool_to_expr(b: bool) -> Expr {
        c(
            if b {
                name!("Bool.true")
            } else {
                name!("Bool.false")
            },
            0,
        )
    }

    /// `instToExprArray.toExpr as` for elements of type `ty`: `List.toArray.{0} ty` of the list
    /// built with `List.cons.{0} ty`, ending in `List.nil.{0} ty`.
    fn array_to_expr(ty: &Expr, elems: Vec<Expr>) -> Expr {
        let nil = crate::data::vocab::expr::mk_app(c(name!("List.nil"), 1), ty.clone());
        let cons = crate::data::vocab::expr::mk_app(c(name!("List.cons"), 1), ty.clone());
        let list = elems.into_iter().rev().fold(nil, |acc, e| {
            crate::data::vocab::expr::mk_app_b(cons.clone(), e, acc)
        });
        crate::data::vocab::expr::mk_app_b(c(name!("List.toArray"), 1), ty.clone(), list)
    }

    fn nats(xs: &LArray<Nat>) -> Expr {
        array_to_expr(
            &nat_ty(),
            xs.iter()
                .map(|n| crate::data::vocab::expr::mk_nat_lit(n.clone()))
                .collect(),
        )
    }

    /// `toExpr action`.
    pub fn to_expr(action: &IntAction) -> Expr {
        let beta = array_ty(c(name!("Int"), 0));
        let alpha = nat_ty();
        let ints = |xs: &LArray<Int>| {
            array_to_expr(&c(name!("Int"), 0), xs.iter().map(int_to_expr).collect())
        };
        match action.view() {
            ActionView::AddEmpty { id, rup_hints } => crate::data::vocab::expr::mk_app4(
                c(name!("Std.Tactic.BVDecide.LRAT.Action.addEmpty"), 2),
                beta,
                alpha,
                crate::data::vocab::expr::mk_nat_lit(id.clone()),
                nats(rup_hints),
            ),
            ActionView::AddRup {
                id,
                c: cl,
                rup_hints,
            } => crate::data::vocab::expr::mk_app5(
                c(name!("Std.Tactic.BVDecide.LRAT.Action.addRup"), 2),
                beta,
                alpha,
                crate::data::vocab::expr::mk_nat_lit(id.clone()),
                ints(cl),
                nats(rup_hints),
            ),
            ActionView::AddRat {
                id,
                c: cl,
                pivot,
                rup_hints,
                rat_hints,
            } => {
                // `Literal Nat = Nat × Bool`, generic in the inductive.
                let pivot =
                    <lean_types::Prod<Nat, lean_types::Boxed<bool>> as lean_obj::Value>::from_obj(
                        pivot.clone(),
                    );
                // `toExpr pivot` at `Nat × Bool`.
                let pivot_e = crate::data::vocab::expr::mk_app4(
                    c(name!("Prod.mk"), 2),
                    nat_ty(),
                    c(name!("Bool"), 0),
                    crate::data::vocab::expr::mk_nat_lit(pivot.fst().clone()),
                    bool_to_expr(pivot.snd().get()),
                );
                // `toExpr ratHints` at `Array (Nat × Array Nat)`.
                let pair_ty = crate::data::vocab::expr::mk_app2(
                    c(name!("Prod"), 2),
                    nat_ty(),
                    array_ty(nat_ty()),
                );
                let rats = rat_hints
                    .iter()
                    .map(|p| {
                        crate::data::vocab::expr::mk_app4(
                            c(name!("Prod.mk"), 2),
                            nat_ty(),
                            array_ty(nat_ty()),
                            crate::data::vocab::expr::mk_nat_lit(p.fst().clone()),
                            nats(p.snd()),
                        )
                    })
                    .collect();
                crate::data::vocab::expr::mk_app7(
                    c(name!("Std.Tactic.BVDecide.LRAT.Action.addRat"), 2),
                    beta,
                    alpha,
                    crate::data::vocab::expr::mk_nat_lit(id.clone()),
                    ints(cl),
                    pivot_e,
                    nats(rup_hints),
                    array_to_expr(&pair_ty, rats),
                )
            }
            ActionView::Del { ids } => crate::data::vocab::expr::mk_app3(
                c(name!("Std.Tactic.BVDecide.LRAT.Action.del"), 2),
                beta,
                alpha,
                nats(ids),
            ),
            ActionView::_Phantom(..) => unreachable!(),
        }
    }

    /// `toTypeExpr`: `LRAT.IntAction`.
    pub fn to_type_expr() -> Expr {
        c(name!("Std.Tactic.BVDecide.LRAT.IntAction"), 0)
    }
}

/// `instToExprIntAction._lam_0 instNat instInt instProd action`: `toExpr action` (the instances
/// the compiled lambda captures are those the Rust builds inline).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.LRAT.Cert.0.Lean.Meta.Tactic.BVDecide.instToExprIntAction._lam_0"
)]
pub fn entry_inst_to_expr_int_action_lam_0(
    _inst_nat: lean_obj::Obj,
    _inst_int: lean_obj::Obj,
    _inst_prod: lean_obj::Obj,
    action: lean_obj::Obj,
) -> lean_obj::Obj {
    to_expr::to_expr(&IntAction::from_obj(action)).into_obj()
}

lean_obj::import! {
    pap fn inst_to_expr_lam_pap(inst_nat: lean_obj::Obj, inst_int: lean_obj::Obj, inst_prod: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_BVDecide_LRAT_Cert_0__Lean_Meta_Tactic_BVDecide_instToExprIntAction___lam__0" / 4;
}

/// `instToExprIntAction`: `⟨toExpr, toTypeExpr⟩`, its `toExpr` a closure of the exported lambda.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.LRAT.Cert.0.Lean.Meta.Tactic.BVDecide.instToExprIntAction",
    module = "Lean.Meta.Tactic.BVDecide.LRAT.Cert"
)]
pub fn inst_to_expr_int_action() -> lean_obj::Obj {
    let unit = || lean_obj::Obj::boxed(0);
    let f = inst_to_expr_lam_pap(unit(), unit(), unit());
    lean_obj::Obj::new_ctor(
        0,
        [
            lean_obj::Value::into_obj(f),
            lean_obj::Value::into_obj(to_expr::to_type_expr()),
        ],
        0,
    )
    .finish()
}

// ----- `runExternal`: the SAT solver on the problem written to a temporary DIMACS file.

/// `cnf.dimacs`'s bytes (Std/Sat/CNF/Dimacs.lean, Copyright (c) 2024 Lean FRO, LLC, Apache 2.0),
/// written by slean-sat (perf-sat, spec 028 FR7), atoms of any size (spec 002 FR29: no compiled
/// `dimacs`). A clause's polarities and atoms have the same size (`CNF.Clause.size_polarities`).
pub(crate) fn dimacs_bytes(cnf: &lean_obj::Obj) -> Vec<u8> {
    use lean_obj::Value;
    use lean_types::lean_std::sat::cnf::basic::{CNF, CNFApi};
    use slean_sat::lrat::Atom;
    let cnf = <CNF<lean_obj::Nat> as Value>::cast_ref(cnf);
    let mut w = slean_sat::lrat::DimacsWriter::new();
    for c in cnf.clauses().iter() {
        let view = c.view();
        let pols = <lean_obj::LByteArray as Value>::cast_ref(view.polarities.as_obj()).as_slice();
        w.clause_atoms(view.atoms.iter().zip(pols).map(|(a, &p)| {
            let atom = match a.to_u64() {
                Some(v) => Atom::Small(v),
                None => Atom::Big(a.limbs().expect("a big number")),
            };
            (atom, p == 1)
        }));
    }
    w.finish()
}

type Assignment = LArray<lean_types::Prod<lean_types::Boxed<bool>, lean_obj::Nat>>;

/// The problem `runExternal` hands the solver: Lean's `CNF Nat`, or its DIMACS text already written
/// (perf-sat, spec 028 FR9: the flat bitblaster's CNF, which never becomes a Lean object).
pub enum CnfInput<'a> {
    Lean(&'a lean_obj::Obj),
    Dimacs(Vec<u8>),
}

/// `runExternal`'s body (`IO.FS.withTempFile`'s continuation).
///
/// perf-sat (spec 028 FR7; an edit in kernel-perf's port, agreed with kernel-perf): the DIMACS
/// text is slean-sat's `DimacsWriter` (the compiled `cnf.dimacs` for what it refuses), and when the
/// bundled solver runs in process (spec 028 FR5) the text stays in memory: the temporary file is
/// written only if the solver's binary has to run after all.
#[allow(clippy::too_many_arguments)]
fn run_external_with(
    m: &mut CoreM<'_>,
    cnf: CnfInput<'_>,
    handle: &lean_obj::Obj,
    cnf_path: &FilePath,
    solver: &FilePath,
    lrat_path: &FilePath,
    trim_proofs: bool,
    timeout: &lean_obj::Nat,
    binary_proofs: bool,
    solver_mode: lean_types::lean_std::tactic::bv_decide::syntax::SolverMode,
) -> Res<lean_types::init::prelude::Except<Assignment, LString>> {
    use lean_types::init::prelude::{Except, ExceptApi};
    use lean_types::lean::meta::tactic::bv_decide::external::SolverResultView;
    let in_process = crate::sym::bv_decide::external_in_process::enabled()
        && crate::sym::bv_decide::external_in_process::is_bundled(solver.to_string().as_str());
    let dimacs = with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Serializing SAT problem to DIMACS file")),
        |m| {
            let cnf = match cnf {
                CnfInput::Lean(cnf) => cnf,
                CnfInput::Dimacs(bytes) => {
                    if in_process {
                        return Ok(Some(bytes));
                    }
                    let s = LString::new(std::str::from_utf8(&bytes).expect("ASCII"));
                    lift_io(
                        m,
                        lean_types::externs::init::system::io::put_str(handle, &s),
                    )?;
                    lift_io(m, lean_types::externs::init::system::io::flush(handle))?;
                    return Ok(None);
                }
            };
            let bytes = dimacs_bytes(cnf);
            if in_process {
                return Ok(Some(bytes));
            }
            // ASCII: the writer's digits, signs, spaces and newlines.
            let s = LString::new(std::str::from_utf8(&bytes).expect("ASCII"));
            lift_io(
                m,
                lean_types::externs::init::system::io::put_str(handle, &s),
            )?;
            lift_io(m, lean_types::externs::init::system::io::flush(handle))?;
            Ok(None)
        },
        true,
        "",
    )?;
    let res = with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Running SAT solver")),
        |m| {
            crate::sym::bv_decide::external::sat_query_dimacs(
                m,
                solver,
                cnf_path,
                lrat_path,
                timeout,
                binary_proofs,
                solver_mode,
                dimacs.as_deref(),
            )
        },
        true,
        "",
    )?;
    if let SolverResultView::Sat { assignment } = res.view() {
        return Ok(Except::error(assignment.clone()));
    }
    let lrat_proof = with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Obtaining LRAT certificate")),
        |m| of_file(m, lrat_path, trim_proofs),
        true,
        "",
    )?;
    Ok(Except::ok(lrat_proof))
}

/// `runExternal cnf solver lratPath trimProofs timeout binaryProofs solverMode`: the problem
/// written to a temporary DIMACS file (removed afterwards), the solver run on it, its LRAT
/// certificate loaded when unsatisfiable, the assignment when satisfiable.
#[allow(clippy::too_many_arguments)]
pub fn run_external(
    m: &mut CoreM<'_>,
    cnf: CnfInput<'_>,
    solver: &FilePath,
    lrat_path: &FilePath,
    trim_proofs: bool,
    timeout: &lean_obj::Nat,
    binary_proofs: bool,
    solver_mode: lean_types::lean_std::tactic::bv_decide::syntax::SolverMode,
) -> Res<lean_types::init::prelude::Except<Assignment, LString>> {
    // `IO.FS.withTempFile`: the file removed whatever the continuation does.
    let file = lift_io(m, lean_types::externs::init::system::io::create_temp_file())?;
    let (handle, cnf_path) = (file.fst().clone(), file.snd().clone());
    let r = run_external_with(
        m,
        cnf,
        &handle,
        &cnf_path,
        solver,
        lrat_path,
        trim_proofs,
        timeout,
        binary_proofs,
        solver_mode,
    );
    lift_io(
        m,
        lean_types::externs::init::system::io::remove_file(&cnf_path),
    )?;
    r
}

/// `runExternal cnf solver lratPath trimProofs timeout binaryProofs solverMode`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.runExternal", boxed, repr(x6 = u8))]
pub fn entry_run_external(
    m: &mut CoreM<'_>,
    cnf: lean_types::lean_std::sat::cnf::basic::CNF<lean_obj::Nat>,
    solver: FilePath,
    lrat_path: FilePath,
    trim_proofs: bool,
    timeout: lean_obj::Nat,
    binary_proofs: bool,
    solver_mode: lean_types::lean_std::tactic::bv_decide::syntax::SolverMode,
) -> Res<lean_types::init::prelude::Except<Assignment, LString>> {
    use lean_obj::Value;
    run_external(
        m,
        CnfInput::Lean(cnf.as_obj()),
        &solver,
        &lrat_path,
        trim_proofs,
        &timeout,
        binary_proofs,
        solver_mode,
    )
}
