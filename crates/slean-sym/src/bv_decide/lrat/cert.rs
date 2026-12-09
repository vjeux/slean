//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/LRAT/Cert.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): loading the SAT solver's LRAT certificate (parsed, optionally
//! trimmed) and printing it back.
//!
//! The `ToExpr LRAT.IntAction` instance and `runExternal` (a `withTempFile` continuation) stay
//! Lean's. Safe code over lean-types handles, calling compiled Lean through lean-calls; its C
//! entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::bv_decide::lrat::trim::{IntAction, trim};
use lean_calls::lean_std::tactic::bv_decide::lrat::parser as lrat_parser;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::ExceptView;
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::message::{MessageData, of_str, of_text};
use slean_core::rt::trace::{TraceM, default_trace_result, trace, with_trace_node};

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_SAT = "Meta.Tactic.sat",
}

/// `MonadLift IO CoreM` (`liftIOCore`): an IO error becomes
/// `Exception.error ref (MessageData.ofFormat (Format.text (toString e)))`.
fn lift_io<T>(m: &mut CoreM<'_>, r: Result<T, IoError>) -> Res<T> {
    r.map_err(|e| {
        let s = lean_calls::init::system::io_error::to_string(e);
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
    let input = lean_calls::init::system::io::read_bin_file(lrat_path);
    let proof_input = lift_io(m, input)?;
    let proof = with_trace_node(
        m,
        META_TACTIC_SAT.get(),
        default_trace_result,
        |_, _| Ok(of_text("Parsing LRAT file")),
        |m| match lrat_parser::parse_lrat_proof(proof_input).view() {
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
pub fn of_file(m: &mut CoreM<'_>, lrat_path: &FilePath, trim_proofs: bool) -> Res<LString> {
    let proof = load(m, lrat_path, trim_proofs)?;
    Ok(lrat_parser::lrat_proof_to_string(&proof))
}

// ----- C entries (the compiled signatures' argument forms)

/// `LratCert.load lratPath trimProofs`.
pub fn entry_load(
    m: &mut CoreM<'_>,
    lrat_path: &FilePath,
    trim_proofs: bool,
) -> Res<LArray<IntAction>> {
    load(m, lrat_path, trim_proofs)
}

/// `LratCert.ofFile lratPath trimProofs`.
pub fn entry_of_file(m: &mut CoreM<'_>, lrat_path: &FilePath, trim_proofs: bool) -> Res<LString> {
    of_file(m, lrat_path, trim_proofs)
}
