//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/External.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): running the external SAT solver on a DIMACS problem and reading its
//! verdict, and the solver options.
//!
//! The model parser (`ModelParser`, Parsec over bytes) and `runInterruptible` (a child process
//! polled with tasks) stay Lean's; `satQuery` calls them. Safe code over lean-types handles,
//! calling compiled Lean through lean-calls; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use lean_calls::lean::meta::tactic::bv_decide::external as compiled;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::lean::cadical::basic::Solver;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::external::{
    SatOptions, SatOptionsApi, SolverResult, SolverResultApi, TimedOutView,
};
use lean_types::lean_std::tactic::bv_decide::syntax::SolverMode;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type Res<T> = Result<T, Exception>;

/// `throwError msg` in `CoreM`: the message with its context, at the current reference.
fn throw_error<T>(m: &mut CoreM<'_>, msg: &str) -> Res<T> {
    use slean_core::rt::core_m::CoreOps;
    use slean_core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(slean_core::m!(msg.to_string()))?;
    Err(Exception::error(r, msg))
}

/// `throwSatTimeout`.
pub fn throw_sat_timeout<T>(m: &mut CoreM<'_>) -> Res<T> {
    let mut err = String::from("The SAT solver timed out while solving the problem.\n");
    err.push_str("Consider increasing the timeout with the `timeout` config option.\n");
    err.push_str(
        "If solving your problem relies inherently on using associativity or commutativity, consider enabling the `acNf` config option.",
    );
    throw_error(m, &err)
}

/// An `Int32` option value.
fn int32(v: i32) -> Boxed<u32> {
    Boxed::new(v as u32)
}

/// `SatOptions.ofMode mode`.
pub fn sat_options_of_mode(mode: SolverMode) -> SatOptions {
    let configuration = match mode {
        SolverMode::Proof => "unsat",
        SolverMode::Counterexample => "sat",
        SolverMode::Default => "default",
    };
    SatOptions::mk(
        LString::new(configuration),
        LArray::from_vec(Vec::new()),
        LArray::from_vec(vec![Prod::new(LString::new("shrink"), int32(0))]),
    )
}

/// `SatOptions.addLrat opts binary`.
pub fn sat_options_add_lrat(opts: SatOptions, binary: bool) -> SatOptions {
    let mut long: Vec<LString> = opts.long_options().iter().cloned().collect();
    long.push(LString::new("lrat"));
    long.push(LString::new("quiet"));
    let options = opts
        .options()
        .clone()
        .push(Prod::new(LString::new("binary"), int32(binary as i32)));
    opts.with_long_options(LArray::from_vec(long))
        .with_options(options)
}

/// `SatOptions.addIncremental opts`.
pub fn sat_options_add_incremental(opts: SatOptions) -> SatOptions {
    let options = opts
        .options()
        .clone()
        .push(Prod::new(LString::new("ilb"), int32(2)));
    opts.with_options(options)
}

/// `SatOptions.toArgs.flag opt` (private).
pub fn flag(opt: &str) -> String {
    format!("--{opt}")
}

/// `SatOptions.toArgs.flagValue opt val` (private).
pub fn flag_value(opt: &str, val: u32) -> String {
    format!("--{opt}={}", val as i32)
}

/// `SatOptions.toArgs opts`: the solver's command-line flags.
pub fn sat_options_to_args(opts: &SatOptions) -> Vec<String> {
    let mut args = vec![flag(opts.configuration().as_str())];
    for o in opts.long_options().iter() {
        args.push(flag(o.as_str()));
    }
    for p in opts.options().iter() {
        args.push(flag_value(p.fst().as_str(), p.snd().get()));
    }
    args
}

/// `SatOptions.configureSolver opts solver`: the configuration, long options and options
/// set on the library solver (their results discarded).
pub fn sat_options_configure_solver(opts: &SatOptions, solver: &Solver) {
    let _ = crate::cadical::basic::solver_configure(solver, opts.configuration());
    for o in opts.long_options().iter() {
        let _ = crate::cadical::basic::solver_set_long_option(solver, o);
    }
    for p in opts.options().iter() {
        let _ = crate::cadical::basic::solver_set_option(solver, p.fst(), p.snd().get());
    }
}

/// `ModelParser.parse.run bytes` (`Std.Internal.Parsec.ByteArray.Parser.run`): the assignment,
/// or the error at its offset.
fn run_model_parser(bytes: &[u8]) -> Result<LArray<Prod<Boxed<bool>, Nat>>, String> {
    use lean_types::init::data::byte_array::basic::{Iterator, IteratorApi};
    use lean_types::lean_std::internal::parsec::basic::{ErrorView, ParseResultView};
    let arr = lean_types::ByteArray::from_obj(lean_obj::LByteArray::from_slice(bytes).into_obj());
    let r = compiled::parse(Iterator::mk(arr, Nat::small(0)));
    match r.view() {
        ParseResultView::Success { res, .. } => Ok(res.clone()),
        ParseResultView::Error { pos, err } => {
            let e = match err.view() {
                ErrorView::Eof => "unexpected end of input".to_string(),
                ErrorView::Other { s } => s.as_str().to_string(),
                ErrorView::_Phantom(..) => unreachable!(),
            };
            Err(format!("offset {}: {e}", pos.idx()))
        }
        ParseResultView::_Phantom(..) => unreachable!(),
    }
}

/// `satQuery solverPath problemPath proofOutput timeout binaryProofs mode`: the external
/// solver's verdict on the DIMACS problem, its LRAT proof written to `proofOutput`.
#[allow(clippy::too_many_arguments)]
pub fn sat_query(
    m: &mut CoreM<'_>,
    solver_path: &lean_types::init::system::file_path::FilePath,
    problem_path: &lean_types::init::system::file_path::FilePath,
    proof_output: &lean_types::init::system::file_path::FilePath,
    timeout: &Nat,
    binary_proofs: bool,
    mode: SolverMode,
) -> Res<SolverResult> {
    use lean_types::init::system::io::{
        SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
    };
    let options = sat_options_add_lrat(sat_options_of_mode(mode), binary_proofs);
    let cmd = solver_path.to_string().clone();
    let mut args = vec![
        problem_path.to_string().clone(),
        proof_output.to_string().clone(),
    ];
    args.extend(
        sat_options_to_args(&options)
            .iter()
            .map(|s| LString::new(s)),
    );
    let spawn = SpawnArgs::mk(
        StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Null),
        cmd,
        LArray::from_vec(args),
        lean_types::Option::none(),
        LArray::from_vec(Vec::new()),
        true,
        false,
    );
    let out = compiled::run_interruptible(m, timeout, spawn)?;
    match out.view() {
        TimedOutView::Timeout => throw_sat_timeout(m),
        TimedOutView::Success { x } => {
            let stdout = x.stdout().as_str().to_string();
            let stderr = x.stderr().as_str().to_string();
            if x.exit_code() == 255 {
                return throw_error(m, &format!("Failed to execute external prover:\n{stderr}"));
            }
            if stdout.starts_with("s UNSATISFIABLE") {
                Ok(SolverResult::unsat())
            } else if stdout.starts_with("s SATISFIABLE") {
                match run_model_parser(stdout.as_bytes()) {
                    Ok(assignment) => Ok(SolverResult::sat(assignment)),
                    Err(err) => throw_error(m, &format!("Error {err} while parsing:\n{stdout}")),
                }
            } else {
                throw_error(
                    m,
                    &format!(
                        "The external prover produced unexpected output, stdout:\n{stdout}\nstderr:\n{stderr}"
                    ),
                )
            }
        }
        TimedOutView::_Phantom(..) => unreachable!(),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `throwSatTimeout`.
pub fn entry_throw_sat_timeout(m: &mut CoreM<'_>) -> Res<lean_obj::Obj> {
    throw_sat_timeout(m)
}

/// `SatOptions.ofMode mode`.
pub fn entry_of_mode(mode: SolverMode) -> SatOptions {
    sat_options_of_mode(mode)
}

/// `SatOptions.addLrat opts binary`.
pub fn entry_add_lrat(opts: SatOptions, binary: bool) -> SatOptions {
    sat_options_add_lrat(opts, binary)
}

/// `SatOptions.addIncremental opts`.
pub fn entry_add_incremental(opts: SatOptions) -> SatOptions {
    sat_options_add_incremental(opts)
}

/// `SatOptions.toArgs.flag opt`.
pub fn entry_flag(opt: &LString) -> LString {
    LString::new(&flag(opt.as_str()))
}

/// `SatOptions.toArgs.flagValue opt val`.
pub fn entry_flag_value(opt: &LString, val: u32) -> LString {
    LString::new(&flag_value(opt.as_str(), val))
}

/// `SatOptions.toArgs opts`.
pub fn entry_to_args(opts: &SatOptions) -> LArray<LString> {
    LArray::from_vec(
        sat_options_to_args(opts)
            .iter()
            .map(|s| LString::new(s))
            .collect(),
    )
}

/// `SatOptions.configureSolver opts solver`.
pub fn entry_configure_solver(opts: &SatOptions, solver: &Solver) -> lean_obj::Obj {
    sat_options_configure_solver(opts, solver);
    lean_obj::Obj::boxed(0)
}

/// `satQuery solverPath problemPath proofOutput timeout binaryProofs mode`.
#[allow(clippy::too_many_arguments)]
pub fn entry_sat_query(
    m: &mut CoreM<'_>,
    solver_path: lean_types::init::system::file_path::FilePath,
    problem_path: lean_types::init::system::file_path::FilePath,
    proof_output: lean_types::init::system::file_path::FilePath,
    timeout: &Nat,
    binary_proofs: bool,
    mode: SolverMode,
) -> Res<SolverResult> {
    sat_query(
        m,
        &solver_path,
        &problem_path,
        &proof_output,
        timeout,
        binary_proofs,
        mode,
    )
}
