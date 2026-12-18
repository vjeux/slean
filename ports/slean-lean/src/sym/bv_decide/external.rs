//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/External.lean` (Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): running the external SAT solver on a DIMACS problem and reading its
//! verdict, and the solver options.
//!
//! The model parser (`ModelParser`) is Rust Parsec over the witness bytes, and
//! `runInterruptible` polls the solver's process (its output read by two tasks). Safe code over
//! lean-types handles; its C entries are generated
//! (by its `#[lean_export]` attributes).

use lean_obj::{LArray, LString, Nat};

use lean_types::lean::cadical::basic::Solver;
use lean_types::lean::meta::tactic::bv_decide::external::{SatOptions, SatOptionsApi};

use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::external::{
    SolverResult, SolverResultApi, TimedOutView,
};
use lean_types::lean_std::tactic::bv_decide::syntax::SolverMode;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};

type Res<T> = Result<T, Exception>;

/// `throwError msg` in `CoreM`: the message with its context, at the current reference.
pub(crate) fn throw_error<T>(m: &mut CoreM<'_>, msg: &str) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(crate::m!(msg.to_string()))?;
    Err(Exception::error(r, msg))
}

/// `throwError msg`.
fn throw_error_msg<T>(m: &mut CoreM<'_>, msg: crate::core::rt::message::MessageData) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::trace::TraceM;
    let r = m.ref_();
    let msg = m.add_message_context(msg)?;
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

/// `SatOptions.addIncremental opts`: `ilb` (taken from bitwuzla), and `lucky` off (quadratic on
/// incremental solves, as each check call visits all variables).
pub fn sat_options_add_incremental(opts: SatOptions) -> SatOptions {
    let options = opts
        .options()
        .clone()
        .push(Prod::new(LString::new("ilb"), int32(2)))
        .push(Prod::new(LString::new("lucky"), int32(0)));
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
    let _ = crate::sym::cadical::basic::solver_configure(solver, opts.configuration());
    for o in opts.long_options().iter() {
        let _ = crate::sym::cadical::basic::solver_set_long_option(solver, o);
    }
    for p in opts.options().iter() {
        let _ = crate::sym::cadical::basic::solver_set_option(solver, p.fst(), p.snd().get());
    }
}

/// Version-neutral solver CLI flags for `(mode, binary_proofs)`.
fn solver_cli_args(mode: SolverMode, binary_proofs: bool) -> Vec<String> {
    sat_options_to_args(&sat_options_add_lrat(
        sat_options_of_mode(mode),
        binary_proofs,
    ))
}

/// `ModelParser.parse.run bytes` (`Std.Internal.Parsec.ByteArray.Parser.run`): the assignment,
/// or the error at its offset.
fn run_model_parser(bytes: &[u8]) -> Result<LArray<Prod<Boxed<bool>, Nat>>, String> {
    match model_parser::parse(bytes, 0) {
        Ok((_, a)) => Ok(model_parser::assignment(a)),
        Err((pos, e)) => Err(format!("offset {pos}: {e}")),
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
    sat_query_dimacs(
        m,
        solver_path,
        problem_path,
        proof_output,
        timeout,
        binary_proofs,
        mode,
        None,
    )
}

/// `satQuery`, with the DIMACS problem in memory (`dimacs`) when `runExternal` kept it there for
/// in-process solving instead of writing `problemPath` (perf-sat, spec 028 FR7): the file is
/// written before the binary runs.
#[allow(clippy::too_many_arguments)]
pub fn sat_query_dimacs(
    m: &mut CoreM<'_>,
    solver_path: &lean_types::init::system::file_path::FilePath,
    problem_path: &lean_types::init::system::file_path::FilePath,
    proof_output: &lean_types::init::system::file_path::FilePath,
    timeout: &Nat,
    binary_proofs: bool,
    mode: SolverMode,
    dimacs: Option<&[u8]>,
) -> Res<SolverResult> {
    let cli_args = solver_cli_args(mode, binary_proofs);
    // The problem file the binary reads, when `runExternal` kept the problem in memory.
    let write_problem = |m: &mut CoreM<'_>| -> Res<()> {
        match dimacs {
            Some(d) => lift_io(
                m,
                std::fs::write(problem_path.to_string().as_str(), d).map_err(|e| {
                    lean_types::init::system::io_error::Error::user_error(LString::new(
                        &e.to_string(),
                    ))
                }),
            ),
            None => Ok(()),
        }
    };
    // perf-sat (spec 028 FR5): the bundled CaDiCaL in process (external_in_process).
    if super::external_in_process::enabled()
        && super::external_in_process::is_bundled(solver_path.to_string().as_str())
        && let Some(r) = super::external_in_process::sat_query(
            m,
            problem_path.to_string().as_str(),
            dimacs,
            proof_output.to_string().as_str(),
            timeout,
            &cli_args,
        )?
    {
        return Ok(r);
    }
    write_problem(m)?;
    sat_query_external(
        m,
        solver_path,
        problem_path,
        proof_output,
        timeout,
        &cli_args,
    )
}

/// `satQuery`'s run of the solver's binary under `runInterruptible`.
fn sat_query_external(
    m: &mut CoreM<'_>,
    solver_path: &lean_types::init::system::file_path::FilePath,
    problem_path: &lean_types::init::system::file_path::FilePath,
    proof_output: &lean_types::init::system::file_path::FilePath,
    timeout: &Nat,
    cli_args: &[String],
) -> Res<SolverResult> {
    use lean_types::init::system::io::{
        SpawnArgs, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
    };
    let cmd = solver_path.to_string().clone();
    let mut args = vec![
        problem_path.to_string().clone(),
        proof_output.to_string().clone(),
    ];
    args.extend(cli_args.iter().map(|s| LString::new(s)));
    let spawn = SpawnArgs::mk(
        StdioConfig::mk(Stdio::Piped, Stdio::Piped, Stdio::Null),
        cmd,
        LArray::from_vec(args),
        lean_types::Option::none(),
        LArray::from_vec(Vec::new()),
        true,
        false,
    );
    let out = run_interruptible(m, timeout, spawn)?;
    match out.view() {
        TimedOutView::Timeout => throw_sat_timeout(m),
        TimedOutView::Success { x } => {
            let stdout = x.stdout().as_str().to_string();
            let stderr = x.stderr().as_str().to_string();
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
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.throwSatTimeout", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_throw_sat_timeout(m: &mut CoreM<'_>) -> Res<lean_obj::Obj> {
    throw_sat_timeout(m)
}

/// `SatOptions.ofMode mode`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.ofMode", boxed, repr(x0 = u8))]
pub fn entry_of_mode(mode: SolverMode) -> SatOptions {
    sat_options_of_mode(mode)
}

/// `SatOptions.addLrat opts binary`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.addLrat", boxed)]
pub fn entry_add_lrat(opts: SatOptions, binary: bool) -> SatOptions {
    sat_options_add_lrat(opts, binary)
}

/// `SatOptions.addIncremental opts`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.addIncremental")]
pub fn entry_add_incremental(opts: SatOptions) -> SatOptions {
    sat_options_add_incremental(opts)
}

/// `SatOptions.toArgs.flag opt`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.SatOptions.toArgs.flag",
    boxed
)]
pub fn entry_flag(opt: &LString) -> LString {
    LString::new(&flag(opt.as_str()))
}

/// `SatOptions.toArgs.flagValue opt val`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.SatOptions.toArgs.flagValue",
    boxed
)]
pub fn entry_flag_value(opt: &LString, val: u32) -> LString {
    LString::new(&flag_value(opt.as_str(), val))
}

/// `SatOptions.toArgs opts`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.toArgs", boxed)]
pub fn entry_to_args(opts: &SatOptions) -> LArray<LString> {
    LArray::from_vec(
        sat_options_to_args(opts)
            .iter()
            .map(|s| LString::new(s))
            .collect(),
    )
}

/// `SatOptions.configureSolver opts solver`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.External.SatOptions.configureSolver",
    world,
    boxed
)]
pub fn entry_configure_solver(opts: &SatOptions, solver: &Solver) -> lean_obj::Obj {
    sat_options_configure_solver(opts, solver);
    lean_obj::Obj::boxed(0)
}

/// `satQuery solverPath problemPath proofOutput timeout binaryProofs mode`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.satQuery", boxed, repr(x5 = u8))]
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

/// Port of `ModelParser` (`External.lean`): the SAT solver's witness, `s SATISFIABLE\n` then
/// `v` lines of literals, the last ending in ` 0`, parsed with `Std.Internal.Parsec.ByteArray`'s
/// combinators over the bytes (positions are byte offsets; errors keep Parsec's position and
/// message).
pub mod model_parser {
    use lean_obj::{Int, LArray, Nat, Value};
    use lean_types::init::data::byte_array::basic::{Iterator, IteratorApi};
    use lean_types::lean_std::internal::parsec::basic::{
        Error, ErrorApi, ParseResult, ParseResultApi,
    };
    use lean_types::prelude::*;
    use lean_types::{Boxed, Prod};

    /// `Std.Internal.Parsec.Error`.
    pub enum PErr {
        Eof,
        Other(String),
    }

    impl std::fmt::Display for PErr {
        /// `instToStringError`.
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                PErr::Eof => f.write_str("unexpected end of input"),
                PErr::Other(s) => f.write_str(s),
            }
        }
    }

    /// A parse: the position after it and its value, or the position of the error.
    pub type P<T> = Result<(usize, T), (usize, PErr)>;

    /// `skipByte b` (`pbyte b`): fails without consuming input.
    fn skip_byte(s: &[u8], i: usize, b: u8) -> P<()> {
        match s.get(i) {
            Some(&got) if got == b => Ok((i + 1, ())),
            Some(_) => Err((i, PErr::Other(format!("expected: '{b}'")))),
            None => Err((i, PErr::Eof)),
        }
    }

    /// `skipString str` (`skipBytes str.toUTF8`): fails at the first byte that differs.
    fn skip_string(s: &[u8], i: usize, want: &[u8]) -> P<()> {
        let mut j = i;
        for &w in want {
            match s.get(j) {
                Some(&got) if got == w => j += 1,
                Some(&got) => {
                    return Err((j, PErr::Other(format!("expected byte {w}, got {got}"))));
                }
                None => return Err((j, PErr::Eof)),
            }
        }
        Ok((j, ()))
    }

    /// `LRAT.Parser.Text.skipNewline`: `skipByteChar '\n' <|> skipString "\r\n"`.
    fn skip_newline(s: &[u8], i: usize) -> P<()> {
        match skip_byte(s, i, b'\n') {
            Ok(r) => Ok(r),
            Err((j, _)) if j == i => skip_string(s, i, b"\r\n"),
            Err(e) => Err(e),
        }
    }

    /// `digits`: one or more ASCII digits.
    fn digits(s: &[u8], i: usize) -> P<Nat> {
        match s.get(i) {
            None => Err((i, PErr::Eof)),
            Some(b) if !b.is_ascii_digit() => Err((i, PErr::Other("digit expected".to_string()))),
            Some(_) => {
                let ten = Nat::from_u64(10);
                let mut acc = Nat::from_u64(0);
                let mut j = i;
                while let Some(&b) = s.get(j) {
                    if !b.is_ascii_digit() {
                        break;
                    }
                    acc = acc.mul(&ten).add(&Nat::from_u64((b - b'0') as u64));
                    j += 1;
                }
                Ok((j, acc))
            }
        }
    }

    /// `LRAT.Parser.Text.parsePos`: a positive number.
    fn parse_pos(s: &[u8], i: usize) -> P<Nat> {
        let (j, n) = digits(s, i)?;
        if n.is_zero() {
            return Err((j, PErr::Other("id was 0".to_string())));
        }
        Ok((j, n))
    }

    /// `LRAT.Parser.Text.parseLit`: a nonzero literal, negative after a `-`.
    fn parse_lit(s: &[u8], i: usize) -> P<Int> {
        match s.get(i) {
            None => Err((i, PErr::Eof)),
            Some(b'-') => {
                let (j, ()) = skip_byte(s, i, b'-')?;
                let (k, n) = parse_pos(s, j)?;
                Ok((k, n.to_int().neg()))
            }
            Some(_) => {
                let (j, n) = parse_pos(s, i)?;
                Ok((j, n.to_int()))
            }
        }
    }

    /// `parsePartialAssignment.wsLit`: a space, then a literal.
    pub fn ws_lit(s: &[u8], i: usize) -> P<Int> {
        let (j, ()) = skip_byte(s, i, b' ')?;
        parse_lit(s, j)
    }

    /// The assignment of a literal: its sign and variable.
    pub type Lit = (bool, Nat);

    /// `parsePartialAssignment`: a `v` line, terminal when it ends in ` 0`.
    pub fn parse_partial_assignment(s: &[u8], i: usize) -> P<(bool, Vec<Lit>)> {
        let (mut j, ()) = skip_byte(s, i, b'v')?;
        // `many (attempt wsLit)`.
        let mut idents = Vec::new();
        while let Ok((k, lit)) = ws_lit(s, j) {
            idents.push(lit);
            j = k;
        }
        let zero = Int::from_i64(0);
        let idents: Vec<Lit> = idents
            .into_iter()
            .map(|l| (l > zero, l.nat_abs()))
            .collect();
        // `tryCatch (skipString " 0") (fun _ => pure (true, idents)) (fun _ => skipNewline …)`.
        match skip_string(s, j, b" 0") {
            Ok((k, ())) => Ok((k, (true, idents))),
            Err((k, _)) if k == j => {
                let (k, ()) = skip_newline(s, j)?;
                Ok((k, (false, idents)))
            }
            Err(e) => Err(e),
        }
    }

    /// `parseLines.go acc`: `v` lines up to the terminal one.
    pub fn parse_lines_go(s: &[u8], i: usize, mut acc: Vec<Lit>) -> P<Vec<Lit>> {
        let mut i = i;
        loop {
            let (j, (terminal, more)) = parse_partial_assignment(s, i)?;
            acc.extend(more);
            if terminal {
                return Ok((j, acc));
            }
            i = j;
        }
    }

    /// `parseHeader`: `s SATISFIABLE` and a newline.
    pub fn parse_header(s: &[u8], i: usize) -> P<()> {
        let (j, ()) = skip_string(s, i, b"s SATISFIABLE")?;
        skip_newline(s, j)
    }

    /// `parse`: the header, then the lines.
    pub fn parse(s: &[u8], i: usize) -> P<Vec<Lit>> {
        let (j, ()) = parse_header(s, i)?;
        parse_lines_go(s, j, Vec::new())
    }

    /// The parsed assignment as Lean's `Array (Bool × Nat)`.
    pub fn assignment(a: Vec<Lit>) -> LArray<Prod<Boxed<bool>, Nat>> {
        LArray::from_vec(
            a.into_iter()
                .map(|(b, n)| Prod::new(Boxed::new(b), n))
                .collect(),
        )
    }

    /// Runs `p` on a `ByteArray.Iterator`, its result as Parsec's `ParseResult` (the iterator
    /// itself when the position is unchanged).
    fn on_iterator<T, R: Value>(
        it: Iterator,
        p: impl FnOnce(&[u8], usize) -> P<T>,
        out: impl FnOnce(T) -> R,
    ) -> ParseResult<R, Iterator> {
        let bytes = lean_obj::LByteArray::from_obj(it.array().clone().into_obj());
        let i = it.idx().to_u64().map_or(usize::MAX, |v| v as usize);
        let at = |j: usize| {
            if j == i {
                it.clone()
            } else {
                Iterator::mk(it.array().clone(), Nat::from_u64(j as u64))
            }
        };
        match p(bytes.as_slice(), i) {
            Ok((j, v)) => ParseResult::success(at(j), out(v)),
            Err((j, e)) => {
                let err = match e {
                    PErr::Eof => Error::eof(),
                    PErr::Other(m) => Error::other(lean_obj::LString::new(&m)),
                };
                ParseResult::error(at(j), err)
            }
        }
    }

    // ----- entries (the compiled signatures' argument forms)

    /// `ModelParser.parsePartialAssignment`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parsePartialAssignment"
    )]
    pub fn entry_parse_partial_assignment(
        it: Iterator,
    ) -> ParseResult<Prod<Boxed<bool>, LArray<Prod<Boxed<bool>, Nat>>>, Iterator> {
        on_iterator(it, parse_partial_assignment, |(t, a)| {
            Prod::new(Boxed::new(t), assignment(a))
        })
    }

    /// `ModelParser.parsePartialAssignment.wsLit`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parsePartialAssignment.wsLit"
    )]
    pub fn entry_ws_lit(it: Iterator) -> ParseResult<Int, Iterator> {
        on_iterator(it, ws_lit, |l| l)
    }

    /// `ModelParser.parseLines`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parseLines"
    )]
    pub fn entry_parse_lines(
        it: Iterator,
    ) -> ParseResult<LArray<Prod<Boxed<bool>, Nat>>, Iterator> {
        on_iterator(it, |s, i| parse_lines_go(s, i, Vec::new()), assignment)
    }

    /// `ModelParser.parseLines.go acc`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parseLines.go"
    )]
    pub fn entry_parse_lines_go(
        acc: LArray<Prod<Boxed<bool>, Nat>>,
        it: Iterator,
    ) -> ParseResult<LArray<Prod<Boxed<bool>, Nat>>, Iterator> {
        let acc: Vec<Lit> = acc
            .iter()
            .map(|p| (p.fst().get(), p.snd().clone()))
            .collect();
        on_iterator(it, |s, i| parse_lines_go(s, i, acc), assignment)
    }

    /// `ModelParser.parseHeader`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parseHeader"
    )]
    pub fn entry_parse_header(it: Iterator) -> ParseResult<lean_obj::Obj, Iterator> {
        on_iterator(it, parse_header, |()| lean_obj::Obj::boxed(0))
    }

    /// `ModelParser.parse`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.BVDecide.External.0.Lean.Meta.Tactic.BVDecide.External.ModelParser.parse"
    )]
    pub fn entry_parse(it: Iterator) -> ParseResult<LArray<Prod<Boxed<bool>, Nat>>, Iterator> {
        on_iterator(it, parse, assignment)
    }
}

// ----- `runInterruptible`: the solver process, polled until it exits, times out or is
// cancelled.

/// `MonadLift IO CoreM`: an IO error becomes `Exception.error ref (toString e)`.
fn lift_io<T>(
    m: &mut CoreM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> Res<T> {
    use crate::core::rt::core_m::CoreOps;
    r.map_err(|e| {
        let s = slean_init::system::init::system::io_error::to_string(e);
        Exception::error(m.ref_(), crate::core::rt::message::of_text(s.as_str()))
    })
}

lean_obj::import! {
    /// `child.stderr.readToEnd` as an `IO String` action (the compiled `runInterruptible`'s lambda).
    pap fn read_stderr_pap(h: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_External_runInterruptible___lam__0___boxed" / 2;
    /// `child.stdout.readToEnd`.
    pap fn read_stdout_pap(h: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Meta_Tactic_BVDecide_External_runInterruptible___lam__1___boxed" / 2;
}

/// `runInterruptible._lam_0 stderr`: the handle read to its end.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.External.runInterruptible._lam_0",
    world,
    boxed
)]
pub fn entry_run_interruptible_lam_0(h: &lean_obj::Obj) -> lean_obj::Obj {
    entry_run_interruptible_read(h)
}

/// `runInterruptible._lam_1 stdout`: the handle read to its end.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.BVDecide.External.runInterruptible._lam_1",
    world,
    boxed
)]
pub fn entry_run_interruptible_lam_1(h: &lean_obj::Obj) -> lean_obj::Obj {
    entry_run_interruptible_read(h)
}

/// A handle read to its end, as a `BaseIO (Except IO.Error String)` result.
fn entry_run_interruptible_read(h: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::prelude::{Except, ExceptApi};
    // `(child.stdout.readToEnd).toBaseIO`: the read's outcome as an `Except`, returned as is (a
    // `BaseIO` action returns its value, no `EST.Out`; what `IO.asTask` hands `BaseIO.asTask`).
    let r: Except<lean_types::init::system::io_error::Error, lean_obj::LString> =
        match slean_init::system::init::system::io::handle_read_to_end(h) {
            Ok(s) => Except::ok(s),
            Err(e) => Except::error(e),
        };
    r.into_obj()
}

/// `runInterruptible.killAndWait child` (private): the child killed and waited for.
fn kill_and_wait(
    cfg: &lean_types::init::system::io::StdioConfig,
    child: &lean_types::init::system::io::Child,
) -> Result<(), lean_types::init::system::io_error::Error> {
    lean_types::externs::init::system::io::kill(cfg, child, true)?;
    lean_types::externs::init::system::io::child_wait(cfg, child)?;
    Ok(())
}

/// `runInterruptible timeout args`: `args` run with piped output and no input, read to the end by
/// two dedicated tasks, and polled (sleeping 1 ms, doubling up to 64 ms) until it exits; killed
/// and waited for when `timeout` seconds pass (`.timeout`) or the cancellation token is set (an
/// interrupt exception). Its `go`, `killAndWait`, `withTimeoutCheck` and `withInterruptCheck` are
/// this loop.
pub fn run_interruptible(
    m: &mut CoreM<'_>,
    timeout: &lean_obj::Nat,
    args: lean_types::init::system::io::SpawnArgs,
) -> Res<
    lean_types::lean::meta::tactic::bv_decide::external::TimedOut<
        lean_types::init::system::io::Output,
    >,
> {
    use lean_obj::Value;
    use lean_types::init::system::io::{
        ChildApi, OutputApi, SpawnArgsApi, Stdio, StdioConfig, StdioConfigApi,
    };
    use lean_types::lean::meta::tactic::bv_decide::external::{TimedOut, TimedOutApi};
    // `{ args with stdout := .piped, stderr := .piped, stdin := .null }`
    let cfg = StdioConfig::mk(Stdio::Null, Stdio::Piped, Stdio::Piped);
    let cmd = args.cmd().clone();
    let args = args.with_to_stdio_config(cfg.clone());
    let child = match lean_types::externs::init::system::io::spawn(args) {
        Ok(child) => child,
        Err(e) => {
            // `throwError "Failed to execute external prover `{args.cmd}`:\n{e}\n\n..."`: the
            // error through its `ToFormat` (`toString`).
            let e = slean_init::system::init::system::io_error::to_string(e);
            let msg = crate::m!(
                "Failed to execute external prover `",
                cmd.as_str(),
                "`:\n",
                crate::core::rt::message::of_text(e.as_str()),
                "\n\nThe prover can be configured with the option `sat.solver`."
            );
            return throw_error_msg(m, msg);
        }
    };
    // `Task.Priority.dedicated`
    let dedicated = lean_obj::Nat::small(9);
    type ReadTask = lean_types::Task<
        lean_types::init::prelude::Except<
            lean_types::init::system::io_error::Error,
            lean_obj::LString,
        >,
    >;
    let stdout: ReadTask = lean_types::externs::init::system::io::base_io_as_task(
        read_stdout_pap(child.stdout().clone()).into_obj(),
        dedicated.clone(),
    );
    let stderr: ReadTask = lean_types::externs::init::system::io::base_io_as_task(
        read_stderr_pap(child.stderr().clone()).into_obj(),
        dedicated,
    );
    // `go (timeout * 1000) 1 64 child stdout stderr`
    let mut budget_ms: u64 = timeout
        .to_u64()
        .and_then(|t| t.checked_mul(1000))
        .unwrap_or(u64::MAX);
    let mut sleep_ms: u64 = 1;
    let max_sleep_ms: u64 = 64;
    let of_except = |m: &mut CoreM<'_>,
                     r: &lean_types::init::prelude::Except<
        lean_types::init::system::io_error::Error,
        lean_obj::LString,
    >| {
        use lean_types::init::prelude::ExceptView;
        let r = match r.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            ExceptView::_Phantom(..) => unreachable!(),
        };
        lift_io(m, r)
    };
    loop {
        // `withTimeoutCheck budgetMs cleanup`
        if budget_ms == 0 {
            lift_io(m, kill_and_wait(&cfg, &child))?;
            return Ok(TimedOut::timeout());
        }
        // `withInterruptCheck cleanup`
        let tk = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            m.ctx().to_cold().cancel_tk_q().get().cloned()
        };
        if let Some(tk) = tk
            && slean_init::system::init::system::cancel_token::is_set_export(tk)
        {
            lift_io(m, kill_and_wait(&cfg, &child))?;
            use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
            let id = crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                .get()
                .clone();
            return Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())));
        }
        match lift_io(
            m,
            lean_types::externs::init::system::io::try_wait(&cfg, &child),
        )?
        .get()
        {
            Some(code) => {
                let out = of_except(m, stdout.get())?;
                let err = of_except(m, stderr.get())?;
                let output = lean_types::init::system::io::Output::mk(code.get(), out, err);
                return Ok(TimedOut::success(output));
            }
            None => {
                let _ = slean_init::system::init::system::io::sleep(sleep_ms as u32);
                let next = if sleep_ms >= max_sleep_ms {
                    sleep_ms
                } else {
                    sleep_ms * 2
                };
                budget_ms = budget_ms.saturating_sub(sleep_ms);
                sleep_ms = next;
            }
        }
    }
}

/// `runInterruptible timeout args`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.runInterruptible", boxed)]
pub fn entry_run_interruptible(
    m: &mut CoreM<'_>,
    timeout: &lean_obj::Nat,
    args: lean_types::init::system::io::SpawnArgs,
) -> Res<
    lean_types::lean::meta::tactic::bv_decide::external::TimedOut<
        lean_types::init::system::io::Output,
    >,
> {
    run_interruptible(m, timeout, args)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.addIncremental._closed_2._boxed_const_1", module = "Lean.Meta.Tactic.BVDecide.External")] pub c_l_lean_meta_tactic_bvdecide_external_satoptions_addincremental_closed_2_boxed_const_1 "Lean.Meta.Tactic.BVDecide.External.SatOptions.addIncremental._closed_2._boxed_const_1" = {
        let v1141_x_1 = nat(2);
        let x_1 = ({ let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v1141_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) }) as u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.External.SatOptions.ofMode._closed_3._boxed_const_1", module = "Lean.Meta.Tactic.BVDecide.External")] pub c_l_lean_meta_tactic_bvdecide_external_satoptions_ofmode_closed_3_boxed_const_1 "Lean.Meta.Tactic.BVDecide.External.SatOptions.ofMode._closed_3._boxed_const_1" = {
        let v1142_x_1 = nat(0);
        let x_1 = ({ let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v1142_x_1); n.to_u64().unwrap_or_else(|| n.limbs().map_or(0, |l| l[0])) }) as u32;
        boxed(x_1 as usize)
    } }
}
