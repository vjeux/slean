//! Port of Lean v4.37.0's `src/Lean/Cadical/Basic.lean` (Copyright (c) 2025 Lean FRO, LLC,
//! Apache 2.0): the safe interface to the bundled CaDiCaL SAT solver, its states and statuses,
//! over `Lean.Cadical.Internal`'s `@[extern]` bindings.
//!
//! The derived instances (`DecidableEq`, `Hashable`, `Repr`, the `ctorElim`s) stay Lean's.
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use lean_obj::{LString, Nat, Value};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean::cadical::basic::{Solver, SolverApi, State, Status};
use lean_types::lean::cadical::internal::Status as IStatus;
use lean_types::prelude::*;

type IoRes<T> = Result<T, IoError>;

/// `State.initializing` … `State.inconclusive`: the solver's state bits.
pub mod state {
    use super::State;
    /// `State.initializing`.
    pub const INITIALIZING: State = 1;
    /// `State.configuring`.
    pub const CONFIGURING: State = 2;
    /// `State.steady`.
    pub const STEADY: State = 4;
    /// `State.adding`.
    pub const ADDING: State = 8;
    /// `State.solving`.
    pub const SOLVING: State = 16;
    /// `State.satisfied`.
    pub const SATISFIED: State = 32;
    /// `State.unsatisfied`.
    pub const UNSATISFIED: State = 64;
    /// `State.deleting`.
    pub const DELETING: State = 128;
    /// `State.inconclusive`.
    pub const INCONCLUSIVE: State = 256;
    /// `State.ready` (private).
    pub const READY: State = CONFIGURING | STEADY | SATISFIED | UNSATISFIED | INCONCLUSIVE;
    /// `State.valid` (private).
    pub const VALID: State = READY | ADDING;
    /// `State.invalid` (private).
    pub const INVALID: State = INITIALIZING | DELETING;
}

/// `State.isReady s`.
pub fn state_is_ready(s: State) -> bool {
    s & state::READY != 0
}

/// `State.isValid s`.
pub fn state_is_valid(s: State) -> bool {
    s & state::VALID != 0
}

/// `State.isInvalid s`.
pub fn state_is_invalid(s: State) -> bool {
    s & state::INVALID != 0
}

/// `State.toString s`.
pub fn state_to_string(s: State) -> &'static str {
    match s {
        state::INITIALIZING => "INITIALIZING",
        state::CONFIGURING => "CONFIGURING",
        state::STEADY => "STEADY",
        state::ADDING => "ADDING",
        state::SOLVING => "SOLVING",
        state::SATISFIED => "SATISFIED",
        state::UNSATISFIED => "UNSATISFIED",
        state::INCONCLUSIVE => "INCONCLUSIVE",
        _ => "INVALID_STATE",
    }
}

/// `Status.toInt32 s`.
pub fn status_to_int32(s: Status) -> u32 {
    match s {
        Status::Satisfiable => 10,
        Status::Unsatisfiable => 20,
        Status::Unknown => 0,
    }
}

/// `Status.toString s`.
pub fn status_to_string(s: Status) -> &'static str {
    match s {
        Status::Satisfiable => "SAT",
        Status::Unsatisfiable => "UNSAT",
        Status::Unknown => "UNKNOWN",
    }
}

/// `Status.ofInternal s` (private).
pub fn status_of_internal(s: IStatus) -> Status {
    match s {
        IStatus::Satisfiable => Status::Satisfiable,
        IStatus::Unsatisfiable => Status::Unsatisfiable,
        IStatus::Unknown => Status::Unknown,
    }
}

/// A failed `assert!`: Lean's panic, the rest of the action skipped.
fn assert_failed(decl: &str, line: u32, msg: &str) {
    crate::sym::sym_m::lean_panic(&format!(
        "PANIC at {decl} Lean.Cadical.Basic:{line}:2: {msg}"
    ));
}

/// The value an `IO` action's panic yields: the `Inhabited (EIO IO.Error α)` default, a throw.
fn io_default<T>() -> IoRes<T> {
    Err(IoError::user_error(LString::new(
        "(`Inhabited.default` for `IO.Error`)",
    )))
}

/// `Solver.toApiLit lit pol` (private): the solver's signed literal of a variable.
pub fn to_api_lit(lit: &Nat, pol: bool) -> IoRes<u32> {
    let lit = lit.add(&Nat::small(1));
    if lit > Nat::from_u64(i32::MAX as u64) {
        return Err(IoError::user_error(LString::new(
            "Literal {lit} too large for SAT API",
        )));
    }
    let l = lit.to_u64().unwrap_or(0) as u32;
    Ok(if pol {
        l
    } else {
        (l as i32).wrapping_neg() as u32
    })
}

/// The internal solver of a `Solver`.
fn inner(s: &Solver) -> &lean_obj::Obj {
    s.solver()
}

/// `Solver.new`.
pub fn solver_new() -> Solver {
    Solver::mk(lean_types::externs::lean::cadical::internal::new())
}

/// `Solver.state s`.
pub fn solver_state(s: &Solver) -> State {
    lean_types::externs::lean::cadical::internal::state(inner(s))
}

/// `Solver.clause s clause`: the clause's literals added, then its terminating 0.
pub fn solver_clause(
    s: &Solver,
    clause: &lean_types::lean_std::internal::sat::cnf::basic::Clause<Nat>,
) -> IoRes<()> {
    if !state_is_valid(solver_state(s)) {
        assert_failed(
            "Lean.Cadical.Solver.clause",
            176,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3562234251._hygCtx._hyg.11.0 ).isValid\n  ",
        );
        return io_default();
    }
    let pols = lean_obj::LByteArray::cast_ref(clause.polarities().obj()).as_slice();
    for (i, lit) in clause.atoms().iter().enumerate() {
        let pol = pols.get(i).copied().unwrap_or(0) == 1;
        let l = to_api_lit(lit, pol)?;
        let _ = lean_types::externs::lean::cadical::internal::add(inner(s), l);
    }
    let _ = lean_types::externs::lean::cadical::internal::add(inner(s), 0);
    Ok(())
}

/// `Solver.inconsistent s`.
pub fn solver_inconsistent(s: &Solver) -> bool {
    lean_types::externs::lean::cadical::internal::inconsistent(inner(s))
}

/// `Solver.assume s lit pol`.
pub fn solver_assume(s: &Solver, lit: &Nat, pol: bool) -> IoRes<()> {
    if !state_is_ready(solver_state(s)) {
        assert_failed(
            "Lean.Cadical.Solver.assume",
            191,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3174909903._hygCtx._hyg.11.0 ).isReady\n  ",
        );
        return io_default();
    }
    let l = to_api_lit(lit, pol)?;
    let _ = lean_types::externs::lean::cadical::internal::assume(inner(s), l);
    Ok(())
}

/// `Solver.solve s`.
pub fn solver_solve(s: &Solver) -> Status {
    if !state_is_ready(solver_state(s)) {
        assert_failed(
            "Lean.Cadical.Solver.solve",
            198,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3198481143._hygCtx._hyg.9.0 ).isReady\n  ",
        );
        return Status::Satisfiable;
    }
    status_of_internal(IStatus::from_repr(
        lean_types::externs::lean::cadical::internal::solve(inner(s)),
    ))
}

/// `Solver.solveWithTerminator s shouldTerminate` (v4.37): `solve`, with `shouldTerminate` (a
/// `BaseIO Bool` closure) polled from within the search; `.unknown` once it returns `true`.
pub fn solver_solve_with_terminator(s: &Solver, should_terminate: &lean_obj::Obj) -> Status {
    if !state_is_ready(solver_state(s)) {
        assert_failed(
            "Lean.Cadical.Solver.solveWithTerminator",
            208,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3801630527._hygCtx._hyg.11.0 ).isReady\n  ",
        );
        return Status::Satisfiable;
    }
    status_of_internal(IStatus::from_repr(
        lean_types::externs::lean::cadical::internal::solve_with_terminator(
            inner(s),
            should_terminate,
        ),
    ))
}

/// `Solver.val s lit`: whether the satisfying assignment makes the variable true.
pub fn solver_val(s: &Solver, lit: &Nat) -> IoRes<bool> {
    let st = solver_state(s);
    if st != state::SATISFIED {
        let msg = format!(
            "State should be {} but is {}",
            state_to_string(state::SATISFIED),
            state_to_string(st)
        );
        return Err(IoError::user_error(LString::new(&msg)));
    }
    let l = to_api_lit(lit, true)?;
    let v = lean_types::externs::lean::cadical::internal::val(inner(s), l);
    Ok(l == v)
}

/// `Solver.resetAssumptions s`.
pub fn solver_reset_assumptions(s: &Solver) {
    let _ = lean_types::externs::lean::cadical::internal::reset_assumptions(inner(s));
}

/// `Solver.status s`.
pub fn solver_status(s: &Solver) -> Status {
    status_of_internal(IStatus::from_repr(
        lean_types::externs::lean::cadical::internal::status(inner(s)),
    ))
}

/// `Solver.isValidOption opt`.
pub fn solver_is_valid_option(opt: &LString) -> bool {
    lean_types::externs::lean::cadical::internal::is_valid_option(opt)
}

/// `Solver.isPreprocessingOption opt`.
pub fn solver_is_preprocessing_option(opt: &LString) -> bool {
    lean_types::externs::lean::cadical::internal::is_preprocessing_option(opt)
}

/// `Solver.isValidLongOption opt`.
pub fn solver_is_valid_long_option(opt: &LString) -> bool {
    lean_types::externs::lean::cadical::internal::is_valid_long_option(opt)
}

/// `Solver.getOption s opt`.
pub fn solver_get_option(s: &Solver, opt: &LString) -> u32 {
    lean_types::externs::lean::cadical::internal::get(inner(s), opt)
}

/// `Solver.setOption s opt val`.
pub fn solver_set_option(s: &Solver, opt: &LString, val: u32) -> bool {
    if solver_state(s) != state::CONFIGURING {
        assert_failed(
            "Lean.Cadical.Solver.setOption",
            245,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.2432095391._hygCtx._hyg.11.0 ) == .configuring\n  ",
        );
        return false;
    }
    lean_types::externs::lean::cadical::internal::set(inner(s), opt, val)
}

/// `Solver.setLongOption s opt`.
pub fn solver_set_long_option(s: &Solver, opt: &LString) -> bool {
    if solver_state(s) != state::CONFIGURING {
        assert_failed(
            "Lean.Cadical.Solver.setLongOption",
            249,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.2675852425._hygCtx._hyg.10.0 ) == .configuring\n  ",
        );
        return false;
    }
    lean_types::externs::lean::cadical::internal::set_long_option(inner(s), opt)
}

/// `Solver.isValidConfiguration opt`.
pub fn solver_is_valid_configuration(opt: &LString) -> bool {
    lean_types::externs::lean::cadical::internal::is_valid_configuration(opt)
}

/// `Solver.configure s opt`.
pub fn solver_configure(s: &Solver, opt: &LString) -> bool {
    if solver_state(s) != state::CONFIGURING {
        assert_failed(
            "Lean.Cadical.Solver.configure",
            255,
            "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3118119930._hygCtx._hyg.10.0 ) == .configuring\n  ",
        );
        return false;
    }
    lean_types::externs::lean::cadical::internal::configure(inner(s), opt)
}

/// `Solver.terminate s`.
pub fn solver_terminate(s: &Solver) {
    let st = solver_state(s);
    if !(st == state::SOLVING || state_is_ready(st)) {
        assert_failed(
            "Lean.Cadical.Solver.terminate",
            260,
            "assertion violation: state == .solving || state.isReady\n  ",
        );
        return;
    }
    let _ = lean_types::externs::lean::cadical::internal::terminate(inner(s));
}

/// `Solver.printConfigurations`.
pub fn solver_print_configurations() -> IoRes<()> {
    lean_types::externs::lean::cadical::internal::configurations().map(|_| ())
}

/// `Solver.printStatistics s`.
pub fn solver_print_statistics(s: &Solver) -> IoRes<()> {
    lean_types::externs::lean::cadical::internal::statistics(inner(s)).map(|_| ())
}

/// `Solver.printResources s`.
pub fn solver_print_resources(s: &Solver) -> IoRes<()> {
    lean_types::externs::lean::cadical::internal::resources(inner(s)).map(|_| ())
}

// ----- C entries (the compiled signatures' argument forms)

/// `State.toString s`.
#[lean_obj::lean_export("Lean.Cadical.State.toString", boxed, types(x0 = "u16"))]
pub fn entry_state_to_string(s: State) -> LString {
    LString::new(state_to_string(s))
}

/// `State.isReady s`.
#[lean_obj::lean_export("Lean.Cadical.State.isReady", boxed, types(x0 = "u16"))]
pub fn entry_state_is_ready(s: State) -> bool {
    state_is_ready(s)
}

/// `State.isValid s`.
#[lean_obj::lean_export("Lean.Cadical.State.isValid", boxed, types(x0 = "u16"))]
pub fn entry_state_is_valid(s: State) -> bool {
    state_is_valid(s)
}

/// `State.isInvalid s`.
#[lean_obj::lean_export("Lean.Cadical.State.isInvalid", boxed, types(x0 = "u16"))]
pub fn entry_state_is_invalid(s: State) -> bool {
    state_is_invalid(s)
}

/// `Status.toInt32 s`.
#[lean_obj::lean_export("Lean.Cadical.Status.toInt32", boxed, repr(x0 = u8))]
pub fn entry_status_to_int32(s: Status) -> u32 {
    status_to_int32(s)
}

/// `Status.toString s`.
#[lean_obj::lean_export("Lean.Cadical.Status.toString", boxed, repr(x0 = u8))]
pub fn entry_status_to_string(s: Status) -> LString {
    LString::new(status_to_string(s))
}

/// `Status.ofInternal s`.
#[lean_obj::lean_export("_private.Lean.Cadical.Basic.0.Lean.Cadical.Status.ofInternal", boxed, repr(x0 = u8), ret_repr = u8)]
pub fn entry_status_of_internal(s: IStatus) -> Status {
    status_of_internal(s)
}

/// `Solver.toApiLit lit pol`.
#[lean_obj::lean_export(
    "_private.Lean.Cadical.Basic.0.Lean.Cadical.Solver.toApiLit",
    io,
    boxed
)]
pub fn entry_to_api_lit(lit: &Nat, pol: bool) -> IoRes<u32> {
    to_api_lit(lit, pol)
}

/// `Solver.new`.
#[lean_obj::lean_export("Lean.Cadical.Solver.new", world, boxed)]
pub fn entry_solver_new() -> Solver {
    solver_new()
}

/// `Solver.state s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.state", world, boxed, types(ret = "u16"))]
pub fn entry_solver_state(s: &Solver) -> State {
    solver_state(s)
}

/// `Solver.clause s clause`.
#[lean_obj::lean_export("Lean.Cadical.Solver.clause", io, boxed)]
pub fn entry_solver_clause(
    s: &Solver,
    clause: &lean_types::lean_std::internal::sat::cnf::basic::Clause<Nat>,
) -> IoRes<()> {
    solver_clause(s, clause)
}

/// `Solver.inconsistent s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.inconsistent", world, boxed)]
pub fn entry_solver_inconsistent(s: &Solver) -> bool {
    solver_inconsistent(s)
}

/// `Solver.assume s lit pol`.
#[lean_obj::lean_export("Lean.Cadical.Solver.assume", io, boxed)]
pub fn entry_solver_assume(s: Solver, lit: &Nat, pol: bool) -> IoRes<()> {
    solver_assume(&s, lit, pol)
}

/// `Solver.solve s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.solve", world, boxed, ret_repr = u8)]
pub fn entry_solver_solve(s: &Solver) -> Status {
    solver_solve(s)
}

/// `Solver.solveWithTerminator s shouldTerminate`.
#[lean_obj::lean_export("Lean.Cadical.Solver.solveWithTerminator", world, boxed, ret_repr = u8)]
pub fn entry_solver_solve_with_terminator(s: &Solver, should_terminate: &lean_obj::Obj) -> Status {
    solver_solve_with_terminator(s, should_terminate)
}

/// `Solver.val s lit`.
#[lean_obj::lean_export("Lean.Cadical.Solver.val", io, boxed)]
pub fn entry_solver_val(s: Solver, lit: &Nat) -> IoRes<bool> {
    solver_val(&s, lit)
}

/// `Solver.resetAssumptions s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.resetAssumptions", world, boxed)]
pub fn entry_solver_reset_assumptions(s: &Solver) {
    solver_reset_assumptions(s)
}

/// `Solver.status s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.status", world, boxed, ret_repr = u8)]
pub fn entry_solver_status(s: &Solver) -> Status {
    solver_status(s)
}

/// `Solver.isValidOption opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.isValidOption", boxed)]
pub fn entry_solver_is_valid_option(opt: &LString) -> bool {
    solver_is_valid_option(opt)
}

/// `Solver.isPreprocessingOption opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.isPreprocessingOption", boxed)]
pub fn entry_solver_is_preprocessing_option(opt: &LString) -> bool {
    solver_is_preprocessing_option(opt)
}

/// `Solver.isValidLongOption opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.isValidLongOption", boxed)]
pub fn entry_solver_is_valid_long_option(opt: &LString) -> bool {
    solver_is_valid_long_option(opt)
}

/// `Solver.getOption s opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.getOption", world, boxed)]
pub fn entry_solver_get_option(s: &Solver, opt: &LString) -> u32 {
    solver_get_option(s, opt)
}

/// `Solver.setOption s opt val`.
#[lean_obj::lean_export("Lean.Cadical.Solver.setOption", world, boxed)]
pub fn entry_solver_set_option(s: &Solver, opt: &LString, val: u32) -> bool {
    solver_set_option(s, opt, val)
}

/// `Solver.setLongOption s opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.setLongOption", world, boxed)]
pub fn entry_solver_set_long_option(s: &Solver, opt: &LString) -> bool {
    solver_set_long_option(s, opt)
}

/// `Solver.isValidConfiguration opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.isValidConfiguration", boxed)]
pub fn entry_solver_is_valid_configuration(opt: &LString) -> bool {
    solver_is_valid_configuration(opt)
}

/// `Solver.configure s opt`.
#[lean_obj::lean_export("Lean.Cadical.Solver.configure", world, boxed)]
pub fn entry_solver_configure(s: &Solver, opt: &LString) -> bool {
    solver_configure(s, opt)
}

/// `Solver.terminate s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.terminate", world, boxed)]
pub fn entry_solver_terminate(s: &Solver) {
    solver_terminate(s)
}

/// `Solver.printConfigurations`.
#[lean_obj::lean_export("Lean.Cadical.Solver.printConfigurations", io, boxed)]
pub fn entry_solver_print_configurations() -> IoRes<()> {
    solver_print_configurations()
}

/// `Solver.printStatistics s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.printStatistics", io, boxed)]
pub fn entry_solver_print_statistics(s: &Solver) -> IoRes<()> {
    solver_print_statistics(s)
}

/// `Solver.printResources s`.
#[lean_obj::lean_export("Lean.Cadical.Solver.printResources", io, boxed)]
pub fn entry_solver_print_resources(s: &Solver) -> IoRes<()> {
    solver_print_resources(s)
}

// ----- `State.instToString`, `Status.instToString`: `⟨toString⟩`, closures of the exported
// `toString`s (one-field structures: the closure itself).

lean_obj::import! {
    pap fn state_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_Cadical_State_toString___boxed" / 1;
    pap fn status_to_string_pap() -> lean_obj::closure::Closure = "l_Lean_Cadical_Status_toString___boxed" / 1;
}

/// `State.instToString`.
#[lean_obj::lean_export("Lean.Cadical.State.instToString", module = "Lean.Cadical.Basic")]
pub fn state_inst_to_string() -> lean_obj::Obj {
    state_to_string_pap().into_obj()
}

/// `Status.instToString`.
#[lean_obj::lean_export("Lean.Cadical.Status.instToString", module = "Lean.Cadical.Basic")]
pub fn status_inst_to_string() -> lean_obj::Obj {
    status_to_string_pap().into_obj()
}

// ----- `src/Lean/Cadical/Internal.lean` (Copyright (c) 2026 Lean FRO, LLC, Apache 2.0): its two
// definitions with code; the rest are `@[extern]` bindings to CaDiCaL's C++ FFI.

/// `Lean.Cadical.Internal.Status.toInt32 s`: CaDiCaL's status codes.
#[lean_obj::lean_export("Lean.Cadical.Internal.Status.toInt32", boxed, repr(x0 = u8))]
pub fn entry_internal_status_to_int32(s: IStatus) -> u32 {
    match s {
        IStatus::Satisfiable => 10,
        IStatus::Unsatisfiable => 20,
        IStatus::Unknown => 0,
    }
}

/// `Lean.Cadical.Internal.signature := getSignature ()`.
#[lean_obj::lean_export("Lean.Cadical.Internal.signature", module = "Lean.Cadical.Internal")]
pub fn entry_internal_signature() -> LString {
    lean_types::externs::lean::cadical::internal::get_signature(lean_obj::Obj::boxed(0))
}

/// `Lean.Cadical.Internal.instHashableStatus.hash` (derived): lean-derive's impl, here with the
/// rest of the module's exports.
pub fn entry_internal_inst_hashable_status_hash(x: IStatus) -> u64 {
    lean_types::derive::Hashable::hash(&x)
}

/// `Lean.Cadical.Internal.instReprStatus.repr` (derived): lean-derive's impl over slean-data's
/// runtime.
pub fn entry_internal_inst_repr_status_repr(
    x: IStatus,
    prec: &Nat,
) -> lean_types::init::data::format::basic::Format {
    lean_types::derive::Repr::repr_prec::<crate::data::derive_rt::Rt>(
        &x,
        lean_types::derive::prec_of(prec),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    /// `Lean.Cadical.State.adding`
    #[lean_obj::lean_export("Lean.Cadical.State.adding", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_adding() -> u16 {
        8u16
    }
    /// `Lean.Cadical.State.configuring`
    #[lean_obj::lean_export("Lean.Cadical.State.configuring", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_configuring() -> u16 {
        2u16
    }
    /// `Lean.Cadical.State.deleting`
    #[lean_obj::lean_export("Lean.Cadical.State.deleting", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_deleting() -> u16 {
        128u16
    }
    /// `Lean.Cadical.State.inconclusive`
    #[lean_obj::lean_export("Lean.Cadical.State.inconclusive", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_inconclusive() -> u16 {
        256u16
    }
    /// `Lean.Cadical.State.initializing`
    #[lean_obj::lean_export("Lean.Cadical.State.initializing", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_initializing() -> u16 {
        1u16
    }
    /// `Lean.Cadical.State.satisfied`
    #[lean_obj::lean_export("Lean.Cadical.State.satisfied", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_satisfied() -> u16 {
        32u16
    }
    /// `Lean.Cadical.State.solving`
    #[lean_obj::lean_export("Lean.Cadical.State.solving", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_solving() -> u16 {
        16u16
    }
    /// `Lean.Cadical.State.steady`
    #[lean_obj::lean_export("Lean.Cadical.State.steady", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_steady() -> u16 {
        4u16
    }
    /// `Lean.Cadical.State.unsatisfied`
    #[lean_obj::lean_export("Lean.Cadical.State.unsatisfied", module = "Lean.Cadical.Basic")]
    pub fn c_l_lean_cadical_state_unsatisfied() -> u16 {
        64u16
    }
    /// `_private.Lean.Cadical.Basic.0.Lean.Cadical.State.invalid`
    #[lean_obj::lean_export(
        "_private.Lean.Cadical.Basic.0.Lean.Cadical.State.invalid",
        module = "Lean.Cadical.Basic"
    )]
    pub fn c_l_private_lean_cadical_basic_0_lean_cadical_state_invalid() -> u16 {
        129u16
    }
    /// `_private.Lean.Cadical.Basic.0.Lean.Cadical.State.ready`
    #[lean_obj::lean_export(
        "_private.Lean.Cadical.Basic.0.Lean.Cadical.State.ready",
        module = "Lean.Cadical.Basic"
    )]
    pub fn c_l_private_lean_cadical_basic_0_lean_cadical_state_ready() -> u16 {
        358u16
    }
    /// `_private.Lean.Cadical.Basic.0.Lean.Cadical.State.valid`
    #[lean_obj::lean_export(
        "_private.Lean.Cadical.Basic.0.Lean.Cadical.State.valid",
        module = "Lean.Cadical.Basic"
    )]
    pub fn c_l_private_lean_cadical_basic_0_lean_cadical_state_valid() -> u16 {
        366u16
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Cadical.Internal.0.Lean.Cadical.Internal.SolverImpl", module = "Lean.Cadical.Internal")] pub c_l_private_lean_cadical_internal_0_lean_cadical_internal_solverimpl "_private.Lean.Cadical.Internal.0.Lean.Cadical.Internal.SolverImpl" = { boxed(0) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
