//! Lean's CaDiCaL bindings in Rust: the `@[extern]` functions of `Lean.Cadical.Internal`, ported
//! from Lean v4.36.0's src/runtime/cadical.cpp (Apache 2.0) one function for one, over the CaDiCaL
//! 2.1.2 cadical-sys compiles from its bundled source (byte-identical to the source Lean builds;
//! spec 028 FR5, DEC-3). A solver is a Lean external object whose data is the `CaDiCaL::Solver`
//! pointer, as Lean's binding makes it, deleted by the class's finalizer. Every function but `new`
//! takes the solver borrowed (`@&`), so none takes ownership of it.
//!
//! Tier 1 (SAFETY.md): the C entries Lean's compiled code and the IR interpreter call, reading
//! Lean's objects through the runtime's `lean.h` functions.

#[cfg(windows)]
use crate::win_bridge::ffi;
#[cfg(unix)]
use cadical_sys::bridge::ffi;
use cxx::UniquePtr;
use slean_base::sync::OnceLock;
use slean_rt::frame::{Borrowed, FromC as _};
use slean_rt::lean::{
    lean_alloc_external, lean_box, lean_external_class, lean_get_external_data,
    lean_io_result_mk_ok, lean_mk_string_from_bytes, lean_object, lean_register_external_class,
    lean_string_cstr,
};
use std::ffi::{CStr, c_char, c_void};
use std::mem::ManuallyDrop;

type Obj = *mut lean_object;

/// `g_cadical_solver_external_class`, as an address. Lean's runtime registers it at startup
/// (`initialize_cadical`); here the first solver registers it, so a binary that links no solver
/// needs no initializer.
static CLASS: OnceLock<usize> = OnceLock::new();

/// `cadical_solver_finalizer`: deletes the solver.
unsafe extern "C-unwind" fn cadical_solver_finalizer(ptr: *mut c_void) {
    // SAFETY: the data of a solver external, the pointer `UniquePtr::into_raw` gave in
    // `lean_cadical_solver_new`; the runtime finalizes an object once.
    drop(unsafe { UniquePtr::<ffi::Solver>::from_raw(ptr as *mut ffi::Solver) });
}

/// `cadical_solver_foreach`: a solver holds no Lean object.
unsafe extern "C-unwind" fn cadical_solver_foreach(_: *mut c_void, _: Obj) {}

fn class() -> *mut lean_external_class {
    *CLASS.get_or_init(|| {
        lean_register_external_class(Some(cadical_solver_finalizer), Some(cadical_solver_foreach))
            as usize
    }) as *mut lean_external_class
}

/// `initialize_cadical`: registers the solvers' external class (which the first solver also does).
#[unsafe(no_mangle)]
pub extern "C" fn initialize_cadical() {
    class();
}

/// `to_solver`: the solver of a solver external, for one call. The external keeps owning it:
/// the handle is never dropped here. (spec 043 FR19: any call may change it.)
fn with_solver<R>(s: Obj, f: impl FnOnce(&mut UniquePtr<ffi::Solver>) -> R) -> R {
    // SAFETY: Lean's declarations pass only solvers `lean_cadical_solver_new` made (the type is
    // opaque), borrowed and alive for the call; their data is a `CaDiCaL::Solver` pointer.
    let raw = unsafe { lean_get_external_data(s) } as *mut ffi::Solver;
    // SAFETY: the pointer `UniquePtr::into_raw` gave up to the external; `ManuallyDrop` keeps the
    // handle from deleting it.
    let mut solver = ManuallyDrop::new(unsafe { UniquePtr::from_raw(raw) });
    let r = f(&mut solver);
    slean_rt::cell_reads::changed(borrowed(s));
    r
}

/// A solver as the runtime's frame has it (spec 043 FR19).
fn borrowed<'a>(s: Obj) -> Borrowed<'a> {
    // SAFETY: a live external, borrowed for the call ([`with_solver`]).
    unsafe { Borrowed::from_c(s) }
}

/// `lean_string_cstr`: a borrowed Lean string's text up to its first NUL, as C++ reads it.
fn string(o: Obj) -> String {
    // SAFETY: a borrowed Lean string: its data is NUL-terminated UTF-8.
    let text = unsafe { CStr::from_ptr(lean_string_cstr(o) as *const c_char) };
    String::from_utf8_lossy(text.to_bytes()).into_owned()
}

/// `to_lit`.
fn to_lit(lit: u32) -> i32 {
    lit as i32
}

/// `to_status`: the constructor index of `Lean.Cadical.Internal.Status` for CaDiCaL's code.
pub fn to_status(r: i32) -> u8 {
    match r {
        10 => 0, // satisfiable
        20 => 1, // unsatisfiable
        _ => 2,  // unknown
    }
}

/// `to_int32`.
fn to_int32(v: i32) -> u32 {
    v as u32
}

/// `to_int64`.
fn to_int64(v: i64) -> u64 {
    v as u64
}

/// `unit`.
fn unit() -> Obj {
    lean_box(0)
}

/// `io_unit`.
fn io_unit() -> Obj {
    // SAFETY: a scalar, given to the result.
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

/// `Lean.Cadical.Internal.getSignature (u : Unit) : String`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_signature(_u: Obj) -> Obj {
    let s = ffi::signature();
    // SAFETY: `s`'s bytes, valid UTF-8, outlive the call.
    unsafe { lean_mk_string_from_bytes(s.as_ptr() as *const c_char, s.len()) }
}

/// `Solver.new : BaseIO Solver`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_new() -> Obj {
    let solver = ffi::constructor();
    // SAFETY: the class registered for solvers; the external owns the solver from here.
    let solver = unsafe { lean_alloc_external(class(), solver.into_raw() as *mut c_void) };
    slean_rt::cell_reads::made(borrowed(solver));
    solver
}

/// `Solver.add (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_add(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::add(p, to_lit(lit)));
    unit()
}

/// `Solver.clause (s : @& Solver) (lits : @& Array Int32) : BaseIO Unit`.
///
/// # Safety
/// `lits` is a borrowed Lean `Array Int32`: its elements are boxed `UInt32`s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_cadical_solver_clause(s: Obj, lits: Obj) -> Obj {
    // SAFETY: the caller's.
    let buf: Vec<i32> = unsafe { array_lits(lits) };
    with_solver(s, |p| ffi::clause6(p, &buf));
    unit()
}

/// The literals of a borrowed `Array Int32` (`lean_unbox_uint32 (lean_array_get_core lits i)`).
///
/// # Safety
/// `lits` is a borrowed Lean `Array Int32`.
unsafe fn array_lits(lits: Obj) -> Vec<i32> {
    // SAFETY: the caller's.
    let n = unsafe { slean_rt::lean::lean_array_size(lits) };
    (0..n)
        .map(|i| {
            // SAFETY: `i < n`; an element of an `Array Int32` is a boxed `UInt32`.
            to_lit(unsafe {
                slean_rt::lean::lean_unbox_uint32(slean_rt::lean::lean_array_get_core(lits, i))
            })
        })
        .collect()
}

/// `Solver.inconsistent (s : @& Solver) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_inconsistent(s: Obj) -> u8 {
    with_solver(s, |p| ffi::inconsistent(p)) as u8
}

/// `Solver.assume (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_assume(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::assume(p, to_lit(lit)));
    unit()
}

/// `Solver.solve (s : @& Solver) : BaseIO Status`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_solve(s: Obj) -> u8 {
    to_status(with_solver(s, |p| ffi::solve(p)))
}

/// `callback_terminator::terminate` (Lean v4.37's src/runtime/cadical.cpp): `shouldTerminate ()`,
/// the closure `state` points to, borrowed for the solve. Called by CaDiCaL only with the state
/// `lean_cadical_solver_solve_with_terminator` gave it.
fn should_terminate(state: *mut u8) -> bool {
    let f = state as Obj;
    // SAFETY: `state` is the live `BaseIO Bool` closure the solve borrows (the terminator is
    // disconnected before the call returns); `lean_apply_1` consumes the reference `lean_inc`
    // adds, as Lean's `lean_inc (m_should_terminate); lean_apply_1 (...)`.
    unsafe {
        slean_rt::lean::lean_inc(f);
        slean_rt::lean::lean_unbox(slean_rt::lean::lean_apply_1(f, lean_box(0))) != 0
    }
}

/// `Solver.solveWithTerminator (s : @& Solver) (shouldTerminate : @& BaseIO Bool) : BaseIO Status`
/// (Lean v4.37): `solve` with a terminator asking the closure, connected for the call only.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_solve_with_terminator(s: Obj, should: Obj) -> u8 {
    // SAFETY: the closure is borrowed by the caller for the whole call, which the terminator does
    // not outlive (disconnected before it returns).
    let mut terminator = unsafe { ffi::new_terminator(should as *mut u8, should_terminate) };
    with_solver(s, |p| {
        ffi::connect_terminator(p, &mut terminator);
        let res = ffi::solve(p);
        ffi::disconnect_terminator(p);
        to_status(res)
    })
}

/// `Solver.val (s : @& Solver) (lit : Int32) : BaseIO Int32`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_val(s: Obj, lit: u32) -> u32 {
    to_int32(with_solver(s, |p| ffi::val(p, to_lit(lit))))
}

/// `Solver.flip (s : @& Solver) (lit : Int32) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_flip(s: Obj, lit: u32) -> u8 {
    with_solver(s, |p| ffi::flip(p, to_lit(lit))) as u8
}

/// `Solver.flippable (s : @& Solver) (lit : Int32) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_flippable(s: Obj, lit: u32) -> u8 {
    with_solver(s, |p| ffi::flippable(p, to_lit(lit))) as u8
}

/// `Solver.failed (s : @& Solver) (lit : Int32) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_failed(s: Obj, lit: u32) -> u8 {
    with_solver(s, |p| ffi::failed(p, to_lit(lit))) as u8
}

/// `Solver.constrain (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_constrain(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::constrain(p, to_lit(lit)));
    unit()
}

/// `Solver.constraintFailed (s : @& Solver) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_constraint_failed(s: Obj) -> u8 {
    with_solver(s, |p| ffi::constraint_failed(p)) as u8
}

/// `Solver.lookahead (s : @& Solver) : BaseIO Int32` (without the `c ...` lines Lean's CaDiCaL
/// prints: see `lean_cadical_solver_usage`).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_lookahead(s: Obj) -> u32 {
    to_int32(with_solver(s, |p| ffi::lookahead(p)))
}

/// `Solver.resetAssumptions (s : @& Solver) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_reset_assumptions(s: Obj) -> Obj {
    with_solver(s, |p| ffi::reset_assumptions(p));
    unit()
}

/// `Solver.resetConstraint (s : @& Solver) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_reset_constraint(s: Obj) -> Obj {
    with_solver(s, |p| ffi::reset_constraint(p));
    unit()
}

/// `Solver.state (s : @& Solver) : BaseIO UInt16`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_state(s: Obj) -> u16 {
    with_solver(s, |p| ffi::state(p)) as u16
}

/// `Solver.status (s : @& Solver) : BaseIO Status`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_status(s: Obj) -> u8 {
    to_status(with_solver(s, |p| ffi::status(p)))
}

/// `Solver.vars (s : @& Solver) : BaseIO Int32`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_vars(s: Obj) -> u32 {
    to_int32(with_solver(s, |p| ffi::vars(p)))
}

/// `Solver.resize (s : @& Solver) (minMaxVar : Int32) : BaseIO Unit`: CaDiCaL 2.1's `reserve`
/// (renamed `resize`, with unchanged semantics, in CaDiCaL 2.2).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_resize(s: Obj, min_max_var: u32) -> Obj {
    with_solver(s, |p| ffi::reserve(p, to_lit(min_max_var)));
    unit()
}

/// `Solver.isValidOption (opt : @& String) : Bool`; `quiet` and `verbose` are valid, as in Lean's
/// CaDiCaL (cadical-sys's `QUIET` build leaves them out: [`crate::quiet_option`]).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_is_valid_option(opt: Obj) -> u8 {
    let opt = string(opt);
    (crate::quiet_option_value(&opt, 0).is_some() || ffi::is_valid_option(opt)) as u8
}

/// `Solver.isPreprocessingOption (opt : @& String) : Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_is_preprocessing_option(opt: Obj) -> u8 {
    ffi::is_preprocessing_option(string(opt)) as u8
}

/// `Solver.isValidLongOption (opt : @& String) : Bool` (a [`crate::quiet_option`] is valid).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_is_valid_long_option(opt: Obj) -> u8 {
    let opt = string(opt);
    (crate::quiet_option(&opt) || ffi::is_valid_long_option(opt)) as u8
}

/// `Solver.get (s : @& Solver) (opt : @& String) : BaseIO Int32`. `quiet` and `verbose` read 0,
/// their defaults, whatever was set (spec 028 DEC-3: cadical-sys's `QUIET` build has neither).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_get(s: Obj, opt: Obj) -> u32 {
    let opt = string(opt);
    if crate::quiet_option_value(&opt, 0).is_some() {
        return 0;
    }
    to_int32(with_solver(s, |p| ffi::get(p, opt)))
}

/// `Solver.set (s : @& Solver) (opt : @& String) (val : Int32) : BaseIO Bool` (`quiet` and
/// `verbose` in their ranges accepted and ignored: [`crate::quiet_option`]).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_set(s: Obj, opt: Obj, val: u32) -> u8 {
    let opt = string(opt);
    if let Some(ok) = crate::quiet_option_value(&opt, to_lit(val)) {
        return ok as u8;
    }
    with_solver(s, |p| ffi::set(p, opt, to_lit(val))) as u8
}

/// `Solver.setLongOption (s : @& Solver) (opt : @& String) : BaseIO Bool` (a
/// [`crate::quiet_option`] accepted and ignored).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_set_long_option(s: Obj, opt: Obj) -> u8 {
    let opt = string(opt);
    if crate::quiet_option(&opt) {
        return 1;
    }
    with_solver(s, |p| ffi::set_long_option(p, opt)) as u8
}

/// `Solver.isValidConfiguration (opt : @& String) : Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_is_valid_configuration(opt: Obj) -> u8 {
    ffi::is_valid_configuration(string(opt)) as u8
}

/// `Solver.configure (s : @& Solver) (opt : @& String) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_configure(s: Obj, opt: Obj) -> u8 {
    let opt = string(opt);
    with_solver(s, |p| ffi::configure(p, opt)) as u8
}

/// `Solver.optimize (s : @& Solver) (val : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_optimize(s: Obj, val: u32) -> Obj {
    with_solver(s, |p| ffi::optimize(p, to_lit(val)));
    unit()
}

/// `Solver.limit (s : @& Solver) (limit : @& String) (val : Int32) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_limit(s: Obj, limit: Obj, val: u32) -> u8 {
    let limit = string(limit);
    with_solver(s, |p| ffi::limit(p, limit, to_lit(val))) as u8
}

/// `Solver.isValidLimit (s : @& Solver) (limit : @& String) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_is_valid_limit(s: Obj, limit: Obj) -> u8 {
    let limit = string(limit);
    with_solver(s, |p| ffi::is_valid_limit(p, limit)) as u8
}

/// `Solver.active (s : @& Solver) : BaseIO Int32`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_active(s: Obj) -> u32 {
    to_int32(with_solver(s, |p| ffi::active(p)))
}

/// `Solver.redundant (s : @& Solver) : BaseIO Int64`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_redundant(s: Obj) -> u64 {
    to_int64(with_solver(s, |p| ffi::redundant(p)))
}

/// `Solver.irredundant (s : @& Solver) : BaseIO Int64`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_irredundant(s: Obj) -> u64 {
    to_int64(with_solver(s, |p| ffi::irredundant(p)))
}

/// `Solver.simplify (s : @& Solver) (rounds : Int32) : BaseIO Status`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_simplify(s: Obj, rounds: u32) -> u8 {
    to_status(with_solver(s, |p| ffi::simplify(p, to_lit(rounds))))
}

/// `Solver.terminate (s : @& Solver) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_terminate(s: Obj) -> Obj {
    with_solver(s, |p| ffi::terminate(p));
    unit()
}

/// `Solver.frozen (s : @& Solver) (lit : Int32) : BaseIO Bool`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_frozen(s: Obj, lit: u32) -> u8 {
    with_solver(s, |p| ffi::frozen(p, to_lit(lit))) as u8
}

/// `Solver.freeze (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_freeze(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::freeze(p, to_lit(lit)));
    unit()
}

/// `Solver.melt (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_melt(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::melt(p, to_lit(lit)));
    unit()
}

/// `Solver.fixed (s : @& Solver) (lit : Int32) : BaseIO Int32`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_fixed(s: Obj, lit: u32) -> u32 {
    to_int32(with_solver(s, |p| ffi::fixed(p, to_lit(lit))))
}

/// `Solver.phase (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_phase(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::phase(p, to_lit(lit)));
    unit()
}

/// `Solver.unphase (s : @& Solver) (lit : Int32) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_unphase(s: Obj, lit: u32) -> Obj {
    with_solver(s, |p| ffi::unphase(p, to_lit(lit)));
    unit()
}

/// `Solver.conclude (s : @& Solver) : BaseIO Unit`.
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_conclude(s: Obj) -> Obj {
    with_solver(s, |p| ffi::conclude(p));
    unit()
}

/// `Solver.usage : IO Unit`. cadical-sys compiles CaDiCaL with `QUIET`, which leaves its
/// printing out: this prints nothing (spec 028 DEC-3).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_usage() -> Obj {
    ffi::usage();
    io_unit()
}

/// `Solver.configurations : IO Unit` (prints nothing: see `lean_cadical_solver_usage`).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_configurations() -> Obj {
    ffi::configurations();
    io_unit()
}

/// `Solver.statistics (s : @& Solver) : IO Unit` (prints nothing: see
/// `lean_cadical_solver_usage`).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_statistics(s: Obj) -> Obj {
    with_solver(s, |p| ffi::statistics(p));
    io_unit()
}

/// `Solver.resources (s : @& Solver) : IO Unit` (prints nothing: see
/// `lean_cadical_solver_usage`).
#[unsafe(no_mangle)]
pub extern "C" fn lean_cadical_solver_resources(s: Obj) -> Obj {
    with_solver(s, |p| ffi::resources(p));
    io_unit()
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_rt::lean::lean_dec_ref;

    fn lit(l: i32) -> u32 {
        l as u32
    }

    /// spec 028 FR5, DEC-3: Lean's bindings, ported over cadical-sys's CaDiCaL 2.1.2, answer as
    /// Lean's own (the answers of Lean v4.36.0's binary on tests/lean/runtime/cadical_api.lean):
    /// the signature, a satisfiable problem's model, an assumption's failure, an inconsistent
    /// problem, and the solver's deletion by its external object's finalizer.
    #[test]
    fn the_bindings_answer_as_lean_s() {
        let sig = lean_cadical_signature(lean_box(0));
        // SAFETY: the signature, a fresh Lean string, read before it is released.
        let text = unsafe { CStr::from_ptr(lean_string_cstr(sig) as *const c_char) };
        let name = format!("cadical-{}", slean_base::lean_release::CADICAL);
        assert_eq!(text.to_str(), Ok(&*name));
        // SAFETY: the string's only reference.
        unsafe { lean_dec_ref(sig) };

        let s = lean_cadical_solver_new();
        assert_eq!(lean_cadical_solver_state(s), 2); // CONFIGURING
        assert_eq!(lean_cadical_solver_vars(s), 0);
        // (x1 ∨ x2) ∧ ¬x1 ∧ (x2 ∨ x3 ∨ ¬x4)
        for l in [1, 2, 0, -1, 0, 2, 3, -4, 0] {
            lean_cadical_solver_add(s, lit(l));
        }
        lean_cadical_solver_resize(s, 6);
        lean_cadical_solver_freeze(s, 3);
        assert_eq!(lean_cadical_solver_vars(s), 6);
        assert_eq!(lean_cadical_solver_frozen(s, 3), 1);
        assert_eq!(lean_cadical_solver_frozen(s, 4), 0);
        assert_eq!(lean_cadical_solver_solve(s), 0); // satisfiable
        assert_eq!(lean_cadical_solver_status(s), 0);
        assert_eq!(lean_cadical_solver_val(s, 1) as i32, -1);
        assert_eq!(lean_cadical_solver_val(s, 2) as i32, 2);
        assert_eq!(lean_cadical_solver_fixed(s, 1) as i32, -1);
        assert_eq!(lean_cadical_solver_irredundant(s), 1);
        lean_cadical_solver_assume(s, 1);
        assert_eq!(lean_cadical_solver_solve(s), 1); // unsatisfiable
        assert_eq!(lean_cadical_solver_failed(s, 1), 1);
        // SAFETY: the solver's only reference: its finalizer deletes it.
        unsafe { lean_dec_ref(s) };

        let t = lean_cadical_solver_new();
        for l in [1, 0, -1, 0] {
            lean_cadical_solver_add(t, lit(l));
        }
        assert_eq!(lean_cadical_solver_solve(t), 1);
        assert_eq!(lean_cadical_solver_inconsistent(t), 1);
        // SAFETY: as above.
        unsafe { lean_dec_ref(t) };
    }

    /// spec 028 DEC-3: the options cadical-sys's `QUIET` build leaves out are accepted as Lean's
    /// CaDiCaL accepts them (`bv_decide` passes `--quiet`), in their ranges only.
    #[test]
    fn quiet_options_are_accepted_as_lean_s_cadical_accepts_them() {
        for a in [
            "--quiet",
            "--no-quiet",
            "--quiet=0",
            "--quiet=1",
            "--quiet=true",
            "--verbose=3",
        ] {
            assert!(crate::quiet_option(a), "{a}");
        }
        for a in [
            "--quiet=2",
            "--verbose=4",
            "--quiets",
            "-q",
            "quiet",
            "--no-quiet=1",
            "--lrat",
        ] {
            assert!(!crate::quiet_option(a), "{a}");
        }
        assert_eq!(crate::quiet_option_value("verbose", 2), Some(true));
        assert_eq!(crate::quiet_option_value("quiet", 2), Some(false));
        assert_eq!(crate::quiet_option_value("phase", 0), None);
    }

    /// The closure `fun _ => pure true` (`BaseIO Bool` applied to the world): a terminator that
    /// always stops.
    unsafe extern "C-unwind" fn always(_world: Obj) -> Obj {
        lean_box(1)
    }

    /// The closure `fun _ => pure false`.
    unsafe extern "C-unwind" fn never(_world: Obj) -> Obj {
        lean_box(0)
    }

    /// spec 028 DEC-3: `Solver.solveWithTerminator` (Lean v4.37) asks the closure while it searches:
    /// one that always says stop leaves a hard problem unknown, one that never does lets it end.
    #[test]
    fn the_terminator_asks_the_closure() {
        // Random 3-SAT at the threshold, 200 variables: well past CaDiCaL's first terminator check.
        let mut random = slean_base::random::Random::new(7);
        let mut next = move || random.bits() as u32;
        let solve = |f: unsafe extern "C-unwind" fn(Obj) -> Obj, next: &mut dyn FnMut() -> u32| {
            let s = lean_cadical_solver_new();
            for _ in 0..852 {
                for _ in 0..3 {
                    let v = (next() % 200 + 1) as i32;
                    lean_cadical_solver_add(s, lit(if next() % 2 == 0 { v } else { -v }));
                }
                lean_cadical_solver_add(s, 0);
            }
            // SAFETY: a closure of arity 1 over no captures, released after the solve.
            let c = unsafe { slean_rt::lean::lean_alloc_closure(f as *mut c_void, 1, 0) };
            let status = lean_cadical_solver_solve_with_terminator(s, c);
            // SAFETY: the closure's and the solver's only references.
            unsafe {
                lean_dec_ref(c);
                lean_dec_ref(s);
            }
            status
        };
        assert_eq!(solve(always, &mut next), 2); // unknown: terminated
        assert_ne!(solve(never, &mut next), 2);
    }

    /// spec 028 DEC-3: `Lean.Cadical.Internal.Status`'s constructor for CaDiCaL's codes.
    #[test]
    fn statuses_are_lean_s_constructors() {
        assert_eq!([to_status(10), to_status(20), to_status(0)], [0, 1, 2]);
    }
}
