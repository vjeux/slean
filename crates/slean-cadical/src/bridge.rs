//! The cxx bridge of slean-cadical's calls into CaDiCaL's C++ API (spec 028 DEC-3): the `ffi`
//! surface Lean's bindings ([`crate::binding`]) and the command-line application ([`crate::app`])
//! use. The C++ side, `slean_cadical_bridge.hpp`, is written by the build script, which compiles it
//! against the CaDiCaL that cadical-sys compiles (3.0.1, the solver Lean v4.37.0 links). Its types
//! are aliases in the `slean_cadical` namespace, so its cxx glue never collides with cadical-sys's
//! own bridge over the same C++ class.

#[cxx::bridge(namespace = "slean_cadical")]
pub mod ffi {
    unsafe extern "C++" {
        include!("slean_cadical_bridge.hpp");

        type Solver;
        type Terminator;

        pub fn constructor() -> UniquePtr<Solver>;
        pub fn signature() -> String;
        pub fn version() -> String;

        pub fn add(solver: &mut UniquePtr<Solver>, literal: i32);
        pub fn clause6(solver: &mut UniquePtr<Solver>, v: &[i32]);
        pub fn inconsistent(solver: &mut UniquePtr<Solver>) -> bool;
        pub fn assume(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn solve(solver: &mut UniquePtr<Solver>) -> i32;
        pub fn val(solver: &mut UniquePtr<Solver>, lit: i32) -> i32;
        pub fn flip(solver: &mut UniquePtr<Solver>, lit: i32) -> bool;
        pub fn flippable(solver: &mut UniquePtr<Solver>, lit: i32) -> bool;
        pub fn failed(solver: &mut UniquePtr<Solver>, lit: i32) -> bool;
        pub fn constrain(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn constraint_failed(solver: &mut UniquePtr<Solver>) -> bool;
        pub fn lookahead(solver: &mut UniquePtr<Solver>) -> i32;
        pub fn reset_assumptions(solver: &mut UniquePtr<Solver>);
        pub fn reset_constraint(solver: &mut UniquePtr<Solver>);
        pub fn state(solver: &UniquePtr<Solver>) -> i32;
        pub fn status(solver: &UniquePtr<Solver>) -> i32;
        pub fn vars(solver: &mut UniquePtr<Solver>) -> i32;
        pub fn resize(solver: &mut UniquePtr<Solver>, min_max_var: i32);

        pub fn is_valid_option(name: String) -> bool;
        pub fn is_preprocessing_option(name: String) -> bool;
        pub fn is_valid_long_option(arg: String) -> bool;
        pub fn get(solver: &mut UniquePtr<Solver>, name: String) -> i32;
        pub fn set(solver: &mut UniquePtr<Solver>, name: String, val: i32) -> bool;
        pub fn set_long_option(solver: &mut UniquePtr<Solver>, arg: String) -> bool;
        pub fn is_valid_configuration(name: String) -> bool;
        pub fn configure(solver: &mut UniquePtr<Solver>, name: String) -> bool;
        pub fn optimize(solver: &mut UniquePtr<Solver>, val: i32);
        pub fn limit(solver: &mut UniquePtr<Solver>, arg: String, val: i32) -> bool;
        pub fn is_valid_limit(solver: &mut UniquePtr<Solver>, arg: String) -> bool;
        pub fn active(solver: &UniquePtr<Solver>) -> i32;
        pub fn redundant(solver: &UniquePtr<Solver>) -> i64;
        pub fn irredundant(solver: &UniquePtr<Solver>) -> i64;
        pub fn simplify(solver: &mut UniquePtr<Solver>, rounds: i32) -> i32;
        pub fn terminate(solver: &mut UniquePtr<Solver>);
        pub fn frozen(solver: &UniquePtr<Solver>, lit: i32) -> bool;
        pub fn freeze(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn melt(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn fixed(solver: &UniquePtr<Solver>, lit: i32) -> i32;
        pub fn phase(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn unphase(solver: &mut UniquePtr<Solver>, lit: i32);
        pub fn conclude(solver: &mut UniquePtr<Solver>);
        pub fn usage();
        pub fn configurations();
        pub fn statistics(solver: &mut UniquePtr<Solver>);
        pub fn resources(solver: &mut UniquePtr<Solver>);

        #[allow(clippy::missing_safety_doc)]
        pub unsafe fn new_terminator(
            s: *mut u8,
            terminate: unsafe fn(*mut u8) -> bool,
        ) -> UniquePtr<Terminator>;
        pub fn connect_terminator(
            solver: &mut UniquePtr<Solver>,
            terminator: &mut UniquePtr<Terminator>,
        );
        pub fn disconnect_terminator(solver: &mut UniquePtr<Solver>);
    }
}
