lean_obj::import! {
    /// `Lean.Cadical.Internal.Solver.terminate`
    #[slot]
    pub fn terminate(s0: &lean_obj::Obj) -> lean_obj::Obj = "lean_cadical_solver_terminate";
    /// `Lean.Cadical.Internal.Solver.resetAssumptions`
    #[slot]
    pub fn reset_assumptions(s0: &lean_obj::Obj) -> lean_obj::Obj = "lean_cadical_solver_reset_assumptions";
    /// `Lean.Cadical.Internal.Solver.solve`
    #[slot]
    pub fn solve(s0: &lean_obj::Obj) -> u8 = "lean_cadical_solver_solve";
    /// `Lean.Cadical.Internal.Solver.solveWithTerminator`
    #[slot]
    pub fn solve_with_terminator(s0: &lean_obj::Obj, should_terminate1: &lean_obj::Obj) -> u8 = "lean_cadical_solver_solve_with_terminator";
    /// `Lean.Cadical.Internal.Solver.new`
    #[slot]
    pub fn new() -> lean_obj::Obj = "lean_cadical_solver_new";
    /// `Lean.Cadical.Internal.Solver.status`
    #[slot]
    pub fn status(s0: &lean_obj::Obj) -> u8 = "lean_cadical_solver_status";
    /// `Lean.Cadical.Internal.Solver.add`
    #[slot]
    pub fn add(s0: &lean_obj::Obj, lit1: u32) -> lean_obj::Obj = "lean_cadical_solver_add";
    /// `Lean.Cadical.Internal.Solver.isValidLongOption`
    #[slot]
    pub fn is_valid_long_option(opt0: &lean_obj::LString) -> bool = "lean_cadical_solver_is_valid_long_option";
    /// `Lean.Cadical.Internal.Solver.state`
    #[slot]
    pub fn state(s0: &lean_obj::Obj) -> u16 = "lean_cadical_solver_state";
    /// `Lean.Cadical.Internal.Solver.isPreprocessingOption`
    #[slot]
    pub fn is_preprocessing_option(opt0: &lean_obj::LString) -> bool = "lean_cadical_solver_is_preprocessing_option";
    /// `Lean.Cadical.Internal.Solver.isValidConfiguration`
    #[slot]
    pub fn is_valid_configuration(opt0: &lean_obj::LString) -> bool = "lean_cadical_solver_is_valid_configuration";
    /// `Lean.Cadical.Internal.Solver.assume`
    #[slot]
    pub fn assume(s0: &lean_obj::Obj, lit1: u32) -> lean_obj::Obj = "lean_cadical_solver_assume";
    /// `Lean.Cadical.Internal.Solver.val`
    #[slot]
    pub fn val(s0: &lean_obj::Obj, lit1: u32) -> u32 = "lean_cadical_solver_val";
    /// `Lean.Cadical.Internal.Solver.isValidOption`
    #[slot]
    pub fn is_valid_option(opt0: &lean_obj::LString) -> bool = "lean_cadical_solver_is_valid_option";
    /// `Lean.Cadical.Internal.Solver.resources`
    #[slot]
    pub fn resources(s0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_cadical_solver_resources";
    /// `_private.Lean.Cadical.Internal.0.Lean.Cadical.Internal.getSignature`
    #[slot]
    pub fn get_signature(u0: lean_obj::Obj) -> lean_obj::LString = "lean_cadical_signature";
    /// `Lean.Cadical.Internal.Solver.statistics`
    #[slot]
    pub fn statistics(s0: &lean_obj::Obj) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_cadical_solver_statistics";
    /// `Lean.Cadical.Internal.Solver.setLongOption`
    #[slot]
    pub fn set_long_option(s0: &lean_obj::Obj, opt1: &lean_obj::LString) -> bool = "lean_cadical_solver_set_long_option";
    /// `Lean.Cadical.Internal.Solver.configurations`
    #[slot]
    pub fn configurations() -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> = "lean_cadical_solver_configurations";
    /// `Lean.Cadical.Internal.Solver.set`
    #[slot]
    pub fn set(s0: &lean_obj::Obj, opt1: &lean_obj::LString, val2: u32) -> bool = "lean_cadical_solver_set";
    /// `Lean.Cadical.Internal.Solver.configure`
    #[slot]
    pub fn configure(s0: &lean_obj::Obj, opt1: &lean_obj::LString) -> bool = "lean_cadical_solver_configure";
    /// `Lean.Cadical.Internal.Solver.inconsistent`
    #[slot]
    pub fn inconsistent(s0: &lean_obj::Obj) -> bool = "lean_cadical_solver_inconsistent";
    /// `Lean.Cadical.Internal.Solver.get`
    #[slot]
    pub fn get(s0: &lean_obj::Obj, opt1: &lean_obj::LString) -> u32 = "lean_cadical_solver_get";
}
