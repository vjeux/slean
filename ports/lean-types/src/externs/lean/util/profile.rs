lean_obj::import! {
    /// `Lean.profileit`
    #[slot]
    pub fn profileit<T0: lean_obj::Value>(category1: &lean_obj::LString, opts2: &lean_types::lean::data::options::Options, r_fn3: lean_obj::Obj, decl4: lean_types::init::prelude::Name) -> T0 = "lean_profileit";
    /// `Lean.displayCumulativeProfilingTimes`
    #[slot]
    pub fn display_cumulative_profiling_times() -> lean_obj::Obj = "lean_display_cumulative_profiling_times";
    /// `_private.Lean.Util.Profile.0.Lean.get_profiler`
    #[slot]
    pub fn get_profiler(o0: &lean_types::lean::data::options::Options) -> bool = "lean_get_profiler";
}
