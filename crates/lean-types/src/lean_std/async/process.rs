//! Lean module `Std.Async.Process`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// `Std.IO.Process.PId`, represented by its field `toUInt64`.
pub type PId = u64;

#[lean_obj::lean_struct("Std.IO.Process.ResourceUsageStats")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Repr), skip(Inhabited))]
#[lean(default = <ResourceUsageStats as ResourceUsageStatsApi>::mk(<crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), <crate::lean_std::time::internal::unit_val::UnitVal as crate::lean_std::time::internal::unit_val::UnitValApi>::mk(lean_obj::Int::from_i64(0)), 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64))]
#[lean(reprfield = "cpuUserTime", get = cpu_user_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "cpuSystemTime", get = cpu_system_time, inst = "Std.Time.Millisecond.instReprOffset")]
#[lean(reprfield = "peakResidentSetSizeKb", get = peak_resident_set_size_kb)]
#[lean(reprfield = "sharedMemorySizeKb", get = shared_memory_size_kb)]
#[lean(reprfield = "unsharedDataSizeKb", get = unshared_data_size_kb)]
#[lean(reprfield = "unsharedStackSizeKb", get = unshared_stack_size_kb)]
#[lean(reprfield = "minorPageFaults", get = minor_page_faults)]
#[lean(reprfield = "majorPageFaults", get = major_page_faults)]
#[lean(reprfield = "swapOperations", get = swap_operations)]
#[lean(reprfield = "blockInputOps", get = block_input_ops)]
#[lean(reprfield = "blockOutputOps", get = block_output_ops)]
#[lean(reprfield = "messagesSent", get = messages_sent)]
#[lean(reprfield = "messagesReceived", get = messages_received)]
#[lean(reprfield = "signalsReceived", get = signals_received)]
#[lean(reprfield = "voluntaryContextSwitches", get = voluntary_context_switches)]
#[lean(reprfield = "involuntaryContextSwitches", get = involuntary_context_switches)]
pub struct ResourceUsageStats {
    cpu_user_time: crate::lean_std::time::internal::unit_val::UnitVal,
    cpu_system_time: crate::lean_std::time::internal::unit_val::UnitVal,
    peak_resident_set_size_kb: u64,
    shared_memory_size_kb: u64,
    unshared_data_size_kb: u64,
    unshared_stack_size_kb: u64,
    minor_page_faults: u64,
    major_page_faults: u64,
    swap_operations: u64,
    block_input_ops: u64,
    block_output_ops: u64,
    messages_sent: u64,
    messages_received: u64,
    signals_received: u64,
    voluntary_context_switches: u64,
    involuntary_context_switches: u64,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ResourceUsageStats;
}
