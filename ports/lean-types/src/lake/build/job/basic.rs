//! Lean module `Lake.Build.Job.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.Job")]
pub struct Job<T0> {
    task: lean_obj::Obj,
    kind: crate::lake::build::data::OptDataKind<T0>,
    caption: lean_obj::LString,
    optional: bool,
}

#[lean_obj::lean_enum("Lake.JobAction")]
#[derive(LeanRepr, LeanInhabited, LeanOrd)]
#[lean(default = crate::lake::build::job::basic::JobAction::Unknown)]
pub enum JobAction {
    Unknown,
    Reuse,
    Replay,
    Unpack,
    Fetch,
    Build,
}

#[lean_obj::lean_struct("Lake.JobState")]
#[derive(LeanInhabited)]
#[lean(default = <JobState as JobStateApi>::mk(<crate::lake::util::log::Log as crate::lake::util::log::LogApi>::mk(lean_obj::LArray::from_vec(vec![])), crate::lake::build::job::basic::JobAction::Unknown, false, false, <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), <crate::List<crate::lake::build::trace::BuildTrace> as crate::ListApi<_>>::nil(), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), lean_obj::Nat::from_u64(0)))]
pub struct JobState {
    log: crate::lake::util::log::Log,
    #[lean(scalar = u8)]
    action: JobAction,
    wants_rebuild: bool,
    canceled: bool,
    trace: crate::lake::build::trace::BuildTrace,
    build_time: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Job<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct JobState;
}
