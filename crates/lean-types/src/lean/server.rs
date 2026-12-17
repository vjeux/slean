//! Lean module `Lean.Server`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod async_list;
pub mod code_actions;
pub mod completion;
pub mod file_source;
pub mod file_worker;
pub mod go_to;
pub mod info_utils;
pub mod logging;
pub mod protocol_overview;
pub mod references;
pub mod request_cancellation;
pub mod requests;
pub mod rpc;
pub mod server_task;
pub mod snapshots;
pub mod test;
pub mod utils;
pub mod watchdog;
