//! `Lake.Build.*`.

pub mod key;
pub mod trace;
mod trace_build;
mod trace_generic;

pub use trace_generic::entry_points as trace_entry_points;
