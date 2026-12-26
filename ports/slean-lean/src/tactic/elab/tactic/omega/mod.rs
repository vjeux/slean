//! `Lean.Elab.Tactic.Omega.*`: `omega` runs on the engine (`slean_meta_arena::omega`). Here are its entry, what it says where it
//! fails, and what compiled code calls by name.

pub mod core;
mod failed;
pub(crate) use failed::failed;
pub mod frontend;
pub mod min_nat_abs;
pub mod omega_m;
