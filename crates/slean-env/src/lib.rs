//! Lean's environment extensions ported to Rust on lean-obj's safe API, lean-types' views and
//! lean-containers (PORT-DESIGN.md, SAFETY.md tier 3; owner: olean/db). One Rust file per Lean
//! file. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod env_extension;
pub mod environment;
pub mod hygiene;
pub mod internal_exception_id;
pub mod scoped_env_extension;

#[path = "gen/exports.rs"]
pub mod exports;
