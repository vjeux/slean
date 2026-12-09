//! Lean's Lean/Data and Lean/Util modules ported to Rust on lean-obj's safe API, lean-types' views
//! and lean-containers (PORT-DESIGN.md, SAFETY.md tier 3; owner: olean/db). One Rust file per Lean
//! file, under the Lean path (`Lean/Data/PersistentHashMap.lean` is `data/persistent_hash_map.rs`).
//! Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports` generates their
//! C entries in `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod data;
pub mod monad;
pub mod util;
pub mod vocab;

#[path = "gen/exports.rs"]
pub mod exports;
