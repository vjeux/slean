//! Lean's Lean/Data and Lean/Util modules ported to Rust on lean-obj's safe API, lean-types' views
//! and lean-containers (PORT-DESIGN.md, SAFETY.md tier 3; owner: olean/db). One Rust file per Lean
//! file, under the Lean path (`Lean/Data/PersistentHashMap.lean` is `data/persistent_hash_map.rs`).
//! Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports` generates their
//! C entries in `gen/exports.rs` as `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod data;
pub mod derive_rt;
pub mod doc_string_types;
pub mod monad;
pub mod names;
pub mod panic;
pub mod postprocess_traces;
pub mod util;
pub mod vocab;

#[path = "gen/exports.rs"]
pub mod exports;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;
pub mod options_startup;
pub mod rec_depth_profile_startup;
pub mod stored_traces_startup;

#[path = "gen/constants.rs"]
pub mod gen_constants;
pub mod inst_lambdas;
