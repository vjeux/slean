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
pub mod specializations;
pub mod util;
pub mod vocab;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-data.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-data.rs";);

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-data.rs";);
pub mod options_startup;
pub mod rec_depth_profile_startup;
pub mod stored_traces_startup;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-data.rs";);
pub mod inst_lambdas;
