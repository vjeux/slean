//! Lean module `Lake.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod binder;
pub mod casing;
pub mod cli;
pub mod cycle;
pub mod date;
pub mod e_state_t;
pub mod equip_t;
pub mod error;
pub mod exit;
pub mod family;
pub mod file_path;
pub mod git;
pub mod io;
pub mod json_object;
pub mod lift;
pub mod lock;
pub mod log;
pub mod main_m;
pub mod message;
pub mod name;
pub mod native_lib;
pub mod opaque;
pub mod opaque_type;
pub mod ord_hash_set;
pub mod ordered_tag_attribute;
pub mod proc;
pub mod rb_array;
pub mod reservoir;
pub mod store;
pub mod store_insts;
pub mod string;
pub mod task;
pub mod url;
pub mod version;
