//! Lean module `Lean.Data`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod array;
pub mod assoc_list;
pub mod budgeted_cache;
pub mod declaration_range;
pub mod edit_distance;
pub mod format;
pub mod fuzzy_matching;
pub mod html;
pub mod iterators;
pub mod json;
pub mod json_rpc;
pub mod kv_map;
pub mod l_bool;
pub mod l_option;
pub mod lsp;
pub mod markdown;
pub mod name;
pub mod name_map;
pub mod name_trie;
pub mod open_decl;
pub mod options;
pub mod persistent_array;
pub mod persistent_hash_map;
pub mod persistent_hash_set;
pub mod position;
pub mod pp_context;
pub mod prefix_tree;
pub mod r_array;
pub mod rb_map;
pub mod rb_tree;
pub mod s_map;
pub mod s_set;
pub mod trie;
pub mod union_find;
