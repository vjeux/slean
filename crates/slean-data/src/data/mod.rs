//! Lean/Data.

pub mod array;
pub mod assoc_list;
pub mod edit_distance;
pub mod format_startup;
pub mod fuzzy_matching;
slean_version::if_ge_4_36! {
    pub mod html;
    pub mod html_elab;
    pub mod html_syntax;
}
pub mod json;
pub mod json_elab;
pub mod json_from_to;
pub mod json_parse;
pub mod json_rpc;
pub mod kv_map;
pub mod l_bool;
pub mod l_option;
pub mod lsp;
pub mod lsp_ipc;
pub mod lsp_language_features;
pub mod lsp_utf16;
pub mod name;
pub mod name_map;
pub mod name_trie;
pub mod open_decl;
pub mod options;
pub mod persistent_array;
pub mod persistent_hash_map;
pub mod persistent_hash_map_iter;
pub mod persistent_hash_set;
pub mod position;
pub mod prefix_tree;
pub mod rarray;
pub mod rb_map;
pub mod rb_tree;
pub mod s_map;
pub mod s_set;
pub mod stream_io;
pub mod trie;
