//! Lean module `Lean`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod add_decl;
pub mod attributes;
pub mod auto_decl;
pub mod aux_recursor;
pub mod builtin_doc_attr;
pub mod cadical;
pub mod class;
pub mod compacted_region;
pub mod compiler;
pub mod const_map;
pub mod const_trie;
pub mod core_m;
pub mod data;
pub mod decl_keyed_map;
pub mod declaration;
pub mod declaration_range;
pub mod def_eq_attrib;
pub mod deprecated_module;
pub mod doc_string;
pub mod elab;
pub mod env_extension;
pub mod environment;
pub mod error_explanation;
pub mod exception;
pub mod expr;
pub mod extra_mod_uses;
pub mod fmt;
pub mod head_index;
pub mod hygiene;
pub mod identifier_suggestion;
pub mod importing_flag;
pub mod internal_exception_id;
pub mod keyed_decls_attribute;
pub mod label_attribute;
pub mod language;
pub mod level;
pub mod library_suggestions;
pub mod linter;
pub mod load_dynlib;
pub mod local_context;
pub mod log;
pub mod message;
pub mod meta;
pub mod metavar_context;
pub mod modifiers;
pub mod monad_env;
pub mod namespace;
pub mod original_const_kind;
pub mod parser;
pub mod parser_compiler;
pub mod postprocess_traces;
pub mod pretty_printer;
pub mod private_name;
pub mod proj_fns;
pub mod reducibility_attrs;
pub mod replay;
pub mod reserved_name_action;
pub mod resolve_name;
pub mod runtime;
pub mod scoped_env_extension;
pub mod server;
pub mod setup;
pub mod shell;
pub mod structure;
pub mod sub_expr;
pub mod syntax;
pub mod to_expr;
pub mod to_level;
pub mod util;
pub mod widget;
