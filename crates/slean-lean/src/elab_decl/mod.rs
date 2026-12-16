//! Lean's declaration elaborators, ported to safe Rust over lean-types and lean-obj
//! (PORT-DESIGN.md, SAFETY.md tier 3; owner: elab-decl): `structure` and `inductive` commands and
//! their mutual-inductive framework (`src/Lean/Elab/Structure.lean`, `Inductive.lean`,
//! `MutualInductive.lean`), computed fields (`ComputedFields.lean`) and pattern variables
//! (`PatternVar.lean`). One Rust file per Lean file, one function per definition, same names and
//! order. Ported declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports`
//! generates their C entries in `gen/exports.rs`. Definitions that build syntax with quotations
//! and derived instances stay compiled; monad-generic helpers run on their callers' dictionaries.

#![forbid(unsafe_code)]

pub mod coinductive;
pub mod compat_entries;
pub mod computed_fields;
pub mod idbg;
pub mod inductive;
pub mod mutual_inductive;
pub mod pattern_var;
pub mod selftest;
pub mod structure;
#[allow(dead_code)]
pub(crate) mod term;
#[allow(dead_code)]
pub(crate) mod util;
pub mod util_commands;

// Lean's `do`-notation elaborator (`src/Lean/Elab/Do`, `src/Lean/Elab/BuiltinDo`), merged from the
// former slean-elab-do crate (spec 016 FR58). spec 036 FR4: v4.33/v4.34 run their compiled `do`
// elaborator whole (abi-gen exports none of its ports there: v4.35 reworked it), so these modules
// are only built from v4.35.
slean_version::if_ge_4_35! {
pub mod dm;
pub mod quote;
pub mod do_ {
    pub mod basic;
    pub mod control;
    pub mod forward_syntax;
    pub mod infer_control_info;
    pub mod legacy;
    pub mod pattern_var;
    pub mod switch;
}
pub mod builtin_do {
    pub mod basic;
    #[path = "for_.rs"]
    pub mod r#for;
    pub mod forward;
    #[path = "if_.rs"]
    pub mod r#if;
    pub mod jump;
    #[path = "let_.rs"]
    pub mod r#let;
    #[path = "match_.rs"]
    pub mod r#match;
    pub mod match_expr;
    pub mod misc;
    pub mod repeat;
    pub mod try_catch;
}
pub mod do_options_startup;
pub mod do_trace_startup;
}

pub mod attr_startup;
pub mod options_startup;
pub mod trace_startup;

/// Every port's exported symbols, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = crate::exports::entry_points();
    v.extend(selftest::probes());
    v
}
