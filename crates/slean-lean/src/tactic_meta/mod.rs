//! Lean's functional induction principles, the `cbv` evaluator, `try?` and its "Try this"
//! suggestions (`src/Lean/Meta/Tactic/FunInd.lean`, `Cbv/`, `Try/`, `TryThis.lean`,
//! `IndependentOf.lean`; `src/Lean/Elab/Tactic/Try.lean`, `AutoTry.lean`), ported to Rust over
//! lean-types and lean-obj (PORT-DESIGN.md, SAFETY.md; owner: tactic-meta).
//! One Rust file per Lean file, one function per definition, same names and order. Ported
//! declarations are listed in `ports.txt`; `cargo xtask abi-gen --exports` generates their C
//! entries in `gen/exports.rs`.

#![forbid(unsafe_code)]

pub mod cbv_try_startup;
pub mod elab;
pub mod ext;
pub mod helpers;
pub mod meta;
pub mod meta_startup;
pub mod quote;
// spec 036 FR4: Parser.Tactic.Doc's attribute initFns are held on v4.37 (their lambdas were renumbered there).
slean_version::if_lt_4_37! {
    pub mod tactic_doc_attrs;
}
pub mod try_startup;
/// slean-parser's port of `Lean.Parser.Tactic.Doc`, whose entries this crate holds with the
/// module's attributes (one export block per module).
pub use crate::parser::safe::tactic_doc as parser_tactic_doc;

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    crate::exports::entry_points()
}

/// Builds every port's closed terms once (each module's `init`). The exports call it first.
pub fn init_ports() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        crate::tactic::init_ports();
    });
}

pub mod auto_try_startup;
pub mod deriving_type_name;

// Lean's grind tactic frontend, merged from the former slean-grind-elab crate (spec 016 FR58).
// spec 036: every port is held on <= v4.35 and >= v4.37 (ports-compat.txt), the compiled
// originals run there; it is built on v4.36 only.
slean_version::if_ge_4_36! {
slean_version::if_lt_4_37! {
pub mod grind_elab;
}
}
pub mod options_startup;
