//! Lean's own `Lean.*` modules ported to Rust (spec 002 FR32, DEC-17): one crate with a module
//! per area, as Lean's source tree is one package. Each module names the Lean files it ports.

#![forbid(unsafe_code)]

// Generated code names the crate from outside and inside alike.
extern crate self as slean_lean;

pub mod compiler;
pub mod compiler_ir;
pub mod core;
pub mod data;
pub mod doc;
pub mod elab;
pub mod elab_decl;
pub mod env;
pub mod grammar;
pub mod grind;
pub mod meta;
pub mod meta_match;
pub mod parser;
pub mod pp;
pub mod reuse;
pub mod server;
pub mod session;
pub mod simp;
pub mod sym;
pub mod tactic;
pub mod tactic_do;
pub mod tactic_meta;

/// Every port's exported symbols, referenced from the binary so the linker keeps them (with them,
/// their Rust entries for `import!` sites: static link-section data, spec 016 FR26), and the
/// start-up registration that must run before Lean's initializers: the configuration engine of
/// the `declare_config_elab` ports, before `Lean.Elab.ConfigEval.Types`' initializer port (the
/// other registration) runs. One call per binary: the ported crates are one crate (spec 002 FR32),
/// whose 20 former crates' `entry_points()` each called this crate's whole list (and registered
/// its 17,000 slots again) after the merge.
pub fn entry_points() -> Vec<*const ()> {
    crate::core::config_elab::register(crate::elab::config_eval::engine::elab_config_plain);
    let mut v = crate::exports::entry_points();
    v.extend(crate::meta::level_params::hook_entries::entry_points());
    v.extend(crate::elab_decl::selftest::probes());
    v.extend(crate::sym::selftest::probes());
    v.extend(crate::tactic::selftest::probes());
    v.extend(crate::pp::selftest::probes());
    v
}

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived/mod.rs"]
pub mod derived;
#[path = "gen/exports.rs"]
pub mod exports;
#[path = "gen/constants.rs"]
pub mod gen_constants;
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
