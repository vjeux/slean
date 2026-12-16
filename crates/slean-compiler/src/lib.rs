//! Lean's compiler (`src/Lean/Compiler`: LCNF, IR, code generation), ported to Rust on lean-obj's
//! safe API and lean-types' views, with byte-identical output (PORT-DESIGN.md, SAFETY.md tier 3;
//! owner: IR). One Rust file per Lean file. Ported declarations are listed in `ports.txt`;
//! `cargo xtask abi-gen --exports` generates their C entries in `gen/exports.rs` as
//! `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

// The unit-test binary links the runtime without Lean's compiled Init: slean-init defines the Init
// functions the runtime calls (spec 010 FR20).
#[cfg(test)]
use slean_init as _;

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-compiler.rs";);

pub mod lcnf {
    pub mod alpha_eqv;
    pub mod aux_decl_cache;
    pub mod base_types;
    pub mod basic;
    pub mod basic_generic;
    pub mod basic_ports;
    pub mod bind;
    pub mod check;
    pub mod closure;
    pub mod compatible_types;
    pub mod compiler_m;
    pub mod compiler_m_ports;
    pub mod config_options;
    pub mod constant_fold;
    pub mod constant_fold_tables;
    pub mod cse;
    pub mod decl_hash;
    pub mod depends_on;
    pub mod elim_dead;
    pub mod elim_dead_branches;
    pub mod extract_closed;
    pub mod fixed_params;
    pub mod float_let_in;
    pub mod fvar_util;
    pub mod infer_type;
    pub mod instance_lams;
    pub mod internalize;
    pub mod irrelevant;
    pub mod join_points;
    pub mod l_ctx;
    pub mod lambda_lifting;
    pub mod lctx_store;
    pub mod level;
    pub mod live_vars;
    pub mod main_decls;
    pub mod monad_dict;
    pub mod monad_scope;
    pub mod mono_types;
    pub mod overlay;
    pub mod pass_ctors;
    pub mod pass_manager;
    pub mod passes;
    pub mod phase_ext;
    pub mod pretty_printer;
    pub mod probing;
    pub mod pull_fun_decls;
    pub mod pull_let_decls;
    pub mod push_proj;
    pub mod reduce_arity;
    pub mod reduce_jp_arity;
    pub mod renaming;
    pub mod scope_m;
    pub mod simp;
    pub mod simp_case;
    pub mod spec_info;
    pub mod specialize;
    pub mod split_scc;
    pub mod struct_proj_cases;
    pub mod to_decl;
    pub mod to_expr;
    slean_version::if_ge_4_35! {
        pub mod to_lcnf;
    }
    pub mod to_mono;
    pub mod toposort;
    pub mod types;
    pub mod util;
    pub mod visibility;
    /// The impure phase and the C emitter (`Lean.Compiler.LCNF.ToImpure`, `ExplicitBoxing`,
    /// `ExplicitRC`, `EmitC`, …): compiler-ir's ports, moved from slean-compiler-ir to sit above
    /// the LCNF core they call, as Lean's module graph has them.
    pub mod impure {
        pub mod coalesce_rc;
        pub mod emit_c;
        pub mod emit_util;
        pub mod expand_reset_reuse;
        pub mod explicit_boxing;
        pub mod explicit_rc;
        pub mod infer_borrow;
        pub(crate) mod lcnf_m;
        pub mod propagate_borrow;
        pub mod reset_reuse;
        pub mod simple_ground_expr;
        pub mod to_impure;
        pub mod to_impure_type;
    }
}

/// `Lean.Compiler.IR.ToIR` and `ToIRType`: the LCNF-to-IR bridge (compiler-ir's ports).
pub mod to_ir;
pub mod to_ir_type;

pub mod aux_decl_cache_startup;
pub mod compat_entries;
pub mod config_options_startup;
pub mod constant_fold_startup;
pub mod elim_dead_branches_startup;
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-compiler.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-compiler.rs";);
pub mod lcnf_trace_startup;
pub mod main_startup;
pub mod mono_types_startup;
pub mod passes_startup;
pub mod phase_ext_startup;
pub mod spec_info_startup;

/// A closed term of Lean's compiled code whose identity can reach saved data (a binder name's
/// prefix in an LCNF declaration, spec 019 FR2): one object per site, shared by every call, as the
/// compiled C has one static object per closed term. (`.olean` files share constructor objects by
/// address, not by contents.)
macro_rules! closed {
    ($ty:ty, $init:expr) => {{
        static CELL: std::sync::OnceLock<lean_obj::Shared<$ty>> = std::sync::OnceLock::new();
        CELL.get_or_init(|| lean_obj::Shared::new($init))
            .get()
            .clone()
    }};
}
pub(crate) use closed;

/// Lean's `panic!`/`unreachable!` in a pure function (`mkPanicMessageWithDecl`): prints
/// `PANIC at {decl} {module}:{line}:{col}: {msg}` as Lean's runtime does, and returns `default`,
/// the value of the result type's `Inhabited` instance.
pub(crate) fn panic_at<T: lean_obj::Value>(
    default: T,
    decl: &str,
    module: &str,
    line: u32,
    col: u32,
    msg: &str,
) -> T {
    use lean_types::init::prelude::{Inhabited, InhabitedApi};
    lean_calls::init::prelude::panic_core(
        &Inhabited::mk(default),
        lean_obj::LString::new(&format!("PANIC at {decl} {module}:{line}:{col}: {msg}")),
    )
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-compiler.rs";);
