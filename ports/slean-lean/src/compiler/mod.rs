//! Lean's compiler (`src/Lean/Compiler`: LCNF, IR, code generation), ported to Rust on lean-obj's
//! safe API and lean-types' views, with byte-identical output (SAFETY.md tier 3;
//! owner: IR). One Rust file per Lean file. Each ported declaration's C entry is its function's
//! `#[lean_export]` attribute (spec 016).

#![forbid(unsafe_code)]

pub mod lcnf {
    pub mod alpha_eqv;
    pub mod arena;
    pub mod aux_decl_cache;
    pub mod base_types;
    pub mod basic;
    pub mod basic_generic;
    pub mod basic_ports;
    pub mod bind;
    pub mod casts;
    pub mod check;
    pub mod closure;
    pub(crate) mod code_form;
    pub mod compatible_types;
    pub mod compiler_m;
    pub mod compiler_m_ports;
    pub mod computing;
    pub mod config_options;
    pub mod constant_fold;
    pub mod constant_fold_tables;
    pub mod copies;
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
    pub mod names_here;
    pub mod one_object;
    pub mod overlay;
    pub mod own_types;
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

    pub mod to_lcnf;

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
pub mod config_options_startup;
pub mod constant_fold_startup;
pub mod elim_dead_branches_startup;
pub mod lcnf_trace_startup;
pub mod main_startup;
pub mod mono_types_startup;
pub mod passes_startup;
pub mod phase_ext_startup;
pub mod spec_info_startup;

/// A closed term of Lean's compiled code whose identity can reach saved data (a binder name's
/// prefix in an LCNF declaration, spec 023 FR70): one object per site, shared by every call, as the
/// compiled C has one static object per closed term. (`.olean` files share constructor objects by
/// address, not by contents.)
macro_rules! closed {
    ($ty:ty, $init:expr) => {{
        static CELL: crate::sync::OnceLock<lean_obj::Shared<$ty>> = crate::sync::OnceLock::new();
        CELL.get_or_init(|| lean_obj::Shared::new($init))
            .get()
            .clone()
    }};
}
pub(crate) use closed;

/// `unreachable!` in a monad whose `Inhabited` default is `pure default`, for a `Unit`: the report.
pub(crate) fn unreachable_unit(decl: &str, module: &str, line: u32, col: u32) {
    let unit = lean_obj::Obj::boxed(0);
    let _ = panic_at(
        unit,
        decl,
        module,
        line,
        col,
        "unreachable code has been reached",
    );
}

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
    lean_types::externs::init::prelude::panic_core(
        &Inhabited::mk(default),
        lean_obj::LString::new(&format!("PANIC at {decl} {module}:{line}:{col}: {msg}")),
    )
}
