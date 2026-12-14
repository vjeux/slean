//! `Lean.Meta.Sym` (`src/Lean/Meta/Sym`), ported to Rust on lean-obj's safe API, lean-types'
//! views and lean-containers (PORT-DESIGN.md, SAFETY.md tier 3; owner: kernel-perf). One Rust
//! file per Lean file, one function per definition. Module paths mirror Lean's below
//! `Lean.Meta.Sym`: the port of `Lean.Meta.Sym.Arith.Poly` is [`arith::poly`]. Ported
//! declarations are listed in `ports.txt` (`ports.pending.txt` until their batch's landing
//! gate); `cargo xtask abi-gen --exports` generates their C entries in `gen/exports.rs` as
//! `lean_obj::export!` invocations. `SLEAN_RUST` switches a port off and `SLEAN_RUST_CHECK`
//! cross-checks it against the original.

#![forbid(unsafe_code)]
#![allow(non_upper_case_globals)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-sym.rs";);

pub mod init_globals;
pub mod sym_m_startup;
pub mod sym_simp_register_command;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-sym.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-sym.rs";);
pub mod meta_startup;

pub mod abstract_s;
// spec 036 FR4: v4.37 declarations the ported code calls through their compiled originals.
slean_version::if_ge_4_37! {
    pub mod v437;
}
pub mod alpha_share_builder;
pub mod alpha_share_common_safe;
pub mod apply;
pub mod arith;
// spec 036 FR4: held on <= v4.34 and >= v4.37 (ports-compat.txt).
slean_version::if_ge_4_35! {
    slean_version::if_lt_4_37! {
        pub mod bv_decide;
    }
}
slean_version::if_ge_4_36! {
    pub mod cadical;
}
pub mod canon;
// v4.35's compatibility entries (BVDecide on SymM, DSimp.zetaDelta): <= v4.34 holds those ports.
slean_version::if_ge_4_35! {
    pub mod compat_entries;
}
pub mod d_simp;
pub mod elab;
pub mod eta;
pub mod expr_match;
pub mod expr_ptr;
pub mod grind;
pub mod infer_type;
pub mod instantiate_mvars_s;
pub mod instantiate_s;
pub mod intro;
pub mod is_class;
pub mod let_to_have;
pub mod lift_let;
pub mod lit_values;
pub mod loose_bvars_s;
pub mod max_fvar;
pub mod names;
pub mod offset;
pub mod options_startup;
pub mod pattern;
pub mod proof_inst_info;
pub mod reduce;
pub mod replace_s;
pub mod selftest;
pub mod simp;
pub mod sym_m;
pub mod sym_startup;
pub mod synth_instance;
pub mod trace_startup;
pub mod util;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();
    v.extend(selftest::probes());
    v
}

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-sym.rs";);
