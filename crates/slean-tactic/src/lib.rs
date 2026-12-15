//! Lean's tactic framework and built-in tactics (`src/Lean/Elab/Tactic`, `src/Lean/Meta/Tactic`
//! minus Simp and Grind), ported to Rust over lean-types and lean-obj (PORT-DESIGN.md, SAFETY.md;
//! owner: tactics).
//! One Rust file per Lean file, one function per definition, same names and order.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[cfg(not(slean_non_default_abi))]
#[path = "gen/derived/mod.rs"]
pub mod derived;
slean_version::abi_non_default_leaf_mod!(pub mod derived = "derived/slean-tactic.rs";);

pub mod calls;
pub mod compat_entries;
pub mod doc_startup;
pub mod elab;
pub mod expr_util;
pub mod generic;
pub mod lint;
pub mod meta;
pub mod meta_startup;
pub mod names;
pub mod quote;
pub mod runtime;
pub mod selftest;
pub mod syntax;
slean_version::if_ge_4_37! {
    pub mod v437;
}

/// Every entry point of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = exports::entry_points();
    v.extend(selftest::probes());
    v
}

/// Builds every port's closed terms once (each module's `init`; a `ports.txt` `init` line runs it
/// at module initialization once `export!` lands). The differential probes call it first.
pub fn init_ports() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        meta::tactic::util::init();
        meta::tactic::clear::init();
        meta::tactic::rename::init();
        meta::tactic::assumption::init();
        meta::tactic::intro::init();
        meta::tactic::revert::init();
        meta::tactic::assert::init();
        meta::tactic::replace::init();
        meta::tactic::lets::init();
        meta::tactic::repeat::init();
        meta::tactic::apply::init();
        meta::tactic::constructor::init();
        meta::tactic::subst::init();
        meta::tactic::injection::init();
        meta::tactic::generalize::init();
        meta::tactic::refl::init();
        meta::tactic::rewrite::init();
        meta::tactic::cleanup::init();
        meta::tactic::unify_eq::init();
        meta::tactic::induction::init();
        meta::tactic::cases::init();
        meta::tactic::elim_info::init();
        meta::tactic::contradiction::init();
        meta::tactic::rfl::init();
        meta::tactic::delta::init();
        meta::tactic::congr::init();
        syntax::init();
        elab::tactic::basic::init();
        elab::tactic::elab_term::init();
        elab::tactic::builtin_tactic::init();
        elab::tactic::builtin_tactic::init_case_kinds();
        meta::tactic::split_if::init();
        meta::tactic::split::init();
        elab::tactic::monotonicity::init();
        meta::tactic::norm_cast::init();
        elab::tactic::norm_cast::init();
        elab::tactic::conv::pattern::init();
        elab::tactic::omega::omega_m::init();
        elab::tactic::omega::core::init();
        elab::tactic::omega::frontend::init();
        meta::tactic::ac::init();
        meta::tactic::solve_by_elim::init();
        elab::tactic::solve_by_elim::init();
        meta::tactic::library_search::init();
        meta::tactic::rewrites::init();
        meta::tactic::acyclic::init();
        elab::tactic::library_search::init();
        elab::tactic::location::init();
        elab::tactic::injection::init();
        elab::tactic::induction::init();
        elab::tactic::induction::init_entry_points();
        elab::tactic::rfl::init();
        elab::tactic::symm::init();
        elab::tactic::delta::init();
        elab::tactic::unfold::init();
        elab::tactic::change::init();
        elab::tactic::show::init();
        elab::tactic::false_or_by_contra::init();
        elab::tactic::lets::init();
        elab::tactic::repeat::init();
        elab::tactic::conv::change::init();
        elab::tactic::conv::basic::init();
        elab::tactic::conv::simp::init();
        elab::tactic::conv::congr::init();
        elab::tactic::rewrite::init();
        elab::tactic::as_aux_lemma::init();
        elab::tactic::rename_inaccessibles::init();
        elab::tactic::show_term::init();
        elab::deriving::util::init();
        elab::deriving::hashable::init();
        elab::deriving::nonempty::init();
        elab::deriving::refl_beq::init();
        elab::deriving::lawful_beq::init();
        elab::deriving::dec_eq::init();
        elab::deriving::from_to_json::init();
        elab::deriving::to_expr::init();
        elab::deriving::inhabited::init();
        elab::tactic::discr_tree_key::init();
        elab::tactic::doc::init();
        elab::tactic::r#match::init();
        slean_version::if_ge_4_35! {
            elab::tactic::cbv::init();
        }
        elab::deriving::ord::init();
        elab::deriving::repr::init();
        elab::deriving::beq::init();
        elab::tactic::simp::init();
        elab::tactic::split::init();
        elab::tactic::guard::init();
        elab::tactic::congr::init();
        elab::tactic::decide::init();
        elab::tactic::conv::lets::init();
        elab::tactic::rcases::init();
        elab::tactic::ext::init();
        meta::tactic::expose_names::init();
    });
}

pub mod deriving_startup;
#[cfg(not(slean_non_default_abi))]
#[path = "gen/exports.rs"]
pub mod exports;
slean_version::abi_non_default_leaf_mod!(pub mod exports = "exports/slean-tactic.rs";);
#[cfg(not(slean_non_default_abi))]
#[path = "gen/lean_globals.rs"]
pub mod lean_globals;
slean_version::abi_non_default_leaf_mod!(pub mod lean_globals = "lean_globals/slean-tactic.rs";);
pub mod options_startup;
pub mod simp_attr_startup;
pub mod tactic_util_startup;
pub mod trace_startup;

#[cfg(not(slean_non_default_abi))]
#[path = "gen/constants.rs"]
pub mod gen_constants;
slean_version::abi_non_default_leaf_mod!(pub mod gen_constants = "constants/slean-tactic.rs";);
pub mod pfix_monotone_startup;
