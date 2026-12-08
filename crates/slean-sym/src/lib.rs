//! `Lean.Meta.Sym` (`src/Lean/Meta/Sym`), ported to Rust over lean-abi's views (PORT-DESIGN.md;
//! owners: kernel, kernel-perf). One Rust file per Lean file, one function per definition.
//! Module paths mirror Lean's below `Lean.Meta.Sym`: the port of `Lean.Meta.Sym.Arith.Poly` is
//! [`arith::poly`]. Each port defines every global symbol of its compiled module, so
//! `cargo xtask slean` swaps the compiled module out; `SLEAN_RUST` switches a port off and
//! `SLEAN_RUST_CHECK` cross-checks it against the original.
#![allow(clippy::missing_safety_doc, non_upper_case_globals)]

pub mod alpha_share_common;
pub mod arith;
mod entry;
pub mod eta;
pub mod expr_match;
pub mod expr_ptr;
pub mod infer_type;
pub mod instantiate_mvars_s;
pub mod is_class;
pub mod lit_values;
pub mod max_fvar;
pub mod monad;
pub mod names;
pub mod num;
pub mod offset;
pub mod simp;

/// The entry points of every port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = arith::poly::entry_points();
    v.extend(arith::to_expr::entry_points());
    v.extend(arith::var_rename::entry_points());
    v.extend(expr_ptr::entry_points());
    v.extend(lit_values::entry_points());
    v.extend(offset::entry_points());
    v.extend(is_class::entry_points());
    v.extend(alpha_share_common::entry_points());
    v.extend(simp::discr_tree::entry_points());
    v.extend(eta::entry_points());
    v.extend(max_fvar::entry_points());
    v.extend(infer_type::entry_points());
    v.extend(instantiate_mvars_s::entry_points());
    v
}
