//! Computed constants of slean-sym's modules (`Lean.Meta.Sym.Simp.Attr`, `Simp.Theorems`,
//! `Intro`): with them in Rust, the modules initialize through `init!` steps instead of their
//! compiled initializers (spec 016 FR37). Ported by kernel perf (`abi-gen --exports --init-gaps`).

use lean_obj::{Nat, Obj};

/// `mkSymSimpAttr`'s `(ref : Name := by exact decl_name%)` (Sym/Simp/Attr.lean).
pub fn mk_sym_simp_attr_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// `registerSymSimpAttr`'s `(ref : Name := by exact decl_name%)` (Sym/Simp/Attr.lean).
pub fn register_sym_simp_attr_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// `mkSymSimpExt`'s `(name : Name := by exact decl_name%)` (Sym/Simp/Theorems.lean).
pub fn mk_sym_simp_ext_auto_1() -> Obj {
    crate::env::globals::by_exact_decl_name()
}

/// `hugeNat := 1000000` (Sym/Intro.lean).
pub fn huge_nat() -> Nat {
    Nat::small(1000000)
}
