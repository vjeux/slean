//! Lean module `Lean.Compiler.LCNF.AuxDeclCache`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.AuxDeclCacheKey")]
pub struct AuxDeclCacheKey {
    #[lean(scalar = u8)]
    pu: crate::lean::compiler::lcnf::basic::Purity,
    decl: crate::lean::compiler::lcnf::basic::Decl,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.CacheAuxDeclResult")]
pub enum CacheAuxDeclResult {
    New,
    AlreadyCached {
        decl_name: crate::init::prelude::Name,
    },
}

/// `Hash`/`Eq` of [`AuxDeclCacheKey`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::AuxDeclCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Compiler_LCNF_instHashableAuxDeclCacheKey_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Compiler_LCNF_instBEqAuxDeclCacheKey_beq(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AuxDeclCacheKey;
    pub struct CacheAuxDeclResult;
}
