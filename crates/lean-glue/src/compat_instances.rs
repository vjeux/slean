//! Version-specific `Hashable` and `BEq` instances outside default v4.36.0 (spec 026 FR8,
//! spec 036 FR2): checked in directly so `lean-glue` requires zero `target/lean-abi/<V>/lean-glue`
//! generation at build time across all 5 supported Lean versions (`v4.33`–`v4.37`).

slean_version::if_lt_4_35! {
    lean_obj::import! {
        /// `Lean.Elab.Tactic.Do.Internal.SpecAttr.instHashableSpecProof._lam_0` (renamed to VCGen in v4.35).
        #[slot]
        pub fn l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instHashableSpecProof___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instHashableSpecProof___lam__0";
        /// `Lean.Elab.Tactic.Do.Internal.SpecAttr.instBEqSpecProof.beq` (renamed to VCGen in v4.35).
        #[slot]
        pub fn l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instBEqSpecProof_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Elab_Tactic_Do_Internal_SpecAttr_instBEqSpecProof_beq";
    }
}

slean_version::if_lt_4_36! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.instHashableEMatchTheoremPtr._lam_0` (used by unpruned <= v4.35 views).
        #[slot]
        pub fn l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0";
        /// `Lean.Meta.Grind.instBEqEMatchTheoremPtr._lam_0` (used by unpruned <= v4.35 views).
        #[slot]
        pub fn l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0";
    }
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `Lean.Meta.Grind.instHashableEMatchTheoremPtr._lam_0` (used by unpruned v4.37 views).
        #[slot]
        pub fn l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_instHashableEMatchTheoremPtr___lam__0";
        /// `Lean.Meta.Grind.instBEqEMatchTheoremPtr._lam_0` (used by unpruned v4.37 views).
        #[slot]
        pub fn l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_instBEqEMatchTheoremPtr___lam__0";
        /// `Lean.Meta.Grind.instHashableHoistKey.hash` (added in v4.37).
        #[slot]
        pub fn l_Lean_Meta_Grind_instHashableHoistKey_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_instHashableHoistKey_hash";
        /// `Lean.Meta.Grind.instBEqHoistKey.beq` (added in v4.37).
        #[slot]
        pub fn l_Lean_Meta_Grind_instBEqHoistKey_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_instBEqHoistKey_beq";
        /// `Lean.Meta.Sym.instHashableObjectPtr._lam_0` (added in v4.37).
        #[slot]
        pub fn l_Lean_Meta_Sym_instHashableObjectPtr___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Sym_instHashableObjectPtr___lam__0";
        /// `Lean.Meta.Sym.instBEqObjectPtr._lam_0` (added in v4.37).
        #[slot]
        pub fn l_Lean_Meta_Sym_instBEqObjectPtr___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Sym_instBEqObjectPtr___lam__0";
        /// `Lean.Server.FileWorker.instHashableAbsoluteLspSemanticToken.hash` (added in v4.37).
        #[slot]
        pub fn l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash";
        /// `Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken.beq` (added in v4.37).
        #[slot]
        pub fn l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq";
    }
}
