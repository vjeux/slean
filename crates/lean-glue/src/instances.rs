// Tier-2 glue lean-types calls (SAFETY.md), hand-maintained.
//! Lean's `Hashable` and `BEq` instances that lean-types' `HashEq` impls call (spec 016).

lean_obj::import! {
    /// `Lean.Level.beq`
    pub fn lean_level_eq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "lean_level_eq";
    /// `Lean.Expr.eqv`
    pub fn lean_expr_eqv(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "lean_expr_eqv";
    /// `Lean.Expr.equal`
    pub fn lean_expr_equal(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "lean_expr_equal";
    /// `Lean.Name.beq`
    pub fn lean_name_eq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "lean_name_eq";
    /// `Literal.natHash` of a big number (`lean_nat_big_hash`, mpz.cpp's `hash_digits`)
    pub fn lean_nat_big_hash(a: &lean_obj::Obj) -> u64 = "lean_nat_big_hash";
    /// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey.hash`
    #[slot]
    pub fn l_Lean_Compiler_LCNF_instHashableAuxDeclCacheKey_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Compiler_LCNF_instHashableAuxDeclCacheKey_hash";
    /// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey.beq`
    #[slot]
    pub fn l_Lean_Compiler_LCNF_instBEqAuxDeclCacheKey_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Compiler_LCNF_instBEqAuxDeclCacheKey_beq";
    /// `Lean.Elab.Tactic.Do.SpecAttr.instHashableSpecProof._lam_0`
    #[slot]
    pub fn l_Lean_Elab_Tactic_Do_SpecAttr_instHashableSpecProof___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Elab_Tactic_Do_SpecAttr_instHashableSpecProof___lam__0";
    /// `Lean.Elab.Tactic.Do.SpecAttr.instBEqSpecProof.beq`
    #[slot]
    pub fn l_Lean_Elab_Tactic_Do_SpecAttr_instBEqSpecProof_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Elab_Tactic_Do_SpecAttr_instBEqSpecProof_beq";
    /// `Lean.Elab.Tactic.VCGen.SpecAttr.instHashableSpecProof._lam_0`
    #[slot]
    pub fn l_Lean_Elab_Tactic_VCGen_SpecAttr_instHashableSpecProof___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instHashableSpecProof___lam__0";
    /// `Lean.Elab.Tactic.VCGen.SpecAttr.instBEqSpecProof.beq`
    #[slot]
    pub fn l_Lean_Elab_Tactic_VCGen_SpecAttr_instBEqSpecProof_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instBEqSpecProof_beq";
    /// `Lean.HeadIndex.hash`
    #[slot]
    pub fn l_Lean_HeadIndex_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_HeadIndex_hash";
    /// `Lean.instBEqHeadIndex.beq`
    #[slot]
    pub fn l_Lean_instBEqHeadIndex_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_instBEqHeadIndex_beq";
    /// `Lean.Literal.hash`
    #[slot]
    pub fn l_Lean_Literal_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Literal_hash";
    /// `Lean.instBEqLiteral.beq`
    #[slot]
    pub fn l_Lean_instBEqLiteral_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_instBEqLiteral_beq";
    /// `Lean.instHashableLocalInstance._lam_0`
    #[slot]
    pub fn l_Lean_instHashableLocalInstance___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_instHashableLocalInstance___lam__0";
    /// `Lean.instBEqLocalInstance._lam_0`
    #[slot]
    pub fn l_Lean_instBEqLocalInstance___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_instBEqLocalInstance___lam__0";
    /// `Lean.Lsp.instHashableCompletionItem.hash`
    #[slot]
    pub fn l_Lean_Lsp_instHashableCompletionItem_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Lsp_instHashableCompletionItem_hash";
    /// `Lean.Lsp.instBEqCompletionItem.beq`
    #[slot]
    pub fn l_Lean_Lsp_instBEqCompletionItem_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Lsp_instBEqCompletionItem_beq";
    /// `Lean.Lsp.instHashableResolvableCompletionItem.hash`
    #[slot]
    pub fn l_Lean_Lsp_instHashableResolvableCompletionItem_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Lsp_instHashableResolvableCompletionItem_hash";
    /// `Lean.Lsp.instBEqResolvableCompletionItem.beq`
    #[slot]
    pub fn l_Lean_Lsp_instBEqResolvableCompletionItem_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Lsp_instBEqResolvableCompletionItem_beq";
    /// `Lean.Meta.Canonicalizer.instHashableExprVisited._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0";
    /// `Lean.Meta.Canonicalizer.instBEqExprVisited._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0";
    /// `Lean.Meta.Grind.instHashableCongrTheoremCacheKey._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Grind_instHashableCongrTheoremCacheKey___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_instHashableCongrTheoremCacheKey___lam__0";
    /// `Lean.Meta.Grind.instBEqCongrTheoremCacheKey._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Grind_instBEqCongrTheoremCacheKey___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_instBEqCongrTheoremCacheKey___lam__0";
    /// `Lean.Meta.Grind.instHashableOrigin._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Grind_instHashableOrigin___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_instHashableOrigin___lam__0";
    /// `Lean.Meta.Grind.instBEqOrigin._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Grind_instBEqOrigin___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_instBEqOrigin___lam__0";
    /// `Lean.Meta.Grind.SplitInfo.hash`
    #[slot]
    pub fn l_Lean_Meta_Grind_SplitInfo_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Grind_SplitInfo_hash";
    /// `Lean.Meta.Grind.SplitInfo.beq`
    #[slot]
    pub fn l_Lean_Meta_Grind_SplitInfo_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Grind_SplitInfo_beq";
    /// `Lean.Meta.Sym.instHashableAlphaKey._private_1`
    #[slot]
    pub fn l_Lean_Meta_Sym_instHashableAlphaKey___private__1(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Sym_instHashableAlphaKey___private__1";
    /// `Lean.Meta.Sym.instBEqAlphaKey._private_1`
    #[slot]
    pub fn l_Lean_Meta_Sym_instBEqAlphaKey___private__1(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Sym_instBEqAlphaKey___private__1";
    /// `Lean.Meta.instHashableSynthInstanceCacheKey.hash`
    #[slot]
    pub fn l_Lean_Meta_instHashableSynthInstanceCacheKey_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_instHashableSynthInstanceCacheKey_hash";
    /// `Lean.Meta.instBEqSynthInstanceCacheKey.beq`
    #[slot]
    pub fn l_Lean_Meta_instBEqSynthInstanceCacheKey_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_instBEqSynthInstanceCacheKey_beq";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.instHashableHyp._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0";
    /// `Lean.Meta.Tactic.BVDecide.Normalize.instBEqHyp._lam_0`
    #[slot]
    pub fn l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0";
    /// `Lean.Parser.instHashableParserCacheKey._lam_0`
    #[slot]
    pub fn l_Lean_Parser_instHashableParserCacheKey___lam__0(x: &lean_obj::Obj) -> u64 = "l_Lean_Parser_instHashableParserCacheKey___lam__0";
    /// `Lean.Parser.instBEqParserCacheKey.beq`
    #[slot]
    pub fn l_Lean_Parser_instBEqParserCacheKey_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Parser_instBEqParserCacheKey_beq";
    /// `Lean.Server.FileWorker.instHashableAbsoluteLspSemanticToken.hash`
    #[slot]
    pub fn l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash(x: &lean_obj::Obj) -> u64 = "l_Lean_Server_FileWorker_instHashableAbsoluteLspSemanticToken_hash";
    /// `Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken.beq`
    #[slot]
    pub fn l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool = "l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq";
}
