//! Port of Lean v4.36.0's `src/Lean/Data/Lsp/LanguageFeatures.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): its explicit code. The JSON instances are derived (lean-derive) and
//! the `names` tables are constants, which stay compiled.

use lean_obj::Nat;
use lean_types::lean::data::lsp::language_features::{SemanticTokenModifier, SemanticTokenType};

/// `Lean.Lsp.SemanticTokenType.toNat tokenType`: `tokenType.ctorIdx`.
pub fn semantic_token_type_to_nat(token_type: SemanticTokenType) -> Nat {
    Nat::small(token_type as usize)
}

/// `Lean.Lsp.SemanticTokenModifier.toNat modifier`: `modifier.ctorIdx`.
pub fn semantic_token_modifier_to_nat(modifier: SemanticTokenModifier) -> Nat {
    Nat::small(modifier as usize)
}
