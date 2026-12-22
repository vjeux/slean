//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

use lean_types::lean::data::lsp::basic_aux::{Position, PositionApi as _};
use lean_types::lean::data::lsp::language_features::SemanticTokenModifiersApi as _;
use lean_types::lean::server::file_worker::semantic_highlighting::{
    AbsoluteLspSemanticToken, AbsoluteLspSemanticTokenApi as _,
};

/// `Lean.Lsp.instBEqPosition.beq a b`: the lines, then the characters.
fn position_beq(a: &Position, b: &Position) -> bool {
    a.line() == b.line() && a.character() == b.character()
}

/// `Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken.beq a b` (`deriving BEq`): the fields
/// in declaration order, the positions by `instBEqPosition`, the type by its constructor, the
/// priority and the modifiers' bits by `Nat.decEq`. The modifiers' `BEq` is their `DecidableEq`'s,
/// which no derive of the field's Rust type writes, so this instance is not derived.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken.beq",
    boxed,
    slot
)]
pub fn inst_beq_absolute_lsp_semantic_token_beq(
    a: &AbsoluteLspSemanticToken,
    b: &AbsoluteLspSemanticToken,
) -> bool {
    position_beq(a.pos(), b.pos())
        && position_beq(a.tail_pos(), b.tail_pos())
        && a.r#type() as u8 == b.r#type() as u8
        && a.priority() == b.priority()
        && a.modifiers().to_bits() == b.modifiers().to_bits()
}

lean_obj::import! {
    pap fn inst_beq_absolute_lsp_semantic_token_beq_pap() -> lean_obj::closure::Closure = "l_Lean_Server_FileWorker_instBEqAbsoluteLspSemanticToken_beq___boxed" / 2;
}

lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken", module = "Lean.Server.FileWorker.SemanticHighlighting")] pub c_l_lean_server_fileworker_instbeqabsolutelspsemantictoken "Lean.Server.FileWorker.instBEqAbsoluteLspSemanticToken" = {
    lean_obj::cst::obj(inst_beq_absolute_lsp_semantic_token_beq_pap())
} }
