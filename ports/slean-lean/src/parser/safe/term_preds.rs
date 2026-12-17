//! Ports of small syntax predicates of Lean v4.36.0's parser modules (Copyright Microsoft
//! Corporation, Apache 2.0) on lean-obj's safe API: `Term.isIdent` and
//! `Term.isIdentOrDotIdentOrProj` (`src/Lean/Parser/Term.lean`), `Term.getDoElems`
//! (`src/Lean/Parser/Do.lean`) and `LeadingIdentBehavior`'s derived `==`
//! (`src/Lean/Parser/Basic.lean`).

use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{NameView, Syntax, SyntaxView};

use crate::core::rt::names::name;

/// `Syntax.isAntiquot`: a node of a kind `_.antiquot`.
fn is_antiquot(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, .. } => {
            matches!(kind.view(), NameView::Str { str, .. } if str.as_str() == "antiquot")
        }
        _ => false,
    }
}

/// `Term.isIdent stx`: an identifier or an antiquotation.
pub fn is_ident(stx: &Syntax) -> bool {
    is_antiquot(stx) || matches!(stx.view(), SyntaxView::Ident { .. })
}

/// `Term.isIdentOrDotIdentOrProj stx`.
pub fn is_ident_or_dot_ident_or_proj(stx: &Syntax) -> bool {
    if is_ident(stx) {
        return true;
    }
    let k = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    k == name(&["Lean", "Parser", "Term", "dotIdent"])
        || k == name(&["Lean", "Parser", "Term", "proj"])
}

/// `stx[i]` (`missing` out of range).
fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// The arguments of a node (none for the others).
fn args(stx: &Syntax) -> Vec<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `Term.getDoElems doSeq`: the elements of a bracketed or indented `do` sequence.
pub fn get_do_elems(do_seq: &Syntax) -> LArray<Syntax> {
    let k = slean_init::core_data::init::prelude::syntax_get_kind(do_seq.clone());
    let items = if k == name(&["Lean", "Parser", "Term", "doSeqBracketed"]) {
        args(&arg(do_seq, 1))
    } else if k == name(&["Lean", "Parser", "Term", "doSeqIndent"]) {
        args(&arg(do_seq, 0))
    } else {
        Vec::new()
    };
    LArray::from_vec(items.iter().map(|a| arg(a, 0)).collect())
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.Parser.Term.isIdent`.
    #[lean_obj::lean_export("Lean.Parser.Term.isIdent", boxed)]
    pub fn is_ident(stx: &Syntax) -> bool {
        super::is_ident(stx)
    }
    /// `Lean.Parser.Term.isIdentOrDotIdentOrProj`.
    #[lean_obj::lean_export("Lean.Parser.Term.isIdentOrDotIdentOrProj", boxed)]
    pub fn is_ident_or_dot_ident_or_proj(stx: Syntax) -> bool {
        super::is_ident_or_dot_ident_or_proj(&stx)
    }
    /// `Lean.Parser.Term.getDoElems`.
    #[lean_obj::lean_export("Lean.Parser.Term.getDoElems")]
    pub fn get_do_elems(
        do_seq: lean_types::init::prelude::TSyntax,
    ) -> LArray<lean_types::init::prelude::TSyntax> {
        // `TSyntax k` is its `raw` syntax at runtime (a single-field structure).
        let elems = super::get_do_elems(&Syntax::from_obj(do_seq.into_obj()));
        LArray::from_vec(
            elems
                .iter()
                .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.clone().into_obj()))
                .collect(),
        )
    }
    /// `Lean.Parser.instBEqLeadingIdentBehavior.beq`.
    pub fn leading_ident_behavior_beq(
        a: lean_types::lean::parser::basic::LeadingIdentBehavior,
        b: lean_types::lean::parser::basic::LeadingIdentBehavior,
    ) -> bool {
        a as u8 == b as u8
    }
}
