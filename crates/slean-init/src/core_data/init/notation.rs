//! Init/Notation.lean (Lean 4, Apache 2.0) (spec 002 FR28): the compiled lambdas Init.Notation's
//! generated constants close over.

use lean_obj::Obj;

/// `instance : CoeOut (TSyntax k) Syntax := ⟨TSyntax.raw⟩` (`_redArg._lam_0`): a `TSyntax` is its
/// `raw` syntax.
#[lean_obj::lean_export("Lean.instCoeOutTSyntaxSyntax._redArg._lam_0", boxed)]
pub fn inst_coe_out_tsyntax_syntax_lam(s: &Obj) -> Obj {
    s.clone()
}

/// `instance : Coe SyntaxNodeKind SyntaxNodeKinds := ⟨fun k => [k]⟩` (`_lam_0`).
#[lean_obj::lean_export("Lean.instCoeSyntaxNodeKindSyntaxNodeKinds._lam_0")]
pub fn inst_coe_syntax_node_kind_syntax_node_kinds_lam(k: Obj) -> Obj {
    let nil = Obj::boxed(0);
    Obj::new_ctor(1, [k, nil], 0).finish()
}
