//! Lean module `Lean.Elab.Extra`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.AnalyzeResult")]
pub struct AnalyzeResult {
    #[lean("max?")]
    max_q: crate::Option<crate::lean::expr::Expr>,
    has_uncomparable: bool,
    has_unknown: bool,
}

#[lean_obj::lean_enum("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.BinOpKind")]
#[derive(LeanBEq)]
pub enum BinOpKind {
    Regular,
    Lazy,
    Leftact,
    Rightact,
}

#[lean_obj::lean_enum("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.Tree")]
pub enum Tree {
    Term {
        r#ref: crate::init::prelude::Syntax,
        info_trees: crate::lean::data::persistent_array::PersistentArray<
            crate::lean::elab::info_tree::types::InfoTree,
        >,
        val: crate::lean::expr::Expr,
    },
    Binop {
        r#ref: crate::init::prelude::Syntax,
        #[lean(scalar = u8)]
        kind: BinOpKind,
        f: crate::lean::expr::Expr,
        lhs: Tree,
        rhs: Tree,
    },
    Unop {
        r#ref: crate::init::prelude::Syntax,
        f: crate::lean::expr::Expr,
        arg: Tree,
    },
    MacroExpansion {
        macro_name: crate::init::prelude::Name,
        stx: crate::init::prelude::Syntax,
        #[lean("stx'")]
        stx_prime: crate::init::prelude::Syntax,
        nested: Tree,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AnalyzeResult;
    pub struct Tree;
}
