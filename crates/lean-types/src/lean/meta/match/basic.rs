//! Lean module `Lean.Meta.Match.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Match.Alt")]
#[derive(LeanInhabited)]
#[lean(default = <Alt as AltApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::List<crate::lean::local_context::LocalDecl> as crate::ListApi<_>>::nil(), <crate::List<Pattern> as crate::ListApi<_>>::nil(), <crate::List<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>> as crate::ListApi<_>>::nil(), <lean_obj::LArray<lean_obj::Nat>>::new()))]
pub struct Alt {
    r#ref: crate::init::prelude::Syntax,
    idx: lean_obj::Nat,
    rhs: crate::lean::expr::Expr,
    fvar_decls: crate::List<crate::lean::local_context::LocalDecl>,
    patterns: crate::List<Pattern>,
    cnstrs: crate::List<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>>,
    not_alt_idxs: lean_obj::LArray<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.Match.AltLHS")]
#[derive(LeanInhabited)]
#[lean(default = <AltLHS as AltLHSApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::List<crate::lean::local_context::LocalDecl> as crate::ListApi<_>>::nil(), <crate::List<Pattern> as crate::ListApi<_>>::nil()))]
pub struct AltLHS {
    r#ref: crate::init::prelude::Syntax,
    fvar_decls: crate::List<crate::lean::local_context::LocalDecl>,
    patterns: crate::List<Pattern>,
}

#[lean_obj::lean_enum("Lean.Meta.Match.Example")]
pub enum Example {
    Var(crate::lean::expr::FVarId),
    Underscore,
    Ctor(crate::init::prelude::Name, crate::List<Example>),
    Val(crate::lean::expr::Expr),
    ArrayLit(crate::List<Example>),
}

#[lean_obj::lean_struct("Lean.Meta.Match.MatcherResult")]
pub struct MatcherResult {
    matcher: crate::lean::expr::Expr,
    counter_examples: lean_obj::LArray<crate::List<Example>>,
    unused_alt_idxs: crate::List<lean_obj::Nat>,
    add_matcher: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Meta.Match.Pattern")]
#[derive(LeanInhabited)]
#[lean(default = <Pattern as PatternApi>::inaccessible(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum Pattern {
    Inaccessible {
        e: crate::lean::expr::Expr,
    },
    Var {
        fvar_id: crate::lean::expr::FVarId,
    },
    Ctor {
        ctor_name: crate::init::prelude::Name,
        us: crate::List<crate::lean::level::Level>,
        params: crate::List<crate::lean::expr::Expr>,
        fields: crate::List<Pattern>,
    },
    Val {
        e: crate::lean::expr::Expr,
    },
    ArrayLit {
        r#type: crate::lean::expr::Expr,
        xs: crate::List<Pattern>,
    },
    As {
        var_id: crate::lean::expr::FVarId,
        p: Pattern,
        h_id: crate::lean::expr::FVarId,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Match.Problem")]
#[derive(LeanInhabited)]
#[lean(default = <Problem as ProblemApi>::mk(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), <crate::List<crate::lean::expr::Expr> as crate::ListApi<_>>::nil(), <crate::List<Alt> as crate::ListApi<_>>::nil(), <crate::List<Example> as crate::ListApi<_>>::nil()))]
pub struct Problem {
    mvar_id: crate::lean::expr::MVarId,
    vars: crate::List<crate::lean::expr::Expr>,
    alts: crate::List<Alt>,
    examples: crate::List<Example>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt;
    pub struct AltLHS;
    pub struct Example;
    pub struct MatcherResult;
    pub struct Pattern;
    pub struct Problem;
}
