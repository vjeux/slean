//! Lean module `Lean.Elab.Do.Legacy`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.Do.Alt")]
pub struct Alt<T0> {
    r#ref: crate::init::prelude::Syntax,
    vars: lean_obj::LArray<crate::init::prelude::Syntax>,
    patterns: crate::init::prelude::Syntax,
    rhs: T0,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.AltExpr")]
pub struct AltExpr<T0> {
    r#ref: crate::init::prelude::Syntax,
    #[lean("var?")]
    var_q: crate::Option<crate::init::prelude::Syntax>,
    fun_name: crate::init::prelude::Syntax,
    pvars: lean_obj::LArray<crate::init::prelude::Syntax>,
    rhs: T0,
}

#[lean_obj::lean_enum("Lean.Elab.Term.Do.Code")]
#[derive(LeanInhabited)]
#[lean(default = <Code as CodeApi>::action(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()))]
pub enum Code {
    Decl {
        xs: lean_obj::LArray<crate::init::prelude::Syntax>,
        do_elem: crate::init::prelude::Syntax,
        k: Code,
    },
    Reassign {
        xs: lean_obj::LArray<crate::init::prelude::Syntax>,
        do_elem: crate::init::prelude::Syntax,
        k: Code,
    },
    Joinpoint {
        name: crate::init::prelude::Name,
        params: lean_obj::LArray<crate::Prod<crate::init::prelude::Syntax, crate::Boxed<bool>>>,
        body: Code,
        k: Code,
    },
    Seq {
        action: crate::init::prelude::Syntax,
        k: Code,
    },
    Action {
        action: crate::init::prelude::Syntax,
    },
    Break {
        r#ref: crate::init::prelude::Syntax,
    },
    Continue {
        r#ref: crate::init::prelude::Syntax,
    },
    Return {
        r#ref: crate::init::prelude::Syntax,
        val: crate::init::prelude::Syntax,
    },
    Ite {
        r#ref: crate::init::prelude::Syntax,
        #[lean("h?")]
        h_q: crate::Option<crate::init::prelude::Syntax>,
        opt_ident: crate::init::prelude::Syntax,
        cond: crate::init::prelude::Syntax,
        then_branch: Code,
        else_branch: Code,
    },
    Match {
        r#ref: crate::init::prelude::Syntax,
        r#gen: crate::init::prelude::Syntax,
        discrs: crate::init::prelude::Syntax,
        opt_motive: crate::init::prelude::Syntax,
        alts: lean_obj::LArray<Alt<Code>>,
    },
    MatchExpr {
        r#ref: crate::init::prelude::Syntax,
        meta: bool,
        discr: crate::init::prelude::Syntax,
        alts: lean_obj::LArray<AltExpr<Code>>,
        else_branch: Code,
    },
    Jmp {
        r#ref: crate::init::prelude::Syntax,
        jp_name: crate::init::prelude::Name,
        args: lean_obj::LArray<crate::init::prelude::Syntax>,
    },
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.CodeBlock")]
pub struct CodeBlock {
    code: Code,
    uvars: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::init::prelude::Name,
        crate::init::prelude::Syntax,
    >,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.DoIfView")]
pub struct DoIfView {
    r#ref: crate::init::prelude::Syntax,
    opt_ident: crate::init::prelude::Syntax,
    cond: crate::init::prelude::Syntax,
    then_branch: crate::init::prelude::Syntax,
    else_branch: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.JPDecl")]
pub struct JPDecl {
    name: crate::init::prelude::Name,
    params: lean_obj::LArray<crate::Prod<crate::init::prelude::Syntax, crate::Boxed<bool>>>,
    body: Code,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.ToCodeBlock.Catch")]
pub struct Catch {
    x: crate::init::prelude::Syntax,
    opt_type: crate::init::prelude::Syntax,
    code_block: CodeBlock,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.ToCodeBlock.Context")]
pub struct ToCodeBlockContext {
    r#ref: crate::init::prelude::Syntax,
    m: crate::init::prelude::Syntax,
    return_type: crate::init::prelude::Syntax,
    mutable_vars: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::init::prelude::Name,
        crate::init::prelude::Syntax,
    >,
    inside_for: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.ToCodeBlock.ToForInTermResult")]
pub struct ToForInTermResult {
    uvars: lean_obj::LArray<crate::init::prelude::Syntax>,
    term: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.Term.Do.ToTerm.Context")]
pub struct ToTermContext {
    m: crate::init::prelude::Syntax,
    return_type: crate::init::prelude::Syntax,
    uvars: lean_obj::LArray<crate::init::prelude::Syntax>,
    #[lean(scalar = u8)]
    kind: Kind,
}

#[lean_obj::lean_enum("Lean.Elab.Term.Do.ToTerm.Kind")]
pub enum Kind {
    Regular,
    ForIn,
    ForInWithReturn,
    NestedBC,
    NestedPR,
    NestedSBC,
    NestedPRBC,
}

#[lean_obj::lean_struct("Lean.Elab.Term.ExtractMonadResult")]
pub struct ExtractMonadResult {
    m: crate::lean::expr::Expr,
    return_type: crate::lean::expr::Expr,
    expected_type: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Alt<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct AltExpr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Code;
    pub struct CodeBlock;
    pub struct DoIfView;
    pub struct JPDecl;
    pub struct Catch;
    pub struct ToCodeBlockContext;
    pub struct ToForInTermResult;
    pub struct ToTermContext;
    pub struct ExtractMonadResult;
}
