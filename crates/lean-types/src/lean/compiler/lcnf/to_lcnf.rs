//! Lean module `Lean.Compiler.LCNF.ToLCNF`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.CacheKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct CacheKey {
    expr: crate::lean::expr::Expr,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
    ignore_noncomputable: bool,
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.Context")]
pub struct Context {
    ignore_noncomputable: bool,
    expected_type: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_enum("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.Element")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Compiler.LCNF.ToLCNF.instInhabitedElement"))]
#[lean(default = <Element as ElementApi>::jp(<crate::lean::compiler::lcnf::basic::FunDecl as crate::lean::compiler::lcnf::basic::FunDeclApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<crate::lean::compiler::lcnf::basic::Param>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::compiler::lcnf::basic::Code as crate::lean::compiler::lcnf::basic::CodeApi>::jmp(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::compiler::lcnf::basic::Arg>>::new()))))]
pub enum Element {
    Jp {
        decl: crate::lean::compiler::lcnf::basic::FunDecl,
    },
    Fun {
        decl: crate::lean::compiler::lcnf::basic::FunDecl,
    },
    Let {
        decl: crate::lean::compiler::lcnf::basic::LetDecl,
    },
    Cases {
        p: crate::lean::compiler::lcnf::basic::Param,
        cases: crate::lean::compiler::lcnf::basic::Cases,
    },
    Unreach {
        p: crate::lean::compiler::lcnf::basic::Param,
    },
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.ToLCNF.0.Lean.Compiler.LCNF.ToLCNF.State")]
pub struct State {
    lctx: crate::lean::local_context::LocalContext,
    cache: lean_obj::Obj,
    should_cache: bool,
    type_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::lean::expr::Expr,
    >,
    is_type_former_type_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::Expr,
        crate::Boxed<bool>,
    >,
    seq: lean_obj::LArray<Element>,
    to_any: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CacheKey;
    pub struct Context;
    pub struct Element;
    pub struct State;
}
