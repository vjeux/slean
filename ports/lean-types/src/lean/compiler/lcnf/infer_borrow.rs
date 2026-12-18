//! Lean module `Lean.Compiler.LCNF.InferBorrow`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.Ctx")]
pub struct Ctx {
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    curr_decl: crate::init::prelude::Name,
    param_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_enum("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.OwnReason")]
#[lean(skip(Elim))]
pub enum OwnReason {
    ResetReuse {
        result_f_var: crate::lean::expr::FVarId,
    },
    ConstructorResult {
        result_f_var: crate::lean::expr::FVarId,
    },
    ConstructorArg {
        result_f_var: crate::lean::expr::FVarId,
    },
    ForwardProjectionProp {
        result_f_var: crate::lean::expr::FVarId,
    },
    BackwardProjectionProp {
        result_f_var: crate::lean::expr::FVarId,
    },
    FunctionCallResult {
        result_f_var: crate::lean::expr::FVarId,
    },
    LiteralResult {
        result_f_var: crate::lean::expr::FVarId,
    },
    FunctionCallArg {
        result_f_var: crate::lean::expr::FVarId,
    },
    FvarCall {
        result_f_var: crate::lean::expr::FVarId,
    },
    PartialApplication {
        result_f_var: crate::lean::expr::FVarId,
    },
    TailCallPreservation {
        func_name: crate::init::prelude::Name,
    },
    JpArgPropagation {
        jp_f_var: crate::lean::expr::FVarId,
    },
    JpTailCallPreservation {
        jp_f_var: crate::lean::expr::FVarId,
    },
    OwnedAnnotation,
}

#[lean_obj::lean_struct("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap")]
pub struct ParamMap {
    map: crate::lean_std::data::hash_map::basic::HashMap<
        Key,
        lean_obj::LArray<crate::lean::compiler::lcnf::basic::Param>,
    >,
    annotated_borrows: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

#[lean_obj::lean_enum("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.Key")]
#[derive(LeanBEq, LeanHashable)]
pub enum Key {
    Decl {
        name: crate::init::prelude::Name,
    },
    Jp {
        name: crate::init::prelude::Name,
        jp_id: crate::lean::expr::FVarId,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Ctx;
    pub struct OwnReason;
    pub struct ParamMap;
    pub struct Key;
}
