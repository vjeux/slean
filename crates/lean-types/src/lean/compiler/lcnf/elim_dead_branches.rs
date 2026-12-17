//! Lean module `Lean.Compiler.LCNF.ElimDeadBranches`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.UnreachableBranches.InterpContext")]
pub struct InterpContext {
    decls: lean_obj::LArray<crate::lean::compiler::lcnf::basic::Decl>,
    curr_fn_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.UnreachableBranches.InterpState")]
pub struct InterpState {
    assignments: lean_obj::LArray<
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::FVarId, Value>,
    >,
    fun_vals: lean_obj::LArray<Value>,
}

#[lean_obj::lean_enum("Lean.Compiler.LCNF.UnreachableBranches.Value")]
#[derive(LeanInhabited)]
#[lean(default = <Value as ValueApi>::bot())]
pub enum Value {
    Bot,
    Top,
    Ctor {
        i: crate::init::prelude::Name,
        vs: lean_obj::LArray<Value>,
    },
    Choice {
        vs: crate::List<Value>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct InterpContext;
    pub struct InterpState;
    pub struct Value;
}
