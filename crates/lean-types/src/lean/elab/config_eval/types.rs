//! Lean module `Lean.Elab.ConfigEval.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.ConfigItem")]
pub struct ConfigItem {
    r#ref: crate::init::prelude::Syntax,
    option: crate::init::prelude::TSyntax,
    value: crate::init::prelude::Syntax,
    #[lean("bool?")]
    bool_q: crate::Option<crate::Boxed<bool>>,
    orig_option_name: crate::init::prelude::Name,
    option_comps: crate::List<crate::init::prelude::Syntax>,
    prev_option_comps: crate::List<crate::init::prelude::Syntax>,
}

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.EvalConfigItem", trivial)]
pub struct EvalConfigItem<T0> {
    set: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.EvalExpr")]
pub struct EvalExpr<T0> {
    eval_expr: lean_obj::Obj,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.ConfigEval.EvalTerm")]
pub struct EvalTerm<T0> {
    eval_term: lean_obj::Obj,
    type_expr: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConfigItem;
    pub struct EvalConfigItem<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct EvalExpr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct EvalTerm<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
