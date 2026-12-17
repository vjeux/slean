//! Lean module `Lean.Elab.App`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.ElabAppArgs.Context")]
pub struct ElabAppArgsContext {
    ellipsis: bool,
    explicit: bool,
    result_is_out_param_support: bool,
    num_implicit_params: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Term.ElabAppArgs.State")]
pub struct ElabAppArgsState {
    f: crate::lean::expr::Expr,
    f_type: crate::lean::expr::Expr,
    f_args: lean_obj::LArray<crate::lean::expr::Expr>,
    args: crate::List<crate::lean::elab::arg::Arg>,
    named_args: crate::List<crate::lean::elab::arg::NamedArg>,
    #[lean("expectedType?")]
    expected_type_q: crate::Option<crate::lean::expr::Expr>,
    eta_args: lean_obj::LArray<crate::Prod<crate::init::prelude::Name, crate::lean::expr::Expr>>,
    to_set_error_ctx: lean_obj::LArray<crate::lean::expr::MVarId>,
    inst_m_vars: lean_obj::LArray<crate::lean::expr::MVarId>,
    propagate_expected: bool,
    #[lean("resultTypeOutParam?")]
    result_type_out_param_q: crate::Option<crate::lean::expr::MVarId>,
    found_named_args: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.ElabElim.Context")]
pub struct ElabElimContext {
    elim_info: ElabElimInfo,
    expected_type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Elab.Term.ElabElim.State")]
pub struct ElabElimState {
    f: crate::lean::expr::Expr,
    f_type: crate::lean::expr::Expr,
    named_args: crate::List<crate::lean::elab::arg::NamedArg>,
    args: crate::List<crate::lean::elab::arg::Arg>,
    inst_m_vars: lean_obj::LArray<crate::lean::expr::MVarId>,
    idx: lean_obj::Nat,
    #[lean("motive?")]
    motive_q: crate::Option<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.ElabElimInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ElabElimInfo as ElabElimInfoApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![])))]
pub struct ElabElimInfo {
    elim_expr: crate::lean::expr::Expr,
    elim_type: crate::lean::expr::Expr,
    motive_pos: lean_obj::Nat,
    majors_pos: lean_obj::LArray<lean_obj::Nat>,
}

#[lean_obj::lean_enum("Lean.Elab.Term.LValResolution")]
pub enum LValResolution {
    ProjFn {
        base_struct_name: crate::init::prelude::Name,
        struct_name: crate::init::prelude::Name,
        field_name: crate::init::prelude::Name,
        levels: crate::List<crate::lean::level::Level>,
    },
    ProjIdx {
        struct_name: crate::init::prelude::Name,
        idx: lean_obj::Nat,
    },
    Const {
        base_struct_name: crate::init::prelude::Name,
        struct_name: crate::init::prelude::Name,
        const_name: crate::init::prelude::Name,
        levels: crate::List<crate::lean::level::Level>,
    },
    LocalRec {
        base_name: crate::init::prelude::Name,
        fvar: crate::lean::expr::Expr,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElabAppArgsContext;
    pub struct ElabAppArgsState;
    pub struct ElabElimContext;
    pub struct ElabElimState;
    pub struct ElabElimInfo;
    pub struct LValResolution;
}
