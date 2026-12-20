//! Lean module `Lean.Elab.Do.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Elab.Do.CodeLiveness")]
pub enum CodeLiveness {
    DeadSyntactically,
    DeadSemantically,
    Alive,
}

#[lean_obj::lean_struct("Lean.Elab.Do.ContInfo")]
pub struct ContInfo {
    return_cont: ReturnCont,
    break_cont: crate::Option<lean_obj::Obj>,
    continue_cont: crate::Option<lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Elab.Do.Context")]
pub struct Context {
    monad_info: MonadInfo,
    mut_vars: lean_obj::LArray<MutVar>,
    mut_var_defs:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, MutVar>,
    do_block_result_type: crate::lean::expr::Expr,
    cont_info: lean_obj::Obj,
    #[lean(scalar = u8)]
    dead_code: CodeLiveness,
    ops: lean_obj::Obj,
    control_info_cache: crate::lean::elab::r#do::infer_control_info::ControlInfoCache,
}

#[lean_obj::lean_struct("Lean.Elab.Do.DoElemCont")]
pub struct DoElemCont {
    result_name: crate::init::prelude::Name,
    result_type: crate::lean::expr::Expr,
    k: lean_obj::Obj,
    #[lean(scalar = u8)]
    kind: DoElemContKind,
}

#[lean_obj::lean_enum("Lean.Elab.Do.DoElemContKind")]
#[derive(LeanInhabited)]
#[lean(default = crate::lean::elab::r#do::basic::DoElemContKind::NonDuplicable)]
pub enum DoElemContKind {
    NonDuplicable,
    Duplicable,
}

#[lean_obj::lean_struct("Lean.Elab.Do.DoOps")]
pub struct DoOps {
    mk_pure_app: lean_obj::Obj,
    mk_bind_app: lean_obj::Obj,
    #[lean("isPureApp?")]
    is_pure_app_q: lean_obj::Obj,
    #[lean("splitMonadApp?")]
    split_monad_app_q: lean_obj::Obj,
    mk_monad_app: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Do.MonadInfo")]
pub struct MonadInfo {
    m: crate::lean::expr::Expr,
    u: crate::lean::level::Level,
    v: crate::lean::level::Level,
    cached_p_unit: crate::lean::expr::Expr,
    cached_p_unit_unit: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Elab.Do.MutVar")]
#[derive(LeanInhabited)]
#[lean(default = <MutVar as MutVarApi>::mk(<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing()), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), false))]
pub struct MutVar {
    ident: crate::init::prelude::TSyntax,
    base_id: crate::lean::expr::FVarId,
    erased: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Do.ReturnCont")]
pub struct ReturnCont {
    result_type: crate::lean::expr::Expr,
    k: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Do.SavedState", trivial)]
pub struct SavedState {
    term: crate::lean::elab::term::term_elab_m::TermSavedState,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ContInfo;
    pub struct Context;
    pub struct DoElemCont;
    pub struct DoOps;
    pub struct MonadInfo;
    pub struct MutVar;
    pub struct ReturnCont;
    pub struct SavedState;
}
