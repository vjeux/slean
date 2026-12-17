//! Lean module `Lean.Elab.Do.Control`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Do.ControlStack")]
pub struct ControlStack {
    description: lean_obj::Obj,
    m: lean_obj::Obj,
    st_m: lean_obj::Obj,
    run_in_base: lean_obj::Obj,
    restore_cont: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Do.EffectForwarder")]
pub struct EffectForwarder {
    orig_cont: crate::lean::elab::r#do::basic::DoElemCont,
    #[lean("returnBase?")]
    return_base_q: crate::Option<ControlStack>,
    #[lean("breakBase?")]
    break_base_q: crate::Option<ControlStack>,
    #[lean("continueBase?")]
    continue_base_q: crate::Option<ControlStack>,
    lifted_stack: ControlStack,
    lifted_do_block_result_type: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ControlStack;
    pub struct EffectForwarder;
}
