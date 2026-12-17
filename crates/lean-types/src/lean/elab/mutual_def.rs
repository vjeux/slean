//! Lean module `Lean.Elab.MutualDef`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.DefViewElabHeader")]
#[derive(LeanInhabited)]
#[lean(default = <DefViewElabHeader as DefViewElabHeaderApi>::mk(<crate::lean::elab::def_view::DefView as crate::derive::Inhabited>::default_value(), <crate::lean::elab::def_view::DefViewElabHeaderData as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::language::basic::SnapshotBundle<crate::lean::elab::term::term_elab_m::TacticParsedSnapshot>> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::language::basic::SnapshotBundle<crate::Option<crate::lean::elab::def_view::BodyProcessedSnapshot>>> as crate::OptionApi<_>>::none()))]
pub struct DefViewElabHeader {
    to_def_view: crate::lean::elab::def_view::DefView,
    to_def_view_elab_header_data: crate::lean::elab::def_view::DefViewElabHeaderData,
    #[lean("tacSnap?")]
    tac_snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<
            crate::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    #[lean("bodySnap?")]
    body_snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<
            crate::Option<crate::lean::elab::def_view::BodyProcessedSnapshot>,
        >,
    >,
}

#[lean_obj::lean_enum("Lean.Elab.Term.AsyncBodyInfo", inductive)]
pub enum AsyncBodyInfo {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Lean.Elab.Term.MutualClosure.ClosureState")]
pub struct ClosureState {
    new_local_decls: lean_obj::LArray<crate::lean::local_context::LocalDecl>,
    local_decls: lean_obj::LArray<crate::lean::local_context::LocalDecl>,
    new_let_decls: lean_obj::LArray<crate::lean::local_context::LocalDecl>,
    expr_args: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Elab.Term.MutualClosure.FixPoint.State")]
pub struct State {
    used_f_vars_map: lean_obj::Obj,
    modified: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Term.MutualClosure.LetRecClosure")]
pub struct LetRecClosure {
    r#ref: crate::init::prelude::Syntax,
    local_decls: lean_obj::LArray<crate::lean::local_context::LocalDecl>,
    closed: crate::lean::expr::Expr,
    to_lift: crate::lean::elab::term::term_elab_m::LetRecToLift,
}

#[lean_obj::lean_struct("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.ExprWithHoles")]
pub struct ExprWithHoles {
    r#ref: crate::init::prelude::Syntax,
    expr: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DefViewElabHeader;
    pub struct AsyncBodyInfo;
    pub struct ClosureState;
    pub struct State;
    pub struct LetRecClosure;
    pub struct ExprWithHoles;
}
