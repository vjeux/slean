//! Lean module `Lean.Elab.DefView`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.BodyProcessedSnapshot")]
pub struct BodyProcessedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    state: crate::lean::elab::term::term_elab_m::TermSavedState,
    value: crate::lean::expr::Expr,
    more_snaps: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
}

#[lean_obj::lean_enum("Lean.Elab.DefKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::elab::def_view::DefKind::Def)]
pub enum DefKind {
    Def,
    Instance,
    Theorem,
    Example,
    Opaque,
    Abbrev,
}

#[lean_obj::lean_struct("Lean.Elab.DefParsed")]
pub struct DefParsed {
    full_header_ref: crate::init::prelude::Syntax,
    header_processed_snap:
        crate::lean::language::basic::SnapshotTask<crate::Option<HeaderProcessedSnapshot>>,
}

#[lean_obj::lean_struct("Lean.Elab.DefView")]
#[derive(LeanInhabited)]
#[lean(default = <DefView as DefViewApi>::mk(<DefKind as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::elab::decl_modifiers::Modifiers as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>::none(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::Option<crate::init::prelude::TSyntax> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::language::basic::SnapshotBundle<crate::Option<HeaderProcessedSnapshot>>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LArray<crate::init::prelude::Syntax>> as crate::OptionApi<_>>::none()))]
pub struct DefView {
    #[lean(scalar = u8)]
    kind: DefKind,
    r#ref: crate::init::prelude::Syntax,
    header_ref: crate::init::prelude::Syntax,
    modifiers: crate::lean::elab::decl_modifiers::Modifiers,
    decl_id: crate::init::prelude::Syntax,
    binders: crate::init::prelude::Syntax,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
    value: crate::init::prelude::Syntax,
    #[lean("docString?")]
    doc_string_q: crate::Option<crate::init::prelude::TSyntax>,
    #[lean("headerSnap?")]
    header_snap_q: crate::Option<
        crate::lean::language::basic::SnapshotBundle<crate::Option<HeaderProcessedSnapshot>>,
    >,
    #[lean("deriving?")]
    deriving_q: crate::Option<lean_obj::LArray<crate::init::prelude::Syntax>>,
}

#[lean_obj::lean_struct("Lean.Elab.DefViewElabHeaderData")]
#[derive(LeanInhabited)]
#[lean(default = <DefViewElabHeaderData as DefViewElabHeaderDataApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <lean_obj::LArray<crate::init::prelude::Syntax>>::new(), lean_obj::Nat::from_u64(0), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct DefViewElabHeaderData {
    short_decl_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    level_names: crate::List<crate::init::prelude::Name>,
    binder_ids: lean_obj::LArray<crate::init::prelude::Syntax>,
    num_params: lean_obj::Nat,
    r#type: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Elab.DefsParsedSnapshot")]
pub struct DefsParsedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    defs: lean_obj::LArray<DefParsed>,
    post_body_snap:
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
}

#[lean_obj::lean_struct("Lean.Elab.HeaderProcessedSnapshot")]
pub struct HeaderProcessedSnapshot {
    to_snapshot: crate::lean::language::basic::Snapshot,
    view_: DefViewElabHeaderData,
    state: crate::lean::elab::term::term_elab_m::TermSavedState,
    #[lean("tacStx?")]
    tac_stx_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("tacSnap?")]
    tac_snap_q: crate::Option<
        crate::lean::language::basic::SnapshotTask<
            crate::lean::elab::term::term_elab_m::TacticParsedSnapshot,
        >,
    >,
    body_stx: crate::init::prelude::Syntax,
    body_snap: crate::lean::language::basic::SnapshotTask<crate::Option<BodyProcessedSnapshot>>,
    more_snaps: lean_obj::LArray<
        crate::lean::language::basic::SnapshotTask<crate::lean::language::basic::SnapshotTree>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BodyProcessedSnapshot;
    pub struct DefParsed;
    pub struct DefView;
    pub struct DefViewElabHeaderData;
    pub struct DefsParsedSnapshot;
    pub struct HeaderProcessedSnapshot;
}
