//! Lean module `Lean.Meta.Tactic.Grind.Attr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Grind.AttrKind")]
pub enum AttrKind {
    Ematch {
        k: crate::lean::meta::tactic::grind::extension::EMatchTheoremKind,
    },
    Cases {
        eager: bool,
    },
    Intro,
    Infer,
    Ext,
    Symbol {
        prio: lean_obj::Nat,
    },
    Inj,
    #[lean(fn = fun_cc)]
    FunCC,
    Norm {
        post: bool,
        inv: bool,
    },
    Unfold,
    Homo {
        fallback: bool,
    },
    HomoPred,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AttrKind;
}
