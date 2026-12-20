//! Lean module `Lean.Fmt.Formatters.Lean.Parser.Term`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Fmt.fmtStr.Element")]
#[derive(LeanInhabited)]
#[lean(default =<Element as ElementApi>:: word (lean_obj::LString::new ("")))]
pub enum Element {
    Word {
        s: lean_obj::LString,
    },
    Ws {
        s: lean_obj::LString,
    },
    Nl {
        cr: bool,
        post: lean_obj::LString,
    },
    Gap,
    Interp {
        term: crate::lean::fmt::core::basic::Doc<crate::lean::fmt::core::formatter::DefaultCost>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Element;
}
pub mod basic;
