//! Lean module `Lean.Data.Markdown.Inline`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// `Lean.Markdown.Extensions`, represented by its field `latexMath`.
pub type Extensions = bool;

#[lean_obj::lean_struct("Lean.Markdown.ExternalRef")]
#[derive(LeanInhabited)]
#[lean(default = <ExternalRef as ExternalRefApi>::mk(lean_obj::LString::new(""), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), false))]
pub struct ExternalRef {
    destination: lean_obj::LString,
    #[lean("title?")]
    title_q: crate::Option<lean_obj::LString>,
    override_document: bool,
}

#[lean_obj::lean_enum("Lean.Markdown.Inline")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum Inline {
    Text {
        range: crate::init::data::string::subslice::Subslice,
    },
    Code {
        open_ticks: crate::init::data::string::subslice::Subslice,
        content: InlineCodeContent,
        close_ticks: crate::init::data::string::subslice::Subslice,
    },
    Italic {
        open_delim: crate::init::data::string::subslice::Subslice,
        content: lean_obj::LArray<Inline>,
        close_delim: crate::init::data::string::subslice::Subslice,
    },
    Bold {
        open_delim: crate::init::data::string::subslice::Subslice,
        content: lean_obj::LArray<Inline>,
        close_delim: crate::init::data::string::subslice::Subslice,
    },
    Link {
        open_bracket: crate::init::data::string::subslice::Subslice,
        text: lean_obj::LArray<Inline>,
        close_bracket: crate::init::data::string::subslice::Subslice,
        target: LinkTarget,
    },
    Image {
        bang: crate::init::data::string::subslice::Subslice,
        open_bracket: crate::init::data::string::subslice::Subslice,
        alt: lean_obj::LArray<Inline>,
        close_bracket: crate::init::data::string::subslice::Subslice,
        target: LinkTarget,
    },
    HardBreak {
        marker: crate::init::data::string::subslice::Subslice,
        newline: crate::init::data::string::subslice::Subslice,
    },
    Autolink {
        open_angle: crate::init::data::string::subslice::Subslice,
        url: crate::init::data::string::subslice::Subslice,
        close_angle: crate::init::data::string::subslice::Subslice,
        is_email: bool,
    },
    Math {
        open_dollars: crate::init::data::string::subslice::Subslice,
        content: MathContent,
        close_dollars: crate::init::data::string::subslice::Subslice,
        display: bool,
    },
    Html {
        lines: crate::lean::data::markdown::lines::Lines,
    },
    SoftBreak {
        range: crate::init::data::string::subslice::Subslice,
    },
    Escape {
        backslash: crate::init::data::string::subslice::Subslice,
        char: crate::init::data::string::subslice::Subslice,
    },
    Entity {
        range: crate::init::data::string::subslice::Subslice,
        value: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lean.Markdown.InlineCodeContent", trivial)]
pub struct InlineCodeContent {
    lines: crate::lean::data::markdown::lines::Lines,
}

#[lean_obj::lean_struct("Lean.Markdown.LinkDestination")]
pub struct LinkDestination {
    #[lean("angles?")]
    angles_q: crate::Option<
        crate::Prod<
            crate::init::data::string::subslice::Subslice,
            crate::init::data::string::subslice::Subslice,
        >,
    >,
    url: crate::init::data::string::subslice::Subslice,
}

#[lean_obj::lean_struct(
    "Lean.Markdown.LinkLabel",
    ctor = "_private.Lean.Data.Markdown.Inline.0.Lean.Markdown.LinkLabel.mk",
    trivial
)]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
pub struct LinkLabel {
    name: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Markdown.LinkTarget")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum LinkTarget {
    Inline {
        open_paren: crate::init::data::string::subslice::Subslice,
        destination: LinkDestination,
        close_paren: crate::init::data::string::subslice::Subslice,
        #[lean("title?")]
        title_q: crate::Option<LinkTitle>,
    },
    Reference {
        ref_target: RefTarget,
        label: crate::lean::data::markdown::lines::Lines,
        form: ReferenceLinkForm,
    },
}

#[lean_obj::lean_struct("Lean.Markdown.LinkTitle")]
pub struct LinkTitle {
    opener: crate::init::data::string::subslice::Subslice,
    content: crate::lean::data::markdown::lines::Lines,
    closer: crate::init::data::string::subslice::Subslice,
}

#[lean_obj::lean_struct("Lean.Markdown.MathContent", trivial)]
pub struct MathContent {
    lines: crate::lean::data::markdown::lines::Lines,
}

#[lean_obj::lean_struct("Lean.Markdown.RefDef")]
pub struct RefDef {
    open_bracket: crate::init::data::string::subslice::Subslice,
    label: crate::lean::data::markdown::lines::Lines,
    close_bracket: crate::init::data::string::subslice::Subslice,
    colon: crate::init::data::string::subslice::Subslice,
    destination: LinkDestination,
    #[lean("title?")]
    title_q: crate::Option<LinkTitle>,
}

#[lean_obj::lean_enum("Lean.Markdown.RefTarget")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum RefTarget {
    InDocument { definition: RefDef },
    External { r#ref: ExternalRef },
}

#[lean_obj::lean_enum("Lean.Markdown.ReferenceLinkForm")]
#[lean(extra(Elim = [&::lean_obj::Obj]))]
pub enum ReferenceLinkForm {
    Full {
        open_bracket: crate::init::data::string::subslice::Subslice,
        close_bracket: crate::init::data::string::subslice::Subslice,
    },
    Collapsed {
        open_bracket: crate::init::data::string::subslice::Subslice,
        close_bracket: crate::init::data::string::subslice::Subslice,
    },
    Shortcut,
}

/// `Hash`/`Eq` of [`LinkLabel`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::LinkLabel {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<LinkLabel as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <LinkLabel as lean_obj::Value>::cast_ref(a),
            <LinkLabel as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExternalRef;
    pub struct Inline;
    pub struct InlineCodeContent;
    pub struct LinkDestination;
    pub struct LinkLabel;
    pub struct LinkTarget;
    pub struct LinkTitle;
    pub struct MathContent;
    pub struct RefDef;
    pub struct RefTarget;
    pub struct ReferenceLinkForm;
}
