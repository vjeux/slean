//! Lean module `Lean.DocString.Types`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Doc.Block")]
#[derive(LeanBEq, LeanRepr, LeanOrd)]
pub enum Block<T0, T1> {
    Para {
        contents: lean_obj::LArray<Inline<T0>>,
    },
    Code {
        content: lean_obj::LString,
    },
    Ul {
        items: lean_obj::LArray<ListItem<Block<T0, T1>>>,
    },
    Ol {
        start: lean_obj::Int,
        items: lean_obj::LArray<ListItem<Block<T0, T1>>>,
    },
    Dl {
        items: lean_obj::LArray<DescItem<Inline<T0>, Block<T0, T1>>>,
    },
    Blockquote {
        items: lean_obj::LArray<Block<T0, T1>>,
    },
    Concat {
        content: lean_obj::LArray<Block<T0, T1>>,
    },
    Other {
        container: T1,
        content: lean_obj::LArray<Block<T0, T1>>,
    },
}

#[lean_obj::lean_struct("Lean.Doc.DescItem")]
#[derive(LeanBEq, LeanRepr, LeanOrd)]
#[lean(borrowed(BEq), borrowed(Ord))]
pub struct DescItem<T0, T1> {
    term: lean_obj::LArray<T0>,
    desc: lean_obj::LArray<T1>,
}

#[lean_obj::lean_enum("Lean.Doc.Inline")]
#[derive(LeanBEq, LeanRepr, LeanOrd)]
pub enum Inline<T0> {
    Text {
        string: lean_obj::LString,
    },
    Emph {
        content: lean_obj::LArray<Inline<T0>>,
    },
    Bold {
        content: lean_obj::LArray<Inline<T0>>,
    },
    Code {
        string: lean_obj::LString,
    },
    Math {
        #[lean(scalar = u8)]
        mode: MathMode,
        string: lean_obj::LString,
    },
    Linebreak {
        string: lean_obj::LString,
    },
    Link {
        content: lean_obj::LArray<Inline<T0>>,
        url: lean_obj::LString,
    },
    Footnote {
        name: lean_obj::LString,
        content: lean_obj::LArray<Inline<T0>>,
    },
    Image {
        alt: lean_obj::LString,
        url: lean_obj::LString,
    },
    Concat {
        content: lean_obj::LArray<Inline<T0>>,
    },
    Other {
        container: T0,
        content: lean_obj::LArray<Inline<T0>>,
    },
}

#[lean_obj::lean_struct("Lean.Doc.ListItem", trivial)]
#[derive(LeanBEq, LeanRepr, LeanOrd)]
#[lean(borrowed(BEq, Ord))]
pub struct ListItem<T0> {
    contents: lean_obj::LArray<T0>,
}

#[lean_obj::lean_enum("Lean.Doc.MathMode")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanOrd)]
pub enum MathMode {
    Inline,
    Display,
}

#[lean_obj::lean_struct("Lean.Doc.Part")]
#[derive(LeanBEq, LeanRepr, LeanOrd)]
pub struct Part<T0, T1, T2> {
    title: lean_obj::LArray<Inline<T0>>,
    title_string: lean_obj::LString,
    metadata: crate::Option<T2>,
    content: lean_obj::LArray<Block<T0, T1>>,
    sub_parts: lean_obj::LArray<Part<T0, T1, T2>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Block<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct DescItem<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Inline<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ListItem<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Part<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
}
