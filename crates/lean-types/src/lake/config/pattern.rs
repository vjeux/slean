//! Lean module `Lake.Config.Pattern`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.PathPatDescr")]
pub enum PathPatDescr {
    Path {
        p: Pattern<lean_obj::LString, StrPatDescr>,
    },
    Extension {
        p: Pattern<lean_obj::LString, StrPatDescr>,
    },
    FileName {
        p: Pattern<lean_obj::LString, StrPatDescr>,
    },
}

#[lean_obj::lean_struct("Lake.Pattern")]
pub struct Pattern<T0, T1> {
    filter: lean_obj::Obj,
    name: crate::init::prelude::Name,
    #[lean("descr?")]
    descr_q: crate::Option<PatternDescr<T0, T1>>,
}

#[lean_obj::lean_enum("Lake.PatternDescr")]
pub enum PatternDescr<T0, T1> {
    Not {
        p: Pattern<T0, T1>,
    },
    All {
        ps: lean_obj::LArray<Pattern<T0, T1>>,
    },
    Any {
        ps: lean_obj::LArray<Pattern<T0, T1>>,
    },
    Coe {
        p: T1,
    },
}

#[lean_obj::lean_enum("Lake.StrPatDescr")]
#[derive(LeanInhabited)]
#[lean(default = <StrPatDescr as StrPatDescrApi>::mem(<lean_obj::LArray<lean_obj::LString>>::new()))]
pub enum StrPatDescr {
    Mem {
        xs: lean_obj::LArray<lean_obj::LString>,
    },
    StartsWith {
        affix: lean_obj::LString,
    },
    EndsWith {
        affix: lean_obj::LString,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PathPatDescr;
    pub struct Pattern<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct PatternDescr<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct StrPatDescr;
}
