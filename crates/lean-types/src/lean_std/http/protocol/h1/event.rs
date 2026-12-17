//! Lean module `Std.Http.Protocol.H1.Event`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Event")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <Event as EventApi>::need_more_data(<crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none()))]
pub enum Event {
    EndHeaders {
        head: lean_obj::Obj,
    },
    NeedMoreData {
        size: crate::Option<lean_obj::Nat>,
    },
    Failed {
        err: crate::lean_std::http::protocol::h1::error::Error,
    },
    Close,
    CloseBody,
    NeedAnswer,
    Next,
    Continue,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Event;
}
