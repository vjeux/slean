//! Lean module `Std.Http.Protocol.H1.Reader`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Reader.BodyState")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <BodyState as BodyStateApi>::fixed(lean_obj::Nat::from_u64(0)))]
pub enum BodyState {
    Fixed {
        remaining: lean_obj::Nat,
    },
    ChunkedSize,
    ChunkedBody {
        ext: lean_obj::LArray<
            crate::Prod<
                crate::lean_std::http::data::chunk::ExtensionName,
                crate::Option<crate::lean_std::http::data::chunk::ExtensionValue>,
            >,
        >,
        remaining: lean_obj::Nat,
    },
    Trailers {
        ext: lean_obj::LArray<
            crate::Prod<
                crate::lean_std::http::data::chunk::ExtensionName,
                crate::Option<crate::lean_std::http::data::chunk::ExtensionValue>,
            >,
        >,
        count: lean_obj::Nat,
    },
    CloseDelimited,
}

#[lean_obj::lean_enum("Std.Http.Protocol.H1.Reader.State")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default =<State as StateApi>:: pending ())]
pub enum State {
    Pending,
    NeedStartLine,
    NeedHeader { count: lean_obj::Nat },
    ReadBody { body: BodyState },
    Continue { body: BodyState },
    Complete,
    Closed,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BodyState;
    pub struct State;
}
