//! Lean module `Std.Http.Protocol.H1.Redirect`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Protocol.H1.RedirectBodyAction")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Repr), skip(Inhabited), skip(Elim))]
#[lean(default = crate::lean_std::http::protocol::h1::redirect::RedirectBodyAction::Empty)]
pub enum RedirectBodyAction {
    Empty,
    Replay,
}

#[lean_obj::lean_enum("Std.Http.Protocol.H1.RedirectOutcome")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <RedirectOutcome as RedirectOutcomeApi>::done())]
pub enum RedirectOutcome {
    Done,
    Follow { plan: RedirectPlan },
}

#[lean_obj::lean_struct("Std.Http.Protocol.H1.RedirectPlan")]
pub struct RedirectPlan {
    origin: crate::lean_std::http::data::uri::basic::Origin,
    target: crate::lean_std::http::data::uri::basic::RequestTarget,
    #[lean(scalar = u8)]
    method: crate::lean_std::http::data::method::Method,
    headers: crate::lean_std::http::data::headers::Headers,
    #[lean(scalar = u8)]
    body_action: RedirectBodyAction,
    is_cross_origin: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RedirectOutcome;
    pub struct RedirectPlan;
}
