//! Lean module `Init.Data.String.Pattern.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("String.Slice.Pattern.ForwardPattern")]
pub struct ForwardPattern<T0> {
    #[lean("skipPrefix?")]
    skip_prefix_q: lean_obj::Obj,
    #[lean("skipPrefixOfNonempty?")]
    skip_prefix_of_nonempty_q: lean_obj::Obj,
    starts_with: lean_obj::Obj,
}

#[lean_obj::lean_enum("String.Slice.Pattern.SearchStep")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited), skip(Elim))]
#[lean(default = <SearchStep as SearchStepApi>::rejected(<crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))), <crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)))))]
pub enum SearchStep {
    Rejected {
        start_pos: crate::init::data::string::defs::SlicePos,
        end_pos: crate::init::data::string::defs::SlicePos,
    },
    Matched {
        start_pos: crate::init::data::string::defs::SlicePos,
        end_pos: crate::init::data::string::defs::SlicePos,
    },
}

#[lean_obj::lean_struct(
    "String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher",
    trivial
)]
pub struct DefaultBackwardSearcher<T0> {
    curr_pos: crate::init::data::string::defs::SlicePos,
}

#[lean_obj::lean_struct(
    "String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher",
    trivial
)]
pub struct DefaultForwardSearcher<T0> {
    curr_pos: crate::init::data::string::defs::SlicePos,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ForwardPattern<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SearchStep;
    pub struct DefaultBackwardSearcher<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct DefaultForwardSearcher<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
