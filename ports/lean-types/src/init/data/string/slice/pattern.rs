//! Lean module `Init.Data.String.Slice.Pattern`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("String.Slice.RevSplitIterator")]
#[lean(skip(Elim))]
pub enum RevSplitIterator<T0, T1> {
    Operating {
        curr_pos: crate::init::data::string::defs::SlicePos,
        searcher: crate::init::data::iterators::basic::Iter<
            T0,
            crate::init::data::string::pattern::basic::SearchStep,
        >,
    },
    AtEnd,
}

#[lean_obj::lean_enum("String.Slice.SplitInclusiveIterator")]
#[lean(skip(Elim))]
pub enum SplitInclusiveIterator<T0, T1> {
    Operating {
        curr_pos: crate::init::data::string::defs::SlicePos,
        searcher: crate::init::data::iterators::basic::Iter<
            T0,
            crate::init::data::string::pattern::basic::SearchStep,
        >,
    },
    AtEnd,
}

#[lean_obj::lean_enum("String.Slice.SplitIterator")]
#[lean(skip(Elim))]
pub enum SplitIterator<T0, T1> {
    Operating {
        curr_pos: crate::init::data::string::defs::SlicePos,
        searcher: crate::init::data::iterators::basic::Iter<
            T0,
            crate::init::data::string::pattern::basic::SearchStep,
        >,
    },
    AtEnd,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RevSplitIterator<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct SplitInclusiveIterator<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct SplitIterator<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
