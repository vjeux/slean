//! Lean module `Init.Data.String.Iterate`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("String.Slice.ByteIterator")]
#[derive(LeanInhabited)]
#[lean(default = <ByteIterator as ByteIteratorApi>::mk(<crate::init::data::string::defs::Slice as crate::init::data::string::defs::SliceApi>::mk(lean_obj::LString::new(""), <crate::init::data::string::defs::StringPos as crate::init::data::string::defs::StringPosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))), <crate::init::data::string::defs::StringPos as crate::init::data::string::defs::StringPosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)))), <crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))))]
pub struct ByteIterator {
    s: crate::init::data::string::defs::Slice,
    offset: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_struct("String.Slice.PosIterator", trivial)]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [&::lean_obj::Obj]), no_red(Inhabited))]
#[lean(default = <PosIterator as PosIteratorApi>::mk(<crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)))))]
pub struct PosIterator {
    curr_pos: crate::init::data::string::defs::SlicePos,
}

#[lean_obj::lean_struct("String.Slice.RevPosIterator", trivial)]
#[derive(LeanInhabited)]
#[lean(no_inst(Inhabited), extra(Inhabited = [&::lean_obj::Obj]), no_red(Inhabited))]
#[lean(default = <RevPosIterator as RevPosIteratorApi>::mk(<crate::init::data::string::defs::SlicePos as crate::init::data::string::defs::SlicePosApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)))))]
pub struct RevPosIterator {
    curr_pos: crate::init::data::string::defs::SlicePos,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ByteIterator;
    pub struct PosIterator;
    pub struct RevPosIterator;
}
