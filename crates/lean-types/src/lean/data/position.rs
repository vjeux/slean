//! Lean module `Lean.Data.Position`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.FileMap")]
#[derive(LeanInhabited)]
#[lean(default = <FileMap as FileMapApi>::mk(lean_obj::LString::new(""), <lean_obj::LArray<crate::init::prelude::PosRaw>>::new()))]
pub struct FileMap {
    source: lean_obj::LString,
    positions: lean_obj::LArray<crate::init::prelude::PosRaw>,
}

#[lean_obj::lean_struct("Lean.MonadFileMap", trivial)]
pub struct MonadFileMap<T0> {
    get_file_map: T0,
}

#[lean_obj::lean_struct("Lean.Position")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(default = <Position as PositionApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct Position {
    line: lean_obj::Nat,
    column: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FileMap;
    pub struct MonadFileMap<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Position;
}
