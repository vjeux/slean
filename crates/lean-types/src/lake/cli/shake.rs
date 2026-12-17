//! Lean module `Lake.CLI.Shake`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lake.CLI.Shake.0.Lake.Shake.Bitset", trivial)]
#[derive(LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(inst(Inhabited = "Lake.Shake.instInhabitedBitset"))]
#[lean(default = <Bitset as BitsetApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct Bitset {
    to_nat: lean_obj::Nat,
}

#[lean_obj::lean_struct("_private.Lake.CLI.Shake.0.Lake.Shake.Needs")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(inst(Inhabited = "Lake.Shake.instInhabitedNeeds"))]
#[lean(default = <Needs as NeedsApi>::mk(<Bitset as crate::derive::Inhabited>::default_value(), <Bitset as crate::derive::Inhabited>::default_value(), <Bitset as crate::derive::Inhabited>::default_value(), <Bitset as crate::derive::Inhabited>::default_value()))]
pub struct Needs {
    r#pub: Bitset,
    r#priv: Bitset,
    meta_pub: Bitset,
    meta_priv: Bitset,
}

#[lean_obj::lean_struct("_private.Lake.CLI.Shake.0.Lake.Shake.NeedsKind")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr), inst(Inhabited = "Lake.Shake.instInhabitedNeedsKind"))]
#[lean(default = <NeedsKind as NeedsKindApi>::mk(false, false))]
pub struct NeedsKind {
    is_exported: bool,
    is_meta: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Bitset;
    pub struct Needs;
    pub struct NeedsKind;
}
