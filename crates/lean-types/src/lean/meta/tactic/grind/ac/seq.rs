//! Lean module `Lean.Meta.Tactic.Grind.AC.Seq`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Grind.AC.SubseqResult")]
pub enum SubseqResult {
    False,
    Exact,
    Prefix {
        s: crate::init::grind::ac::Seq,
    },
    Suffix {
        s: crate::init::grind::ac::Seq,
    },
    Middle {
        p: crate::init::grind::ac::Seq,
        s: crate::init::grind::ac::Seq,
    },
}

#[lean_obj::lean_enum("Lean.Grind.AC.SubsetResult")]
pub enum SubsetResult {
    False,
    Exact,
    Strict { s: crate::init::grind::ac::Seq },
}

#[lean_obj::lean_enum("_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.StartsWithResult")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Grind.AC.instInhabitedStartsWithResult"))]
#[lean(default = <StartsWithResult as StartsWithResultApi>::r#false())]
pub enum StartsWithResult {
    False,
    Exact,
    Prefix { s: crate::init::grind::ac::Seq },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SubseqResult;
    pub struct SubsetResult;
    pub struct StartsWithResult;
}
