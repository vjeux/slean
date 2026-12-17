//! Lean module `Lean.Widget.TaggedText`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Widget.TaggedText")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanRepr)]
#[lean(no_red(ToJson, FromJson))]
pub enum TaggedText<T0> {
    Text(lean_obj::LString),
    Append(lean_obj::LArray<TaggedText<T0>>),
    Tag(T0, TaggedText<T0>),
}

#[lean_obj::lean_struct("_private.Lean.Widget.TaggedText.0.Lean.Widget.TaggedText.TaggedState")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lean.Widget.TaggedText.instInhabitedTaggedState"))]
#[lean(default = <TaggedState as TaggedStateApi>::mk(<TaggedText<crate::Prod<lean_obj::Nat, lean_obj::Nat>> as TaggedTextApi<crate::Prod<lean_obj::Nat, lean_obj::Nat>>>::text(lean_obj::LString::new("")), <crate::List<crate::Prod<lean_obj::Nat, crate::Prod<lean_obj::Nat, TaggedText<crate::Prod<lean_obj::Nat, lean_obj::Nat>>>>> as crate::ListApi<_>>::nil(), lean_obj::Nat::from_u64(0)))]
pub struct TaggedState {
    out: TaggedText<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
    tag_stack: crate::List<
        crate::Prod<
            lean_obj::Nat,
            crate::Prod<lean_obj::Nat, TaggedText<crate::Prod<lean_obj::Nat, lean_obj::Nat>>>,
        >,
    >,
    column: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TaggedText<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TaggedState;
}
