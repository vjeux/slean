//! Lean module `Lean.Util.LeanOptions`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.LeanOption")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <LeanOption as LeanOptionApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <LeanOptionValue as crate::derive::Inhabited>::default_value()))]
pub struct LeanOption {
    name: crate::init::prelude::Name,
    value: LeanOptionValue,
}

#[lean_obj::lean_enum("Lean.LeanOptionValue")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <LeanOptionValue as LeanOptionValueApi>::of_string(lean_obj::LString::new("")))]
pub enum LeanOptionValue {
    OfString { s: lean_obj::LString },
    OfBool { b: bool },
    OfNat { n: lean_obj::Nat },
}

#[lean_obj::lean_struct("Lean.LeanOptions", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <LeanOptions as LeanOptionsApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
#[lean(reprfield = "values", get = values, cast = crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, LeanOptionValue>)]
#[lean(borrowed(Repr))]
pub struct LeanOptions {
    values: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LeanOption;
    pub struct LeanOptionValue;
    pub struct LeanOptions;
}
