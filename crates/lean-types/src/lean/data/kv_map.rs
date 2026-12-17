//! Lean module `Lean.Data.KVMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.DataValue")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <DataValue as DataValueApi>::of_string(lean_obj::LString::new("")))]
pub enum DataValue {
    OfString { v: lean_obj::LString },
    OfBool { v: bool },
    OfName { v: crate::init::prelude::Name },
    OfNat { v: lean_obj::Nat },
    OfInt { v: lean_obj::Int },
    OfSyntax { v: crate::init::prelude::Syntax },
}

#[lean_obj::lean_struct("Lean.KVMap", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <KVMap as KVMapApi>::mk(<crate::List<crate::Prod<crate::init::prelude::Name, DataValue>> as crate::ListApi<_>>::nil()))]
pub struct KVMap {
    entries: crate::List<crate::Prod<crate::init::prelude::Name, DataValue>>,
}

#[lean_obj::lean_struct("Lean.KVMap.Value")]
pub struct Value<T0> {
    to_data_value: lean_obj::Obj,
    #[lean("ofDataValue?")]
    of_data_value_q: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DataValue;
    pub struct KVMap;
    pub struct Value<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
