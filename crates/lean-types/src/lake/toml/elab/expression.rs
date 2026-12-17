//! Lean module `Lake.Toml.Elab.Expression`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lake.Toml.Elab.Expression.0.Lake.Toml.ElabState")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lake.Toml.instInhabitedElabState"))]
#[lean(default = <ElabState as ElabStateApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <lean_obj::LArray<Keyval>>::new()))]
pub struct ElabState {
    key_tys: lean_obj::Obj,
    arr_key_tys: lean_obj::Obj,
    arr_parents: lean_obj::Obj,
    curr_arr_key: crate::init::prelude::Name,
    curr_key: crate::init::prelude::Name,
    items: lean_obj::LArray<Keyval>,
}

#[lean_obj::lean_enum("_private.Lake.Toml.Elab.Expression.0.Lake.Toml.KeyTy")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lake.Toml.instInhabitedKeyTy"))]
#[lean(default = crate::lake::toml::elab::expression::KeyTy::Value)]
pub enum KeyTy {
    Value,
    StdTable,
    Array,
    DottedPrefix,
    HeaderPrefix,
}

#[lean_obj::lean_struct("_private.Lake.Toml.Elab.Expression.0.Lake.Toml.Keyval")]
pub struct Keyval {
    r#ref: crate::init::prelude::Syntax,
    key: crate::init::prelude::Name,
    val: crate::lake::toml::data::value::Value,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElabState;
    pub struct Keyval;
}
