//! Lean module `Lean.Data.Options`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MonadOptions")]
pub struct MonadOptions<T0> {
    get_options: T0,
    get_options_unrestricted: T0,
}

#[lean_obj::lean_struct("Lean.MonadWithOptions", trivial)]
pub struct MonadWithOptions<T0> {
    with_options: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Option")]
pub struct Option<T0> {
    name: crate::init::prelude::Name,
    def_value: T0,
}

#[lean_obj::lean_struct("Lean.Option.Decl")]
pub struct Decl<T0> {
    def_value: T0,
    descr: lean_obj::LString,
    #[lean("deprecation?")]
    deprecation_q: crate::Option<OptionDeprecation>,
}

#[lean_obj::lean_struct("Lean.OptionDecl")]
#[derive(LeanInhabited)]
#[lean(default = <OptionDecl as OptionDeclApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("Lean")), lean_obj::LString::new("instInhabitedOptionDecl")), lean_obj::LString::new("default")), <crate::lean::data::kv_map::DataValue as crate::derive::Inhabited>::default_value(), lean_obj::LString::new(""), <crate::Option<OptionDeprecation> as crate::OptionApi<_>>::none()))]
pub struct OptionDecl {
    name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
    def_value: crate::lean::data::kv_map::DataValue,
    descr: lean_obj::LString,
    #[lean("deprecation?")]
    deprecation_q: crate::Option<OptionDeprecation>,
}

#[lean_obj::lean_struct("Lean.OptionDeprecation")]
#[derive(LeanInhabited)]
#[lean(default = <OptionDeprecation as OptionDeprecationApi>::mk(lean_obj::LString::new(""), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none()))]
pub struct OptionDeprecation {
    since: lean_obj::LString,
    #[lean("text?")]
    text_q: crate::Option<lean_obj::LString>,
    #[lean("newName?")]
    new_name_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Options", ctor = "_private.Lean.Data.Options.0.Lean.Options.mk")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Options.map", of = "map")]
#[lean(proj = "Lean.Options.hasTrace", of = "hasTrace")]
#[lean(arg = map, ty = lean_obj::Obj)]
#[lean(arg = has_trace, ty = bool)]
#[lean(struct_ctor = "_private.Lean.Data.Options.0.Lean.Options.mk")]
pub struct Options {
    map: lean_obj::Obj,
    has_trace: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadOptions<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadWithOptions<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Option<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Decl<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct OptionDecl;
    pub struct OptionDeprecation;
    pub struct Options;
}
