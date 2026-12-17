//! Lean module `Lean.Elab.Command.Scope`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Command.Scope")]
#[derive(LeanInhabited)]
#[lean(default = <Scope as ScopeApi>::mk(lean_obj::LString::new(""), <crate::lean::data::options::Options as crate::lean::data::options::OptionsApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), false), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::List<crate::lean::data::open_decl::OpenDecl> as crate::ListApi<_>>::nil(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), <crate::List<crate::init::prelude::Name> as crate::ListApi<_>>::nil(), false, false, false, <crate::List<crate::init::prelude::TSyntax> as crate::ListApi<_>>::nil()))]
pub struct Scope {
    header: lean_obj::LString,
    opts: crate::lean::data::options::Options,
    curr_namespace: crate::init::prelude::Name,
    open_decls: crate::List<crate::lean::data::open_decl::OpenDecl>,
    level_names: crate::List<crate::init::prelude::Name>,
    var_decls: lean_obj::LArray<crate::init::prelude::TSyntax>,
    var_u_ids: lean_obj::LArray<crate::init::prelude::Name>,
    included_vars: crate::List<crate::init::prelude::Name>,
    omitted_vars: crate::List<crate::init::prelude::Name>,
    is_noncomputable: bool,
    is_public: bool,
    is_meta: bool,
    attrs: crate::List<crate::init::prelude::TSyntax>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Scope;
}
