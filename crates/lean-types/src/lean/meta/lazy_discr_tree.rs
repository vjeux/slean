//! Lean module `Lean.Meta.LazyDiscrTree`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree")]
pub struct LazyDiscrTree<T0> {
    tries: lean_obj::LArray<Trie<T0>>,
    roots: crate::lean_std::data::hash_map::basic::HashMap<Key, lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.Cache")]
pub struct Cache {
    ngen: crate::init::meta_types::NameGenerator,
    core: crate::lean::core_m::Cache,
    meta: crate::lean::meta::basic::Cache,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.ImportData", trivial)]
pub struct ImportData {
    errors: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.ImportFailure")]
pub struct ImportFailure {
    module: crate::init::prelude::Name,
    r#const: crate::init::prelude::Name,
    exception: crate::lean::exception::Exception,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.InitEntry")]
pub struct InitEntry<T0> {
    key: Key,
    entry: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.InitResults")]
pub struct InitResults<T0> {
    tree: PreDiscrTree<T0>,
    errors: lean_obj::LArray<ImportFailure>,
}

#[lean_obj::lean_enum("Lean.Meta.LazyDiscrTree.Key")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = <Key as KeyApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0)))]
pub enum Key {
    Const(crate::init::prelude::Name, lean_obj::Nat),
    Fvar(crate::lean::expr::FVarId, lean_obj::Nat),
    Lit(crate::lean::expr::Literal),
    Star,
    Other,
    Arrow,
    Proj(crate::init::prelude::Name, lean_obj::Nat, lean_obj::Nat),
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.MatchResult", trivial)]
pub struct MatchResult<T0> {
    elts: lean_obj::LArray<lean_obj::LArray<lean_obj::LArray<T0>>>,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.ModuleDiscrTreeRef", trivial)]
pub struct ModuleDiscrTreeRef<T0> {
    r#ref: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.PartialMatch")]
#[derive(LeanInhabited)]
#[lean(default = <PartialMatch as PartialMatchApi>::mk(<lean_obj::LArray<crate::lean::expr::Expr>>::new(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct PartialMatch {
    todo: lean_obj::LArray<crate::lean::expr::Expr>,
    score: lean_obj::Nat,
    c: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.LazyDiscrTree.PreDiscrTree")]
pub struct PreDiscrTree<T0> {
    roots: crate::lean_std::data::hash_map::basic::HashMap<Key, lean_obj::Nat>,
    tries: lean_obj::LArray<lean_obj::LArray<lean_obj::Obj>>,
}

#[lean_obj::lean_struct(
    "Lean.Meta.LazyDiscrTree.Trie",
    ctor = "Lean.Meta.LazyDiscrTree.Trie.node"
)]
pub struct Trie<T0> {
    values: lean_obj::LArray<T0>,
    star: lean_obj::Nat,
    children: crate::lean_std::data::hash_map::basic::HashMap<Key, lean_obj::Nat>,
    pending: lean_obj::LArray<lean_obj::Obj>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LazyDiscrTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Cache;
    pub struct ImportData;
    pub struct ImportFailure;
    pub struct InitEntry<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct InitResults<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Key;
    pub struct MatchResult<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ModuleDiscrTreeRef<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PartialMatch;
    pub struct PreDiscrTree<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Trie<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
