//! Lean module `Lean.Parser.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Parser.LeadingIdentBehavior")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::parser::basic::LeadingIdentBehavior::Default)]
pub enum LeadingIdentBehavior {
    Default,
    Symbol,
    Both,
}

#[lean_obj::lean_enum("Lean.Parser.OrElseOnAntiquotBehavior")]
#[derive(LeanBEq)]
pub enum OrElseOnAntiquotBehavior {
    AcceptLhs,
    TakeLongest,
    Merge,
}

#[lean_obj::lean_struct("Lean.Parser.ParserCategory")]
#[derive(LeanInhabited)]
#[lean(default = <ParserCategory as ParserCategoryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj>>>::null(); 32]))), <PrattParsingTables as PrattParsingTablesApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::List<crate::Prod<crate::lean::parser::types::Parser, lean_obj::Nat>> as crate::ListApi<_>>::nil(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::List<crate::Prod<crate::lean::parser::types::Parser, lean_obj::Nat>> as crate::ListApi<_>>::nil()), <LeadingIdentBehavior as crate::derive::Inhabited>::default_value()))]
pub struct ParserCategory {
    decl_name: crate::init::prelude::Name,
    kinds: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        lean_obj::Obj,
    >,
    tables: PrattParsingTables,
    #[lean(scalar = u8)]
    behavior: LeadingIdentBehavior,
}

#[lean_obj::lean_struct("Lean.Parser.PrattParsingTables")]
pub struct PrattParsingTables {
    leading_table: lean_obj::Obj,
    leading_parsers: crate::List<crate::Prod<crate::lean::parser::types::Parser, lean_obj::Nat>>,
    trailing_table: lean_obj::Obj,
    trailing_parsers: crate::List<crate::Prod<crate::lean::parser::types::Parser, lean_obj::Nat>>,
}

#[lean_obj::lean_struct("Lean.Parser.RecoveryContext")]
#[derive(LeanBEq, LeanRepr)]
pub struct RecoveryContext {
    initial_pos: crate::init::prelude::PosRaw,
    initial_size: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ParserCategory;
    pub struct PrattParsingTables;
    pub struct RecoveryContext;
}
