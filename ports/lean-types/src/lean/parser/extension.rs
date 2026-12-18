//! Lean module `Lean.Parser.Extension`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Parser.AliasValue")]
pub enum AliasValue<T0> {
    Const { p: T0 },
    Unary { p: lean_obj::Obj },
    Binary { p: lean_obj::Obj },
}

#[lean_obj::lean_struct("Lean.Parser.ParserAliasInfo")]
pub struct ParserAliasInfo {
    decl_name: crate::init::prelude::Name,
    #[lean("stackSz?")]
    stack_sz_q: crate::Option<lean_obj::Nat>,
    auto_group_args: bool,
}

#[lean_obj::lean_struct("Lean.Parser.ParserAttributeHook", trivial)]
pub struct ParserAttributeHook {
    post_add: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Parser.ParserExtension.Entry")]
#[derive(LeanInhabited)]
#[lean(default = <Entry as EntryApi>::token(lean_obj::LString::new("")))]
pub enum Entry {
    Token {
        val: lean_obj::LString,
    },
    Kind {
        val: crate::init::prelude::Name,
    },
    Category {
        cat_name: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
        #[lean(scalar = u8)]
        behavior: crate::lean::parser::basic::LeadingIdentBehavior,
    },
    Parser {
        cat_name: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
        leading: bool,
        p: crate::lean::parser::types::Parser,
        prio: lean_obj::Nat,
    },
}

#[lean_obj::lean_enum("Lean.Parser.ParserExtension.OLeanEntry")]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <OLeanEntry as OLeanEntryApi>::token(lean_obj::LString::new("")))]
pub enum OLeanEntry {
    Token {
        val: lean_obj::LString,
    },
    Kind {
        val: crate::init::prelude::Name,
    },
    Category {
        cat_name: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
        #[lean(scalar = u8)]
        behavior: crate::lean::parser::basic::LeadingIdentBehavior,
    },
    Parser {
        cat_name: crate::init::prelude::Name,
        decl_name: crate::init::prelude::Name,
        leading: bool,
        first_tokens: crate::lean::parser::types::FirstTokens,
        prio: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Parser.ParserExtension.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::lean::data::trie::Trie<lean_obj::LString> as crate::lean::data::trie::TrieApi<lean_obj::LString>>::leaf(<crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none()), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, lean_obj::Obj>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::parser::basic::ParserCategory>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct State {
    tokens: crate::lean::data::trie::Trie<lean_obj::LString>,
    kinds: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        lean_obj::Obj,
    >,
    categories: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::lean::parser::basic::ParserCategory,
    >,
    aliases: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Parser.ParserResolution")]
pub enum ParserResolution {
    Category {
        cat: crate::init::prelude::Name,
    },
    Parser {
        decl: crate::init::prelude::Name,
        is_descr: bool,
    },
    Alias {
        p: AliasValue<crate::lean::parser::types::Parser>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AliasValue<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ParserAliasInfo;
    pub struct ParserAttributeHook;
    pub struct Entry;
    pub struct OLeanEntry;
    pub struct State;
    pub struct ParserResolution;
}
