//! Lean module `LeanExport.Parse`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("LeanExport.ExportedEnv")]
#[derive(LeanInhabited)]
#[lean(default = <ExportedEnv as ExportedEnvApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, crate::lean::declaration::ConstantInfo> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, crate::lean::declaration::ConstantInfo>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16])))), <lean_obj::LArray<crate::init::prelude::Name>>::new()))]
pub struct ExportedEnv {
    const_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::lean::declaration::ConstantInfo,
    >,
    const_order: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("_private.LeanExport.Parse.0.LeanExport.Parse.State")]
pub struct State {
    stream: crate::init::system::io::Stream,
    name_map:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::init::prelude::Name>,
    level_map:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean::level::Level>,
    expr_map:
        crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean::expr::Expr>,
    recursor_rule_map: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::lean::declaration::RecursorRule,
    >,
    const_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::lean::declaration::ConstantInfo,
    >,
    const_order: lean_obj::LArray<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExportedEnv;
    pub struct State;
}
