//! Lean module `Lean.Meta.Match.MatcherInfo`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.Match.AltParamInfo")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(borrowed(Repr))]
#[lean(default = <AltParamInfo as AltParamInfoApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), false))]
pub struct AltParamInfo {
    num_fields: lean_obj::Nat,
    num_overlaps: lean_obj::Nat,
    has_unit_thunk: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Match.DiscrInfo", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <DiscrInfo as DiscrInfoApi>::mk(<crate::Option<crate::init::prelude::Name> as crate::OptionApi<_>>::none()))]
pub struct DiscrInfo {
    #[lean("hName?")]
    h_name_q: crate::Option<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.Meta.Match.Extension.Entry")]
pub struct Entry {
    name: crate::init::prelude::Name,
    info: MatcherInfo,
}

#[lean_obj::lean_struct("Lean.Meta.Match.Extension.State", trivial)]
pub struct State {
    map: crate::lean::data::s_map::SMap<crate::init::prelude::Name, MatcherInfo>,
}

#[lean_obj::lean_struct("Lean.Meta.Match.MatcherInfo")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <MatcherInfo as MatcherInfoApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <lean_obj::LArray<AltParamInfo>>::new(), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), <lean_obj::LArray<DiscrInfo>>::new(), <Overlaps as crate::derive::Inhabited>::default_value()))]
pub struct MatcherInfo {
    num_params: lean_obj::Nat,
    num_discrs: lean_obj::Nat,
    alt_infos: lean_obj::LArray<AltParamInfo>,
    #[lean("uElimPos?")]
    u_elim_pos_q: crate::Option<lean_obj::Nat>,
    discr_infos: lean_obj::LArray<DiscrInfo>,
    overlaps: Overlaps,
}

#[lean_obj::lean_struct("Lean.Meta.Match.Overlaps", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <Overlaps as OverlapsApi>::mk(<crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::Nat>> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::Nat>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>::nil(); 16]))))))]
pub struct Overlaps {
    map: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::Nat>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AltParamInfo;
    pub struct DiscrInfo;
    pub struct Entry;
    pub struct State;
    pub struct MatcherInfo;
    pub struct Overlaps;
}
