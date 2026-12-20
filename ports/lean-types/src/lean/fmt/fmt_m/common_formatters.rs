//! Lean module `Lean.Fmt.FmtM.CommonFormatters`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.BinderKind")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = BinderKind::Explicit)]
pub enum BinderKind {
    Explicit,
    Implicit,
    Instance,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.BinderWithDependents")]
#[derive(LeanInhabited)]
#[lean(default =<BinderWithDependents as BinderWithDependentsApi>:: mk (lean_obj::Nat::from_u64 (0) ,<BinderKind as crate::derive::Inhabited>:: default_value () ,<crate::init::prelude::TSyntax as crate::init::prelude::TSyntaxApi>:: mk (< crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>:: missing ()) ,<crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>:: none () ,<crate::Option<crate::init::prelude::Syntax> as crate::OptionApi<_>>:: none () ,<lean_obj::LArray<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>>>:: new ()))]
pub struct BinderWithDependents {
    idx: lean_obj::Nat,
    #[lean(scalar = u8)]
    kind: BinderKind,
    binder: crate::init::prelude::TSyntax,
    #[lean("type?")]
    type_q: crate::Option<crate::init::prelude::Syntax>,
    #[lean("default?")]
    default_q: crate::Option<crate::init::prelude::Syntax>,
    dependents: lean_obj::LArray<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>>,
}

#[lean_obj::lean_struct("_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.PendingBinderGroup")]
#[derive(LeanInhabited)]
#[lean(default =<PendingBinderGroup as PendingBinderGroupApi>:: mk (< lean_obj::LArray<BinderWithDependents>>:: new () ,<crate::lean_std::data::hash_set::basic::HashSet<crate::Boxed<BinderKind>> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::Boxed<BinderKind>>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<crate::Boxed<BinderKind>, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Boxed<BinderKind>, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Boxed<BinderKind>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Boxed<BinderKind>, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Boxed<BinderKind>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Boxed<BinderKind>, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Boxed<BinderKind>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Boxed<BinderKind>, lean_obj::Obj>>:: nil () ; 16]))))) ,<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat> as crate::lean_std::data::hash_set::basic::HashSetApi<lean_obj::Nat>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<lean_obj::Nat, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<lean_obj::Nat, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<lean_obj::Nat, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<lean_obj::Nat, lean_obj::Obj>>:: nil () ; 16]))))) ,<crate::lean_std::data::hash_set::basic::HashSet<crate::Boxed<bool>> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::Boxed<bool>>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<crate::Boxed<bool>, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Boxed<bool>, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Boxed<bool>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Boxed<bool>, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Boxed<bool>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Boxed<bool>, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Boxed<bool>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Boxed<bool>, lean_obj::Obj>>:: nil () ; 16]))))) ,<crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Syntax> as crate::lean_std::data::hash_set::basic::HashSetApi<crate::init::prelude::Syntax>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Syntax, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Syntax, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Syntax, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Syntax, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Syntax, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Syntax, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Syntax, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Syntax, lean_obj::Obj>>:: nil () ; 16])))))))]
pub struct PendingBinderGroup {
    binders: lean_obj::LArray<BinderWithDependents>,
    kinds: crate::lean_std::data::hash_set::basic::HashSet<crate::Boxed<BinderKind>>,
    dependents: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
    default_kinds: crate::lean_std::data::hash_set::basic::HashSet<crate::Boxed<bool>>,
    types: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Syntax>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BinderWithDependents;
    pub struct PendingBinderGroup;
}
