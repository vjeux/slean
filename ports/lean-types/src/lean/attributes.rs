//! Lean module `Lean.Attributes`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.AttributeApplicationTime")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::attributes::AttributeApplicationTime::AfterTypeChecking)]
pub enum AttributeApplicationTime {
    AfterTypeChecking,
    AfterCompilation,
    BeforeElaboration,
}

#[lean_obj::lean_struct("Lean.AttributeExtensionOLeanEntry")]
pub struct AttributeExtensionOLeanEntry {
    builder_id: crate::init::prelude::Name,
    r#ref: crate::init::prelude::Name,
    args: crate::List<crate::lean::data::kv_map::DataValue>,
}

#[lean_obj::lean_struct("Lean.AttributeExtensionState")]
#[derive(LeanInhabited)]
#[lean(default = <AttributeExtensionState as AttributeExtensionStateApi>::mk(<crate::List<AttributeExtensionOLeanEntry> as crate::ListApi<_>>::nil(), <crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, AttributeImpl> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::init::prelude::Name, AttributeImpl>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::init::prelude::Name, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::init::prelude::Name, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::init::prelude::Name, lean_obj::Obj>>::nil(); 16]))))))]
pub struct AttributeExtensionState {
    new_entries: crate::List<AttributeExtensionOLeanEntry>,
    map: crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, AttributeImpl>,
}

#[lean_obj::lean_struct("Lean.AttributeImpl")]
pub struct AttributeImpl {
    to_attribute_impl_core: AttributeImplCore,
    add: lean_obj::Obj,
    erase: lean_obj::Obj,
    forwarded_attrs: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.AttributeImplCore")]
#[derive(LeanInhabited)]
#[lean(default = <AttributeImplCore as AttributeImplCoreApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("Lean")), lean_obj::LString::new("instInhabitedAttributeImplCore")), lean_obj::LString::new("default")), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new(""), crate::lean::attributes::AttributeApplicationTime::AfterTypeChecking))]
pub struct AttributeImplCore {
    r#ref: crate::init::prelude::Name,
    name: crate::init::prelude::Name,
    descr: lean_obj::LString,
    #[lean(scalar = u8)]
    application_time: AttributeApplicationTime,
}

#[lean_obj::lean_enum("Lean.AttributeKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::attributes::AttributeKind::Global)]
pub enum AttributeKind {
    Global,
    Local,
    Scoped,
}

#[lean_obj::lean_struct("Lean.EnumAttributes")]
pub struct EnumAttributes<T0> {
    attrs: crate::List<AttributeImpl>,
    ext: crate::lean::environment::PersistentEnvExtension<
        crate::Prod<crate::init::prelude::Name, T0>,
        crate::Prod<crate::init::prelude::Name, T0>,
        lean_obj::Obj,
    >,
}

#[lean_obj::lean_struct("Lean.ParametricAttribute")]
pub struct ParametricAttribute<T0> {
    attr: AttributeImpl,
    ext: crate::lean::environment::PersistentEnvExtension<
        crate::Prod<crate::init::prelude::Name, T0>,
        crate::Prod<crate::init::prelude::Name, T0>,
        crate::Prod<crate::List<crate::init::prelude::Name>, lean_obj::Obj>,
    >,
    preserve_order: bool,
}

#[lean_obj::lean_struct("Lean.ParametricAttributeImpl")]
pub struct ParametricAttributeImpl<T0> {
    to_attribute_impl_core: AttributeImplCore,
    get_param: lean_obj::Obj,
    after_set: lean_obj::Obj,
    preserve_order: bool,
    filter_export: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.TagAttribute")]
pub struct TagAttribute {
    attr: AttributeImpl,
    ext: crate::lean::environment::PersistentEnvExtension<
        crate::init::prelude::Name,
        crate::init::prelude::Name,
        crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AttributeExtensionOLeanEntry;
    pub struct AttributeExtensionState;
    pub struct AttributeImpl;
    pub struct AttributeImplCore;
    pub struct EnumAttributes<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ParametricAttribute<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ParametricAttributeImpl<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TagAttribute;
}
