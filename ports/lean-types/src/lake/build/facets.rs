//! Lean module `Lake.Build.Facets`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.ModuleExportInfo")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lake::build::facets::ModuleExportInfo as crate::lake::build::facets::ModuleExportInfoApi>::mk(<crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lean::setup::ImportArtifacts as crate::derive::Inhabited>::default_value(), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lean::setup::ImportArtifacts as crate::derive::Inhabited>::default_value(), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32))))]
pub struct ModuleExportInfo {
    src_trace: crate::lake::build::trace::BuildTrace,
    arts: crate::lean::setup::ImportArtifacts,
    arts_trace: crate::lake::build::trace::BuildTrace,
    meta_arts_trace: crate::lake::build::trace::BuildTrace,
    all_arts: crate::lean::setup::ImportArtifacts,
    all_arts_trace: crate::lake::build::trace::BuildTrace,
    trans_trace: crate::lake::build::trace::BuildTrace,
    meta_trans_trace: crate::lake::build::trace::BuildTrace,
    all_trans_trace: crate::lake::build::trace::BuildTrace,
    legacy_trans_trace: crate::lake::build::trace::BuildTrace,
}

#[lean_obj::lean_struct("Lake.ModuleFacet", trivial)]
pub struct ModuleFacet<T0> {
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lake.ModuleImportInfo")]
#[derive(LeanInhabited)]
#[lean(default = <crate::lake::build::facets::ModuleImportInfo as crate::lake::build::facets::ModuleImportInfoApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32))))]
pub struct ModuleImportInfo {
    direct_arts: lean_obj::Obj,
    trace: crate::lake::build::trace::BuildTrace,
    trans_trace: crate::lake::build::trace::BuildTrace,
    meta_trans_trace: crate::lake::build::trace::BuildTrace,
    all_trans_trace: crate::lake::build::trace::BuildTrace,
    legacy_trans_trace: crate::lake::build::trace::BuildTrace,
}

#[lean_obj::lean_struct("Lake.ModuleLinkInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ModuleLinkInfo as ModuleLinkInfoApi>::mk(<lean_obj::LArray<lean_obj::LString>>::new(), <lean_obj::LArray<crate::init::system::file_path::FilePath>>::new(), <lean_obj::LArray<crate::lake::config::dynlib::Dynlib>>::new()))]
pub struct ModuleLinkInfo {
    args: lean_obj::LArray<lean_obj::LString>,
    objs: lean_obj::LArray<crate::init::system::file_path::FilePath>,
    libs: lean_obj::LArray<crate::lake::config::dynlib::Dynlib>,
}

#[lean_obj::lean_struct("Lake.ModuleMetaExportInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ModuleMetaExportInfo as ModuleMetaExportInfoApi>::mk(<ModuleExportInfo as crate::derive::Inhabited>::default_value(), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lean::setup::ImportArtifacts as crate::derive::Inhabited>::default_value(), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32)), <crate::lake::build::trace::BuildTrace as crate::lake::build::trace::BuildTraceApi>::mk(lean_obj::LString::new("<nil>"), lean_obj::LArray::from_vec(vec![]), 1723u64, <crate::init::system::io::SystemTime as crate::init::system::io::SystemTimeApi>::mk(lean_obj::Int::from_i64(0), 0u32))))]
pub struct ModuleMetaExportInfo {
    to_module_export_info: ModuleExportInfo,
    meta_arts_trace: crate::lake::build::trace::BuildTrace,
    ir_sig_arts_trace: crate::lake::build::trace::BuildTrace,
    all_arts: crate::lean::setup::ImportArtifacts,
    all_arts_trace: crate::lake::build::trace::BuildTrace,
    meta_trans_trace: crate::lake::build::trace::BuildTrace,
    all_trans_trace: crate::lake::build::trace::BuildTrace,
    legacy_trans_trace: crate::lake::build::trace::BuildTrace,
    ir_sig_trans_trace: crate::lake::build::trace::BuildTrace,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ModuleExportInfo;
    pub struct ModuleFacet<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ModuleImportInfo;
    pub struct ModuleLinkInfo;
    pub struct ModuleMetaExportInfo;
}
