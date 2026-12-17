//! Lean module `Lean.Setup`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.IRPhases")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::setup::IRPhases::Runtime)]
pub enum IRPhases {
    Runtime,
    Comptime,
    All,
}

#[lean_obj::lean_struct("Lean.Import")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <Import as ImportApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false, true, false))]
pub struct Import {
    module: crate::init::prelude::Name,
    import_all: bool,
    is_exported: bool,
    is_meta: bool,
}

#[lean_obj::lean_struct(
    "Lean.ImportArtifacts",
    ctor = "Lean.ImportArtifacts.ofArrays",
    trivial
)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <ImportArtifacts as ImportArtifactsApi>::mk(<lean_obj::LArray<lean_obj::LArray<crate::init::system::file_path::FilePath>>>::new()))]
pub struct ImportArtifacts {
    to_arrays: lean_obj::LArray<lean_obj::LArray<crate::init::system::file_path::FilePath>>,
}

#[lean_obj::lean_struct("Lean.ModuleArtifacts")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited)]
#[lean(default = <ModuleArtifacts as ModuleArtifactsApi>::mk(<crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none(), <crate::Option<crate::init::system::file_path::FilePath> as crate::OptionApi<_>>::none()))]
pub struct ModuleArtifacts {
    #[lean("lean?")]
    lean_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("olean?")]
    olean_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("oleanServer?")]
    olean_server_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("oleanPrivate?")]
    olean_private_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("ilean?")]
    ilean_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("irSig?")]
    ir_sig_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("ir?")]
    ir_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("c?")]
    c_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("bc?")]
    bc_q: crate::Option<crate::init::system::file_path::FilePath>,
}

#[lean_obj::lean_struct("Lean.ModuleHeader")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited)]
#[lean(default = <ModuleHeader as ModuleHeaderApi>::mk(<lean_obj::LArray<Import>>::new(), false))]
pub struct ModuleHeader {
    imports: lean_obj::LArray<Import>,
    is_module: bool,
}

#[lean_obj::lean_struct("Lean.ModuleSetup")]
#[derive(LeanToJson, LeanFromJson, LeanRepr, LeanInhabited)]
#[lean(default = <ModuleSetup as ModuleSetupApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), false, <crate::Option<lean_obj::LArray<Import>> as crate::OptionApi<_>>::none(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), lean_obj::LArray::from_vec(vec![]), lean_obj::LArray::from_vec(vec![]), <crate::lean::util::lean_options::LeanOptions as crate::lean::util::lean_options::LeanOptionsApi>::mk(lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()))))]
#[lean(field = "name", get = name, ty = crate::init::prelude::Name)]
#[lean(field = "package?", get = package_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "isModule", get = is_module, ty = bool)]
#[lean(field = "imports?", get = imports_q, ty = crate::Option<lean_obj::LArray<Import>>)]
#[lean(field = "importArts", get = import_arts, ty = lean_obj::Obj, cast = crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, ImportArtifacts>)]
#[lean(field = "dynlibs", get = dynlibs, ty = lean_obj::LArray<crate::init::system::file_path::FilePath>)]
#[lean(field = "plugins", get = plugins, ty = lean_obj::LArray<Plugin>)]
#[lean(field = "options", get = options, ty = crate::lean::util::lean_options::LeanOptions)]
#[lean(reprfield = "name", get = name)]
#[lean(reprfield = "package?", get = package_q)]
#[lean(reprfield = "isModule", get = is_module)]
#[lean(reprfield = "imports?", get = imports_q)]
#[lean(reprfield = "importArts", get = import_arts, cast = crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, ImportArtifacts>)]
#[lean(reprfield = "dynlibs", get = dynlibs)]
#[lean(reprfield = "plugins", get = plugins)]
#[lean(reprfield = "options", get = options)]
pub struct ModuleSetup {
    name: crate::init::prelude::Name,
    #[lean("package?")]
    package_q: crate::Option<lean_obj::LString>,
    is_module: bool,
    #[lean("imports?")]
    imports_q: crate::Option<lean_obj::LArray<Import>>,
    import_arts: lean_obj::Obj,
    dynlibs: lean_obj::LArray<crate::init::system::file_path::FilePath>,
    plugins: lean_obj::LArray<Plugin>,
    options: crate::lean::util::lean_options::LeanOptions,
}

#[lean_obj::lean_struct("Lean.Plugin")]
#[derive(LeanToJson, LeanRepr)]
pub struct Plugin {
    path: crate::init::system::file_path::FilePath,
    #[lean("initFn?")]
    init_fn_q: crate::Option<lean_obj::LString>,
}

/// `Hash`/`Eq` of [`Import`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Import {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Import as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Import as lean_obj::Value>::cast_ref(a),
            <Import as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Import;
    pub struct ImportArtifacts;
    pub struct ModuleArtifacts;
    pub struct ModuleHeader;
    pub struct ModuleSetup;
    pub struct Plugin;
}
