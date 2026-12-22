//! Lean/Setup.lean: the artifact accessors (`ImportArtifacts`, `ModuleArtifacts`), plugins
//! (`Plugin.ofFilePath`, `Plugin.fromJson?`) and `ModuleSetup.load`.

use lean_obj::{LArray, LString, Value};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean::data::json::basic::{Json, JsonView};
use lean_types::lean::setup::{ImportArtifacts, ModuleSetup, Plugin, PluginApi};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

fn arrays(arts: &ImportArtifacts) -> &LArray<LArray<FilePath>> {
    LArray::<LArray<FilePath>>::cast_ref(arts.as_obj())
}
fn art(arts: &ImportArtifacts, i: usize, j: usize) -> LOption<FilePath> {
    match arrays(arts).get(i).and_then(|a| a.get(j)) {
        Some(p) => LOption::some(p.clone()),
        None => LOption::none(),
    }
}
/// `ImportArtifacts.olean? arts`.
pub fn olean_q(arts: &ImportArtifacts) -> LOption<FilePath> {
    art(arts, 0, 0)
}
/// `ImportArtifacts.oleanServer? arts`.
pub fn olean_server_q(arts: &ImportArtifacts) -> LOption<FilePath> {
    art(arts, 0, 1)
}
/// `ImportArtifacts.oleanPrivate? arts`.
pub fn olean_private_q(arts: &ImportArtifacts) -> LOption<FilePath> {
    art(arts, 0, 2)
}
/// `ImportArtifacts.irSig? arts`.
pub fn ir_sig_q(arts: &ImportArtifacts) -> LOption<FilePath> {
    art(arts, 1, 0)
}
/// `ImportArtifacts.ir? arts`.
pub fn ir_q(arts: &ImportArtifacts) -> LOption<FilePath> {
    art(arts, 1, 1)
}
/// `Plugin.ofFilePath path`: the initialization function derived from the library's name.
#[lean_obj::lean_export("Lean.Plugin.ofFilePath")]
pub fn plugin_of_file_path(path: FilePath) -> Plugin {
    Plugin::mk(path, LOption::none())
}
/// `Plugin.fromJson? data`: a path, or an object with `path` and an optional `initFn`.
#[lean_obj::lean_export("Lean.Plugin.fromJson?")]
pub fn plugin_from_json_q(data: Json) -> Except<LString, Plugin> {
    use crate::data::data::json::{get_obj_val_d, get_str_q};
    let path_of = |j: Json| -> Result<FilePath, LString> {
        match get_str_q(j).view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(FilePath::mk(a0.clone())),
            lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    };
    match data.view() {
        JsonView::Str { s } => Except::ok(plugin_of_file_path(FilePath::mk(s.clone()))),
        JsonView::Obj { .. } => {
            let path = match path_of(get_obj_val_d(data.clone(), &LString::new("path"))) {
                Ok(p) => p,
                Err(e) => return Except::error(e),
            };
            let init = get_obj_val_d(data, &LString::new("initFn"));
            let init_fn = match init.view() {
                JsonView::Null => LOption::none(),
                _ => match get_str_q(init).view() {
                    lean_types::init::prelude::ExceptView::Ok { a0 } => LOption::some(a0.clone()),
                    lean_types::init::prelude::ExceptView::Error { a0 } => {
                        return Except::error(a0.clone());
                    }
                    _ => unreachable!(),
                },
            };
            Except::ok(Plugin::mk(path, init_fn))
        }
        _ => Except::error(LString::new("expected string or object")),
    }
}
/// `ModuleSetup.load path`: the JSON file parsed as a `ModuleSetup`.
pub fn module_setup_load(path: &FilePath) -> Result<ModuleSetup, IoError> {
    let contents = slean_init::system::init::system::io::read_file(path)?;
    module_setup_of(contents).map_err(|e| {
        IoError::user_error(LString::new(&format!(
            "failed to load header from {}: {}",
            path.to_string().as_str(),
            e.as_str()
        )))
    })
}

/// The setup that Lake wrote as the JSON `text`, whose native imports are this run's from now on (spec 015
/// FR78): the precompiled ones, which slean's Lake builds no library of.
pub(crate) fn module_setup_of(text: LString) -> Result<ModuleSetup, LString> {
    use lean_types::init::prelude::ExceptView;
    let parsed = crate::data::data::json_parse::parse(text);
    let json = match parsed.view() {
        ExceptView::Ok { a0 } => a0,
        ExceptView::Error { a0 } => return Err(a0.clone()),
    };
    crate::compiler_ir::compiler::init_attr::set_native_imports(native_imports(json));
    match ::lean_types::lean::setup::lean_inst_from_json_module_setup_from_json::<
        crate::data::derive_rt::Rt,
    >(json.clone())
    .view()
    {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
    }
}

/// The property of a setup that names a module's native imports (spec 015 FR78): slean's Lake adds it when
/// there are some ([`with_native_imports`]). Stock Lean's `ModuleSetup` has no such field, and its `lean` passes
/// over it.
const NATIVE_IMPORTS: &str = "sleanNativeImports";

/// `setup`, a `ModuleSetup` as JSON, naming the native imports `modules`, when there are some.
pub fn with_native_imports(setup: Json, modules: &[String]) -> Json {
    use lean_types::lean::data::json::basic::JsonApi as _;
    if modules.is_empty() {
        return setup;
    }
    let names = modules.iter().map(|m| Json::str(LString::new(m))).collect();
    crate::data::data::json::set_obj_val_bang(
        setup,
        LString::new(NATIVE_IMPORTS),
        Json::arr(LArray::from_vec(names)),
    )
}

/// The native imports that `setup` names ([`with_native_imports`]).
fn native_imports(setup: &Json) -> Vec<String> {
    let listed =
        crate::data::data::json::get_obj_val_d(setup.clone(), &LString::new(NATIVE_IMPORTS));
    let JsonView::Arr { elems } = listed.view() else {
        return Vec::new();
    };
    let name = |j: &Json| match j.view() {
        JsonView::Str { s } => Some(s.as_str().to_string()),
        _ => None,
    };
    elems.iter().filter_map(name).collect()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_lean_array_fromjson_x3f_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Array_fromJson_x3f" / 3;
        pap fn p_l_lean_array_tojson_2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Array_toJson" / 3;
        pap fn p_l_lean_instcoenameimport_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instCoeNameImport___lam__0" / 1;
        pap fn p_l_lean_instfromjsonfilepath_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instFromJsonFilePath___lam__0" / 1;
        pap fn p_l_lean_instfromjsonimportartifacts_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instFromJsonImportArtifacts___lam__0" / 2;
        pap fn p_l_lean_insttojsonfilepath_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToJsonFilePath___lam__0" / 1;
        pap fn p_l_lean_insttojsonimportartifacts_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instToJsonImportArtifacts___lam__0" / 2;
        pap fn p_l_lean_insttostringimport_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToStringImport___lam__0" / 1;
        pap fn p_l_lean_plugin_fromjson_x3f_0() -> lean_obj::closure::Closure = "l_Lean_Plugin_fromJson_x3f" / 1;
        pap fn p_l_lean_plugin_offilepath_0() -> lean_obj::closure::Closure = "l_Lean_Plugin_ofFilePath" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instCoeNameImport", module = "Lean.Setup")] pub c_l_lean_instcoenameimport "Lean.instCoeNameImport" = { obj(p_l_lean_instcoenameimport_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instFromJsonImportArtifacts", module = "Lean.Setup")] pub c_l_lean_instfromjsonimportartifacts "Lean.instFromJsonImportArtifacts" = {
        let v720_x_1 = obj(p_l_lean_instfromjsonfilepath_lam_0_0());
        let v721_x_1 = obj(p_l_lean_array_fromjson_x3f_2(boxed(0), v720_x_1.clone()));
        obj(p_l_lean_instfromjsonimportartifacts_lam_0_1(v721_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToJsonImportArtifacts", module = "Lean.Setup")] pub c_l_lean_insttojsonimportartifacts "Lean.instToJsonImportArtifacts" = {
        let v778_x_1 = obj(p_l_lean_insttojsonfilepath_lam_0_0());
        let v779_x_1 = obj(p_l_lean_array_tojson_2(boxed(0), v778_x_1.clone()));
        obj(p_l_lean_insttojsonimportartifacts_lam_0_1(v779_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToStringImport", module = "Lean.Setup")] pub c_l_lean_insttostringimport "Lean.instToStringImport" = { obj(p_l_lean_insttostringimport_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Plugin.instCoeFilePath", module = "Lean.Setup")] pub c_l_lean_plugin_instcoefilepath "Lean.Plugin.instCoeFilePath" = { obj(p_l_lean_plugin_offilepath_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Plugin.instFromJson", module = "Lean.Setup")] pub c_l_lean_plugin_instfromjson "Lean.Plugin.instFromJson" = { obj(p_l_lean_plugin_fromjson_x3f_0()) } }
}
