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
    module_setup_load_as_read(path).map(|(setup, _)| setup)
}

/// [`module_setup_load`], and the text that was read.
pub(crate) fn module_setup_load_as_read(
    path: &FilePath,
) -> Result<(ModuleSetup, LString), IoError> {
    let contents = slean_init::system::init::system::io::read_file(path)?;
    let parsed = crate::data::data::json_parse::parse(contents.clone());
    let r = match parsed.view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => {
            ::lean_types::lean::setup::lean_inst_from_json_module_setup_from_json::<
                crate::data::derive_rt::Rt,
            >(a0.clone())
        }
        lean_types::init::prelude::ExceptView::Error { a0 } => Except::error(a0.clone()),
        _ => unreachable!(),
    };
    match r.view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => Ok((a0.clone(), contents)),
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            Err(IoError::user_error(LString::new(&format!(
                "failed to load header from {}: {}",
                path.to_string().as_str(),
                a0.as_str()
            ))))
        }
        _ => unreachable!(),
    }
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
