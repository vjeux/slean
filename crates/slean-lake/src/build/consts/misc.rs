//! Constants of `Lake/Build/Common.lean`, `Info.lean`, `ModuleArtifacts.lean` and
//! `Module.lean` (spec 002 FR16): their `ToJson`/`FromJson`/`ToOutputJson`/`ToString`
//! instances, `Module`'s `CheckExists` and `GetMTime`, and the default `ModuleDeps`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};

lean_obj::import! {
    /// `BuildMetadata.fromJson?`.
    pap fn build_metadata_from_json_pap() -> Closure = "l_Lake_BuildMetadata_fromJson_x3f___boxed" / 1;
    /// `BuildMetadata.toJson`.
    pap fn build_metadata_to_json_pap() -> Closure = "l_Lake_BuildMetadata_toJson" / 1;
    /// `ModuleOutputDescrs.fromJson?`.
    pap fn module_output_descrs_from_json_pap() -> Closure = "l_Lake_ModuleOutputDescrs_fromJson_x3f" / 1;
    /// `ModuleOutputDescrs.toJson`.
    pap fn module_output_descrs_to_json_pap() -> Closure = "l_Lake_ModuleOutputDescrs_toJson" / 1;
    /// `BuildInfo.key`.
    fn build_info_key(info: Obj) -> Obj = "l_Lake_BuildInfo_key";
    /// `BuildKey.toString`.
    fn build_key_to_string(key: Obj) -> Obj = "l_Lake_BuildKey_toString";
    /// `Module.checkExists self (private := false) (server := false)` (`BaseIO Bool`).
    fn module_check_exists(m: Obj, private: u8, server: u8) -> u8 = "l_Lake_Module_checkExists";
    /// `Module.getMTime self (private := false) (server := false)` (`IO MTime`).
    fn module_get_mtime(m: Obj, private: u8, server: u8) -> Obj = "l_Lake_Module_getMTime";
}

/// `Lake.instFromJsonBuildMetadata`: `⟨BuildMetadata.fromJson?⟩`.
pub fn inst_from_json_build_metadata() -> Obj {
    build_metadata_from_json_pap().into_obj()
}

/// `Lake.instToJsonBuildMetadata`: `⟨BuildMetadata.toJson⟩`.
pub fn inst_to_json_build_metadata() -> Obj {
    build_metadata_to_json_pap().into_obj()
}

/// `Lake.instToOutputJsonArtifact`: an artifact's output is its description's JSON.
pub fn inst_to_output_json_artifact() -> Obj {
    to_output_json_artifact_lam_0_pap().into_obj()
}

/// `Lake.instToOutputJsonPUnit`: `null`.
pub fn inst_to_output_json_p_unit() -> Obj {
    to_output_json_p_unit_lam_0_pap().into_obj()
}

/// `Lake.instToStringBuildInfo`: the string of the info's key.
pub fn inst_to_string_build_info() -> Obj {
    to_string_build_info_lam_0_pap().into_obj()
}

/// `Lake.instFromJsonModuleOutputDescrs`: `⟨ModuleOutputDescrs.fromJson?⟩`.
pub fn inst_from_json_module_output_descrs() -> Obj {
    module_output_descrs_from_json_pap().into_obj()
}

/// `Lake.instToJsonModuleOutputDescrs`: `⟨ModuleOutputDescrs.toJson⟩`.
pub fn inst_to_json_module_output_descrs() -> Obj {
    module_output_descrs_to_json_pap().into_obj()
}

/// `Lake.instCheckExistsModule`: `⟨(·.checkExists)⟩` (`BaseIO`).
pub fn inst_check_exists_module() -> Obj {
    check_exists_module_lam_0_pap().into_obj()
}

/// `Lake.instGetMTimeModule`: `⟨(·.getMTime)⟩` (`IO`).
pub fn inst_get_mtime_module() -> Obj {
    get_mtime_module_lam_0_pap().into_obj()
}

/// `Lake.instInhabitedModuleDeps.default`: no dynlibs, no plugins.
pub fn inst_inhabited_module_deps_default() -> Obj {
    Obj::new_ctor(
        0,
        [
            LArray::<Obj>::new().into_obj(),
            LArray::<Obj>::new().into_obj(),
        ],
        0,
    )
    .finish()
}

// ----- The instances' lambdas, ported and exported (see `trace`'s note).

/// `Lake.instToOutputJsonArtifact._lam_0`: the artifact's description's JSON.
pub fn to_output_json_artifact_lam_0(art: &Obj) -> Obj {
    let descr = art.ctor().expect("an Artifact").field(0).clone();
    crate::config::artifact::artifact_descr_to_json(descr).into_obj()
}

/// `Lake.instToOutputJsonPUnit._lam_0`: `null`.
pub fn to_output_json_p_unit_lam_0(_u: Obj) -> Obj {
    Obj::boxed(0)
}

/// `Lake.instToStringBuildInfo._lam_0`: the string of the info's key.
pub fn to_string_build_info_lam_0(info: Obj) -> Obj {
    build_key_to_string(build_info_key(info))
}

/// `Lake.instCheckExistsModule._lam_0`: `checkExists` of the public olean (`BaseIO Bool`).
pub fn check_exists_module_lam_0(m: Obj) -> u8 {
    module_check_exists(m, 0, 0)
}

/// `Lake.instGetMTimeModule._lam_0`: `getMTime` of the public olean (`IO`).
pub fn get_mtime_module_lam_0(m: Obj) -> Obj {
    module_get_mtime(m, 0, 0)
}

lean_obj::import! {
    pap fn to_output_json_artifact_lam_0_pap() -> Closure = "l_Lake_instToOutputJsonArtifact___lam__0___boxed" / 1;
    pap fn to_output_json_p_unit_lam_0_pap() -> Closure = "l_Lake_instToOutputJsonPUnit___lam__0" / 1;
    pap fn to_string_build_info_lam_0_pap() -> Closure = "l_Lake_instToStringBuildInfo___lam__0" / 1;
    pap fn check_exists_module_lam_0_pap() -> Closure = "l_Lake_instCheckExistsModule___lam__0___boxed" / 2;
    pap fn get_mtime_module_lam_0_pap() -> Closure = "l_Lake_instGetMTimeModule___lam__0___boxed" / 2;
}
