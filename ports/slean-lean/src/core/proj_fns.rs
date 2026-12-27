//! Port of Lean v4.36.0's `src/Lean/ProjFns.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the projection-function and auxiliary-parent-projection extensions. The `[MonadEnv m]`
//! wrappers and the derived `Repr` instances stay compiled (a closure over a port needs
//! import!'s `pap` form).

use lean_obj::{Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};
use lean_types::lean::proj_fns::{
    AuxParentProjectionInfo, AuxParentProjectionInfoApi, ProjectionFunctionInfo,
};
use lean_types::prelude::*;

/// `OLeanLevel.exported`, `MapDeclarationExtension.find?`'s default level.
const EXPORTED: u8 = 0;

/// `ext.toEnvExtension.asyncMode`, the default `asyncMode` of `find?` and `contains`.
fn default_async_mode<T: Value>(ext: &MapDeclarationExtension<T>) -> &AsyncMode {
    ext.to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
}

/// `addProjectionFnInfo env projName ctorName numParams i fromClass`
#[lean_obj::lean_export("Lean.addProjectionFnInfo", boxed)]
pub fn add_projection_fn_info(
    env: LeanEnvironment,
    proj_name: Name,
    ctor_name: Name,
    num_params: Nat,
    i: Nat,
    from_class: bool,
) -> LeanEnvironment {
    let info = ProjectionFunctionInfo::mk(ctor_name, num_params, i, from_class);
    crate::core::rt::compat::map_ext_insert(
        crate::lean_globals::lean::proj_fns::PROJECTION_FN_INFO_EXT
            .get()
            .clone(),
        env,
        proj_name,
        info,
        false,
    )
}

/// `Environment.getProjectionFnInfo? env projName := projectionFnInfoExt.find? env projName`
#[lean_obj::lean_export("Lean.Environment.getProjectionFnInfo?")]
pub fn get_projection_fn_info_q(
    env: LeanEnvironment,
    proj_name: Name,
) -> LOption<ProjectionFunctionInfo> {
    let ext = crate::lean_globals::lean::proj_fns::PROJECTION_FN_INFO_EXT.get();
    let default =
        crate::lean_globals::lean::proj_fns::INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT
            .get()
            .clone();
    crate::core::ext_calls::find_q(
        Inhabited::mk(default),
        ext,
        env,
        proj_name,
        default_async_mode(ext),
        EXPORTED,
    )
}

/// `Environment.isProjectionFn env declName := projectionFnInfoExt.contains env declName`
#[lean_obj::lean_export("Lean.Environment.isProjectionFn", boxed)]
pub fn is_projection_fn(env: LeanEnvironment, decl_name: Name) -> bool {
    let ext = crate::lean_globals::lean::proj_fns::PROJECTION_FN_INFO_EXT.get();
    let default =
        crate::lean_globals::lean::proj_fns::INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT
            .get()
            .clone();
    crate::core::rt::compat::map_ext_contains(
        Inhabited::mk(default),
        ext,
        env,
        decl_name,
        default_async_mode(ext),
    )
}

/// `Environment.getProjectionStructureName? env projName`: the structure of a projection
/// function, through its constructor's `induct`.
#[lean_obj::lean_export("Lean.Environment.getProjectionStructureName?")]
pub fn get_projection_structure_name_q(env: LeanEnvironment, proj_name: Name) -> LOption<Name> {
    let info = get_projection_fn_info_q(env.clone(), proj_name);
    let Some(info) = info.get() else {
        return LOption::none();
    };
    let found = crate::env::environment::find_q(env, info.ctor_name().clone(), false);
    match found.get().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => LOption::some(val.induct().clone()),
        _ => LOption::none(),
    }
}

/// `addAuxParentProjectionInfo env projName numParams fromClass`
#[lean_obj::lean_export("Lean.addAuxParentProjectionInfo", boxed)]
pub fn add_aux_parent_projection_info(
    env: LeanEnvironment,
    proj_name: Name,
    num_params: Nat,
    from_class: bool,
) -> LeanEnvironment {
    let info = AuxParentProjectionInfo::mk(num_params, from_class);
    crate::core::rt::compat::map_ext_insert(
        crate::lean_globals::lean::proj_fns::AUX_PARENT_PROJ_INFO_EXT
            .get()
            .clone(),
        env,
        proj_name,
        info,
        false,
    )
}

/// `Environment.getAuxParentProjectionInfo? env projName := auxParentProjInfoExt.find? env
/// projName`
#[lean_obj::lean_export("Lean.Environment.getAuxParentProjectionInfo?")]
pub fn get_aux_parent_projection_info_q(
    env: LeanEnvironment,
    proj_name: Name,
) -> LOption<AuxParentProjectionInfo> {
    let ext = crate::lean_globals::lean::proj_fns::AUX_PARENT_PROJ_INFO_EXT.get();
    let default =
        crate::lean_globals::lean::proj_fns::INST_INHABITED_AUX_PARENT_PROJECTION_INFO_DEFAULT
            .get()
            .clone();
    crate::core::ext_calls::find_q(
        Inhabited::mk(default),
        ext,
        env,
        proj_name,
        default_async_mode(ext),
        EXPORTED,
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "proj_fns/derived.rs"]
pub mod derived;
