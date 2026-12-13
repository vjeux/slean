//! Port of Lean v4.36.0's `src/Lean/ProjFns.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the projection-function and auxiliary-parent-projection extensions. The `[MonadEnv m]`
//! wrappers and the derived `Repr` instances stay compiled (a closure over a port needs
//! import!'s `pap` form).

use lean_calls::lean::env_extension::insert;
use lean_calls::lean::environment::environment_find_q_;
use lean_calls::lean::proj_fns::{
    AUX_PARENT_PROJ_INFO_EXT, INST_INHABITED_AUX_PARENT_PROJECTION_INFO_DEFAULT,
    INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT, PROJECTION_FN_INFO_EXT,
};
use lean_obj::{Nat, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Inhabited, Name};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{AsyncMode, LeanEnvironment};
use lean_types::lean::proj_fns::{AuxParentProjectionInfo, ProjectionFunctionInfo};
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
pub fn add_projection_fn_info(
    env: LeanEnvironment,
    proj_name: Name,
    ctor_name: Name,
    num_params: Nat,
    i: Nat,
    from_class: bool,
) -> LeanEnvironment {
    let info = ProjectionFunctionInfo::mk(ctor_name, num_params, i, from_class);
    slean_version::if_else_ge_4_36!({
        insert(
            PROJECTION_FN_INFO_EXT.get().clone(),
            env,
            proj_name,
            info,
            false,
        )
    } else {
        insert(PROJECTION_FN_INFO_EXT.get().clone(), env, proj_name, info)
    })
}

/// `Environment.getProjectionFnInfo? env projName := projectionFnInfoExt.find? env projName`
pub fn get_projection_fn_info_q(
    env: LeanEnvironment,
    proj_name: Name,
) -> LOption<ProjectionFunctionInfo> {
    let ext = PROJECTION_FN_INFO_EXT.get();
    let default = INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT
        .get()
        .clone();
    crate::ext_calls::find_q(
        Inhabited::mk(default),
        ext,
        env,
        proj_name,
        default_async_mode(ext),
        EXPORTED,
    )
}

/// `Environment.isProjectionFn env declName := projectionFnInfoExt.contains env declName`
pub fn is_projection_fn(env: LeanEnvironment, decl_name: Name) -> bool {
    let ext = PROJECTION_FN_INFO_EXT.get();
    let default = INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT
        .get()
        .clone();
    slean_version::if_else_ge_4_36!({
        crate::ext_calls::contains(
            Inhabited::mk(default),
            ext,
            env,
            decl_name,
            default_async_mode(ext),
        )
    } else {
        lean_calls::lean::env_extension::contains(Inhabited::mk(default), ext, env, decl_name)
    })
}

/// `Environment.getProjectionStructureName? env projName`: the structure of a projection
/// function, through its constructor's `induct`.
pub fn get_projection_structure_name_q(env: LeanEnvironment, proj_name: Name) -> LOption<Name> {
    let info = get_projection_fn_info_q(env.clone(), proj_name);
    let Some(info) = info.get() else {
        return LOption::none();
    };
    let found = environment_find_q_(env, info.ctor_name().clone(), false);
    match found.get().map(|c| c.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => LOption::some(val.induct().clone()),
        _ => LOption::none(),
    }
}

/// `addAuxParentProjectionInfo env projName numParams fromClass`
pub fn add_aux_parent_projection_info(
    env: LeanEnvironment,
    proj_name: Name,
    num_params: Nat,
    from_class: bool,
) -> LeanEnvironment {
    let info = AuxParentProjectionInfo::mk(num_params, from_class);
    slean_version::if_else_ge_4_36!({
        insert(
            AUX_PARENT_PROJ_INFO_EXT.get().clone(),
            env,
            proj_name,
            info,
            false,
        )
    } else {
        insert(AUX_PARENT_PROJ_INFO_EXT.get().clone(), env, proj_name, info)
    })
}

/// `Environment.getAuxParentProjectionInfo? env projName := auxParentProjInfoExt.find? env
/// projName`
pub fn get_aux_parent_projection_info_q(
    env: LeanEnvironment,
    proj_name: Name,
) -> LOption<AuxParentProjectionInfo> {
    let ext = AUX_PARENT_PROJ_INFO_EXT.get();
    let default = INST_INHABITED_AUX_PARENT_PROJECTION_INFO_DEFAULT
        .get()
        .clone();
    crate::ext_calls::find_q(
        Inhabited::mk(default),
        ext,
        env,
        proj_name,
        default_async_mode(ext),
        EXPORTED,
    )
}
