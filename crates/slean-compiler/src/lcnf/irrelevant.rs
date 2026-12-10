//! Port of `Lean.Compiler.LCNF.Irrelevant` (`src/Lean/Compiler/LCNF/Irrelevant.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the lookup of a type's persisted trivial-structure
//! info.

use lean_obj::{LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;

type TrivialStructureInfo = lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo;

/// `Irrelevant.hasTrivialStructure? infoExt declName`.
pub fn has_trivial_structure_q(
    m: &mut CoreM<'_>,
    info_ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
    decl_name: &Name,
) -> Result<lean_types::Option<TrivialStructureInfo>, Exception> {
    if lean_calls::lean::compiler::lcnf::util::is_runtime_builtin_type(decl_name) {
        return Ok(lean_types::Option::none());
    }
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { .. } = info.view() else {
        return Ok(lean_types::Option::none());
    };
    let env = m.env().clone();
    // `infoExt.find? env declName` with its defaults: the extension's own `asyncMode`, level
    // `exported`.
    let async_mode = lean_types::lean::environment::AsyncMode::from_obj(
        lean_obj::Value::as_obj(info_ext)
            .ctor()
            .unwrap()
            .field(0)
            .ctor()
            .unwrap()
            .field(2)
            .clone(),
    );
    let inst =
        lean_types::init::prelude::Inhabited::<lean_types::Option<TrivialStructureInfo>>::from_obj(
            Obj::boxed(0),
        );
    let found = lean_calls::lean::env_extension::find_q(
        inst,
        info_ext,
        env,
        decl_name.clone(),
        &async_mode,
        0,
    );
    match found.get() {
        Some(info) => Ok(info.clone()),
        None => {
            let msg = slean_core::m!(
                "`",
                decl_name.clone(),
                "` was not compiled; `compileDecls` must run on inductive types first"
            );
            Err(crate::lcnf::types::throw_core_error(m, msg))
        }
    }
}

/// Port entries of `Lean.Compiler.LCNF.Irrelevant`.
pub mod entries {
    use super::*;

    /// `Irrelevant.hasTrivialStructure?`.
    pub fn has_trivial_structure_q(
        m: &mut CoreM<'_>,
        info_ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
        decl_name: Name,
    ) -> Result<lean_types::Option<TrivialStructureInfo>, Exception> {
        super::has_trivial_structure_q(m, info_ext, &decl_name)
    }
    #[allow(dead_code)]
    fn _s(s: &str) -> LString {
        LString::new(s)
    }
}

lean_obj::import! {
    /// `getConstInfo declName` (CoreM), as this module's compiled code specializes it.
    fn get_const_info(m: &mut CoreM<'_>, c: Name) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> =
        "l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Irrelevant_0__Lean_Compiler_LCNF_getRelevantCtorFields_x3f_spec__0"(c, m..2);
}
