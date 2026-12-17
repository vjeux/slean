//! Port of `Lean.Compiler.LCNF.Irrelevant` (`src/Lean/Compiler/LCNF/Irrelevant.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the lookup of a type's persisted trivial-structure
//! info.

use crate::core::rt::core_m::CoreOps;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type TrivialStructureInfo = lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo;

/// `Irrelevant.hasTrivialStructure? infoExt declName`.
pub fn has_trivial_structure_q(
    m: &mut CoreM<'_>,
    info_ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
    decl_name: &Name,
) -> Result<lean_types::Option<TrivialStructureInfo>, Exception> {
    if crate::compiler::lcnf::util::is_runtime_builtin_type(decl_name) {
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
    let found =
        crate::core::ext_calls::find_q(inst, info_ext, env, decl_name.clone(), &async_mode, 0);
    match found.get() {
        Some(info) => Ok(info.clone()),
        None => {
            let msg = crate::m!(
                "`",
                decl_name.clone(),
                "` was not compiled; `compileDecls` must run on inductive types first"
            );
            Err(crate::compiler::lcnf::types::throw_core_error(m, msg))
        }
    }
}

/// Port entries of `Lean.Compiler.LCNF.Irrelevant`.
pub mod entries {
    use super::*;

    /// `Irrelevant.hasTrivialStructure?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Irrelevant.hasTrivialStructure?", boxed)]
    pub fn has_trivial_structure_q(
        m: &mut CoreM<'_>,
        info_ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
        decl_name: Name,
    ) -> Result<lean_types::Option<TrivialStructureInfo>, Exception> {
        super::has_trivial_structure_q(m, info_ext, &decl_name)
    }
}

/// `getConstInfo declName` (CoreM): slean_core's.
fn get_const_info(
    m: &mut CoreM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

lean_obj::import! {
    fn get_other_decl_base_type(m: &mut CoreM<'_>, n: Name, us: lean_types::List<lean_types::lean::level::Level>) -> Result<lean_types::lean::expr::Expr, Exception> =
        "l_Lean_Compiler_LCNF_getOtherDeclBaseType"(n, us, m..2);
    fn map_decl_ext_insert(ext: MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>, env: lean_types::lean::environment::LeanEnvironment, n: Name, v: lean_types::Option<TrivialStructureInfo>, allow_overwrite: bool) -> lean_types::lean::environment::LeanEnvironment =
        "l_Lean_MapDeclarationExtension_insert"(_, ext, env, n, v, allow_overwrite);
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    core: &mut CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `getRelevantCtorFields?.go info`: the relevance mask of the constructor's fields.
fn relevant_ctor_fields_go(
    m: &mut CoreM<'_>,
    info: &lean_types::lean::declaration::ConstructorVal,
    trivial_type: &Obj,
) -> Result<lean_obj::LArray<lean_types::Boxed<bool>>, Exception> {
    use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
    let num_params = info.num_params().to_small().unwrap_or(usize::MAX);
    let ty = info.to_constant_val().r#type().clone();
    let trivial = trivial_type.clone();
    run_meta(m, move |mm| {
        use crate::meta::basic::MetaOps as _;
        // `forallTelescopeReducing ctorType fun xs _ => …` (cleanupAnnotations and whnfType false)
        mm.forall_telescope_reducing(ty, false, false, |mm, xs, _| {
            let mut out = Vec::new();
            for x in xs.iter().skip(num_params) {
                let t = crate::meta::infer_type::exports::infer_type_imp(mm, x.clone())?;
                let c = lean_obj::closure::Closure::from_obj(trivial.clone());
                let b = c
                    .call(mm, vec![t.into_obj()])
                    .map_err(Exception::from_obj)?;
                let b = lean_types::Boxed::<bool>::from_obj(b).get();
                out.push(lean_types::Boxed::new(!b));
            }
            Ok(lean_obj::LArray::from_vec(out))
        })
    })
}

/// `getRelevantCtorFields? ctorName trivialType`.
pub fn get_relevant_ctor_fields_q(
    m: &mut CoreM<'_>,
    ctor_name: &Name,
    trivial_type: &Obj,
) -> Result<Option<lean_obj::LArray<lean_types::Boxed<bool>>>, Exception> {
    use lean_types::lean::declaration::ConstructorValApi as _;
    let info = get_const_info(m, ctor_name.clone())?;
    let ConstantInfoView::CtorInfo { val } = info.view() else {
        // `unreachable!` at Irrelevant.lean 23:47: the panic, then `default` (`none`).
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Compiler.LCNF.Irrelevant"),
            &LString::new(
                "_private.Lean.Compiler.LCNF.Irrelevant.0.Lean.Compiler.LCNF.getRelevantCtorFields?",
            ),
            lean_obj::Nat::small(23),
            lean_obj::Nat::small(47),
            &LString::new("unreachable code has been reached"),
        );
        // `panic msg` at `CoreM`: its `default` action throws `default`.
        let act = lean_types::externs::init::prelude::panic_core(
            &crate::env::globals::core_inst_inhabited_core_m(),
            msg,
        );
        let r = lean_obj::closure::Closure::from_obj(act)
            .call(m, vec![])
            .map_err(Exception::from_obj)?;
        return Ok(
            lean_types::Option::<lean_obj::LArray<lean_types::Boxed<bool>>>::from_obj(r)
                .get()
                .cloned(),
        );
    };
    let val = val.clone();
    let private = crate::core::private_name::is_private_name;
    if !private(val.induct()) && private(ctor_name) {
        match with_exporting_core(m, true, |m| relevant_ctor_fields_go(m, &val, trivial_type)) {
            Ok(r) => Ok(Some(r)),
            Err(e) if crate::compiler::lcnf::types::caught(&e) => Ok(None),
            Err(e) => Err(e),
        }
    } else {
        Ok(Some(relevant_ctor_fields_go(m, &val, trivial_type)?))
    }
}

/// `Irrelevant.computeHasTrivialStructure? trivialType declName`.
pub fn compute_has_trivial_structure_q(
    m: &mut CoreM<'_>,
    trivial_type: &Obj,
    decl_name: &Name,
) -> Result<Option<TrivialStructureInfo>, Exception> {
    use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi as _;
    use lean_types::lean::declaration::InductiveValApi as _;
    if crate::compiler::lcnf::util::is_runtime_builtin_type(decl_name) {
        return Ok(None);
    }
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val: ind } = info.view() else {
        return Ok(None);
    };
    let ind = ind.clone();
    if ind.is_unsafe() || ind.is_rec() {
        return Ok(None);
    }
    let ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
    let [ctor_name] = ctors.as_slice() else {
        return Ok(None);
    };
    let ctor_type = get_other_decl_base_type(m, ctor_name.clone(), lean_types::List::nil())?;
    if crate::compiler::lcnf::types::is_erased(&ctor_type) {
        return Ok(None);
    }
    let Some(mask) = get_relevant_ctor_fields_q(m, ctor_name, trivial_type)? else {
        return Ok(None);
    };
    let mut result: Option<TrivialStructureInfo> = None;
    for (i, b) in mask.iter().enumerate() {
        if b.get() {
            if result.is_some() {
                return Ok(None);
            }
            result = Some(TrivialStructureInfo::mk(
                ctor_name.clone(),
                ind.num_params().clone(),
                lean_obj::Nat::small(i),
            ));
        }
    }
    Ok(result)
}

/// `Irrelevant.setHasTrivialStructure? infoExt trivialType declName`.
pub fn set_has_trivial_structure_q(
    m: &mut CoreM<'_>,
    info_ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
    trivial_type: &Obj,
    decl_name: &Name,
) -> Result<(), Exception> {
    let env = m.env().clone();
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
    if crate::env::env_extension::map_find(
        inst,
        info_ext,
        env,
        decl_name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .is_some()
    {
        return Ok(());
    }
    let v = match compute_has_trivial_structure_q(m, trivial_type, decl_name)? {
        Some(i) => lean_types::Option::some(i),
        None => lean_types::Option::none(),
    };
    let ext = info_ext.clone();
    let n = decl_name.clone();
    m.modify_env(move |env| map_decl_ext_insert(ext.clone(), env, n, v, false));
    Ok(())
}

/// Port entries of `Lean.Compiler.LCNF.Irrelevant`'s trivial-structure computation.
pub mod compute_entries {
    use super::*;

    /// `getRelevantCtorFields?`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Irrelevant.0.Lean.Compiler.LCNF.getRelevantCtorFields?",
        boxed
    )]
    pub fn get_relevant_ctor_fields_q(
        m: &mut CoreM<'_>,
        ctor_name: Name,
        trivial_type: Obj,
    ) -> Result<lean_types::Option<lean_obj::LArray<lean_types::Boxed<bool>>>, Exception> {
        Ok(
            match super::get_relevant_ctor_fields_q(m, &ctor_name, &trivial_type)? {
                Some(a) => lean_types::Option::some(a),
                None => lean_types::Option::none(),
            },
        )
    }
    /// `Irrelevant.computeHasTrivialStructure?`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Irrelevant.0.Lean.Compiler.LCNF.Irrelevant.computeHasTrivialStructure?",
        boxed
    )]
    pub fn compute_has_trivial_structure_q(
        m: &mut CoreM<'_>,
        trivial_type: Obj,
        decl_name: Name,
    ) -> Result<lean_types::Option<TrivialStructureInfo>, Exception> {
        Ok(
            match super::compute_has_trivial_structure_q(m, &trivial_type, &decl_name)? {
                Some(a) => lean_types::Option::some(a),
                None => lean_types::Option::none(),
            },
        )
    }
    /// `Irrelevant.setHasTrivialStructure?`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Irrelevant.setHasTrivialStructure?", boxed)]
    pub fn set_has_trivial_structure_q(
        m: &mut CoreM<'_>,
        info_ext: MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
        trivial_type: Obj,
        decl_name: Name,
    ) -> Result<(), Exception> {
        super::set_has_trivial_structure_q(m, &info_ext, &trivial_type, &decl_name)
    }
}

/// `withExporting (isExporting := e) x` at `CoreM` (src/Lean/Environment.lean): outside a `module`
/// file, or when the flag already has the value, just `x`; otherwise `x` with the flag set,
/// restored afterwards, error or not.
fn with_exporting_core<T>(
    m: &mut CoreM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut CoreM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || old == is_exporting {
        return x(m);
    }
    m.modify_env(|env| crate::env::environment::set_exporting(env, is_exporting));
    let r = x(m);
    m.modify_env(|env| crate::env::environment::set_exporting(env, old));
    r
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "irrelevant/derived.rs"]
pub mod derived;
