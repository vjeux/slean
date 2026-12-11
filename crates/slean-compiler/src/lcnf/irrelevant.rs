//! Port of `Lean.Compiler.LCNF.Irrelevant` (`src/Lean/Compiler/LCNF/Irrelevant.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the lookup of a type's persisted trivial-structure
//! info.

use lean_obj::{LString, Obj, Value};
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

lean_obj::import! {
    fn get_other_decl_base_type(m: &mut CoreM<'_>, n: Name, us: lean_types::List<lean_types::lean::level::Level>) -> Result<lean_types::lean::expr::Expr, Exception> =
        "l_Lean_Compiler_LCNF_getOtherDeclBaseType"(n, us, m..2);
    /// `Meta.forallTelescopeReducing type k cleanupAnnotations whnfType` at `MetaM`, as
    /// `getRelevantCtorFields?.go`'s compiled code specializes it.
    fn forall_telescope_reducing(m: &mut lean_types::monad::MetaM<'_>, ty: lean_types::lean::expr::Expr, k: Obj, cleanup: bool, whnf_type: bool) -> Result<Obj, Exception> =
        "l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_Irrelevant_0__Lean_Compiler_LCNF_getRelevantCtorFields_x3f_go_spec__1___redArg"(ty, k, cleanup, whnf_type, m..4);
    /// `withExporting x isExporting` (CoreM), as `getRelevantCtorFields?` specializes it.
    fn with_exporting(m: &mut CoreM<'_>, x: Obj, is_exporting: bool) -> Result<Obj, Exception> =
        "l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Irrelevant_0__Lean_Compiler_LCNF_getRelevantCtorFields_x3f_spec__1___redArg"(x, is_exporting, m..2);
    fn map_decl_ext_insert(ext: &MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>, env: lean_types::lean::environment::LeanEnvironment, n: Name, v: lean_types::Option<TrivialStructureInfo>, allow_overwrite: bool) -> lean_types::lean::environment::LeanEnvironment =
        "l_Lean_MapDeclarationExtension_insert"(_, ext, env, n, v, allow_overwrite);
}

/// `MetaM.run' x` from `CoreM`, on Meta.Context/State `{}`.
fn run_meta<T>(
    core: &mut CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Result<T, Exception>,
) -> Result<T, Exception> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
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
        let k = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
            2,
            move |mm, a| {
                let xs = lean_obj::LArray::<lean_types::lean::expr::Expr>::from_obj(a[0].clone());
                let r = (|| -> Result<lean_obj::LArray<lean_types::Boxed<bool>>, Exception> {
                    let mut out = Vec::new();
                    for x in xs.iter().skip(num_params) {
                        let t = lean_calls::lean::meta::basic::infer_type(mm, x.clone())?;
                        let c = lean_obj::closure::Closure::from_obj(trivial.clone());
                        let b = c
                            .call(mm, vec![t.into_obj()])
                            .map_err(Exception::from_obj)?;
                        let b = lean_types::Boxed::<bool>::from_obj(b).get();
                        out.push(lean_types::Boxed::new(!b));
                    }
                    Ok(lean_obj::LArray::from_vec(out))
                })();
                r.map(lean_obj::Value::into_obj)
                    .map_err(lean_obj::Value::into_obj)
            },
        );
        let r = forall_telescope_reducing(mm, ty, k.into_obj(), false, false)?;
        Ok(lean_obj::LArray::<lean_types::Boxed<bool>>::from_obj(r))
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
        let msg = lean_calls::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Compiler.LCNF.Irrelevant"),
            &LString::new(
                "_private.Lean.Compiler.LCNF.Irrelevant.0.Lean.Compiler.LCNF.getRelevantCtorFields?",
            ),
            lean_obj::Nat::small(23),
            lean_obj::Nat::small(47),
            &LString::new("unreachable code has been reached"),
        );
        let r = panic_core_m(m, msg)?;
        return Ok(r.get().cloned());
    };
    let val = val.clone();
    let private = lean_calls::lean::private_name::is_private_name;
    if !private(val.induct()) && private(ctor_name) {
        let trivial = trivial_type.clone();
        let v2 = val.clone();
        let x = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(
            0,
            move |m, _| {
                relevant_ctor_fields_go(m, &v2, &trivial)
                    .map(lean_obj::Value::into_obj)
                    .map_err(lean_obj::Value::into_obj)
            },
        );
        match with_exporting(m, x.into_obj(), true) {
            Ok(r) => Ok(Some(lean_obj::LArray::from_obj(r))),
            Err(e) if crate::lcnf::types::caught(&e) => Ok(None),
            Err(e) => Err(e),
        }
    } else {
        Ok(Some(relevant_ctor_fields_go(m, &val, trivial_type)?))
    }
}

lean_obj::import! {
    /// `panic msg` at `CoreM (Option (Array Bool))`, as `getRelevantCtorFields?` specializes it.
    fn panic_core_m(m: &mut CoreM<'_>, msg: LString) -> Result<lean_types::Option<lean_obj::LArray<lean_types::Boxed<bool>>>, Exception> =
        "l_panic___at___00__private_Lean_Compiler_LCNF_Irrelevant_0__Lean_Compiler_LCNF_getRelevantCtorFields_x3f_spec__2"(msg, m..2);
}

/// `Irrelevant.computeHasTrivialStructure? trivialType declName`.
pub fn compute_has_trivial_structure_q(
    m: &mut CoreM<'_>,
    trivial_type: &Obj,
    decl_name: &Name,
) -> Result<Option<TrivialStructureInfo>, Exception> {
    use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi as _;
    use lean_types::lean::declaration::InductiveValApi as _;
    if lean_calls::lean::compiler::lcnf::util::is_runtime_builtin_type(decl_name) {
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
    if crate::lcnf::types::is_erased(&ctor_type) {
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
    if lean_calls::lean::env_extension::find_q(
        inst,
        info_ext,
        env,
        decl_name.clone(),
        &async_mode,
        0,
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
    m.modify_env(move |env| map_decl_ext_insert(&ext, env, n, v, false));
    Ok(())
}

/// Port entries of `Lean.Compiler.LCNF.Irrelevant`'s trivial-structure computation.
pub mod compute_entries {
    use super::*;

    /// `getRelevantCtorFields?`.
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
    pub fn set_has_trivial_structure_q(
        m: &mut CoreM<'_>,
        info_ext: MapDeclarationExtension<lean_types::Option<TrivialStructureInfo>>,
        trivial_type: Obj,
        decl_name: Name,
    ) -> Result<(), Exception> {
        super::set_has_trivial_structure_q(m, &info_ext, &trivial_type, &decl_name)
    }
}
