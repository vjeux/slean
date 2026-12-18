//! Port of `Lean.Compiler.LCNF.MonoTypes` (`src/Lean/Compiler/LCNF/MonoTypes.lean`): `toMonoType`,
//! base phase types to mono phase types (arrows and constants, no dependencies or universes).
//! `erasedExpr`/`anyExpr` are Lean's own objects.

use lean_obj::LArray;
use lean_types::List;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// Whether `n` is the one-component name `s`.
pub(crate) fn name_is1(n: &Name, s: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => {
            str.as_str() == s && matches!(pre.view(), NameView::Anonymous)
        }
        _ => false,
    }
}

/// `e matches .const n _`.
fn is_const_of(e: &Expr, s: &str) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if name_is1(decl_name, s))
}

/// `getParamTypes`.
fn get_param_types(mut ty: &Expr) -> Vec<Expr> {
    let mut r = Vec::new();
    while let ExprView::ForallE {
        binder_type, body, ..
    } = ty.view()
    {
        r.push(binder_type.clone());
        ty = body;
    }
    r
}

fn head_beta(e: &Expr) -> Expr {
    crate::data::vocab::expr2::head_beta(e.clone())
}

fn instantiate1(e: &Expr, v: &Expr) -> Expr {
    slean_leanobj::instantiate::instantiate1(e, v)
}

/// `toMonoType`.
pub(crate) fn to_mono_type(m: &mut CoreM<'_>, ty: &Expr) -> Res<Expr> {
    let ty = head_beta(ty);
    match ty.view() {
        ExprView::Const { .. } => visit_app(m, &ty, &[]),
        ExprView::App { .. } => {
            // `withApp`.
            let mut args = Vec::new();
            let mut f = &ty;
            while let ExprView::App { r#fn, arg } = f.view() {
                args.push(arg.clone());
                f = r#fn;
            }
            args.reverse();
            let f = f.clone();
            visit_app(m, &f, &args)
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let mono_b = to_mono_type(
                m,
                &instantiate1(
                    body,
                    crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR.get(),
                ),
            )?;
            if is_const_of(&mono_b, "lcErased") {
                return Ok(
                    crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                        .get()
                        .clone(),
                );
            }
            let d = to_mono_type(m, binder_type)?;
            Ok(Expr::forall_e(binder_name.clone(), d, mono_b, binder_info))
        }
        ExprView::Sort { .. } => Ok(
            crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                .get()
                .clone(),
        ),
        ExprView::Mdata { data_0, expr } => {
            let b = to_mono_type(m, expr)?;
            Ok(Expr::mdata(data_0.clone(), b))
        }
        _ => Ok(crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
            .get()
            .clone()),
    }
}

/// `toMonoType.visitApp`.
fn visit_app(m: &mut CoreM<'_>, f: &Expr, args: &[Expr]) -> Res<Expr> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
            .get()
            .clone());
    };
    if name_is1(decl_name, "lcErased") {
        return Ok(
            crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                .get()
                .clone(),
        );
    }
    if name_is1(decl_name, "lcAny") {
        return Ok(crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
            .get()
            .clone());
    }
    if name_is1(decl_name, "Decidable") {
        return Ok(Expr::r#const(
            Name::str(Name::anonymous(), lean_obj::LString::new("Bool")),
            List::nil(),
        ));
    }

    if let Some(info) =
        crate::compiler::lcnf::mono_types::has_trivial_structure_q(m, decl_name.clone())?
            .get()
            .cloned()
    {
        let ctor_type = crate::compiler::lcnf::base_types::entries::get_other_decl_base_type(
            m,
            info.ctor_name().clone(),
            List::nil(),
        )?;
        let num_params = info
            .num_params()
            .to_u64()
            .map_or(usize::MAX, |n| n as usize);
        let ps: LArray<Expr> = args.iter().take(num_params).cloned().collect();
        let inst = crate::compiler::lcnf::types::entries::instantiate_forall(m, ctor_type, &ps)?;
        let field_idx = info.field_idx().to_u64().map_or(usize::MAX, |n| n as usize);
        let field_ty = get_param_types(&inst)
            .into_iter()
            .nth(field_idx)
            .expect("toMonoType: the trivial structure's field type");
        return to_mono_type(m, &field_ty);
    }
    let mut result = Expr::r#const(decl_name.clone(), List::nil());
    let mut ty = crate::compiler::lcnf::base_types::entries::get_other_decl_base_type(
        m,
        decl_name.clone(),
        us.clone(),
    )?;
    if is_const_of(&ty, "lcErased") {
        return Ok(
            crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                .get()
                .clone(),
        );
    }
    for arg in args {
        let ty_hb = head_beta(&ty);
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = ty_hb.view()
        else {
            unreachable!("toMonoType: an argument beyond the type's arrows");
        };
        let arg = head_beta(arg);
        let new_arg = if is_const_of(d, "lcErased") || matches!(d.view(), ExprView::Sort { .. }) {
            to_mono_type(m, &arg)?
        } else {
            crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                .get()
                .clone()
        };
        result = Expr::app(result, new_arg);
        ty = instantiate1(b, &arg);
    }
    Ok(result)
}

/// `Lean.Compiler.LCNF.toMonoType`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.toMonoType", boxed)]
pub fn to_mono_type_entry(m: &mut CoreM<'_>, ty: Expr) -> Res<Expr> {
    to_mono_type(m, &ty)
}

/// `Lean.Compiler.LCNF.getParamTypes type`: the binder types of `type`'s leading `forallE`s.
#[lean_obj::lean_export("Lean.Compiler.LCNF.getParamTypes")]
pub fn get_param_types_entry(ty: Expr) -> LArray<Expr> {
    LArray::from_vec(get_param_types(&ty))
}

/// `getParamTypes.go type r`: `r` with the binder types of `type`'s leading `forallE`s pushed.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.getParamTypes.go"
)]
pub fn get_param_types_go(ty: Expr, r: LArray<Expr>) -> LArray<Expr> {
    let mut v: Vec<Expr> = r.iter().cloned().collect();
    v.extend(get_param_types(&ty));
    LArray::from_vec(v)
}

/// `toMonoType.visitApp f args`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.toMonoType.visitApp",
    boxed
)]
pub fn to_mono_type_visit_app(m: &mut CoreM<'_>, f: Expr, args: LArray<Expr>) -> Res<Expr> {
    let args: Vec<Expr> = args.iter().cloned().collect();
    visit_app(m, &f, &args)
}

lean_obj::global! {
    /// `trivialStructureInfoExt : MapDeclarationExtension (Option TrivialStructureInfo)`.
    pub static TRIVIAL_STRUCTURE_INFO_EXT: lean_obj::Obj = "l___private_Lean_Compiler_LCNF_MonoTypes_0__Lean_Compiler_LCNF_trivialStructureInfoExt";
}

/// `hasTrivialStructure? declName` (lines 33–34): `Irrelevant.hasTrivialStructure?` over the
/// persisted `trivialStructureInfoExt`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.hasTrivialStructure?", boxed)]
pub fn has_trivial_structure_q(
    m: &mut CoreM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo>> {
    let ext = lean_types::lean::env_extension::MapDeclarationExtension::from_obj(
        TRIVIAL_STRUCTURE_INFO_EXT.get().clone(),
    );
    super::irrelevant::has_trivial_structure_q(m, &ext, &decl_name)
}

/// `setHasTrivialStructure? declName` (lines 21–23): `Irrelevant.setHasTrivialStructure?` over
/// `trivialStructureInfoExt`, a type being trivial when it is a proposition or a type former
/// type (the closure of [`set_has_trivial_structure_q_lam_0`], as the compiled code passes it).
#[lean_obj::lean_export("Lean.Compiler.LCNF.setHasTrivialStructure?", boxed)]
pub fn set_has_trivial_structure_q(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    lean_obj::import! {
        pap fn trivial_type() -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_setHasTrivialStructure_x3f___lam__0___boxed" / 6;
    }
    let ext = lean_types::lean::env_extension::MapDeclarationExtension::from_obj(
        TRIVIAL_STRUCTURE_INFO_EXT.get().clone(),
    );
    super::irrelevant::set_has_trivial_structure_q(
        m,
        &ext,
        &lean_obj::Value::into_obj(trivial_type()),
        &decl_name,
    )
}

/// `setHasTrivialStructure?._lam_0 type`: `Meta.isProp type <||> Meta.isTypeFormerType type`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.setHasTrivialStructure?._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn set_has_trivial_structure_q_lam_0(
    m: &mut lean_types::monad::MetaM<'_>,
    ty: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    let ty = Expr::from_obj(ty);
    let trivial = crate::meta::infer_type::exports::is_prop(m, ty.clone())?
        || crate::meta::infer_type::exports::is_type_former_type(m, ty)?;
    Ok(lean_obj::Obj::boxed(trivial as usize))
}

lean_obj::global! {
    /// `monoTypeExt : MapDeclarationExtension Expr`.
    pub static MONO_TYPE_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_monoTypeExt";
}

/// `monoTypeExt` typed.
fn mono_type_ext() -> lean_types::lean::env_extension::MapDeclarationExtension<Expr> {
    lean_obj::Value::from_obj(MONO_TYPE_EXT.get().clone())
}

/// `monoTypeExt.find? env declName` with its defaults (the extension's own `asyncMode`, level
/// `exported`).
fn mono_type_find_q(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> lean_types::Option<Expr> {
    use lean_obj::Value as _;
    let ext = mono_type_ext();
    let async_mode = lean_types::lean::environment::AsyncMode::from_obj(
        ext.as_obj()
            .ctor()
            .expect("a PersistentEnvExtension")
            .field(0)
            .ctor()
            .expect("an EnvExtension")
            .field(2)
            .clone(),
    );
    ::lean_obj::retype(crate::env::env_extension::map_find(
        lean_types::init::prelude::Inhabited::from_obj(
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .as_obj()
                .clone(),
        ),
        &ext,
        env,
        decl_name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    ))
}

/// `setOtherDeclMonoType declName` (lines 100–102): the mono type persisted unless the
/// extension has it.
#[lean_obj::lean_export("Lean.Compiler.LCNF.setOtherDeclMonoType", boxed)]
pub fn set_other_decl_mono_type(m: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
    use crate::core::rt::core_m::CoreOps as _;
    if mono_type_find_q(m.env(), &decl_name).get().is_some() {
        return Ok(());
    }
    let base = super::base_types::get_other_decl_base_type(m, &decl_name, List::nil())?;
    let ty = to_mono_type(m, &base)?;
    m.modify_env(|env| {
        crate::core::rt::compat::map_ext_insert(mono_type_ext(), env, decl_name, ty)
    });
    Ok(())
}

/// `getOtherDeclMonoType declName` (lines 113–121): the persisted mono type; else an inductive
/// type or constructor is an error (`compileDecls` computes theirs eagerly) and anything else
/// gets its mono type computed and cached for this module (`monoTypeExt.modifyState` through the
/// extension's `addEntryFn`, no entry exported).
#[lean_obj::lean_export("Lean.Compiler.LCNF.getOtherDeclMonoType", boxed)]
pub fn get_other_decl_mono_type(m: &mut CoreM<'_>, decl_name: Name) -> Res<Expr> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::Value as _;
    if let Some(t) = mono_type_find_q(m.env(), &decl_name).get() {
        return Ok(t.clone());
    }
    let found = crate::env::environment::find_q(m.env(), decl_name.clone(), false);
    if let Some(ci) = found.get() {
        use lean_types::lean::declaration::ConstantInfoView;
        if matches!(
            ci.view(),
            ConstantInfoView::InductInfo { .. } | ConstantInfoView::CtorInfo { .. }
        ) {
            let msg = crate::m!(
                "`",
                decl_name.clone(),
                "` was not compiled; `compileDecls` must run on inductive types first"
            );
            return Err(crate::compiler::lcnf::types::throw_core_error(m, msg));
        }
    }
    let base = super::base_types::get_other_decl_base_type(m, &decl_name, List::nil())?;
    let ty = to_mono_type(m, &base)?;
    let ext = mono_type_ext();
    let add_entry = ext
        .as_obj()
        .ctor()
        .expect("a PersistentEnvExtension")
        .field(3)
        .clone();
    let env_ext = lean_types::lean::environment::EnvExtension::<lean_obj::Obj>::from_obj(
        ext.as_obj()
            .ctor()
            .expect("a PersistentEnvExtension")
            .field(0)
            .clone(),
    );
    // `fun s => { s with state := addEntryFn s.state (declName, type) }` (its `_lam_0`).
    let f = lean_obj::closure::Closure::from_fn_with(
        vec![decl_name.into_obj(), ty.clone().into_obj(), add_entry],
        1,
        |caps, a| {
            let s = a[0].ctor().expect("a PersistentEnvExtensionState");
            let entry = lean_obj::Obj::new_ctor(0, [caps[0].clone(), caps[1].clone()], 0).finish();
            let state = lean_obj::closure::Closure::cast_ref(&caps[2])
                .apply(vec![s.field(1).clone(), entry]);
            lean_obj::Obj::new_ctor(0, [s.field(0).clone(), state], 0).finish()
        },
    );
    m.modify_env(|env| {
        crate::compiler_ir::compiler::lcnf::public_decls_ext::env_ext_modify_state(env, &env_ext, f)
    });
    Ok(ty)
}
