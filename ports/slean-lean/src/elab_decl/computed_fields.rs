//! Port of Lean v4.36.0's `src/Lean/Elab/ComputedFields.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): computed fields of inductive types, simulated with `implemented_by`.
//! Stays compiled: the `computed_field` attribute's registration (an initializer).

use crate::elab_decl::util::*;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstructorValApi;
use lean_types::lean::elab::computed_fields::ContextApi;
use lean_types::lean::expr::Expr;
use lean_types::monad::{ComputedFieldsM, CoreM, MetaM};
use lean_types::{ListApi, OptionApi};

names! {
    UNSAFE_CAST = "unsafeCast";
}

/// `mkUnsafeCastTo expectedType e`: `unsafeCast (β := expectedType) e`.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.mkUnsafeCastTo", boxed)]
pub fn mk_unsafe_cast_to(m: &mut MetaM<'_>, expected_type: Expr, e: Expr) -> R<Expr> {
    crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        UNSAFE_CAST.get().clone(),
        LArray::from_vec(vec![
            lean_types::Option::none(),
            lean_types::Option::some(expected_type),
            lean_types::Option::some(e),
        ]),
    )
}

/// `isScalarField ctor`: the constructor has no fields.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.isScalarField", boxed)]
pub fn is_scalar_field(m: &mut CoreM<'_>, ctor: Name) -> R<bool> {
    let v = get_const_info_ctor(m, ctor)?;
    Ok(nat_usize(v.num_fields()) == 0)
}

/// spec 023 FR120: whether the implementation's constructor for `ctor` goes without the computed fields. It does if `ctor` has no
/// fields (`isScalarField`), and if the type's values are numbers when the program runs, since all that its constructors hold is
/// proofs or types. Lean gives such a type's implementation the computed fields, and compiles its values as numbers all the same
/// (before 4.38: lean4#16926).
fn without_computed_fields(m: &mut CoreM<'_>, ctor: Name) -> R<bool> {
    use crate::core::rt::CoreOps as _;
    use lean_types::lean::declaration::InductiveValApi as _;
    if is_scalar_field(m, ctor.clone())? {
        return Ok(true);
    }
    let ind = get_const_info_ctor(m, ctor)?.induct().clone();
    for ctor in get_const_info_induct(m, ind)?.ctors().iter() {
        let ctor = get_const_info_ctor(m, ctor.clone())?;
        let names = m.names();
        let relevant =
            crate::compiler::lcnf::impure::to_impure_type::ctor_has_relevant_field(m, &ctor);
        m.give_names_back(names);
        if relevant? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `validateComputedFields`: no computed field's type depends on the value or the indices.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.validateComputedFields", boxed)]
pub fn validate_computed_fields(m: &mut ComputedFieldsM<'_>) -> R<()> {
    let ctx = m.ctx().clone();
    let val_id = crate::data::vocab::expr::fvar_id_bang(ctx.val());
    for cf in ctx.comp_field_vars().iter() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), cf.clone())?;
        if crate::data::vocab::expr2::contains_fvar(&ty, &val_id) {
            let msg = crate::m!(
                "computed field ",
                cf.clone(),
                "'s type must not depend on value",
                crate::data::vocab::message_format::indent_expr_port(ty)
            );
            return throw_error(m, msg);
        }
        if ctx.indices().iter().any(|i| {
            crate::data::vocab::expr2::contains_fvar(
                &ty,
                &crate::data::vocab::expr::fvar_id_bang(i),
            )
        }) {
            let msg = crate::m!(
                "computed field ",
                cf.clone(),
                "'s type must not depend on indices",
                crate::data::vocab::message_format::indent_expr_port(ty)
            );
            return throw_error(m, msg);
        }
    }
    Ok(())
}

/// `getComputedFieldValue computedField ctorTerm`: the computed field's value on a constructor
/// application, unfolded (through its well-founded equation when it has one) and reduced until
/// the constructor term no longer occurs.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.getComputedFieldValue", boxed)]
pub fn get_computed_field_value(
    m: &mut MetaM<'_>,
    computed_field: Name,
    ctor_term: Expr,
) -> R<Expr> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::InductiveValApi;
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi;
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let ctor_name = crate::data::vocab::expr::const_name_bang(
        &crate::data::vocab::expr::get_app_fn(&ctor_term),
    );
    let ctor = get_const_info_ctor(m, ctor_name.clone())?;
    let ind = get_const_info_induct(m, ctor.induct().clone())?;
    let n = nat_usize(ind.num_params()) + nat_usize(ind.num_indices());
    let mut xs: Vec<lean_types::Option<Expr>> =
        (0..n).map(|_| lean_types::Option::none()).collect();
    xs.push(lean_types::Option::some(ctor_term.clone()));
    let val = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        computed_field.clone(),
        LArray::from_vec(xs),
    )?;
    let env = m.inner().env();
    let ext = crate::lean_globals::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let wf = crate::core::ext_calls::find_q(
        crate::lean_globals::lean::elab::pre_definition::wf::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone(),
        ext,
        env,
        computed_field.clone(),
        &async_mode,
        0,
    );
    let val = match wf.get() {
        Some(wf_eqn) => {
            let f = crate::data::vocab::expr::get_app_fn(&val);
            let value = crate::meta::level_params::exports::instantiate_level_params(
                wf_eqn.value(),
                wf_eqn.level_params().clone(),
                crate::data::vocab::expr::const_levels_bang(&f),
            );
            crate::data::vocab::expr::mk_app_n(value, &crate::data::vocab::expr::get_app_args(val))
        }
        None => crate::meta::whnf::exports::unfold_definition(m, val)?,
    };
    let ct = ctor_term.clone();
    let (pred, _scope_pred) = crate::elab::scoped::scoped_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        move |_, args| {
            let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
            Ok(Obj::boxed(
                crate::data::util::find_expr::occurs(ct.clone(), &e) as usize,
            ))
        },
    );
    let val = crate::meta::whnf::exports::whnf_head_pred(m, val, pred.into_obj())?;
    if !crate::data::util::find_expr::occurs(ctor_term.clone(), &val) {
        return Ok(val);
    }
    let msg = crate::m!(
        "computed field ",
        computed_field,
        " does not reduce for constructor ",
        ctor_name
    );
    throw_error(m, msg)
}

names! {
    IMPL = "_impl";

}

fn suffix(n: &Name, s: &Name) -> Name {
    slean_init::core_data::init::prelude::name_append(n.clone(), s.clone())
}

/// `mkImplType`: the implementation inductive `name._impl`, whose constructors store the computed
/// fields (except for constructors without fields).
#[lean_obj::lean_export("Lean.Elab.ComputedFields.mkImplType", boxed)]
pub fn mk_impl_type(m: &mut ComputedFieldsM<'_>) -> R<Name> {
    use lean_types::lean::declaration::{
        ConstantValApi, Constructor, ConstructorApi, Declaration, DeclarationApi, InductiveType,
        InductiveTypeApi, InductiveValApi,
    };
    let ctx = m.ctx().clone();
    let ind = ctx.to_inductive_val().clone();
    let cval = ind.to_constant_val().clone();
    let name = suffix(cval.name(), IMPL.get());
    let lparams = ctx.lparams().clone();
    let params = ctx.params().clone();
    let comp_field_vars = ctx.comp_field_vars().clone();
    let mut ctors = Vec::new();
    for ctor in ind.ctors().iter() {
        let mm = m.inner_mut();
        let ty = crate::meta::infer_type::exports::infer_type_imp(
            mm,
            crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(ctor.clone(), lparams.clone()),
                &params,
            ),
        )?;
        let (tctx, fields, ret_ty) = crate::elab_decl::term::forall_telescope_ctx(mm, ty, false)?;
        let (name2, lp2, ps2, cfv, ctor2) = (
            name.clone(),
            lparams.clone(),
            params.clone(),
            comp_field_vars.clone(),
            ctor.clone(),
        );
        let ty = mm.with_ctx(&tctx, move |mm| -> R<Expr> {
            let ret_ty = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(name2, lp2),
                &crate::data::vocab::expr::get_app_args(ret_ty),
            );
            let scalar = without_computed_fields(mm.inner_mut(), ctor2)?;
            let mut xs: Vec<Expr> = ps2.iter().cloned().collect();
            if !scalar {
                xs.extend(cfv.iter().cloned());
            }
            xs.extend(fields.iter().cloned());
            crate::meta::binding::exports::mk_forall_fvars(
                mm,
                &LArray::from_vec(xs),
                ret_ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })?;
        ctors.push(Constructor::mk(suffix(ctor, IMPL.get()), ty));
    }
    let ind_type = InductiveType::mk(
        name.clone(),
        cval.r#type().clone(),
        lean_types::ListApi::from_vec(ctors),
    );
    let decl = Declaration::induct_decl(
        cval.level_params().clone(),
        ind.num_params().clone(),
        lean_types::ListApi::from_vec(vec![ind_type]),
        ind.is_unsafe(),
    );
    crate::env::add_decl::add_decl(m.inner_mut().inner_mut(), decl, false)?;
    Ok(name)
}

names! {
    OVERRIDE_SUFFIX = "_override";
}

/// `setImplementedBy declName impName` in `MetaM`.
fn set_implemented_by(m: &mut MetaM<'_>, decl_name: Name, imp_name: Name) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::init::prelude::ExceptView;
    let env = m.inner().env();
    let r = crate::env::attributes::set_param(
        ::lean_obj::retype(
            crate::lean_globals::lean::compiler::implemented_by_attr::IMPLEMENTED_BY_ATTR
                .get()
                .clone(),
        ),
        env,
        decl_name,
        ::lean_obj::retype(imp_name),
    );
    match r.view() {
        ExceptView::Ok { a0 } => {
            let env = a0.clone();
            crate::elab_decl::term::meta_modify_env(m, move |_| env);
            Ok(())
        }
        ExceptView::Error { a0 } => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = crate::data::vocab::message::message_of_format(Format::text(a0.clone()));
            throw_error(m, msg)
        }
        _ => unreachable!(),
    }
}

/// `withExporting (isExporting := isExporting) x` in `MetaM` (`modifyEnv` resets the caches, so it
/// is skipped when the flag does not change).
fn with_exporting_meta<T>(
    m: &mut MetaM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    let env = m.inner().env();
    let old = env.is_exporting();
    if !crate::env::environment::header(&env).is_module() || old == is_exporting {
        return x(m);
    }
    crate::elab_decl::term::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    crate::elab_decl::term::meta_modify_env(m, |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}

/// `overrideConstructors`: each constructor implemented by `ctor._override`, which builds the
/// `_impl` constructor with the computed field values.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.overrideConstructors", boxed)]
pub fn override_constructors(m: &mut ComputedFieldsM<'_>) -> R<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
        InductiveValApi, ReducibilityHintsApi,
    };
    let ctx = m.ctx().clone();
    let ind = ctx.to_inductive_val().clone();
    let level_params = ind.to_constant_val().level_params().clone();
    let lparams = ctx.lparams().clone();
    let params = ctx.params().clone();
    let comp_fields = ctx.comp_fields().clone();
    for ctor in ind.ctors().iter() {
        let mm = m.inner_mut();
        let ty = crate::meta::infer_type::exports::infer_type_imp(
            mm,
            crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(ctor.clone(), lparams.clone()),
                &params,
            ),
        )?;
        let (tctx, fields, ret_ty) = crate::elab_decl::term::forall_telescope_ctx(mm, ty, false)?;
        let (ctor2, lp, lps, ps, cfs) = (
            ctor.clone(),
            lparams.clone(),
            level_params.clone(),
            params.clone(),
            comp_fields.clone(),
        );
        mm.with_ctx(&tctx, move |mm| -> R<()> {
            let all_args: Vec<Expr> = ps.iter().cloned().chain(fields.iter().cloned()).collect();
            let ctor_term = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(ctor2.clone(), lp.clone()),
                &LArray::from_vec(all_args.clone()),
            );
            let (c3, ct) = (ctor2.clone(), ctor_term);
            let vals: Vec<Expr> = with_exporting_meta(mm, false, |mm| {
                if without_computed_fields(mm.inner_mut(), c3)? {
                    return Ok(Vec::new());
                }
                let mut out = Vec::new();
                for cf in cfs.iter() {
                    out.push(get_computed_field_value(mm, cf.clone(), ct.clone())?);
                }
                Ok(out)
            })?;
            let name = suffix(&ctor2, OVERRIDE_SUFFIX.get());
            let ty = crate::meta::infer_type::exports::infer_type_imp(
                mm,
                crate::data::vocab::expr::mk_const(ctor2.clone(), lp.clone()),
            )?;
            let impl_args: Vec<Expr> = ps
                .iter()
                .cloned()
                .chain(vals)
                .chain(fields.iter().cloned())
                .collect();
            let impl_app = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(suffix(&ctor2, IMPL.get()), lp.clone()),
                &LArray::from_vec(impl_args),
            );
            let cast = mk_unsafe_cast_to(mm, ret_ty, impl_app)?;
            let value = crate::meta::binding::exports::mk_lambda_fvars(
                mm,
                &LArray::from_vec(all_args),
                cast,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )?;
            let all = lean_types::ListApi::from_vec(vec![name.clone()]);
            let dval = DefinitionVal::mk(
                ConstantVal::mk(name.clone(), lps.clone(), ty),
                value,
                lean_types::lean::declaration::ReducibilityHints::opaque(),
                lean_types::lean::declaration::DefinitionSafety::Unsafe,
                all,
            );
            crate::env::add_decl::add_decl(mm.inner_mut(), Declaration::defn_decl(dval), false)?;
            set_implemented_by(mm, ctor2.clone(), name.clone())?;
            if without_computed_fields(mm.inner_mut(), ctor2.clone())? {
                crate::meta::basic_misc::exports::set_inline_attribute(
                    mm,
                    name,
                    lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
                )?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

names! {
    A_NAME = "a";
    M_NAME = "m";
}

fn lambda_f_vars(m: &mut MetaM<'_>, xs: Vec<Expr>, e: Expr) -> R<Expr> {
    crate::meta::binding::exports::mk_lambda_fvars(
        m,
        &LArray::from_vec(xs),
        e,
        false,
        true,
        false,
        true,
        lean_types::lean::expr::BinderInfo::Implicit,
    )
}

/// `overrideCasesOn`: `casesOn` implemented by `casesOn._override`, which cases on the `_impl`
/// type (constructor minors take the computed fields too).
#[lean_obj::lean_export("Lean.Elab.ComputedFields.overrideCasesOn", boxed)]
pub fn override_cases_on(m: &mut ComputedFieldsM<'_>) -> R<()> {
    use lean_types::lean::declaration::{
        ConstantValApi, Declaration, DeclarationApi, DefinitionValApi, InductiveValApi,
        ReducibilityHintsApi,
    };
    let ctx = m.ctx().clone();
    let ind = ctx.to_inductive_val().clone();
    let name = ind.to_constant_val().name().clone();
    let num_indices = ind
        .num_indices()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize);
    let ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
    let (lparams, params, comp_field_vars) = (
        ctx.lparams().clone(),
        ctx.params().clone(),
        ctx.comp_field_vars().clone(),
    );
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(name.clone());
    let cases_on = get_const_info_defn(m, cases_on_name.clone())?;
    let impl_name = suffix(&name, IMPL.get());
    crate::meta_match::constructions::cases_on::exports::mk_cases_on(
        m.inner_mut(),
        impl_name.clone(),
    )?;
    let mm = m.inner_mut();
    let ty = crate::meta::basic_misc::exports::instantiate_forall(
        mm,
        cases_on.to_constant_val().r#type().clone(),
        &params,
    )?;
    let (tctx, xs, const_motive) = crate::elab_decl::term::forall_telescope_ctx(mm, ty, false)?;
    let level_params = cases_on.to_constant_val().level_params().clone();
    let value = mm.with_ctx(&tctx, move |mm| -> R<Expr> {
        let default_expr = || {
            use lean_types::init::prelude::InhabitedApi;
            crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                .get()
                .default()
                .clone()
        };
        let indices: Vec<Expr> = xs.iter().skip(1).take(num_indices).cloned().collect();
        let major = get_bang(&xs, num_indices + 1, default_expr);
        let minors: Vec<Expr> = xs.iter().skip(num_indices + 2).cloned().collect();
        let impl_args: Vec<Expr> = params
            .iter()
            .cloned()
            .chain(indices.iter().cloned())
            .collect();
        let major_impl_ty = crate::data::vocab::expr::mk_app_n(
            crate::data::vocab::expr::mk_const(impl_name.clone(), lparams.clone()),
            &LArray::from_vec(impl_args),
        );
        // `withLocalDeclD `a majorImplTy fun majorImpl => withLetDecl `m (← inferType constMotive) constMotive fun m => ...`
        let (actx, major_impl) = crate::elab_decl::term::local_decl_ctx(
            mm,
            A_NAME.get().clone(),
            lean_types::lean::expr::BinderInfo::Default as u8,
            major_impl_ty.clone(),
            0,
        )?;
        let (cm, ind2) = (const_motive.clone(), indices.clone());
        let motive = mm.with_ctx(&actx, move |mm| -> R<Expr> {
            let mty = crate::meta::infer_type::exports::infer_type_imp(mm, cm.clone())?;
            let (lctx2, mv) = crate::elab_decl::term::let_decl_ctx(
                mm,
                M_NAME.get().clone(),
                mty,
                cm.clone(),
                false,
                0,
            )?;
            mm.with_ctx(&lctx2, move |mm| {
                let mut v = vec![mv.clone()];
                v.extend(ind2.iter().cloned());
                v.push(major_impl.clone());
                lambda_f_vars(mm, v, mv)
            })
        })?;
        let major_cast = mk_unsafe_cast_to(mm, major_impl_ty, major)?;
        let mut minors2 = Vec::new();
        for (minor, ctor) in minors.iter().zip(ctors.iter()) {
            let mty = crate::meta::infer_type::exports::infer_type_imp(mm, minor.clone())?;
            let (mctx, margs, _) = crate::elab_decl::term::forall_telescope_ctx(mm, mty, false)?;
            let (minor, ctor, cfv, cm) = (
                minor.clone(),
                ctor.clone(),
                comp_field_vars.clone(),
                const_motive.clone(),
            );
            let v = mm.with_ctx(&mctx, move |mm| -> R<Expr> {
                let scalar = without_computed_fields(mm.inner_mut(), ctor)?;
                let mut xs: Vec<Expr> = if scalar {
                    Vec::new()
                } else {
                    cfv.iter().cloned().collect()
                };
                xs.extend(margs.iter().cloned());
                let app = crate::data::vocab::expr::mk_app_n(minor, &margs);
                let cast = mk_unsafe_cast_to(mm, cm, app)?;
                lambda_f_vars(mm, xs, cast)
            })?;
            minors2.push(v);
        }
        let levels: Vec<lean_types::lean::level::Level> = level_params
            .iter()
            .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
            .collect();
        let mut args: Vec<Expr> = params.iter().cloned().collect();
        args.push(motive);
        args.extend(indices.iter().cloned());
        args.push(major_cast);
        args.extend(minors2);
        let body = crate::data::vocab::expr::mk_app_n(
            crate::data::vocab::expr::mk_const(
                crate::core::aux_recursor::mk_cases_on_name(impl_name.clone()),
                ListApi::from_vec(levels),
            ),
            &LArray::from_vec(args),
        );
        let all_xs: Vec<Expr> = params.iter().cloned().chain(xs.iter().cloned()).collect();
        lambda_f_vars(mm, all_xs, body)
    })?;
    let name_override = suffix(&cases_on_name, OVERRIDE_SUFFIX.get());
    let cval = cases_on
        .to_constant_val()
        .clone()
        .with_name(name_override.clone());
    let dval = cases_on
        .clone()
        .with_to_constant_val(cval)
        .with_all(ListApi::from_vec(vec![name_override.clone()]))
        .with_value(value)
        .with_hints(lean_types::lean::declaration::ReducibilityHints::opaque())
        .with_safety(lean_types::lean::declaration::DefinitionSafety::Unsafe);
    crate::env::add_decl::add_decl(
        m.inner_mut().inner_mut(),
        Declaration::defn_decl(dval),
        false,
    )?;
    crate::meta::basic_misc::exports::set_inline_attribute(
        m.inner_mut(),
        name_override.clone(),
        lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
    )?;
    set_implemented_by(m.inner_mut(), cases_on_name, name_override)?;
    Ok(())
}

names! {
    X_NAME = "x";
}

/// `overrideComputedFields`: each computed field implemented by `field._override`, which reads the
/// stored value off the `_impl` constructor (or computes it for constructors without fields).
#[lean_obj::lean_export("Lean.Elab.ComputedFields.overrideComputedFields", boxed)]
pub fn override_computed_fields(m: &mut ComputedFieldsM<'_>) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionVal, DefinitionValApi,
        InductiveValApi, ReducibilityHintsApi,
    };
    let ctx = m.ctx().clone();
    let ind = ctx.to_inductive_val().clone();
    let name = ind.to_constant_val().name().clone();
    let level_params = ind.to_constant_val().level_params().clone();
    let ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
    let (comp_fields, comp_field_vars, lparams, params, indices, val) = (
        ctx.comp_fields().clone(),
        ctx.comp_field_vars().clone(),
        ctx.lparams().clone(),
        ctx.params().clone(),
        ctx.indices().clone(),
        ctx.val().clone(),
    );
    let impl_name = suffix(&name, IMPL.get());
    let x_ty = crate::data::vocab::expr::mk_app_n(
        crate::data::vocab::expr::mk_const(impl_name.clone(), lparams.clone()),
        &LArray::from_vec(
            params
                .iter()
                .cloned()
                .chain(indices.iter().cloned())
                .collect(),
        ),
    );
    let mm = m.inner_mut();
    let (xctx, x_impl) = crate::elab_decl::term::local_decl_ctx(
        mm,
        X_NAME.get().clone(),
        lean_types::lean::expr::BinderInfo::Default as u8,
        x_ty,
        0,
    )?;
    mm.with_ctx(&xctx, move |mm| -> R<()> {
        for (cfn, cf) in comp_fields.iter().zip(comp_field_vars.iter()) {
            if crate::compiler_ir::compiler::extern_attr::is_extern(mm.inner().env(), cfn.clone()) {
                crate::env::core_m_ops::compile_decls(
                    mm.inner_mut(),
                    LArray::from_vec(vec![cfn.clone()]),
                    true,
                )?;
                continue;
            }
            let (ctors2, lp, ps, cfv, cfn2, cf2) = (
                ctors.clone(),
                lparams.clone(),
                params.clone(),
                comp_field_vars.clone(),
                cfn.clone(),
                cf.clone(),
            );
            let cases: Vec<Expr> = with_exporting_meta(mm, false, move |mm| {
                let mut out = Vec::new();
                for ctor in ctors2.iter() {
                    let ty = crate::meta::infer_type::exports::infer_type_imp(
                        mm,
                        crate::data::vocab::expr::mk_app_n(
                            crate::data::vocab::expr::mk_const(ctor.clone(), lp.clone()),
                            &ps,
                        ),
                    )?;
                    let (tctx, fields, _) =
                        crate::elab_decl::term::forall_telescope_ctx(mm, ty, false)?;
                    let (ctor, lp, ps, cfv, cfn2, cf2) = (
                        ctor.clone(),
                        lp.clone(),
                        ps.clone(),
                        cfv.clone(),
                        cfn2.clone(),
                        cf2.clone(),
                    );
                    let v = mm.with_ctx(&tctx, move |mm| -> R<Expr> {
                        if without_computed_fields(mm.inner_mut(), ctor.clone())? {
                            let all: Vec<Expr> =
                                ps.iter().cloned().chain(fields.iter().cloned()).collect();
                            let term = crate::data::vocab::expr::mk_app_n(
                                crate::data::vocab::expr::mk_const(ctor, lp),
                                &LArray::from_vec(all),
                            );
                            let v = get_computed_field_value(mm, cfn2, term)?;
                            lambda_f_vars(mm, fields.iter().cloned().collect(), v)
                        } else {
                            let xs: Vec<Expr> =
                                cfv.iter().cloned().chain(fields.iter().cloned()).collect();
                            lambda_f_vars(mm, xs, cf2)
                        }
                    })?;
                    out.push(v);
                }
                Ok(out)
            })?;
            let cfn_override = suffix(cfn, OVERRIDE_SUFFIX.get());
            let piv: Vec<Expr> = params
                .iter()
                .cloned()
                .chain(indices.iter().cloned())
                .chain(std::iter::once(val.clone()))
                .collect();
            let cf_ty = crate::meta::infer_type::exports::infer_type_imp(mm, cf.clone())?;
            let ty = crate::meta::binding::exports::mk_forall_fvars(
                mm,
                &LArray::from_vec(piv.clone()),
                cf_ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )?;
            let cf_ty = crate::meta::infer_type::exports::infer_type_imp(mm, cf.clone())?;
            let mut ix: Vec<Expr> = indices.iter().cloned().collect();
            ix.push(x_impl.clone());
            let motive = lambda_f_vars(mm, ix, cf_ty)?;
            let x_ty = crate::meta::infer_type::exports::infer_type_imp(mm, x_impl.clone())?;
            let cast = mk_unsafe_cast_to(mm, x_ty, val.clone())?;
            let mut opt_args: Vec<Expr> = params.iter().cloned().collect();
            opt_args.push(motive);
            opt_args.extend(indices.iter().cloned());
            opt_args.push(cast);
            opt_args.extend(cases);
            let opt_args: Vec<lean_types::Option<Expr>> =
                opt_args.into_iter().map(lean_types::Option::some).collect();
            let app = crate::meta::app_builder::exports::mk_app_opt_m(
                mm,
                crate::core::aux_recursor::mk_cases_on_name(impl_name.clone()),
                LArray::from_vec(opt_args),
            )?;
            let value = lambda_f_vars(mm, piv, app)?;
            let all = ListApi::from_vec(vec![cfn_override.clone()]);
            let dval = DefinitionVal::mk(
                ConstantVal::mk(cfn_override.clone(), level_params.clone(), ty),
                value,
                lean_types::lean::declaration::ReducibilityHints::opaque(),
                lean_types::lean::declaration::DefinitionSafety::Unsafe,
                all,
            );
            crate::env::add_decl::add_decl(mm.inner_mut(), Declaration::defn_decl(dval), false)?;
            if let Some(attr) = crate::compiler_ir::compiler::inline_attrs::get_inline_attribute_q(
                mm.inner().env(),
                cfn.clone(),
            )
            .get()
            .cloned()
            {
                use lean_types::BoxedApi;
                crate::meta::basic_misc::exports::set_inline_attribute(
                    mm,
                    cfn_override.clone(),
                    lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(
                        attr.get() as u8,
                    ),
                )?;
            }
            set_implemented_by(mm, cfn.clone(), cfn_override)?;
        }
        Ok(())
    })
}

/// `mkComputedFieldOverrides declName compFields`: the `_impl` type and the overrides of
/// `casesOn`, the constructors and the computed fields of the inductive `declName`.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.mkComputedFieldOverrides", boxed)]
pub fn mk_computed_field_overrides(
    m: &mut MetaM<'_>,
    decl_name: Name,
    comp_fields: LArray<Name>,
) -> R<()> {
    mk_computed_field_overrides_with(m, decl_name, comp_fields, &|_, _| Ok(()))
}

/// How far the implementation of types with computed fields has come.
#[derive(Clone, Copy)]
enum Reached<'a> {
    /// The form of this type's values is known, and nothing goes by it yet.
    Form(&'a Name),
    /// All types' `casesOn` go by it, and are compiled.
    Cases,
}

/// `mkComputedFieldOverrides`; `reached` runs in between.
fn mk_computed_field_overrides_with(
    m: &mut MetaM<'_>,
    decl_name: Name,
    comp_fields: LArray<Name>,
    reached: &dyn Fn(&mut MetaM<'_>, Reached<'_>) -> R<()>,
) -> R<()> {
    use lean_obj::monad::MonadHandle;
    use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};
    use lean_types::lean::elab::computed_fields::{Context, ContextApi as _};
    let ind = get_const_info_induct(m, decl_name)?;
    if ind.ctors().iter().count() < 2 {
        return throw_error(m, text("computed fields require at least two constructors"));
    }
    let cval = ind.to_constant_val().clone();
    let lparams: Vec<lean_types::lean::level::Level> = cval
        .level_params()
        .iter()
        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
        .collect();
    let lparams: lean_types::List<lean_types::lean::level::Level> = ListApi::from_vec(lparams);
    let (tctx, params_indices, _) =
        crate::elab_decl::term::forall_telescope_ctx(m, cval.r#type().clone(), false)?;
    m.with_ctx(&tctx, move |m| -> R<()> {
        let val_ty = crate::data::vocab::expr::mk_app_n(
            crate::data::vocab::expr::mk_const(cval.name().clone(), lparams.clone()),
            &params_indices,
        );
        let (vctx, val) = crate::elab_decl::term::local_decl_ctx(
            m,
            X_NAME.get().clone(),
            lean_types::lean::expr::BinderInfo::Default as u8,
            val_ty,
            0,
        )?;
        m.with_ctx(&vctx, move |m| -> R<()> {
            let np = ind.num_params().to_u64().map_or(usize::MAX, |n| n as usize);
            let params: Vec<Expr> = params_indices.iter().take(np).cloned().collect();
            let indices: Vec<Expr> = params_indices.iter().skip(np).cloned().collect();
            let args: Vec<Expr> = params
                .iter()
                .cloned()
                .chain(indices.iter().cloned())
                .chain(std::iter::once(val.clone()))
                .collect();
            with_comp_field_vars(
                m,
                &comp_fields,
                0,
                &args,
                Vec::new(),
                &mut |m, comp_field_vars| {
                    let ctx = Context::mk(
                        ind.clone(),
                        lparams.clone(),
                        LArray::from_vec(params.clone()),
                        comp_fields.clone(),
                        LArray::from_vec(comp_field_vars),
                        LArray::from_vec(indices.clone()),
                        val.clone(),
                    );
                    let mut cm = lean_obj::monad::ReaderLayer::new(&ctx, m.reborrow());
                    crate::elab_decl::computed_fields::validate_computed_fields(&mut cm)?;
                    let ty = crate::elab_decl::computed_fields::mk_impl_type(&mut cm)?;
                    crate::env::core_m_ops::compile_decls(
                        cm.inner_mut().inner_mut(),
                        LArray::from_vec(vec![ty]),
                        true,
                    )?;
                    let form = Reached::Form(ind.to_constant_val().name());
                    reached(cm.inner_mut(), form)?;
                    crate::elab_decl::computed_fields::override_cases_on(&mut cm)?;
                    crate::elab_decl::computed_fields::override_constructors(&mut cm)?;
                    crate::elab_decl::computed_fields::override_computed_fields(&mut cm)?;
                    Ok(())
                },
            )
        })
    })
}

/// `withLocalDeclsD compFieldVars k` of `mkComputedFieldOverrides`: one local per computed field
/// (named by its last component), typed by applying the field to `args`, each in the context of
/// the previous ones.
fn with_comp_field_vars(
    m: &mut MetaM<'_>,
    comp_fields: &LArray<Name>,
    i: usize,
    args: &[Expr],
    acc: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<()>,
) -> R<()> {
    let Some(field) = comp_fields.get(i).cloned() else {
        return k(m, acc);
    };
    let n = {
        use lean_types::prelude::*;
        crate::data::data::name::update_prefix(field.clone(), Name::anonymous())
    };
    let app =
        crate::meta::app_builder::exports::mk_app_m(m, field, LArray::from_vec(args.to_vec()))?;
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, app)?;
    let (ctx, x) = crate::elab_decl::term::local_decl_ctx(
        m,
        n,
        lean_types::lean::expr::BinderInfo::Default as u8,
        ty,
        0,
    )?;
    let mut acc = acc;
    acc.push(x);
    m.with_ctx(&ctx, move |m| {
        with_comp_field_vars(m, comp_fields, i + 1, args, acc, k)
    })
}

/// `setComputedFields computedFields`: the overrides of each inductive's computed fields (fields
/// must carry `@[computed_field]`), then the compilation of the overrides.
#[lean_obj::lean_export("Lean.Elab.ComputedFields.setComputedFields", boxed)]
pub fn set_computed_fields(
    m: &mut MetaM<'_>,
    computed_fields: LArray<lean_types::Prod<Name, LArray<Name>>>,
) -> R<()> {
    set_computed_fields_with(m, &computed_fields, &|_, _| Ok(()))
}

/// `setComputedFields`, and the code of the types' eliminators, which their declaration left out (spec 023 FR120): Lean's, where each
/// field stands where it did; where a computed field takes the place of another, made once `casesOn` goes by the implementation's form,
/// and before a computed field's own value can ask for one.
///
/// Where something goes wrong with the fields, no type of the block has any: what goes by the implementation's form is taken back, and
/// the eliminators get the code that they'd have without computed fields. (Lean leaves `casesOn` with that form then, and constructors
/// without it.)
pub fn set_computed_fields_and_code(
    m: &mut MetaM<'_>,
    computed_fields: &LArray<lean_types::Prod<Name, LArray<Name>>>,
) -> R<()> {
    use crate::core::rt::CoreOps as _;
    use crate::meta_match::constructions::ctor_elim::compile_eliminators;
    use lean_types::ProdApi;
    let with_fields = computed_fields.iter().filter(|p| !p.snd().is_empty());
    let types: Vec<Name> = with_fields.map(|p| p.fst().clone()).collect();
    let without = std::cell::RefCell::new(types.clone());
    let compile = |m: &mut MetaM<'_>, of: Vec<Name>| -> R<()> {
        without.borrow_mut().retain(|n| !of.contains(n));
        of.iter().try_for_each(|n| compile_eliminators(m, n))
    };
    let reached = |m: &mut MetaM<'_>, now: Reached<'_>| match now {
        Reached::Form(n) if !types.contains(n) || fields_have_moved(m, n)? => Ok(()),
        Reached::Form(n) => compile(m, vec![n.clone()]),
        Reached::Cases => {
            let rest = without.borrow().clone();
            compile(m, rest)
        }
    };
    let before = m.inner().env();
    let done = set_computed_fields_with(m, computed_fields, &reached);
    if done.is_err() {
        crate::elab_decl::term::meta_modify_env(m, move |_| before);
        // (What went wrong with the fields is what's said, but for an interrupt or a limit's error.)
        for n in &types {
            lean_obj::except::try_catch(m, |m| compile_eliminators(m, n), |_, _| Ok(()))?;
        }
    }
    done
}

/// Whether a field of one of `ind_name`'s constructors stands elsewhere in the implementation's constructor, which has the computed fields
/// before it.
fn fields_have_moved(m: &mut MetaM<'_>, ind_name: &Name) -> R<bool> {
    use crate::compiler::lcnf::impure::to_impure_type::get_ctor_layout;
    use lean_types::lean::declaration::InductiveValApi as _;
    let places = |m: &mut MetaM<'_>, ctor: &Name| -> R<Vec<Option<[Nat; 2]>>> {
        Ok(places_in(&get_ctor_layout(m.inner_mut(), ctor)?))
    };
    let ind = get_const_info_induct(m, ind_name.clone())?;
    for ctor in ind.ctors().iter() {
        let (was, is) = (places(m, ctor)?, places(m, &suffix(ctor, IMPL.get()))?);
        let own = is.len().saturating_sub(was.len());
        if was != is[own..] {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Where each field of a constructor is: how many objects further on (those that don't fit into the first are in others), and at which byte
/// behind that object's head. A field that nothing is kept of is nowhere.
///
/// (An object's and a word's place counts from there. A smaller number's counts from behind them all, so one that stands first among
/// the small ones moves with each object and each word that's before it.)
fn places_in(
    layout: &lean_types::lean::compiler::lcnf::to_impure_type::CtorLayout,
) -> Vec<Option<[Nat; 2]>> {
    use lean_types::lean::compiler::lcnf::to_impure_type::{
        CtorFieldInfoView as At, CtorLayoutApi as _,
    };
    let (first, word) = (Nat::from_u64(0), Nat::from_u64(8));
    let of = layout.ctor_info().view();
    let small_ones = of.size.add(of.usize).mul(&word);
    let place = |at: At<'_>| match at {
        At::Erased | At::Void => None,
        At::Object { i, .. } | At::Usize { i } => Some([first.clone(), i.mul(&word)]),
        At::Scalar { offset, .. } => Some([first.clone(), small_ones.add(offset)]),
        At::Spilled { depth, i, .. } => Some([depth.clone(), i.mul(&word)]),
        At::_Phantom(..) => unreachable!(),
    };
    layout
        .field_info()
        .iter()
        .map(|f| place(f.view()))
        .collect()
}

fn set_computed_fields_with(
    m: &mut MetaM<'_>,
    computed_fields: &LArray<lean_types::Prod<Name, LArray<Name>>>,
    reached: &dyn Fn(&mut MetaM<'_>, Reached<'_>) -> R<()>,
) -> R<()> {
    use crate::core::rt::CoreOps;
    use lean_types::ProdApi;
    use lean_types::lean::declaration::InductiveValApi;
    for p in computed_fields.iter() {
        let (ind_name, names) = (p.fst().clone(), p.snd().clone());
        for n in names.iter() {
            let env = m.inner().env();
            if !crate::env::attributes::has_tag(
                crate::lean_globals::lean::elab::computed_fields::COMPUTED_FIELD_ATTR.get(),
                env,
                n.clone(),
            ) {
                let msg = crate::m!("'", n.clone(), "' must be tagged with @[computed_field]");
                crate::core::rt::log::log_error(m, msg)?;
            }
        }
        mk_computed_field_overrides_with(m, ind_name, names, reached)?;
    }
    let cases: Vec<Name> = computed_fields
        .iter()
        .map(|p| {
            suffix(
                &crate::core::aux_recursor::mk_cases_on_name(p.fst().clone()),
                OVERRIDE_SUFFIX.get(),
            )
        })
        .collect();
    crate::env::core_m_ops::compile_decls(m.inner_mut(), LArray::from_vec(cases), true)?;
    reached(m, Reached::Cases)?;
    let mut to_compile = Vec::new();
    for p in computed_fields.iter() {
        let ind = get_const_info_induct(m, p.fst().clone())?;
        for ctor in ind.ctors().iter() {
            to_compile.push(suffix(ctor, OVERRIDE_SUFFIX.get()));
        }
        for field_name in p.snd().iter() {
            if !crate::compiler_ir::compiler::extern_attr::is_extern(
                m.inner().env(),
                field_name.clone(),
            ) {
                to_compile.push(suffix(field_name, OVERRIDE_SUFFIX.get()));
            }
        }
    }
    crate::env::core_m_ops::compile_decls(m.inner_mut(), LArray::from_vec(to_compile), true)?;
    Ok(())
}
