//! Port of Lean v4.36.0's `src/Lean/Elab/ComputedFields.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): computed fields of inductive types, simulated with `implemented_by`.
//! Stay compiled for now: the `computed_field` attribute's registration and the overrides
//! (`mkImplType`, `overrideCasesOn`, `overrideConstructors`, `overrideComputedFields`,
//! `mkComputedFieldOverrides`, `setComputedFields`, `getComputedFieldValue`).

use crate::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::ConstructorValApi;
use lean_types::lean::elab::computed_fields::ContextApi;
use lean_types::lean::expr::Expr;
use lean_types::monad::{ComputedFieldsM, CoreM, MetaM};
use lean_types::{ListApi, OptionApi};

static_names! {
    UNSAFE_CAST = "unsafeCast";
}

/// `mkUnsafeCastTo expectedType e`: `unsafeCast (β := expectedType) e`.
pub fn mk_unsafe_cast_to(m: &mut MetaM<'_>, expected_type: Expr, e: Expr) -> R<Expr> {
    lean_calls::lean::meta::app_builder::mk_app_opt_m(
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
pub fn is_scalar_field(m: &mut CoreM<'_>, ctor: Name) -> R<bool> {
    let v =
        lean_calls::lean::elab::computed_fields::get_const_info_ctor_at_is_scalar_field(m, ctor)?;
    Ok(nat_usize(v.num_fields()) == 0)
}

/// `validateComputedFields`: no computed field's type depends on the value or the indices.
pub fn validate_computed_fields(m: &mut ComputedFieldsM<'_>) -> R<()> {
    let ctx = m.ctx().clone();
    let val_id = lean_calls::lean::expr::fvar_id_bang(ctx.val());
    for cf in ctx.comp_field_vars().iter() {
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), cf.clone())?;
        if lean_calls::lean::expr::contains_f_var(&ty, &val_id) {
            let msg = slean_core::m!(
                "computed field ",
                cf.clone(),
                "'s type must not depend on value",
                lean_calls::lean::message::indent_expr(ty)
            );
            return throw_error(m, msg);
        }
        if ctx.indices().iter().any(|i| {
            lean_calls::lean::expr::contains_f_var(&ty, &lean_calls::lean::expr::fvar_id_bang(i))
        }) {
            let msg = slean_core::m!(
                "computed field ",
                cf.clone(),
                "'s type must not depend on indices",
                lean_calls::lean::message::indent_expr(ty)
            );
            return throw_error(m, msg);
        }
    }
    Ok(())
}

/// `getComputedFieldValue computedField ctorTerm`: the computed field's value on a constructor
/// application, unfolded (through its well-founded equation when it has one) and reduced until
/// the constructor term no longer occurs.
pub fn get_computed_field_value(
    m: &mut MetaM<'_>,
    computed_field: Name,
    ctor_term: Expr,
) -> R<Expr> {
    use lean_types::lean::declaration::InductiveValApi;
    use lean_types::lean::elab::pre_definition::wf::eqns::EqnInfoApi;
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use slean_core::rt::CoreOps;
    let ctor_name =
        lean_calls::lean::expr::const_name_bang(&lean_calls::lean::expr::get_app_fn(&ctor_term));
    let ctor =
        lean_calls::lean::elab::computed_fields::get_const_info_ctor_at_get_computed_field_value(
            m,
            ctor_name.clone(),
        )?;
    let ind =
        lean_calls::lean::elab::computed_fields::get_const_info_induct_at_get_computed_field_value(
            m,
            ctor.induct().clone(),
        )?;
    let n = nat_usize(ind.num_params()) + nat_usize(ind.num_indices());
    let mut xs: Vec<lean_types::Option<Expr>> =
        (0..n).map(|_| lean_types::Option::none()).collect();
    xs.push(lean_types::Option::some(ctor_term.clone()));
    let val = lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        computed_field.clone(),
        LArray::from_vec(xs),
    )?;
    let env = m.inner().env();
    let ext = lean_calls::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let wf = lean_calls::lean::env_extension::find_q(
        lean_calls::lean::elab::pre_definition::wf::eqns::INST_INHABITED_EQN_INFO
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
            let f = lean_calls::lean::expr::get_app_fn(&val);
            let value = lean_calls::lean::util::instantiate_level_params::instantiate_level_params(
                wf_eqn.value(),
                wf_eqn.level_params().clone(),
                lean_calls::lean::expr::const_levels_bang(&f),
            );
            lean_calls::lean::expr::mk_app_n(value, &lean_calls::lean::expr::get_app_args(val))
        }
        None => lean_calls::lean::meta::whnf::unfold_definition(m, val)?,
    };
    let ct = ctor_term.clone();
    let pred = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, move |_, args| {
        let e = Expr::from_obj(args.into_iter().next().expect("an expression"));
        Ok(Obj::boxed(
            lean_calls::lean::util::find_expr::occurs(ct.clone(), &e) as usize,
        ))
    });
    let val = lean_calls::lean::elab::computed_fields::whnf_head_pred_at_get_computed_field_value(
        m,
        pred.into_obj(),
        val,
    )?;
    if !lean_calls::lean::util::find_expr::occurs(ctor_term.clone(), &val) {
        return Ok(val);
    }
    let msg = slean_core::m!(
        "computed field ",
        computed_field,
        " does not reduce for constructor ",
        ctor_name
    );
    throw_error(m, msg)
}

static_names! {
    IMPL = "_impl";

}

fn suffix(n: &Name, s: &Name) -> Name {
    lean_calls::init::prelude::name_append(n.clone(), s.clone())
}

/// `mkImplType`: the implementation inductive `name._impl`, whose constructors store the computed
/// fields (except for constructors without fields).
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
        let ty = lean_calls::lean::meta::basic::infer_type(
            mm,
            lean_calls::lean::expr::mk_app_n(
                lean_calls::lean::expr::mk_const(ctor.clone(), lparams.clone()),
                &params,
            ),
        )?;
        let (tctx, fields, ret_ty) = crate::term::forall_telescope_ctx(mm, ty, false)?;
        let (name2, lp2, ps2, cfv, ctor2) = (
            name.clone(),
            lparams.clone(),
            params.clone(),
            comp_field_vars.clone(),
            ctor.clone(),
        );
        let ty = mm.with_ctx(&tctx, move |mm| -> R<Expr> {
            let ret_ty = lean_calls::lean::expr::mk_app_n(
                lean_calls::lean::expr::mk_const(name2, lp2),
                &lean_calls::lean::expr::get_app_args(ret_ty),
            );
            let scalar = is_scalar_field(mm.inner_mut(), ctor2)?;
            let mut xs: Vec<Expr> = ps2.iter().cloned().collect();
            if !scalar {
                xs.extend(cfv.iter().cloned());
            }
            xs.extend(fields.iter().cloned());
            lean_calls::lean::meta::basic::mk_forall_f_vars(
                mm,
                &LArray::from_vec(xs),
                ret_ty,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit as u8,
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
    lean_calls::lean::add_decl::lean_add_decl(m.inner_mut().inner_mut(), decl, false)?;
    Ok(name)
}

static_names! {
    OVERRIDE_SUFFIX = "_override";
}

/// `setImplementedBy declName impName` in `MetaM`.
fn set_implemented_by(m: &mut MetaM<'_>, decl_name: Name, imp_name: Name) -> R<()> {
    use lean_types::init::prelude::ExceptView;
    use slean_core::rt::CoreOps;
    let env = m.inner().env();
    let r = lean_calls::lean::attributes::set_param(
        lean_calls::lean::compiler::implemented_by_attr::IMPLEMENTED_BY_ATTR
            .get()
            .clone(),
        env,
        decl_name,
        imp_name,
    );
    match r.view() {
        ExceptView::Ok { a0 } => {
            let env = a0.clone();
            crate::term::meta_modify_env(m, move |_| env);
            Ok(())
        }
        ExceptView::Error { a0 } => {
            use lean_types::init::data::format::basic::{Format, FormatApi};
            let msg = lean_calls::lean::message::of_format(Format::text(a0.clone()));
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
    use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
    use slean_core::rt::CoreOps;
    let env = m.inner().env();
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || old == is_exporting {
        return x(m);
    }
    crate::term::meta_modify_env(m, |env| {
        lean_calls::lean::environment::set_exporting(env, is_exporting)
    });
    let r = x(m);
    crate::term::meta_modify_env(m, |env| {
        lean_calls::lean::environment::set_exporting(env, old)
    });
    r
}

/// `overrideConstructors`: each constructor implemented by `ctor._override`, which builds the
/// `_impl` constructor with the computed field values.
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
        let ty = lean_calls::lean::meta::basic::infer_type(
            mm,
            lean_calls::lean::expr::mk_app_n(
                lean_calls::lean::expr::mk_const(ctor.clone(), lparams.clone()),
                &params,
            ),
        )?;
        let (tctx, fields, ret_ty) = crate::term::forall_telescope_ctx(mm, ty, false)?;
        let (ctor2, lp, lps, ps, cfs) = (
            ctor.clone(),
            lparams.clone(),
            level_params.clone(),
            params.clone(),
            comp_fields.clone(),
        );
        mm.with_ctx(&tctx, move |mm| -> R<()> {
            let all_args: Vec<Expr> = ps.iter().cloned().chain(fields.iter().cloned()).collect();
            let ctor_term = lean_calls::lean::expr::mk_app_n(
                lean_calls::lean::expr::mk_const(ctor2.clone(), lp.clone()),
                &LArray::from_vec(all_args.clone()),
            );
            let (c3, ct) = (ctor2.clone(), ctor_term);
            let vals: Vec<Expr> = with_exporting_meta(mm, false, |mm| {
                if is_scalar_field(mm.inner_mut(), c3)? {
                    return Ok(Vec::new());
                }
                let mut out = Vec::new();
                for cf in cfs.iter() {
                    out.push(get_computed_field_value(mm, cf.clone(), ct.clone())?);
                }
                Ok(out)
            })?;
            let name = suffix(&ctor2, OVERRIDE_SUFFIX.get());
            let ty = lean_calls::lean::meta::basic::infer_type(
                mm,
                lean_calls::lean::expr::mk_const(ctor2.clone(), lp.clone()),
            )?;
            let impl_args: Vec<Expr> = ps
                .iter()
                .cloned()
                .chain(vals)
                .chain(fields.iter().cloned())
                .collect();
            let impl_app = lean_calls::lean::expr::mk_app_n(
                lean_calls::lean::expr::mk_const(suffix(&ctor2, IMPL.get()), lp.clone()),
                &LArray::from_vec(impl_args),
            );
            let cast = mk_unsafe_cast_to(mm, ret_ty, impl_app)?;
            let value = lean_calls::lean::meta::basic::mk_lambda_f_vars(
                mm,
                &LArray::from_vec(all_args),
                cast,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Implicit as u8,
            )?;
            let all = lean_types::ListApi::from_vec(vec![name.clone()]);
            let dval = DefinitionVal::mk(
                ConstantVal::mk(name.clone(), lps.clone(), ty),
                value,
                lean_types::lean::declaration::ReducibilityHints::opaque(),
                lean_types::lean::declaration::DefinitionSafety::Unsafe,
                all,
            );
            lean_calls::lean::add_decl::lean_add_decl(
                mm.inner_mut(),
                Declaration::defn_decl(dval),
                false,
            )?;
            set_implemented_by(mm, ctor2.clone(), name.clone())?;
            if is_scalar_field(mm.inner_mut(), ctor2.clone())? {
                lean_calls::lean::meta::basic::set_inline_attribute(mm, name, 0)?;
            }
            Ok(())
        })?;
    }
    Ok(())
}
