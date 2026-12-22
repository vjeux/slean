//! `Lean.Meta.Constructions.CasesOn` (`Lean/Meta/Constructions/CasesOn.lean`): `casesOn`, from
//! the kernel's `mkCasesOnImp` or, for structure-like propositions, from projections.

use super::*;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use lean_types::lean::declaration::{
    ConstantValApi, ConstructorValApi, InductiveValApi, RecursorValApi,
};
use lean_types::lean::expr::ExprView;

crate::meta_match_name! {
    MK_CASES_ON = "Meta.mkCasesOn",
}

/// `isLargeEliminating declName` (`Lean/MonadEnv.lean`) at `MetaM`.
pub fn is_large_eliminating(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
        return Ok(false);
    };
    let rec_info = crate::core::rt::monad_env::get_const_info(
        m,
        crate::data::vocab::declaration::mk_rec_name(decl_name.clone()),
    )?;
    let rec_lps = crate::data::vocab::declaration::to_constant_val(&rec_info)
        .level_params()
        .len();
    Ok(rec_lps > ind_val.to_constant_val().level_params().len())
}

/// `isCasesOnViaProjs declName`: whether `casesOn` is built by [`mk_cases_on_via_projs_q`].
pub fn is_cases_on_via_projs(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
        return Ok(false);
    };
    if !(ind_val.ctors().len() == 1 && small(ind_val.num_indices()) == 0 && !ind_val.is_rec()) {
        return Ok(false);
    }
    if !crate::meta::infer_type::exports::is_prop_former_type(
        m,
        ind_val.to_constant_val().r#type().clone(),
    )? {
        return Ok(false);
    }
    is_large_eliminating(m, decl_name)
}

/// `mkCasesOnViaProjs? declName`: `casesOn` applying the minor premise to the projections of the
/// major premise, or `none` unless [`is_cases_on_via_projs`].
pub fn mk_cases_on_via_projs_q(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<DefinitionVal>> {
    if !is_cases_on_via_projs(m, decl_name)? {
        return Ok(None);
    }
    let ind_val = get_const_info_induct(m, decl_name)?;
    let rec_info = get_const_info_rec(
        m,
        &crate::data::vocab::declaration::mk_rec_name(decl_name.clone()),
    )?;
    let ctor0 = ind_val
        .ctors()
        .iter()
        .next()
        .cloned()
        .unwrap_or_else(crate::meta_match::names::anonymous);
    let ctor_val = get_const_info_ctor(m, &ctor0)?;
    let np = small(ind_val.num_params());
    with_empty_lctx(m, |m| {
        let rec_type = rec_info.to_constant_val().r#type().clone();
        m.forall_telescope_reducing_aux(
            rec_type,
            Some(np + 2),
            false,
            false,
            |m, xs, major_type| {
                let params = xs[..np.min(xs.len())].to_vec();
                let motive = xs.get(np).cloned().unwrap_or_else(default_expr);
                let minor = xs.get(np + 1).cloned().unwrap_or_else(default_expr);
                let ExprView::ForallE {
                    binder_name: major_name,
                    binder_type: self_type,
                    binder_info: major_bi,
                    ..
                } = major_type.view()
                else {
                    return Ok(None);
                };
                let (major_name, self_type, major_bi) =
                    (major_name.clone(), self_type.clone(), major_bi.clone());
                m.with_local_decl(major_name, major_bi, self_type, |m, major| {
                    let fields: Vec<Expr> = (0..small(ctor_val.num_fields()))
                        .map(|i| Expr::proj(decl_name.clone(), nat(i), major.clone()))
                        .collect();
                    let mut ys = params.clone();
                    ys.extend([motive.clone(), major.clone(), minor.clone()]);
                    let ty = mk_forall_fvars(m, &ys, Expr::app(motive.clone(), major.clone()))?;
                    let value = mk_lambda_fvars(m, &ys, mk_app_n(minor.clone(), &fields))?;
                    Ok(Some(mk_definition_val_inferring_unsafe(
                        m,
                        crate::core::aux_recursor::mk_cases_on_name(decl_name.clone()),
                        rec_info.to_constant_val().level_params().clone(),
                        ty,
                        value,
                        ReducibilityHints::abbrev(),
                    )))
                })
            },
        )
    })
}

/// `mkCasesOn declName`: declares `declName.casesOn`.
pub fn mk_cases_on(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    let msg_name = decl_name.clone();
    with_trace_node(
        m,
        MK_CASES_ON.get(),
        default_trace_result,
        move |_, _| Ok(m!(msg_name)),
        |m| {
            let name = crate::core::aux_recursor::mk_cases_on_name(decl_name.clone());
            // spec 036 FR5: `mkCasesOnViaProjs?` was added in v4.35; <= v4.34 uses `mkCasesOnImp`.
            let via_projs = mk_cases_on_via_projs_q(m, decl_name)?;
            let decl = match via_projs {
                Some(d) => Declaration::defn_decl(d),
                None => {
                    // `toKernelEnv`; the inductive type was read by the attempt above.
                    let kenv = m.env().checked().get().clone();
                    let r =
                        lean_types::externs::lean::meta::constructions::cases_on::mk_cases_on_imp(
                            kenv, decl_name,
                        );
                    of_except_kernel_exception(m, r)?
                }
            };
            add_decl(m, decl)?;
            set_reducible_attribute(m, &name);
            mark_aux_recursor(m, &name);
            enable_realizations_for_const(m, &name)
        },
        true,
        "",
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.isCasesOnViaProjs", boxed)]
    pub fn is_cases_on_via_projs(m: &mut MetaM<'_>, decl_name: Name) -> R<bool> {
        super::is_cases_on_via_projs(m, &decl_name)
    }

    #[lean_obj::lean_export("Lean.mkCasesOnViaProjs?", boxed)]
    pub fn mk_cases_on_via_projs_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> R<lean_types::Option<DefinitionVal>> {
        Ok(lean_types::Option::from_option(
            super::mk_cases_on_via_projs_q(m, &decl_name)?,
        ))
    }

    #[lean_obj::lean_export("Lean.mkCasesOn", boxed)]
    pub fn mk_cases_on(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_cases_on(m, &decl_name)
    }
}
