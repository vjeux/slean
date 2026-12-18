//! `Lean.Meta.Constructions.RecOn` (`Lean/Meta/Constructions/RecOn.lean`): `recOn`, the recursor
//! with the motive and major premise first.

use super::*;
use lean_types::lean::declaration::{ConstantValApi, RecursorValApi};

/// `mkRecOn n`: declares `n.recOn`.
pub fn mk_rec_on(m: &mut MetaM<'_>, n: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let rec_name = crate::data::vocab::declaration::mk_rec_name(n.clone());
    let c = crate::core::rt::monad_env::get_const_info(m, (&rec_name).clone())?;
    let ConstantInfoOwned::Rec(rec_info) = c.view_owned() else {
        return throw_error(m, m!(rec_name, " not a recinfo"));
    };
    let decl = {
        {
            let cval = rec_info.to_constant_val().clone();
            m.forall_telescope(cval.r#type().clone(), false, |m, xs, t| {
                let us = list(
                    vec_of(cval.level_params())
                        .into_iter()
                        .map(lean_types::lean::level::Level::param)
                        .collect(),
                );
                let e = mk_app_n(Expr::r#const(cval.name().clone(), us), xs);
                let num_minors = small(rec_info.num_minors());
                let num_indices = small(rec_info.num_indices());
                let ac_size = xs.len().saturating_sub(num_minors + num_indices + 1);
                let slice = |a: usize, b: usize| xs[a.min(xs.len())..b.min(xs.len())].to_vec();
                let mut vs = slice(0, ac_size);
                vs.extend(slice(
                    ac_size + num_minors,
                    ac_size + num_minors + 1 + num_indices,
                ));
                vs.extend(slice(ac_size, ac_size + num_minors));
                let ty = mk_forall_fvars(m, &vs, t)?;
                let value = mk_lambda_fvars(m, &vs, e)?;
                Ok(mk_definition_val_inferring_unsafe(
                    m,
                    crate::core::aux_recursor::mk_rec_on_name(n.clone()),
                    cval.level_params().clone(),
                    ty,
                    value,
                    ReducibilityHints::abbrev(),
                ))
            })?
        }
    };
    let name = decl.to_constant_val().name().clone();
    add_decl(m, Declaration::defn_decl(decl))?;
    set_reducible_attribute(m, &name);
    mark_aux_recursor(m, &name);
    add_protected(m, &name);
    Ok(())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.mkRecOn", boxed)]
    pub fn mk_rec_on(m: &mut MetaM<'_>, n: Name) -> R<()> {
        super::mk_rec_on(m, &n)
    }
}
