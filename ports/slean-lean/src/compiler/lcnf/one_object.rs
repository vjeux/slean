//! spec 023 FR120: for which types two values that are one object are equal, which `withPtrEq` goes by. (No port: Lean's own check,
//! `checkWithPtrEqType`, accepts types whose values can be functions, and Lean 4.33 to 4.35 have none.)

use crate::core::rt::core_m::CoreOps as _;
use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta_match::util::*;
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveValApi,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;

/// Whether two values of the type `ty` that are one object must be equal. They need not be where a value can hold a proposition or a
/// type, of which nothing is left when the program runs; a function, which can have been given one (`fun g => g True` and
/// `fun g => g False` are one object: lean4#16939); or anything whose type says nothing of what it is.
pub fn is_one_value(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    let names = m.inner().names();
    let r = m.with_transparency(TransparencyMode::All, |m| {
        go(m, &mut FxHashSet::default(), ty)
    });
    m.inner_mut().give_names_back(names);
    r
}

/// [`is_one_value`], where the inductive types in `seen`, each applied to its parameters, are being looked at already.
fn go(m: &mut MetaM<'_>, seen: &mut FxHashSet<ExprKey>, ty: &Expr) -> R<bool> {
    m.with_inc_rec_depth(|m| {
        if crate::meta::infer_type::is_prop(m, ty)? {
            return Ok(true);
        }
        let ty = whnf(m, ty)?;
        let ExprView::Const { decl_name, us } = get_app_fn(&ty).view() else {
            return Ok(false);
        };
        let args = get_app_args(&ty);
        let found = env_find(m, decl_name);
        let val = match found.as_ref().map(|ci| ci.view()) {
            Some(ConstantInfoView::InductInfo { val }) => val.clone(),
            Some(ConstantInfoView::QuotInfo { .. }) => {
                let of = (decl_name == QUOT.get() && args.len() == 2).then(|| &args[0]);
                return of.map_or(Ok(false), |of| go(m, seen, of));
            }
            _ => return Ok(false),
        };
        let params = val.num_params().to_small().filter(|n| *n <= args.len());
        let Some(params) = params.map(|n| &args[..n]) else {
            return Ok(false);
        };
        let params = lean_obj::LArray::from_vec(params.to_vec());
        let applied = Expr::r#const(decl_name.clone(), us.clone());
        if !seen.insert(ExprKey(mk_app_n(applied, params.as_slice()))) {
            return Ok(true);
        }
        for ctor in val.ctors().iter() {
            let found = env_find(m, ctor);
            let Some(ConstantInfoView::CtorInfo { val: ctor }) = found.as_ref().map(|ci| ci.view())
            else {
                return Ok(false);
            };
            let cv = ctor.to_constant_val();
            let of = crate::meta::level_params::exports::instantiate_level_params(
                cv.r#type(),
                cv.level_params().clone(),
                us.clone(),
            );
            let of = crate::meta::basic_misc::exports::instantiate_forall(m, of, &params)?;
            let fields = ctor.num_fields().to_small();
            let each =
                m.forall_telescope_reducing_aux(of, fields, false, false, |m, fields, _| {
                    for field in fields {
                        let ty = infer_type(m, field)?;
                        if !go(m, seen, &ty)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                })?;
            if !each {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

names! {
    QUOT = "Quot";
}
