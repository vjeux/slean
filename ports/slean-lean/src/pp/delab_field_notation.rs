//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/FieldNotation.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0) on lean-obj's safe API: recognizing structure
//! projections (`projInfo`, `parentProj?`, `isParentProj`, `testAppOf`). The generalized field
//! notation tests, which need the private-name checks and telescopes, stay compiled.

#![forbid(unsafe_code)]

use lean_obj::Nat;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::core_m::StateApi as CoreStateApi;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::structure::{
    StructureFieldInfoApi, StructureInfoApi, StructureParentInfoApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;
type R<T> = Result<T, Exception>;

/// What `projInfo` returns: the field, the structure's parameter count, whether it is a true
/// projection, whether it projects to a parent, whether the structure is a class.
pub struct ProjInfo {
    pub field: Name,
    pub num_params: Nat,
    pub is_true_proj: bool,
    pub is_parent_proj: bool,
    pub is_from_class: bool,
}

fn env(m: &MetaM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.inner().with_state(|s| s.env().clone())
}

/// `projInfo c` (private).
pub fn proj_info(m: &mut MetaM<'_>, c: &Name) -> R<Option<ProjInfo>> {
    let env = env(m);
    let (s, field) = match c.view() {
        NameView::Str { pre, str } => (pre.clone(), str.clone()),
        _ => return Ok(None),
    };
    let field = Name::str(Name::anonymous(), field);
    let Some(info) = crate::env::structure::get_structure_info_q(env.clone(), s.clone())
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let is_from_class = crate::env::class::is_class(env.clone(), &s);
    // `getConstInfoInduct s`: a structure is an inductive type
    let num_params = match crate::env::environment::find_q(env.clone(), s.clone(), false)
        .get()
        .map(|ci| ci.view())
    {
        Some(ConstantInfoView::InductInfo { val }) => {
            use lean_types::lean::declaration::InductiveValApi;
            val.num_params().clone()
        }
        // `structure` registers only inductive types, so structure info implies an inductive
        _ => return Ok(None),
    };
    if let Some(fi) = crate::env::structure::get_field_info_q(env, s, field.clone()).get() {
        return Ok(Some(ProjInfo {
            field,
            num_params,
            is_true_proj: true,
            is_parent_proj: fi.subobject_q().get().is_some(),
            is_from_class,
        }));
    }
    if info.parent_info().iter().any(|p| p.proj_fn() == c) {
        return Ok(Some(ProjInfo {
            field,
            num_params,
            is_true_proj: false,
            is_parent_proj: true,
            is_from_class,
        }));
    }
    Ok(None)
}

/// `testAppOf e c`: `e` is an application of `c`, possibly after `whnfD`.
pub fn test_app_of(m: &mut MetaM<'_>, e: Expr, c: &Name) -> R<bool> {
    if crate::data::vocab::expr::is_app_of(&e, c) {
        return Ok(true);
    }
    let e2 = crate::meta::meta_basic::exports::whnf_d(m, e)?;
    Ok(crate::data::vocab::expr::is_app_of(&e2, c))
}

/// `parentProj? explicit e`: the field of a parent projection applied to its structure.
pub fn parent_proj_q(m: &mut MetaM<'_>, explicit: bool, e: &Expr) -> R<Option<Name>> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(None);
    }
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let Some(info) = proj_info(m, decl_name)? else {
        return Ok(None);
    };
    let n_args = crate::data::vocab::expr::get_app_num_args(e);
    if info.is_true_proj
        && info.is_parent_proj
        && (!explicit || info.num_params == Nat::small(0))
        && n_args == info.num_params.add(&Nat::small(1))
    {
        Ok(Some(info.field))
    } else {
        Ok(None)
    }
}

/// Port entries of `Lean.PrettyPrinter.Delaborator.FieldNotation`, with abi-gen's signatures.
pub mod entries {
    use super::*;
    use lean_types::containers::Prod;
    use lean_types::{Boxed, BoxedApi};

    type Info = Prod<Name, Prod<Nat, Prod<Boxed<bool>, Prod<Boxed<bool>, Boxed<bool>>>>>;

    /// `projInfo` (private).
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.FieldNotation.0.Lean.PrettyPrinter.Delaborator.projInfo",
        boxed
    )]
    pub fn proj_info(m: &mut MetaM<'_>, c: Name) -> R<lean_types::Option<Info>> {
        Ok(match super::proj_info(m, &c)? {
            Some(i) => lean_types::Option::some(Prod::new(
                i.field,
                Prod::new(
                    i.num_params,
                    Prod::new(
                        Boxed::new(i.is_true_proj),
                        Prod::new(Boxed::new(i.is_parent_proj), Boxed::new(i.is_from_class)),
                    ),
                ),
            )),
            None => lean_types::Option::none(),
        })
    }
    /// `testAppOf`.
    #[lean_obj::lean_export(
        "_private.Lean.PrettyPrinter.Delaborator.FieldNotation.0.Lean.PrettyPrinter.Delaborator.testAppOf",
        boxed
    )]
    pub fn test_app_of(m: &mut MetaM<'_>, e: Expr, c: &Name) -> R<bool> {
        super::test_app_of(m, e, c)
    }
    /// `parentProj?`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.parentProj?", boxed)]
    pub fn parent_proj_q(
        m: &mut MetaM<'_>,
        explicit: bool,
        e: &Expr,
    ) -> R<lean_types::Option<Name>> {
        Ok(match super::parent_proj_q(m, explicit, e)? {
            Some(n) => lean_types::Option::some(n),
            None => lean_types::Option::none(),
        })
    }
    /// `isParentProj`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.isParentProj", boxed)]
    pub fn is_parent_proj(m: &mut MetaM<'_>, explicit: bool, e: &Expr) -> R<bool> {
        Ok(super::parent_proj_q(m, explicit, e)?.is_some())
    }
}

// ---------------------------------------------------------------------------------------------
// Generalized field notation (FieldNotation.lean: isAppOfBaseName, typeMatchesBaseName,
// generalizedFieldInfo, fieldNotationCandidate?)

/// `isInaccessiblePrivateName n` at `MetaM` (src/Lean/ResolveName.lean; it logs through
/// `checkPrivateInPublic`).
fn is_inaccessible_private_name(m: &mut MetaM<'_>, n: Name) -> Result<bool, Exception> {
    crate::core::rt::monad_env::is_inaccessible_private_name(m, &n)
}

/// `getConstInfo c` at `MetaM`: slean_core's.
fn get_const_info(
    m: &mut MetaM<'_>,
    c: Name,
) -> Result<lean_types::lean::declaration::ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, c)
}

/// `isAppOfBaseName e baseName` (private): the head constant, without its private prefix, is
/// `baseName` and accessible.
fn is_app_of_base_name(m: &mut MetaM<'_>, e: &Expr, base_name: &Name) -> R<bool> {
    let head = crate::data::vocab::expr::get_app_fn(
        &crate::data::vocab::expr2::cleanup_annotations(e.clone()),
    );
    match crate::data::vocab::expr::const_name_q(&head).get() {
        Some(c) => {
            if crate::core::private_name::private_to_user_name(c.clone()) != *base_name {
                return Ok(false);
            }
            Ok(!is_inaccessible_private_name(m, c.clone())?)
        }
        None => Ok(false),
    }
}

/// `typeMatchesBaseName type baseName` (private): the type, unfolded at reducible-and-instances
/// transparency, is an application of `baseName`.
fn type_matches_base_name(m: &mut MetaM<'_>, ty: Expr, base_name: &Name) -> R<bool> {
    use crate::meta::basic::MetaOps;
    m.with_transparency(crate::meta::basic::TransparencyMode::Instances, |m| {
        if is_app_of_base_name(m, &ty, base_name)? {
            return Ok(true);
        }
        let ty = crate::meta::whnf::exports::whnf_core(m, ty)?;
        if is_app_of_base_name(m, &ty, base_name)? {
            return Ok(true);
        }
        match crate::meta::whnf::exports::unfold_definition_q(m, ty, false)?.get() {
            Some(t) => type_matches_base_name(m, t.clone(), base_name),
            None => Ok(false),
        }
    })
}

/// `generalizedFieldInfo c args` (private): the field and the object's argument index, `None`
/// where the Lean function fails.
fn generalized_field_info(m: &mut MetaM<'_>, c: &Name, args: &[Expr]) -> R<Option<(Name, usize)>> {
    use crate::meta::basic::MetaOps;
    let NameView::Str { pre, str: field } = c.view() else {
        return Ok(None);
    };
    let base_name = crate::core::private_name::private_to_user_name(pre.clone());
    if base_name == Name::anonymous() {
        return Ok(None);
    }
    let field = Name::str(Name::anonymous(), field.clone());
    // `Function` is used for pi types
    if base_name == Name::str(Name::anonymous(), lean_obj::LString::new("Function")) {
        return Ok(None);
    }
    let info = get_const_info(m, c.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    m.forall_telescope_reducing_aux(ty, Some(args.len()), false, false, |m, params, _| {
        for (i, p) in params.iter().enumerate() {
            let fvar_id = crate::data::vocab::expr::fvar_id_bang(p);
            if crate::meta::meta_basic::exports::fvar_id_get_user_name(m, fvar_id.clone())?
                == Name::str(Name::anonymous(), lean_obj::LString::new("motive"))
            {
                return Ok(None);
            }
            let fty = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
            let explicit =
                crate::meta::meta_basic::exports::fvar_id_get_binder_info(m, fvar_id.clone())? == 0;
            if type_matches_base_name(m, fty, &base_name)? {
                if !explicit {
                    return Ok(None);
                }
                let arg_ty = crate::meta::infer_type::exports::infer_type_imp(m, args[i].clone())?;
                let arg_ty = m.instantiate_mvars(arg_ty);
                if !is_app_of_base_name(m, &arg_ty, &base_name)? {
                    return Ok(None);
                }
                return Ok(Some((field.clone(), i)));
            } else if explicit {
                // only the first explicit argument can be the object
                return Ok(None);
            }
        }
        Ok(None)
    })
}

/// `fieldNotationCandidate? f args useGeneralizedFieldNotation`: the field name and the object's
/// argument index when `f` can print with field notation.
pub fn field_notation_candidate_q(
    m: &mut MetaM<'_>,
    f: &Expr,
    args: &[Expr],
    use_generalized: bool,
) -> R<Option<(Name, usize)>> {
    let env = env(m);
    let head = crate::data::vocab::expr::consume_mdata(f);
    let ExprView::Const { decl_name: c, .. } = head.view() else {
        return Ok(None);
    };
    let c = c.clone();
    if is_inaccessible_private_name(m, c.clone())? {
        return Ok(None);
    }
    let prefix = crate::data::data::name::get_prefix(&c);
    if prefix == Name::anonymous() {
        return Ok(None);
    }
    if crate::env::pp_attributes::has_pp_no_dot_attribute(env, c.clone()) {
        return Ok(None);
    }
    if let Some(p) = proj_info(m, &c)? {
        if p.is_from_class && !p.is_parent_proj {
            return Ok(None);
        }
        let np = p.num_params.to_small().unwrap_or(usize::MAX);
        if np >= args.len() {
            return Ok(None);
        }
        let t = crate::meta::infer_type::exports::infer_type_imp(m, args[np].clone())?;
        if !test_app_of(m, t, &prefix)? {
            return Ok(None);
        }
        return Ok(Some((p.field, np)));
    }
    if use_generalized {
        let r = lean_obj::except::try_catch(
            m,
            |m| {
                if crate::meta::infer_type::exports::is_proof(m, f.clone())? {
                    return Ok(None);
                }
                generalized_field_info(m, &c, args)
            },
            |_, _| Ok(None),
        )?;
        if r.is_some() {
            return Ok(r);
        }
    }
    Ok(None)
}

/// Port entries of the generalized field notation.
pub mod entries2 {
    use super::*;

    /// `fieldNotationCandidate?`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.fieldNotationCandidate?", boxed)]
    pub fn field_notation_candidate_q(
        m: &mut MetaM<'_>,
        f: Expr,
        args: lean_obj::LArray<Expr>,
        use_generalized: bool,
    ) -> R<lean_types::Option<lean_types::Prod<Name, Nat>>> {
        let v: Vec<Expr> = args.iter().cloned().collect();
        Ok(
            match super::field_notation_candidate_q(m, &f, &v, use_generalized)? {
                Some((n, i)) => lean_types::Option::some({
                    use lean_types::ProdApi;
                    lean_types::Prod::new(n, Nat::small(i))
                }),
                None => lean_types::Option::none(),
            },
        )
    }
}
