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
    let Some(info) = lean_calls::lean::structure::get_structure_info_q(env.clone(), s.clone())
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let is_from_class = lean_calls::lean::class::is_class(env.clone(), &s);
    // `getConstInfoInduct s`: a structure is an inductive type
    let num_params =
        match lean_calls::lean::environment::environment_find_q_(env.clone(), s.clone(), false)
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
    if let Some(fi) = lean_calls::lean::structure::get_field_info_q(env, s, field.clone()).get() {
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
    if lean_calls::lean::expr::is_app_of(&e, c) {
        return Ok(true);
    }
    let e2 = lean_calls::lean::meta::basic::whnf_d(m, e)?;
    Ok(lean_calls::lean::expr::is_app_of(&e2, c))
}

/// `parentProj? explicit e`: the field of a parent projection applied to its structure.
pub fn parent_proj_q(m: &mut MetaM<'_>, explicit: bool, e: &Expr) -> R<Option<Name>> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(None);
    }
    let f = lean_calls::lean::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let Some(info) = proj_info(m, decl_name)? else {
        return Ok(None);
    };
    let n_args = lean_calls::lean::expr::get_app_num_args(e);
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
    pub fn test_app_of(m: &mut MetaM<'_>, e: Expr, c: &Name) -> R<bool> {
        super::test_app_of(m, e, c)
    }
    /// `parentProj?`.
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
    pub fn is_parent_proj(m: &mut MetaM<'_>, explicit: bool, e: &Expr) -> R<bool> {
        Ok(super::parent_proj_q(m, explicit, e)?.is_some())
    }
}
