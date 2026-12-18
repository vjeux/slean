//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/Homo.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `mkHomoPredInstances`, `validateHomoTheorem`, `checkEqInjection?`,
//! the extension getters, `addHomoPredAttr` and `addHomoAttr`. v4.34.1 registers the `[grind hom]`
//! and `[grind hom_pred]` rules but has no solver applying them (`Homomorphism.lean` is v4.35's).
//!
//! Safe code over the `MetaM` / `CoreM` handles, lean-types views and lean-containers; entries
//! from export!.

use crate::grind::handles::Res;
use crate::m;
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
    NOT = "Not",
}

crate::name! {
    CLS_HOM = "grind.hom",
    CLS_HOM_PRED = "grind.hom.pred",
}

/// `mkHomoPredInstances e` (`Homo.lean`): the `[grind hom_pred]` theorems of `e`'s head, each
/// applied to `e`'s trailing arguments (those that fail to elaborate skipped), with their types.
pub fn mk_homo_pred_instances(
    m: &mut lean_types::monad::MetaM<'_>,
    e: &Expr,
) -> Res<Vec<(Expr, Expr)>> {
    use lean_types::lean::meta::tactic::grind::homo::{HomoPredTheorem, HomoPredTheoremApi};
    let mut f = e;
    let mut args = Vec::new();
    while let lean_types::lean::expr::ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    let lean_types::lean::expr::ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(Vec::new());
    };
    let preds = get_homo_pred_theorems(m.inner_mut())?;
    let cmp = |a: &Obj, b: &Obj| {
        slean_rt::containers::name::quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
    };
    let Some((_, thms)) =
        slean_rt::containers::tree_map::raw::get_entry(&cmp, &preds, decl_name.obj())
    else {
        return Ok(Vec::new());
    };
    let thms: Vec<HomoPredTheorem> = lean_types::List::<HomoPredTheorem>::cast_ref(thms)
        .iter()
        .cloned()
        .collect();
    let mut result = Vec::new();
    for thm in thms {
        let Some(arity) = thm.arity().to_small() else {
            continue;
        };
        if args.len() < arity {
            continue;
        }
        let xs = lean_obj::LArray::from_vec(args[args.len() - arity..].to_vec());
        let r = crate::meta::app_builder::exports::mk_app_m(m, thm.decl_name().clone(), xs)
            .and_then(|proof| {
                let ty = crate::grind::meta_calls::infer_type(m, proof.clone())?;
                Ok((proof, ty))
            });
        match r {
            Ok(p) => result.push(p),
            // `try … catch _ => pure ()`: interrupts and runtime exceptions propagate.
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
            }
        }
    }
    Ok(result)
}

/// `mkHomoPredInstances`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkHomoPredInstances", boxed)]
pub fn entry_mk_homo_pred_instances(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
) -> Res<lean_obj::LArray<lean_types::Prod<Expr, Expr>>> {
    Ok(mk_homo_pred_instances(m, &e)?
        .into_iter()
        .map(|(a, b)| lean_types::Prod::new(a, b))
        .collect())
}

crate::name! {
    VH_EQ = "Eq",
    VH_IFF = "Iff",
    VH_NOT = "Not",
}

/// `validateHomoTheorem declName` (`Homo.lean`): every non-instance parameter of a `[grind hom]`
/// theorem is determined by its left-hand side (occurs in it, or in the type of a parameter that
/// does), else the rule is rejected.
pub fn validate_homo_theorem(m: &mut lean_types::monad::MetaM<'_>, decl_name: &Name) -> Res<()> {
    use crate::core::rt::trace::TraceM;
    use crate::meta::basic::MetaOps;
    use crate::meta::expr_match::safe::app_args;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let dn = decl_name.clone();
    m.forall_telescope(ty, false, move |m, xs, concl| {
        let lhs = if let Some(a) = app_args(&concl, VH_EQ.get(), 3) {
            a[1].clone()
        } else if let Some(a) = app_args(&concl, VH_IFF.get(), 2) {
            a[0].clone()
        } else if let Some(a) = app_args(&concl, VH_NOT.get(), 1) {
            a[0].clone()
        } else {
            concl.clone()
        };
        let fvar_of = |x: &Expr| match x.view() {
            lean_types::lean::expr::ExprView::Fvar { fvar_id } => fvar_id.clone(),
            _ => unreachable!("forallTelescope's binders are free variables"),
        };
        let mut covered = vec![false; xs.len()];
        for (i, x) in xs.iter().enumerate() {
            if crate::data::vocab::expr2::contains_fvar(&lhs, &fvar_of(x)) {
                covered[i] = true;
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for i in 0..xs.len() {
                if covered[i] {
                    continue;
                }
                for j in 0..xs.len() {
                    if covered[j] {
                        let ty_y = crate::grind::meta_calls::infer_type(m, xs[j].clone())?;
                        if crate::data::vocab::expr2::contains_fvar(&ty_y, &fvar_of(&xs[i])) {
                            covered[i] = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
        for (i, x) in xs.iter().enumerate() {
            let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(m, x)?;
            // `binderInfo matches .instImplicit` (constructor index 3).
            if (crate::data::vocab::local_context::binder_info(&decl) as u8) == 3 {
                continue;
            }
            if covered[i] {
                continue;
            }
            let x_ty = crate::grind::meta_calls::infer_type(m, x.clone())?;
            let msg = if crate::grind::meta_calls::is_prop(m, x_ty.clone())? {
                crate::m!(
                    "invalid `[grind hom]` theorem, `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is conditional: hypothesis",
                    crate::core::rt::message::indent_expr(&x_ty),
                    "\nis not determined by the left-hand side and would have to be discharged when the rule is applied. Homomorphism rules must be unconditional; use E-matching attributes such as `[grind =]` or `[grind →]` for conditional theorems"
                )
            } else {
                crate::m!(
                    "invalid `[grind hom]` theorem, parameter `",
                    x.clone(),
                    "` of `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is not determined by the left-hand side of the rule"
                )
            };
            let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
            let msg = m.add_message_context(msg)?;
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
        Ok(())
    })
}

/// `validateHomoTheorem`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.validateHomoTheorem", boxed)]
pub fn entry_validate_homo_theorem(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> Res<()> {
    validate_homo_theorem(m, &decl_name)
}

/// `checkEqInjection? declName` (private, `Homo.lean`): for an `=`-injection rule (left-hand side
/// `Eq τ _ _`), the head constant of its source type `τ` (else the not-headed-by-a-constant error).
pub fn check_eq_injection_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
) -> Res<Option<Name>> {
    use crate::core::rt::trace::TraceM;
    use crate::meta::basic::MetaOps;
    use crate::meta::expr_match::safe::app_args;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let dn = decl_name.clone();
    m.forall_telescope(ty, false, move |m, _, concl| {
        let lhs = if let Some(a) = app_args(&concl, VH_EQ.get(), 3) {
            a[1].clone()
        } else if let Some(a) = app_args(&concl, VH_IFF.get(), 2) {
            a[0].clone()
        } else {
            concl.clone()
        };
        let Some(a) = app_args(&lhs, VH_EQ.get(), 3) else {
            return Ok(None);
        };
        let tau = a[0].clone();
        let mut f = &tau;
        while let lean_types::lean::expr::ExprView::App { r#fn, .. } = f.view() {
            f = r#fn;
        }
        match f.view() {
            lean_types::lean::expr::ExprView::Const { decl_name, .. } => Ok(Some(decl_name.clone())),
            _ => {
                let msg = crate::m!(
                    "invalid `[grind hom]` theorem, the source type of the `=`-injection rule `",
                    crate::data::vocab::message_format::of_const_name_port(dn.clone(), false),
                    "` is not headed by a constant",
                    crate::core::rt::message::indent_expr(&tau),
                    "\nhomomorphism rules translate concrete types; generic injections cannot be tracked by the E-graph"
                );
                let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
                let msg = m.add_message_context(msg)?;
                Err(lean_types::lean::exception::Exception::error(r, msg))
            }
        }
    })
}

/// `checkEqInjection?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.checkEqInjection?",
    boxed
)]
pub fn entry_check_eq_injection_q(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Name>> {
    Ok(lean_types::Option::from_option(check_eq_injection_q(
        m, &decl_name,
    )?))
}

/// `ext.getState (← getEnv)` for one of `Homo.lean`'s simple scoped extensions, whose states'
/// `Inhabited` instance is the empty tree (`NameSet` and `NameMap`).
fn homo_ext_state(m: &lean_types::monad::CoreM<'_>, ext: &Obj) -> Obj {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
        ext.clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    // `Std.DTreeMap.Internal.Impl.leaf`, the empty tree.
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(Obj::boxed(1));
    crate::env::scoped_env_extension::get_state(
        &inst,
        &ext,
        crate::core::rt::core_m::CoreOps::env(m),
        &async_mode,
    )
}

/// `getHomoTheorems` (`Homo.lean`, tactic-meta track): the `[grind hom]` rules.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_theorems(
    m: &mut lean_types::monad::CoreM<'_>,
) -> Res<lean_types::lean::meta::sym::simp::theorems::Theorems> {
    crate::sym::simp::theorems::sym_simp_extension_get_theorems(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_EXT.get(),
    )
}

/// `getHomoSourceTypes` (`Homo.lean`, tactic-meta track): the head constants of the
/// homomorphism source types.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoSourceTypes", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_source_types(m: &mut lean_types::monad::CoreM<'_>) -> Res<TreeSet<Name>> {
    Ok(TreeSet::from_obj(homo_ext_state(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_SOURCE_TYPES_EXT.get(),
    )))
}

/// `getHomoPredTheorems` (`Homo.lean`, tactic-meta track): the `[grind hom_pred]` theorems by
/// trigger symbol.
#[lean_obj::lean_export("Lean.Meta.Grind.getHomoPredTheorems", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_homo_pred_theorems(m: &mut lean_types::monad::CoreM<'_>) -> Res<Obj> {
    Ok(homo_ext_state(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_PRED_EXT.get(),
    ))
}

/// `addHomoPredAttr declName attrKind` (`Homo.lean`, tactic-meta track): validates and registers
/// a `[grind hom_pred]` theorem under the head symbol of the application in its conclusion whose
/// trailing arguments are exactly its explicit parameters.
#[lean_obj::lean_export("Lean.Meta.Grind.addHomoPredAttr", boxed, repr(x1 = u8))]
pub fn add_homo_pred_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    use lean_obj::closure::Closure;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    if !crate::grind::meta_calls::is_prop(m, ty.clone())? {
        return crate::meta::synth_instance::throw_error(
            m,
            m!(
                "invalid `[grind hom_pred]` theorem, `",
                crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                "` is not a proposition"
            ),
        );
    }
    m.forall_telescope(ty, false, move |m, xs, ty| {
        let mut xs_explicit = Vec::new();
        for x in xs {
            let decl = crate::meta::meta_basic::exports::get_fvar_local_decl(m, x)?;
            if matches!(decl.binder_info(), lean_types::lean::expr::BinderInfo::Default) {
                xs_explicit.push(x.clone());
            }
        }
        if xs_explicit.is_empty() {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid `[grind hom_pred]` theorem, `",
                    crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                    "` must have at least one explicit parameter; the trigger is inferred from an application whose trailing arguments are the theorem's explicit parameters"
                ),
            );
        }
        // `type.find?`: the predicate as a closure for the runtime's search.
        let explicit = lean_obj::Shared::new(lean_obj::LArray::from_vec(xs_explicit.clone()).into_obj());
        let p = Closure::from_fn(1, move |mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            let found = match e.view() {
                ExprView::App { .. } => {
                    let (f, args) = crate::sym::expr_match::safe::spine(&e);
                    if !matches!(f.view(), ExprView::Const { .. }) {
                        false
                    } else {
                        let xs = lean_obj::LArray::<Expr>::from_obj(explicit.get().clone());
                        let n = xs.iter().count();
                        args.len() >= n
                            && args[args.len() - n..]
                                .iter()
                                .zip(xs.iter())
                                .all(|(a, x)| slean_leanobj::expr_eq::expr_eqv(a, x))
                    }
                }
                _ => false,
            };
            Obj::boxed(found as usize)
        })
        .into_obj();
        let found = slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(&p), &ty);
        let Some(found) = found.get().cloned() else {
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "invalid `[grind hom_pred]` theorem, the conclusion of `",
                    crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                    "` does not contain an application whose trailing arguments are the theorem's explicit parameters"
                ),
            );
        };
        let f = crate::sym::expr_match::safe::spine(&found).0;
        let ExprView::Const { decl_name: key, .. } = f.view() else {
            unreachable!("addHomoPredAttr: the found application's head is a constant")
        };
        let thm = lean_types::lean::meta::tactic::grind::homo::HomoPredTheorem::mk(
            decl_name.clone(),
            Nat::from_u64(xs_explicit.len() as u64),
        );
        let entry = Prod::new(key.clone(), thm);
        crate::grind::handles::scoped_env_extension_add(
            m,
            crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_PRED_EXT.get(),
            entry.into_obj(),
            attr_kind,
        )
    })
}

/// `addHomoAttr`'s `validate`: `validateHomoTheorem`, then the source type of an `=`-injection
/// rule recorded in `homoSourceTypesExt`.
fn homo_validate(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: &Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    validate_homo_theorem(m, decl_name)?;
    if let Some(f) = check_eq_injection_q(m, decl_name)? {
        crate::grind::handles::scoped_env_extension_add(
            m,
            crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_SOURCE_TYPES_EXT.get(),
            f.into_obj(),
            attr_kind,
        )?;
    }
    Ok(())
}

/// `addHomoAttr declName attrKind` (`Homo.lean`, tactic-meta track): validates and registers a
/// `[grind hom]` rule.
#[lean_obj::lean_export("Lean.Meta.Grind.addHomoAttr", boxed, repr(x1 = u8))]
pub fn add_homo_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    // `(validate := validate)`: applied to each declaration `addSymSimpDecl` registers.
    let validate = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        move |m, mut args| {
            let n = Name::from_obj(args.pop().expect("one argument"));
            homo_validate(m, &n, attr_kind)
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::sym::simp::attr::entry_add_sym_simp_decl(
        m,
        crate::lean_globals::lean::meta::tactic::grind::homo::HOMO_EXT
            .get()
            .clone(),
        lean_obj::LString::new("grind hom"),
        decl_name,
        lean_types::lean::attributes::AttributeKind::from_repr(attr_kind as u8),
        validate.into_obj(),
    )
    .map(|_| ())
}
