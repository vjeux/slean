//! Port of `deltaLHSUntilFix`, `rwFixUnder`, `rwFixEq` and `rwFixEqWith` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Eqns.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the unfolding steps of the equation lemmas of a `partial_fixpoint` definition.
//! `mkFixEq`, `registerEqnsInfo` and `mkUnfoldEq` stay compiled.

use crate::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n};
use crate::elab::pre_definition::structural::eqns::with_context;
use crate::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{of_expr, of_str};
use slean_meta::basic::MetaOps;

crate::name! {
    ORDER_FIX = "Lean.Order.fix",
    ORDER_FIX_EQ = "Lean.Order.fix_eq",
    LFP_MONO = "Lean.Order.lfp_monotone",
    LFP_MONO_FIX = "Lean.Order.lfp_monotone_fix",
    CONGR_FUN = "congrFun",
    CONGR_ARG = "congrArg",
    DELTA_LHS_UNTIL_FIX = "deltaLHSUntilFix",
    RW_FIX_EQ_WITH = "rwFixEqWith",
    P = "p",
}

const MODULE: &str = "Lean.Elab.PreDefinition.PartialFixpoint.Eqns";

fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = lean_calls::lean::util::recognizers::eq_q(e)
        .get()
        .cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

fn unreachable_at<T>(decl: &str, pos: &str) -> Res<T> {
    crate::sym_m::lean_panic(&format!(
        "PANIC at {decl} {MODULE}:{pos}: unreachable code has been reached"
    ));
    Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
        .get()
        .default()
        .clone())
}

fn levels_of_head(e: &Expr) -> lean_types::List<lean_types::lean::level::Level> {
    lean_calls::lean::expr::const_levels_bang(&lean_calls::lean::expr::get_app_fn(e))
}

/// `deltaLHSUntilFix declName declNameNonRec mvarId`: the left side's `declName` and
/// `declNameNonRec` unfolded.
pub fn delta_lhs_until_fix(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    decl_name_non_rec: &Name,
    mvar_id: &MVarId,
) -> Res<MVarId> {
    with_context(m, mvar_id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            let msg = lean_types::Option::some(of_str("equality expected"));
            return lean_calls::lean::meta::tactic::util::throw_tactic_ex(
                m,
                DELTA_LHS_UNTIL_FIX.get().clone(),
                mvar_id.clone(),
                msg,
            );
        };
        let captures = vec![
            decl_name.clone().into_obj(),
            decl_name_non_rec.clone().into_obj(),
        ];
        let p = lean_obj::closure::Closure::from_fn_with(captures, 1, |caps, args| {
            let (a, b) = (Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1]));
            let n = Name::from_obj(args[0].clone());
            let hit = lean_calls::init::prelude::name_beq(&n, a)
                || lean_calls::init::prelude::name_beq(&n, b);
            lean_types::Boxed::new(hit).into_obj()
        });
        let lhs2 = lean_calls::lean::meta::tactic::delta::delta_expand(
            m.inner_mut(),
            lhs,
            p.into_obj(),
            false,
        )?;
        let eq = lean_calls::lean::meta::app_builder::mk_eq(m, lhs2, rhs)?;
        lean_calls::lean::meta::tactic::replace::replace_target_def_eq(m, mvar_id.clone(), eq)
    })
}

/// `rwFixUnder lhs`: the fixpoint equation of the `Order.fix`/`lfp_monotone` application under
/// `lhs`'s applications and projections.
pub fn rw_fix_under(m: &mut MetaM<'_>, lhs: &Expr) -> Res<Expr> {
    if lean_calls::lean::expr::is_app_of_arity(lhs, ORDER_FIX.get(), Nat::small(4)) {
        return Ok(mk_app_n(
            Expr::r#const(ORDER_FIX_EQ.get().clone(), levels_of_head(lhs)),
            &get_app(lhs).1,
        ));
    }
    if lean_calls::lean::expr::is_app_of_arity(lhs, LFP_MONO.get(), Nat::small(4)) {
        return Ok(mk_app_n(
            Expr::r#const(LFP_MONO_FIX.get().clone(), levels_of_head(lhs)),
            &get_app(lhs).1,
        ));
    }
    match lhs.view() {
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn.clone(), arg.clone());
            let h = rw_fix_under(m, &f)?;
            lean_calls::lean::meta::app_builder::mk_app_m(
                m,
                CONGR_FUN.get().clone(),
                LArray::from_vec(vec![h, a]),
            )
        }
        ExprView::Proj { r#struct, .. } => {
            let s = r#struct.clone();
            let st = m.infer_type(s.clone())?;
            let body = lean_calls::lean::expr::update_proj_bang_impl(
                lhs.clone(),
                Expr::bvar(Nat::small(0)),
            );
            let f = Expr::lam(P.get().clone(), st, body, BinderInfo::Default);
            let h = rw_fix_under(m, &s)?;
            lean_calls::lean::meta::app_builder::mk_app_m(
                m,
                CONGR_ARG.get().clone(),
                LArray::from_vec(vec![f, h]),
            )
        }
        _ => throw(
            m,
            c(of_str("rwFixUnder: unexpected expression "), of_expr(lhs)),
        ),
    }
}

/// `rwFixEq mvarId`: the goal's left side unrolled once with the fixpoint equation.
pub fn rw_fix_eq(m: &mut MetaM<'_>, mvar_id: &MVarId) -> Res<MVarId> {
    const DECL: &str =
        "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEq";
    with_context(m, mvar_id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return unreachable_at(DECL, "113:41");
        };
        let h = rw_fix_under(m, &lhs)?;
        let ht = m.infer_type(h.clone())?;
        let Some((_, _, lhs_new)) = eq_q(&ht) else {
            return unreachable_at(DECL, "115:51");
        };
        let target_new = lean_calls::lean::meta::app_builder::mk_eq(m, lhs_new, rhs)?;
        let mvar_new = slean_meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = lean_calls::lean::meta::app_builder::mk_eq_trans(m, h, mvar_new.clone())?;
        slean_meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(lean_calls::lean::expr::mvar_id_bang(&mvar_new))
    })
}

/// `rwFixEqWith declNameNonRec fixEq numFixed mvarId`: the packed function's occurrence on the
/// left rewritten with `fixEq` by one `congrArg`.
pub fn rw_fix_eq_with(
    m: &mut MetaM<'_>,
    decl_name_non_rec: &Name,
    fix_eq: &Name,
    num_fixed: &Nat,
    mvar_id: &MVarId,
) -> Res<MVarId> {
    const DECL: &str = "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEqWith";
    with_context(m, mvar_id, |m| {
        let target = lean_calls::lean::meta::tactic::util::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return unreachable_at(DECL, "128:41");
        };
        let captures = vec![
            decl_name_non_rec.clone().into_obj(),
            num_fixed.clone().into_obj(),
        ];
        let p = lean_obj::closure::Closure::from_fn_with(captures, 1, |caps, args| {
            let (n, k) = (Name::cast_ref(&caps[0]), Nat::cast_ref(&caps[1]).clone());
            let e = Expr::from_obj(args[0].clone());
            lean_types::Boxed::new(lean_calls::lean::expr::is_app_of_arity(&e, n, k)).into_obj()
        });
        let found = lean_calls::lean::util::find_expr::find_q(&p.into_obj(), &lhs);
        let Some(packed) = found.get().cloned() else {
            let msg = c(
                c(
                    of_str("no application of `"),
                    lean_calls::lean::message::of_const_name(decl_name_non_rec.clone(), false),
                ),
                of_str("` found"),
            );
            return lean_calls::lean::meta::tactic::util::throw_tactic_ex(
                m,
                RW_FIX_EQ_WITH.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            );
        };
        let pt = m.infer_type(packed.clone())?;
        let abst =
            lean_calls::lean::meta::k_abstract::kabstract(m, lhs.clone(), packed.clone(), {
                use lean_types::init::meta_types::OccurrencesApi;
                lean_types::init::meta_types::Occurrences::all()
            })?;
        let f = Expr::lam(P.get().clone(), pt, abst, BinderInfo::Default);
        let h = mk_app_n(
            Expr::r#const(fix_eq.clone(), levels_of_head(&packed)),
            &get_app(&packed).1,
        );
        let h = lean_calls::lean::meta::app_builder::mk_congr_arg(m, f, h)?;
        let ht = m.infer_type(h.clone())?;
        let Some((_, _, lhs_new)) = eq_q(&ht) else {
            return unreachable_at(DECL, "134:51");
        };
        let eq = lean_calls::lean::meta::app_builder::mk_eq(
            m,
            lean_calls::lean::expr::head_beta(lhs_new),
            rhs,
        )?;
        let mvar_new = slean_meta::imports::mk_fresh_expr_mvar(
            m,
            Some(eq),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = lean_calls::lean::meta::app_builder::mk_eq_trans(m, h, mvar_new.clone())?;
        slean_meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(lean_calls::lean::expr::mvar_id_bang(&mvar_new))
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `deltaLHSUntilFix declName declNameNonRec mvarId`.
pub fn entry_delta_lhs_until_fix(
    m: &mut MetaM<'_>,
    decl_name: Name,
    decl_name_non_rec: Name,
    mvar_id: MVarId,
) -> Res<MVarId> {
    delta_lhs_until_fix(m, &decl_name, &decl_name_non_rec, &mvar_id)
}

/// `rwFixUnder lhs`.
pub fn entry_rw_fix_under(m: &mut MetaM<'_>, lhs: Expr) -> Res<Expr> {
    rw_fix_under(m, &lhs)
}

/// `rwFixEq mvarId`.
pub fn entry_rw_fix_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    rw_fix_eq(m, &mvar_id)
}

/// `rwFixEqWith declNameNonRec fixEq numFixed mvarId`.
pub fn entry_rw_fix_eq_with(
    m: &mut MetaM<'_>,
    decl_name_non_rec: Name,
    fix_eq: Name,
    num_fixed: Nat,
    mvar_id: MVarId,
) -> Res<MVarId> {
    rw_fix_eq_with(m, &decl_name_non_rec, &fix_eq, &num_fixed, &mvar_id)
}

type PfEqnInfo = lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo;
type PreDef = lean_types::lean::elab::pre_definition::basic::PreDefinition;
type PfType = lean_types::Boxed<
    lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType,
>;

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms fixpointType`: the equation
/// information of a partial fixpoint recorded in `eqnInfoExt`.
pub fn register_eqns_info(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDef],
    decl_name_non_rec: &Name,
    fpp: &lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    fixpoint_type: &LArray<PfType>,
) -> Res<()> {
    use lean_containers::Key;
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    for p in pre_defs {
        lean_calls::lean::meta::eqns::ensure_eqn_reserved_names_available(
            m.inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    if pre_defs.iter().all(|p| p.kind() as u8 == 2) {
        return Ok(());
    }
    let mut all_prop = true;
    for p in pre_defs {
        if !slean_meta::infer_type::is_prop(m, p.r#type())? {
            all_prop = false;
            break;
        }
    }
    if all_prop {
        return Ok(());
    }
    let decl_names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    let first = match pre_defs.first() {
        Some(p) => p.decl_name().clone(),
        None => {
            crate::sym_m::lean_panic("Error: index out of bounds");
            lean_calls::lean::elab::pre_definition::basic::INST_INHABITED_PRE_DEFINITION
                .get()
                .default()
                .decl_name()
                .clone()
        }
    };
    let fix_eq = if !decl_name_non_rec.key_eq(&first) {
        lean_types::Option::some(
            lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::mk_fix_eq(
                m,
                decl_name_non_rec.clone(),
            )?,
        )
    } else {
        lean_types::Option::none()
    };
    let ext = lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let infos: Vec<(Name, PfEqnInfo)> = pre_defs
        .iter()
        .map(|p| {
            (
                p.decl_name().clone(),
                <PfEqnInfo as lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi>::mk(
                    p.decl_name().clone(),
                    p.level_params().clone(),
                    p.r#type().clone(),
                    p.value().clone(),
                    decl_names.clone(),
                    decl_name_non_rec.clone(),
                    fpp.clone(),
                    fixpoint_type.clone(),
                    fix_eq.clone(),
                ),
            )
        })
        .collect();
    slean_meta::imports::meta_modify_env(m, move |env| {
        infos.into_iter().fold(env, |env, (n, info)| {
            lean_calls::lean::env_extension::insert(ext.clone(), env, n, info, false)
        })
    });
    Ok(())
}

/// `getUnfoldFor? declName`: the unfold theorem of a partial fixpoint, realized on demand.
pub fn get_unfold_for_q(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Option<Name>> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    let name = lean_calls::lean::meta::eqns::mk_eq_like_name_for(
        env.clone(),
        decl_name.clone(),
        lean_obj::LString::new("eq_def"),
    );
    if lean_calls::lean::environment::contains(env.clone(), name.clone(), true) {
        return Ok(Some(name));
    }
    let ext = lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst =
        lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let Some(info) =
        lean_calls::lean::env_extension::find_q(inst, &ext, env, decl_name.clone(), &mode, 0)
            .get()
            .cloned()
    else {
        return Ok(None);
    };
    Ok(Some(
        lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::mk_unfold_eq(
            m,
            decl_name.clone(),
            info,
        )?,
    ))
}

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms fixpointType`.
pub fn entry_register_eqns_info(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDef>,
    decl_name_non_rec: Name,
    fpp: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    fixpoint_type: LArray<PfType>,
) -> Res<()> {
    let p: Vec<PreDef> = pre_defs.iter().cloned().collect();
    register_eqns_info(m, &p, &decl_name_non_rec, &fpp, &fixpoint_type)
}

/// `getUnfoldFor? declName`.
pub fn entry_get_unfold_for_q(m: &mut MetaM<'_>, decl_name: Name) -> Res<lean_types::Option<Name>> {
    Ok(lean_types::Option::from_option(get_unfold_for_q(
        m, &decl_name,
    )?))
}

/// `eqnInfoExt.find? env declName`.
pub(crate) fn eqn_info_find(
    env: lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<PfEqnInfo> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let ext = lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst =
        lean_calls::lean::elab::pre_definition::partial_fixpoint::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    lean_calls::lean::env_extension::find_q(inst, &ext, env, n.clone(), &mode, 0)
        .get()
        .cloned()
}
