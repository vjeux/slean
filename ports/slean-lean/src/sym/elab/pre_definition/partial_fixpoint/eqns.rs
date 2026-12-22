//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/PartialFixpoint/Eqns.lean` (Copyright (c)
//! 2024 Lean FRO, LLC, Apache 2.0): the unfolding steps of the equation lemmas of a
//! `partial_fixpoint` definition (`deltaLHSUntilFix`, `rwFixUnder`, `rwFixEq`, `rwFixEqWith`),
//! the packed definition's fixpoint equation (`mkFixEq`), the equation information's
//! registration and the unfold theorems (`mkUnfoldEq`, `getUnfoldFor?`).

use crate::core::rt::message::{of_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{get_app, mk_app_n};
use crate::sym::elab::pre_definition::structural::eqns::with_context;
use crate::sym::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    ORDER_FIX = "Lean.Order.fix",
    ORDER_FIX_EQ = "Lean.Order.fix_eq",
    LFP_MONO = "Lean.Order.lfp_monotone",
    LFP_MONO_FIX = "Lean.Order.lfp_monotone_fix",
    CONGR_FUN = "congrFun",
    CONGR_ARG = "congrArg",
    DELTA_LHS_UNTIL_FIX = "deltaLHSUntilFix",
    ELAB_DEFINITION_PARTIAL_FIXPOINT = "Elab.definition.partialFixpoint",
    SMART_UNFOLDING = "smartUnfolding",
    RW_FIX_EQ_WITH = "rwFixEqWith",
    P = "p",
}

const MODULE: &str = "Lean.Elab.PreDefinition.PartialFixpoint.Eqns";

fn eq_q(e: &Expr) -> Option<(Expr, Expr, Expr)> {
    let p = crate::data::util::recognizers::eq_q(e).get().cloned()?;
    let (t, rest) = (p.fst().clone(), p.snd().clone());
    Some((t, rest.fst().clone(), rest.snd().clone()))
}

fn unreachable_at<T>(decl: &str, pos: &str) -> Res<T> {
    crate::sym::sym_m::lean_panic(&format!(
        "PANIC at {decl} {MODULE}:{pos}: unreachable code has been reached"
    ));
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

fn levels_of_head(e: &Expr) -> lean_types::List<lean_types::lean::level::Level> {
    crate::data::vocab::expr::const_levels_bang(&crate::data::vocab::expr::get_app_fn(e))
}

/// `deltaLHSUntilFix declName declNameNonRec mvarId`: the left side's `declName` and
/// `declNameNonRec` unfolded.
pub fn delta_lhs_until_fix(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    decl_name_non_rec: &Name,
    mvar_id: &MVarId,
) -> Res<MVarId> {
    ::lean_obj::retype_result(with_context(m, mvar_id, |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            let msg = lean_types::Option::some(of_str("equality expected"));
            return crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                DELTA_LHS_UNTIL_FIX.get().clone(),
                mvar_id.clone(),
                msg,
            )
            .map(lean_obj::Value::from_obj);
        };
        let captures = vec![
            decl_name.clone().into_obj(),
            decl_name_non_rec.clone().into_obj(),
        ];
        let p = lean_obj::closure::Closure::from_fn_with(captures, 1, |caps, mut args| {
            let (a, b) = (Name::cast_ref(&caps[0]), Name::cast_ref(&caps[1]));
            let n = Name::from_obj(args[0].take());
            let hit = lean_types::externs::init::prelude::name_beq(&n, a)
                || lean_types::externs::init::prelude::name_beq(&n, b);
            lean_types::Boxed::new(hit).into_obj()
        });
        let lhs2 = crate::meta::meta_tactic::delta::exports::delta_expand(
            m.inner_mut(),
            lhs,
            p.into_obj(),
            false,
        )?;
        let eq = crate::meta::app_builder::exports::mk_eq(m, lhs2, rhs)?;
        crate::meta::meta_tactic::replace::exports::replace_target_def_eq(m, mvar_id.clone(), eq)
    }))
}

/// `rwFixUnder lhs`: the fixpoint equation of the `Order.fix`/`lfp_monotone` application under
/// `lhs`'s applications and projections.
pub fn rw_fix_under(m: &mut MetaM<'_>, lhs: &Expr) -> Res<Expr> {
    if crate::data::vocab::expr::is_app_of_arity(lhs, ORDER_FIX.get(), Nat::small(4)) {
        return Ok(mk_app_n(
            Expr::r#const(ORDER_FIX_EQ.get().clone(), levels_of_head(lhs)),
            &get_app(lhs).1,
        ));
    }
    if crate::data::vocab::expr::is_app_of_arity(lhs, LFP_MONO.get(), Nat::small(4)) {
        return Ok(mk_app_n(
            Expr::r#const(LFP_MONO_FIX.get().clone(), levels_of_head(lhs)),
            &get_app(lhs).1,
        ));
    }
    match lhs.view() {
        ExprView::App { r#fn, arg } => {
            let (f, a) = (r#fn.clone(), arg.clone());
            let h = rw_fix_under(m, &f)?;
            crate::meta::app_builder::exports::mk_app_m(
                m,
                CONGR_FUN.get().clone(),
                LArray::from_vec(vec![h, a]),
            )
        }
        ExprView::Proj { r#struct, .. } => {
            let s = r#struct.clone();
            let st = m.infer_type(s.clone())?;
            let body = crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(
                lhs.clone(),
                Expr::bvar(Nat::small(0)),
            );
            let f = Expr::lam(P.get().clone(), st, body, BinderInfo::Default);
            let h = rw_fix_under(m, &s)?;
            crate::meta::app_builder::exports::mk_app_m(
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
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return unreachable_at(DECL, "113:41");
        };
        let h = rw_fix_under(m, &lhs)?;
        let ht = m.infer_type(h.clone())?;
        let Some((_, _, lhs_new)) = eq_q(&ht) else {
            return unreachable_at(DECL, "115:51");
        };
        let target_new = crate::meta::app_builder::exports::mk_eq(m, lhs_new, rhs)?;
        let mvar_new = crate::meta::imports::mk_fresh_expr_mvar(
            m,
            Some(target_new),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = crate::meta::app_builder::exports::mk_eq_trans(m, h, mvar_new.clone())?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(crate::data::vocab::expr::mvar_id_bang(&mvar_new))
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
    ::lean_obj::retype_result(with_context(m, mvar_id, |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((_, lhs, rhs)) = eq_q(&target) else {
            return unreachable_at(DECL, "128:41");
        };
        let captures = vec![
            decl_name_non_rec.clone().into_obj(),
            num_fixed.clone().into_obj(),
        ];
        let p = lean_obj::closure::Closure::from_fn_with(captures, 1, |caps, mut args| {
            let (n, k) = (Name::cast_ref(&caps[0]), Nat::cast_ref(&caps[1]).clone());
            let e = Expr::from_obj(args[0].take());
            lean_types::Boxed::new(crate::data::vocab::expr::is_app_of_arity(&e, n, k)).into_obj()
        });
        let found = crate::data::util::find_expr::find_q(&p.into_obj(), &lhs);
        let Some(packed) = found.get().cloned() else {
            let msg = c(
                c(
                    of_str("no application of `"),
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name_non_rec.clone(),
                        false,
                    ),
                ),
                of_str("` found"),
            );
            return crate::meta::tactic_util::exports::throw_tactic_ex(
                m,
                RW_FIX_EQ_WITH.get().clone(),
                mvar_id.clone(),
                lean_types::Option::some(msg),
            )
            .map(lean_obj::Value::from_obj);
        };
        let pt = m.infer_type(packed.clone())?;
        let abst = crate::meta::kabstract::exports::kabstract(m, lhs.clone(), packed.clone(), {
            use lean_types::init::meta_types::OccurrencesApi;
            lean_types::init::meta_types::Occurrences::all()
        })?;
        let f = Expr::lam(P.get().clone(), pt, abst, BinderInfo::Default);
        let h = mk_app_n(
            Expr::r#const(fix_eq.clone(), levels_of_head(&packed)),
            &get_app(&packed).1,
        );
        let h = crate::meta::app_builder::exports::mk_congr_arg(m, f, h)?;
        let ht = m.infer_type(h.clone())?;
        let Some((_, _, lhs_new)) = eq_q(&ht) else {
            return unreachable_at(DECL, "134:51");
        };
        let eq = crate::meta::app_builder::exports::mk_eq(
            m,
            crate::data::vocab::expr2::head_beta(lhs_new),
            rhs,
        )?;
        let mvar_new = crate::meta::imports::mk_fresh_expr_mvar(
            m,
            Some(eq),
            lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
            Name::anonymous(),
        )?;
        let pf = crate::meta::app_builder::exports::mk_eq_trans(m, h, mvar_new.clone())?;
        crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), pf)?;
        Ok(crate::data::vocab::expr::mvar_id_bang(&mvar_new))
    }))
}

// ----- C entries (the compiled signatures' argument forms)

/// `deltaLHSUntilFix declName declNameNonRec mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.deltaLHSUntilFix",
    boxed
)]
pub fn entry_delta_lhs_until_fix(
    m: &mut MetaM<'_>,
    decl_name: Name,
    decl_name_non_rec: Name,
    mvar_id: MVarId,
) -> Res<MVarId> {
    delta_lhs_until_fix(m, &decl_name, &decl_name_non_rec, &mvar_id)
}

/// `rwFixUnder lhs`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixUnder",
    boxed
)]
pub fn entry_rw_fix_under(m: &mut MetaM<'_>, lhs: Expr) -> Res<Expr> {
    rw_fix_under(m, &lhs)
}

/// `rwFixEq mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEq",
    boxed
)]
pub fn entry_rw_fix_eq(m: &mut MetaM<'_>, mvar_id: MVarId) -> Res<MVarId> {
    rw_fix_eq(m, &mvar_id)
}

/// `rwFixEqWith declNameNonRec fixEq numFixed mvarId`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.rwFixEqWith",
    boxed
)]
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
    use lean_types::lean::elab::pre_definition::basic::PreDefinitionApi;
    use slean_rt::containers::Key;
    for p in pre_defs {
        crate::meta::eqns::exports::ensure_eqn_reserved_names_available(
            m.inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    if pre_defs.iter().all(|p| p.kind() as u8 == 2) {
        return Ok(());
    }
    let mut all_prop = true;
    for p in pre_defs {
        if !crate::meta::infer_type::is_prop(m, p.r#type())? {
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
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            crate::lean_globals::lean::elab::pre_definition::basic::INST_INHABITED_PRE_DEFINITION
                .get()
                .default()
                .decl_name()
                .clone()
        }
    };
    let fix_eq = if !decl_name_non_rec.key_eq(&first) {
        lean_types::Option::some(mk_fix_eq(m, decl_name_non_rec)?)
    } else {
        lean_types::Option::none()
    };
    let ext = crate::lean_globals::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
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
                    )
                ,
            )
        })
        .collect();
    crate::meta::imports::meta_modify_env(m, move |env| {
        infos.into_iter().fold(env, |env, (n, info)| {
            crate::core::rt::compat::map_ext_insert(ext.clone(), env, n, info, false)
        })
    });
    Ok(())
}

/// `getUnfoldFor? declName`: the unfold theorem of a partial fixpoint, realized on demand.
pub fn get_unfold_for_q(m: &mut MetaM<'_>, decl_name: &Name) -> Res<Option<Name>> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::env_extension::MapDeclarationExtensionApi;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let env = m.inner().env();
    let name = crate::meta::eqns::exports::mk_eq_like_name_for(
        env.clone(),
        decl_name.clone(),
        lean_obj::LString::new("eq_def"),
    );
    if crate::env::environment::contains(env.clone(), name.clone(), true) {
        return Ok(Some(name));
    }
    let ext = crate::lean_globals::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst =
        crate::lean_globals::lean::elab::pre_definition::partial_fixpoint::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let Some(info) = crate::env::env_extension::map_find(
        inst,
        &ext,
        env,
        decl_name.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned() else {
        return Ok(None);
    };
    Ok(Some(mk_unfold_eq(m, decl_name, info)?))
}

/// `mkFixEq declNameNonRec`: `declNameNonRec._functional := fun fixed => F` and its fixpoint
/// equation `declNameNonRec._fix_eq : ∀ fixed, declNameNonRec fixed = _functional fixed
/// (declNameNonRec fixed)` added (exported with the definition's body when it is exposed); the
/// equation's name.
pub fn mk_fix_eq(m: &mut MetaM<'_>, decl_name_non_rec: &Name) -> Res<Name> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
        DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
        TheoremVal, TheoremValApi as _,
    };
    let exposed = crate::env::environment::has_exposed_body(m.env(), decl_name_non_rec.clone());
    crate::meta::imports::with_exporting(m, exposed, |m| {
        let env = m.env();
        let name = crate::meta::eqns::mk_eq_like_name_for(&env, decl_name_non_rec, "_fix_eq");
        let functional_name =
            crate::meta::eqns::mk_eq_like_name_for(&env, decl_name_non_rec, "_functional");
        let info =
            crate::sym::elab::pre_definition::util::get_const_info_defn(m, decl_name_non_rec)?;
        let lps = info.to_constant_val().level_params().clone();
        let us = lean_types::List::from_vec(
            lps.iter()
                .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                .collect(),
        );
        let value = info.value().clone();
        let (functional_type, functional_value) =
            crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
                m,
                value.clone(),
                |m, xs, body| {
                    if !(crate::data::vocab::expr::is_app_of_arity(
                        &body,
                        ORDER_FIX.get(),
                        Nat::small(4),
                    ) || crate::data::vocab::expr::is_app_of_arity(
                        &body,
                        LFP_MONO.get(),
                        Nat::small(4),
                    )) {
                        return throw(
                            m,
                            c(
                                c(
                                    c(
                                        of_str("mkFixEq: unexpected body of `"),
                                        crate::data::vocab::message_format::of_const_name_port(
                                            decl_name_non_rec.clone(),
                                            false,
                                        ),
                                    ),
                                    of_str("`:"),
                                ),
                                crate::core::rt::message::indent_expr(&body),
                            ),
                        );
                    }
                    let f = crate::data::vocab::expr::app_arg_bang(
                        &crate::data::vocab::expr::app_fn_bang(&body),
                    );
                    let fty = m.infer_type(f.clone())?;
                    let ty =
                        crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                            m, xs, fty,
                        )?;
                    let val =
                        crate::sym::elab::pre_definition::structural::b_rec_on::mk_lambda_fvars(
                            m, xs, f,
                        )?;
                    Ok((ty, val))
                },
            )?;
        let functional = Declaration::defn_decl(DefinitionVal::mk(
            ConstantVal::mk(functional_name.clone(), lps.clone(), functional_type),
            functional_value,
            ReducibilityHints::abbrev(),
            DefinitionSafety::Safe,
            lean_types::List::cons(functional_name.clone(), lean_types::List::nil()),
        ));
        crate::env::add_decl::add_decl(m.inner_mut(), functional, false)?;
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::compiler_ir::compiler::noncomputable_attr::add_noncomputable(
                env,
                functional_name.clone(),
            )
        });
        let (ty, val) = crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
            m,
            value,
            |m, xs, body| {
                let lhs = mk_app_n(Expr::r#const(decl_name_non_rec.clone(), us.clone()), xs);
                let rhs = Expr::app(
                    mk_app_n(Expr::r#const(functional_name.clone(), us.clone()), xs),
                    lhs.clone(),
                );
                let thm = if crate::data::vocab::expr::is_app_of(&body, ORDER_FIX.get()) {
                    ORDER_FIX_EQ.get().clone()
                } else {
                    LFP_MONO_FIX.get().clone()
                };
                let value = mk_app_n(Expr::r#const(thm, levels_of_head(&body)), &get_app(&body).1);
                let eq = crate::meta::app_builder::exports::mk_eq(m, lhs, rhs)?;
                let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                    m, xs, eq,
                )?;
                let val = crate::sym::elab::pre_definition::structural::b_rec_on::mk_lambda_fvars(
                    m, xs, value,
                )?;
                Ok((ty, val))
            },
        )?;
        let thm = TheoremVal::mk(
            ConstantVal::mk(name.clone(), lps, ty),
            val,
            lean_types::List::cons(name.clone(), lean_types::List::nil()),
        );
        let decl = crate::meta::eqns::mk_thm_or_unsafe_def(&m.env(), thm);
        crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
        Ok(name)
    })
}

/// `trace[Elab.definition.partialFixpoint] msg`.
fn trace_pf(
    m: &mut MetaM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::core::rt::trace::trace(m, ELAB_DEFINITION_PARTIAL_FIXPOINT.get(), msg)
}

/// `mkUnfoldEq declName info`: the unfold theorem `declName.eq_def`, realized (`realizeConst`)
/// by `mkUnfoldEq.doRealize`; its name.
pub fn mk_unfold_eq(m: &mut MetaM<'_>, decl_name: &Name, info: PfEqnInfo) -> Res<Name> {
    let name = crate::meta::eqns::mk_eq_like_name_for(&m.env(), decl_name, "eq_def");
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        decl_name.clone().into_obj(),
        info.into_obj(),
        name.clone().into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let decl_name = Name::cast_ref(&caps[0]).clone();
            let info = PfEqnInfo::cast_ref(&caps[1]).clone();
            let name = Name::cast_ref(&caps[2]).clone();
            mk_unfold_eq_do_realize(m, &decl_name, &info, &name)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::meta::realize::realize_const(m, decl_name.clone(), name.clone(), act.into_obj())?;
    Ok(name)
}

/// `mkUnfoldEq.doRealize name` (unhygienic): `declName xs = body` over the definition's
/// parameters, proved by unfolding the left side to the fixpoint, rewriting with its fixpoint
/// equation (the packed `_fix_eq` when there is one) and `rfl` at `all` transparency without smart
/// unfolding; a failure reported as the unfold theorem's.
fn mk_unfold_eq_do_realize(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    info: &PfEqnInfo,
    name: &Name,
) -> Res<()> {
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi as _, TheoremVal, TheoremValApi as _,
    };
    use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi as _;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    crate::sym::elab::pre_definition::wf::unfold::without_hygiene(m, &|m| {
        crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(
            m,
            info.value().clone(),
            |m, xs, body| {
                let us = lean_types::List::from_vec(
                    info.level_params()
                        .iter()
                        .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                        .collect(),
                );
                let lhs = mk_app_n(Expr::r#const(decl_name.clone(), us), xs);
                let ty = crate::meta::app_builder::exports::mk_eq(m, lhs, body)?;
                let goal = m.with_new_mctx_depth(false, |m| {
                    let r = (|| -> Res<Expr> {
                        let goal =
                            crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                                m,
                                ty.clone(),
                                Name::anonymous(),
                            )?;
                        let mvar_id = crate::data::vocab::expr::mvar_id_bang(&goal);
                        let g = mvar_id.clone();
                        trace_pf(m, || {
                            c(of_str("mkUnfoldEq start:"), MessageData::of_goal(g))
                        })?;
                        let fix_eq_q = info.fix_eq_q().get().cloned();
                        let mvar_id = match fix_eq_q {
                            Some(fix_eq) => {
                                let mvar_id = delta_lhs_until_fix(
                                    m,
                                    decl_name,
                                    &Name::anonymous(),
                                    &mvar_id,
                                )?;
                                let g = mvar_id.clone();
                                trace_pf(m, || {
                                    c(
                                        of_str("mkUnfoldEq after deltaLHS:"),
                                        MessageData::of_goal(g),
                                    )
                                })?;
                                rw_fix_eq_with(
                                    m,
                                    info.decl_name_non_rec(),
                                    &fix_eq,
                                    info.fixed_param_perms().num_fixed(),
                                    &mvar_id,
                                )?
                            }
                            None => {
                                let mvar_id = delta_lhs_until_fix(
                                    m,
                                    decl_name,
                                    info.decl_name_non_rec(),
                                    &mvar_id,
                                )?;
                                let g = mvar_id.clone();
                                trace_pf(m, || {
                                    c(
                                        of_str("mkUnfoldEq after deltaLHS:"),
                                        MessageData::of_goal(g),
                                    )
                                })?;
                                rw_fix_eq(m, &mvar_id)?
                            }
                        };
                        let g = mvar_id.clone();
                        trace_pf(m, || {
                            c(of_str("mkUnfoldEq after rwFixEq:"), MessageData::of_goal(g))
                        })?;
                        crate::meta::imports::with_at_least_transparency(
                            m,
                            lean_types::init::meta_types::TransparencyMode::All,
                            |m| {
                                crate::meta::synth_instance::with_options_unrestricted_meta(
                                    m,
                                    |o| {
                                        crate::data::data::options::set_bool(
                                            o,
                                            SMART_UNFOLDING.get().clone(),
                                            false,
                                        )
                                    },
                                    &|m| {
                                        crate::meta::meta_tactic::refl::exports::refl(
                                            m,
                                            mvar_id.clone(),
                                            true,
                                        )
                                    },
                                )
                            },
                        )?;
                        trace_pf(m, || of_str("mkUnfoldEq rfl succeeded"))?;
                        Ok(m.instantiate_mvars(goal))
                    })();
                    match r {
                        Ok(g) => Ok(g),
                        Err(e) if crate::sym::elab::pre_definition::util::caught(&e) => {
                            let msg = c(
                                c(
                                    c(
                                        of_str("failed to generate unfold theorem for `"),
                                        crate::data::vocab::message_format::of_const_name_port(
                                            decl_name.clone(),
                                            false,
                                        ),
                                    ),
                                    of_str("`:\n"),
                                ),
                                crate::core::rt::imports::exception_to_message_data(e),
                            );
                            throw(m, msg)
                        }
                        Err(e) => Err(e),
                    }
                })?;
                let ty = crate::sym::elab::pre_definition::structural::b_rec_on::mk_forall_fvars(
                    m, xs, ty,
                )?;
                let ty = crate::meta::let_to_have::exports::let_to_have(m, ty)?;
                let value =
                    crate::sym::elab::pre_definition::structural::b_rec_on::mk_lambda_fvars(
                        m, xs, goal,
                    )?;
                let thm = TheoremVal::mk(
                    ConstantVal::mk(name.clone(), info.level_params().clone(), ty),
                    value,
                    lean_types::List::cons(name.clone(), lean_types::List::nil()),
                );
                let decl = crate::meta::eqns::mk_thm_or_unsafe_def(&m.env(), thm);
                crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
                Ok(())
            },
        )
    })
}

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms fixpointType`.
#[lean_obj::lean_export("Lean.Elab.PartialFixpoint.registerEqnsInfo", boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Eqns.0.Lean.Elab.PartialFixpoint.getUnfoldFor?",
    boxed
)]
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
    let ext = crate::lean_globals::lean::elab::pre_definition::partial_fixpoint::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let inst =
        crate::lean_globals::lean::elab::pre_definition::partial_fixpoint::eqns::INST_INHABITED_EQN_INFO
            .get()
            .clone();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    crate::env::env_extension::map_find(
        inst,
        &ext,
        env,
        n.clone(),
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned()
}
