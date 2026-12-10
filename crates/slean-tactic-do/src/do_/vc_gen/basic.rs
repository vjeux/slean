//! `Lean.Elab.Tactic.Do.VCGen.Basic` (`Lean/Elab/Tactic/Do/VCGen/Basic.lean`): the legacy
//! `mvcgen`'s `VCGenM` and its helpers: fuel, verification conditions, shareable `let`s, join
//! points and projection/beta reduction.
//!
//! Stays compiled: the initializers (trace classes, the `mvcgen.warning` option), the derived
//! `DecidableEq Fuel`, `elabConfig` (`declare_config_elab`), the join-point map accessors
//! (`withJP`, `knownJP?`, over a `TreeMap`), the monad-generic `withLocalSpecs`, the `MonadLift`
//! instance, `mkSpecContext` (built from a `simp` syntax quotation), and the `α`-polymorphic
//! combinators `ifOutOfFuel`, `liftSimpM` and `withLetDeclShared`.

use crate::name;
use crate::util::{get_app_fn, has_macro_scopes, is_app_of, mk_app_n};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
    ContextApi, Fuel, FuelApi, FuelView, StateApi,
};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::{MetavarDeclApi, MetavarKind};
use lean_types::monad::{DoVCGenM, MetaM};
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::{get_type, throw_error};

name! {
    OF_NAT_OF_NAT = "OfNat.ofNat",
    DO_JP = "__do_jp",
    PROD = "Prod",
}

/// `burnOne`: one step of fuel spent.
pub fn burn_one(v: &mut DoVCGenM<'_>) {
    let n1 = v.with_state(|s| match s.fuel().view() {
        FuelView::Limited { n } if n.to_small() != Some(0) => Some(Nat::sub(n, &Nat::small(1))),
        _ => None,
    });
    if let Some(n1) = n1 {
        v.state().update(|s| s.with_fuel(Fuel::limited(n1)));
    }
}

/// Whether the fuel is spent (`ifOutOfFuel`'s test).
pub fn out_of_fuel(v: &DoVCGenM<'_>) -> bool {
    v.with_state(|s| matches!(s.fuel().view(), FuelView::Limited { n } if n.to_small() == Some(0)))
}

/// `mvarId.freshenLCtxUserNamesSinceIdx idx`: every user name from local index `idx` on given a
/// macro scope.
pub fn freshen_lctx_user_names_since_idx(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    idx: &Nat,
) -> MetaResult<()> {
    let Some(decl) = calls::find_mvar_decl(m, mvar_id) else {
        return throw_error(m, m!("unknown metavariable ", mvar_id.name()));
    };
    let mut lctx = decl.lctx().clone();
    let decls = lean_calls::lean::data::persistent_array::to_array(lctx.decls());
    let start = idx.to_small().unwrap_or(usize::MAX);
    for d in decls.iter().skip(start) {
        let Some(d) = d.get() else { continue };
        let (fvar_id, n) = match d.view() {
            LocalDeclView::Cdecl {
                fvar_id, user_name, ..
            }
            | LocalDeclView::Ldecl {
                fvar_id, user_name, ..
            } => (fvar_id.clone(), user_name.clone()),
            _ => unreachable!(),
        };
        if !has_macro_scopes(&n) {
            let fresh = calls::mk_fresh_user_name(m, n)?;
            lctx = calls::lctx_set_user_name(lctx, &fvar_id, fresh);
        }
    }
    // `modifyMCtx fun mctx => { mctx with decls := mctx.decls.insert mvarId { decl with lctx } }`
    let mctx = m.mctx();
    let set = lean_obj::closure::Closure::from_fn_with(
        vec![lean_obj::Value::into_obj(lctx)],
        1,
        |caps, _| caps[0].clone(),
    );
    m.set_mctx(lean_calls::lean::metavar_context::modify_expr_m_var_l_ctx(
        mctx,
        mvar_id.clone(),
        lean_obj::Value::into_obj(set),
    ));
    Ok(())
}

/// `addSubGoalAsVC goal`: `goal` recorded as an invariant hole or a verification condition.
pub fn add_sub_goal_as_vc(v: &mut DoVCGenM<'_>, goal: &MVarId) -> MetaResult<()> {
    let initial = v.ctx().initial_ctx_size().clone();
    freshen_lctx_user_names_since_idx(v.inner_mut(), goal, &initial)?;
    let ty = get_type(v.inner_mut(), goal)?;
    // Here we make `mvar` a synthetic opaque goal upon discharge failure.
    calls::set_kind(v.inner_mut(), goal, MetavarKind::SyntheticOpaque);
    let env = v.inner_mut().env();
    if lean_calls::lean::elab::tactic::r#do::attr::is_spec_invariant_type(env, &ty) {
        v.state().update(|s| {
            let invs = s.invariants().clone().push(goal.clone());
            s.with_invariants(invs)
        });
    } else {
        v.state().update(|s| {
            let vcs = s.vcs().clone().push(goal.clone());
            s.with_vcs(vcs)
        });
    }
    Ok(())
}

/// `emitVC subGoal name`: a fresh synthetic opaque goal for `subGoal`, recorded as a VC.
pub fn emit_vc(v: &mut DoVCGenM<'_>, sub_goal: &Expr, name: &Name) -> MetaResult<Expr> {
    let m =
        calls::mk_fresh_expr_synthetic_opaque_mvar(v.inner_mut(), sub_goal.clone(), name.clone())?;
    add_sub_goal_as_vc(v, &crate::util::mvar_id_bang(&m))?;
    Ok(m)
}

/// `isDuplicable e`: whether `e` is cheap enough to duplicate instead of `let`-binding it.
pub fn is_duplicable(e: &Expr) -> bool {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. }
        | ExprView::Sort { .. } => true,
        ExprView::Mdata { expr, .. } => is_duplicable(expr),
        ExprView::Proj { r#struct, .. } => is_duplicable(r#struct),
        ExprView::Lam { .. } | ExprView::ForallE { .. } | ExprView::LetE { .. } => false,
        ExprView::App { .. } => is_app_of(e, OF_NAT_OF_NAT.get()),
        _ => unreachable!(),
    }
}

/// `isJP n`: whether `n` names a `do` join point.
pub fn is_jp(n: &Name) -> bool {
    crate::util::name_eq(
        &lean_calls::init::prelude::erase_macro_scopes(n),
        DO_JP.get(),
    )
}

/// `getNumJoinParams joinTy resTy`: the number of parameters of a join point of type `joinTy`
/// returning `resTy`.
pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: &Expr, res_ty: &Expr) -> MetaResult<usize> {
    if let ExprView::Mdata { .. } = join_ty.view() {
        return get_num_join_params(m, &crate::util::consume_mdata(join_ty), res_ty);
    }
    if calls::expr_eqv(join_ty, res_ty) {
        return Ok(0);
    }
    if let ExprView::ForallE { .. } = join_ty.view() {
        let body = match crate::util::consume_mdata(join_ty).view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => unreachable!(),
        };
        return Ok(1 + get_num_join_params(m, &body, res_ty)?);
    }
    throw_error(
        m,
        m!(
            "getNumJoinParams: residual joinTy not a forall: ",
            join_ty.clone()
        ),
    )
}

/// `reduceProjBeta? e`: `e` with `Prod` projection functions and projections in head position
/// reduced and beta reduced, or `none` when nothing reduced.
pub fn reduce_proj_beta_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let f = get_app_fn(e).clone();
    let rargs = get_app_rev_args(e);
    reduce_proj_beta_go(m, None, f, rargs)
}

/// `e.getAppRevArgs`.
fn get_app_rev_args(e: &Expr) -> Vec<Expr> {
    let mut v = crate::util::get_app_args(e);
    v.reverse();
    v
}

/// `mkAppRev f revArgs`.
fn mk_app_rev(f: &Expr, rargs: &[Expr]) -> Expr {
    let args: Vec<Expr> = rargs.iter().rev().cloned().collect();
    mk_app_n(f.clone(), &args)
}

/// `reduceProjBeta?.go lastReduction f rargs`.
fn reduce_proj_beta_go(
    m: &mut MetaM<'_>,
    last_reduction: Option<Expr>,
    f: Expr,
    mut rargs: Vec<Expr>,
) -> MetaResult<Option<Expr>> {
    match f.view() {
        ExprView::Mdata { expr, .. } => reduce_proj_beta_go(m, last_reduction, expr.clone(), rargs),
        ExprView::App { r#fn, arg } => {
            rargs.push(arg.clone());
            reduce_proj_beta_go(m, last_reduction, r#fn.clone(), rargs)
        }
        ExprView::Lam { .. } => {
            if rargs.is_empty() {
                return Ok(last_reduction);
            }
            let e2 = crate::util::beta_rev(f.clone(), &rargs);
            let f2 = get_app_fn(&e2).clone();
            let r2 = get_app_rev_args(&e2);
            reduce_proj_beta_go(m, Some(e2), f2, r2)
        }
        ExprView::Const { decl_name, .. } => {
            let env = m.env();
            let s =
                lean_calls::lean::proj_fns::get_projection_structure_name_q(env, decl_name.clone());
            match s.get() {
                // only reduce fst and snd for now
                Some(n) if crate::util::name_eq(n, PROD.get()) => {
                    match slean_meta::whnf::unfold_definition_q(m, &mk_app_rev(&f, &rargs), false)?
                    {
                        Some(e2) => {
                            let f2 = get_app_fn(&e2).clone();
                            let r2 = get_app_rev_args(&e2);
                            reduce_proj_beta_go(m, last_reduction, f2, r2)
                        }
                        None => Ok(last_reduction),
                    }
                }
                _ => Ok(last_reduction),
            }
        }
        ExprView::Proj { .. } => match slean_meta::whnf::reduce_proj_q(m, &f)? {
            Some(f2) => {
                let e2 = mk_app_rev(&f2, &rargs);
                let f3 = get_app_fn(&e2).clone();
                let r3 = get_app_rev_args(&e2);
                reduce_proj_beta_go(m, Some(e2), f3, r3)
            }
            None => Ok(last_reduction),
        },
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => match reduce_proj_beta_go(m, None, body.clone(), rargs)? {
            None => Ok(last_reduction),
            Some(body2) => Ok(Some(Expr::let_e(
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                body2,
                nondep,
            ))),
        },
        _ => Ok(last_reduction),
    }
}

name! {
    KIND_SIMP_ERASE = "Lean.Parser.Tactic.simpErase",
    KIND_SIMP_LEMMA = "Lean.Parser.Tactic.simpLemma",
    KIND_SIMP_STAR = "Lean.Parser.Tactic.simpStar",
    KIND_SIMP = "Lean.Parser.Tactic.simp",
    KIND_OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    KIND_CONFIG_ITEM = "Lean.Parser.Tactic.configItem",
    KIND_POS_CONFIG_ITEM = "Lean.Parser.Tactic.posConfigItem",
    KIND_NEG_CONFIG_ITEM = "Lean.Parser.Tactic.negConfigItem",
    KIND_NULL = "null",
    UNFOLD_PARTIAL_APP = "unfoldPartialApp",
    ZETA = "zeta",
}

/// The `TacticM` sub-handles.
fn term_t<'b, 'a>(
    t: &'b mut lean_types::monad::TacticM<'a>,
) -> &'b mut lean_types::monad::TermM<'a> {
    t.inner_mut()
}
fn meta_t<'b, 'a>(t: &'b mut lean_types::monad::TacticM<'a>) -> &'b mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// `(tactic| simp +unfoldPartialApp -zeta [$(Syntax.TSepArray.ofElems simpStuff),*])`, built as
/// the quotation does (atoms and hygienic identifiers at the current reference).
fn mk_simp_call_stx(
    t: &mut lean_types::monad::TacticM<'_>,
    simp_stuff: &[lean_types::init::prelude::Syntax],
) -> lean_types::init::prelude::Syntax {
    let core_ctx = t.inner().inner().inner().ctx().clone();
    mk_simp_call_stx_at(&core_ctx, simp_stuff)
}

/// `mk_simp_call_stx` at the given `CoreM` context (its reference and macro scope).
pub(crate) fn mk_simp_call_stx_at(
    core_ctx: &lean_types::lean::core_m::Context,
    simp_stuff: &[lean_types::init::prelude::Syntax],
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SepArrayApi, Syntax};
    use lean_types::lean::core_m::{ColdApi as CoreColdApi, ContextApi as CoreContextApi};
    let info = lean_calls::init::prelude::from_ref(core_ctx.r#ref(), false);
    let ident = |s: &str, n: &Name| {
        Syntax::ident(
            info.clone(),
            lean_calls::init::prelude::to_raw_substring_prime(lean_obj::LString::new(s)),
            lean_calls::init::prelude::lean_add_macro_scope(
                core_ctx.to_cold().quot_context().clone(),
                n.clone(),
                core_ctx.to_cold().curr_macro_scope().clone(),
            ),
            lean_types::List::nil(),
        )
    };
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let node = |k: &Name, args: Vec<Syntax>| {
        Syntax::node(info.clone(), k.clone(), lean_obj::LArray::from_vec(args))
    };
    let pos = node(
        KIND_POS_CONFIG_ITEM.get(),
        vec![
            atom("+"),
            ident("unfoldPartialApp", UNFOLD_PARTIAL_APP.get()),
        ],
    );
    let neg = node(
        KIND_NEG_CONFIG_ITEM.get(),
        vec![atom("-"), ident("zeta", ZETA.get())],
    );
    let opt_config = node(
        KIND_OPT_CONFIG.get(),
        vec![node(
            KIND_NULL.get(),
            vec![
                node(KIND_CONFIG_ITEM.get(), vec![pos]),
                node(KIND_CONFIG_ITEM.get(), vec![neg]),
            ],
        )],
    );
    let empty = node(KIND_NULL.get(), vec![]);
    let sep = lean_calls::init::meta::defs::sep_array_of_elems(
        lean_obj::LString::new(","),
        &lean_obj::LArray::from_vec(simp_stuff.to_vec()),
    );
    let lemmas = node(
        KIND_NULL.get(),
        sep.elems_and_seps().iter().cloned().collect(),
    );
    let brackets = node(KIND_NULL.get(), vec![atom("["), lemmas, atom("]")]);
    node(
        KIND_SIMP.get(),
        vec![
            atom("simp"),
            opt_config,
            empty.clone(),
            empty.clone(),
            brackets,
            empty,
        ],
    )
}

/// `mkSpecContext optConfig lemmas ignoreStarArg`: the legacy `mvcgen` context: its config, the spec
/// theorems (the registered ones with the `[...]` arguments inserted or erased) and the simp
/// context of the remaining arguments.
pub fn mk_spec_context(
    t: &mut lean_types::monad::TacticM<'_>,
    opt_config: &lean_types::init::prelude::Syntax,
    lemmas: &lean_types::init::prelude::Syntax,
    ignore_star_arg: bool,
) -> MetaResult<lean_types::lean::elab::tactic::r#do::vc_gen::basic::Context> {
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
    use lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheoremApi;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
        Context as DoContext, ContextApi as DoContextApi,
    };
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    use lean_types::lean_std::tactic::r#do::syntax::{Config, ConfigApi};
    use slean_tactic::runtime::TacticOps;
    let config = lean_calls::lean::elab::tactic::r#do::vc_gen::basic::elab_config(
        t,
        opt_config.clone(),
        Config::mk(
            true,
            true,
            true,
            false,
            lean_types::Option::none(),
            true,
            false,
            true,
        ),
        true,
    )?;
    let mut spec_thms = crate::do_::attr::do_get_spec_theorems(meta_t(t).inner_mut());
    let mut simp_stuff: Vec<Syntax> = Vec::new();
    let mut star_arg = false;
    let prio = Nat::small(1000);
    for a in lean_calls::init::meta::defs::get_sep_args(&crate::util::arg(lemmas, 1)).iter() {
        let kind = lean_calls::init::prelude::get_kind(a.clone());
        if crate::util::name_eq(&kind, KIND_SIMP_ERASE.get()) {
            let erased = t.try_catch_restore(
                |t| {
                    let id = crate::util::arg(a, 1);
                    let local = lean_calls::lean::elab::term::term_elab_m::is_local_ident_q(term_t(t), id.clone())?;
                    let thm = match local.get() {
                        Some(e) => {
                            let fvar_id = lean_calls::lean::expr::fvar_id_bang(e);
                            crate::do_::attr::do_mk_spec_theorem_from_local(meta_t(t), &fvar_id, &prio)?
                        }
                        None => {
                            let r = t.observing(|t| {
                                lean_calls::lean::elab::info_tree::main::realize_global_const_no_overload_with_info(
                                    meta_t(t).inner_mut(),
                                    id.clone(),
                                    lean_types::Option::none(),
                                )
                            })?;
                            match r {
                                Some(decl_name) => {
                                    crate::do_::attr::do_mk_spec_theorem_from_const(meta_t(t), &decl_name, &prio)?
                                }
                                None => {
                                    let n = lean_calls::init::prelude::erase_macro_scopes(
                                        &lean_calls::init::prelude::get_id(&id),
                                    );
                                    return slean_tactic::runtime::TacticCtxOps::with_ref_tactic(t, &id, |t| {
                                        lean_calls::lean::elab::tactic::r#do::vc_gen::basic::throw_unknown_constant_tactic(t, n)
                                    });
                                }
                            }
                        }
                    };
                    Ok(lean_types::Option::some(thm.proof().clone()))
                },
                |_t, _e| Ok(lean_types::Option::none()),
            )?;
            match erased.get().cloned() {
                Some(proof) => {
                    spec_thms = crate::do_::attr::do_spec_theorems_erase(spec_thms, proof);
                }
                None => simp_stuff.push(a.clone()),
            }
        } else if crate::util::name_eq(&kind, KIND_SIMP_LEMMA.get()) {
            if !(lean_calls::init::meta::defs::is_none(&crate::util::arg(a, 0))
                && lean_calls::init::meta::defs::is_none(&crate::util::arg(a, 1)))
            {
                simp_stuff.push(a.clone());
                continue;
            }
            let term = crate::util::arg(a, 2);
            // `Term.resolveId? term (withInfo := true) <|> Term.elabCDotFunctionAlias? ⟨term⟩`
            let saved = lean_calls::lean::meta::basic::save_state(meta_t(t))?;
            let resolved = match lean_calls::lean::elab::term::term_elab_m::resolve_id_q(
                term_t(t),
                term.clone(),
                lean_obj::LString::new("term"),
                true,
            ) {
                Ok(r) => r,
                Err(e) => {
                    if lean_calls::lean::exception::is_interrupt(&e)
                        || lean_calls::lean::core_m::is_runtime(e.clone())
                    {
                        return Err(e);
                    }
                    lean_calls::lean::meta::basic::restore(meta_t(t), saved)?;
                    lean_calls::lean::elab::builtin_notation::elab_c_dot_function_alias_q(
                        term_t(t),
                        TSyntax::mk(term.clone()),
                    )?
                }
            };
            match resolved.get().map(|e| e.view()) {
                Some(ExprView::Const { decl_name, .. }) => {
                    let decl_name = decl_name.clone();
                    let _info =
                        lean_calls::lean::elab::tactic::r#do::vc_gen::basic::get_const_info_tactic(
                            t,
                            decl_name.clone(),
                        )?;
                    let thm = t.try_catch_restore(
                        |t| {
                            crate::do_::attr::do_mk_spec_theorem_from_const(
                                meta_t(t),
                                &decl_name,
                                &prio,
                            )
                            .map(Some)
                        },
                        |_t, _e| Ok(None),
                    )?;
                    match thm {
                        Some(thm) => {
                            spec_thms = crate::do_::attr::do_spec_theorems_insert(spec_thms, thm)
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                Some(ExprView::Fvar { fvar_id }) => {
                    let fvar_id = fvar_id.clone();
                    let _decl = lean_calls::lean::meta::basic::get_f_var_local_decl(
                        meta_t(t),
                        &Expr::fvar(fvar_id.clone()),
                    )?;
                    let thm = t.try_catch_restore(
                        |t| {
                            crate::do_::attr::do_mk_spec_theorem_from_local(
                                meta_t(t),
                                &fvar_id,
                                &prio,
                            )
                            .map(Some)
                        },
                        |_t, _e| Ok(None),
                    )?;
                    match thm {
                        Some(thm) => {
                            spec_thms = crate::do_::attr::do_spec_theorems_insert(spec_thms, thm)
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                _ => {
                    return slean_tactic::runtime::TacticCtxOps::with_ref_tactic(t, &term, |t| {
                        throw_error(
                            meta_t(t),
                            m!(
                                "Could not resolve spec theorem `",
                                lean_calls::lean::message::of_syntax(term.clone()),
                                "`"
                            ),
                        )
                    });
                }
            }
        } else if crate::util::name_eq(&kind, KIND_SIMP_STAR.get()) {
            star_arg = true;
            simp_stuff.push(a.clone());
        } else {
            return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
    }
    let stx = mk_simp_call_stx(t, &simp_stuff);
    let simp_theorems = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |c, _| {
        crate::do_::attr::get_spec_simp_theorems(c)
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj)
    });
    let res = lean_calls::lean::elab::tactic::simp::mk_simp_context(
        t,
        &stx,
        false,
        0,
        ignore_star_arg,
        lean_obj::Value::into_obj(simp_theorems),
    )?;
    if star_arg && !ignore_star_arg {
        let fvars = slean_tactic::meta::tactic::util::get_prop_hyps(meta_t(t))?;
        for fvar in fvars.iter() {
            use lean_types::lean::elab::tactic::r#do::attr::{
                DoSpecAttrSpecProof, DoSpecAttrSpecProofApi,
            };
            if crate::do_::attr::do_spec_theorems_is_erased(
                &spec_thms,
                &DoSpecAttrSpecProof::local(fvar.clone()),
            ) {
                continue;
            }
            let thm = t.try_catch_restore(
                |t| {
                    crate::do_::attr::do_mk_spec_theorem_from_local(meta_t(t), fvar, &prio)
                        .map(Some)
                },
                |_t, _e| Ok(None),
            )?;
            if let Some(thm) = thm {
                spec_thms = crate::do_::attr::do_spec_theorems_insert(spec_thms, thm);
            }
        }
    }
    let lctx = meta_t(t).ctx().lctx().clone();
    let initial_ctx_size = lean_calls::lean::local_context::num_indices(lctx);
    Ok(DoContext::mk(
        config,
        spec_thms,
        res.ctx().clone(),
        res.simprocs().clone(),
        lean_obj::Obj::boxed(1),
        initial_ctx_size,
    ))
}

/// `knownJP? jp`: the jump-site information registered for the join point `jp`.
pub fn known_jp_q(
    v: &mut DoVCGenM<'_>,
    jp: &lean_types::lean::expr::FVarId,
) -> Option<lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo> {
    use lean_containers::tree_map::TreeMapExt;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
        ContextApi as DContextApi, JumpSiteInfo,
    };
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    let jps: TreeMap<lean_types::lean::expr::FVarId, JumpSiteInfo> =
        lean_obj::Value::from_obj(v.ctx().jps().clone());
    jps.get(
        |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
            lean_containers::name::quick_cmp(a.name(), b.name())
        },
        jp,
    )
    .cloned()
}

// `declare_config_elab elabConfig VCGen.Config` (Lean/Elab/ConfigEval/Builtins.lean `mkElabConfigCmd`,
// DeriveEvalConfigItem.lean `defEvalConfigItem`): the expansion's `evalConfigItem.set`, its error
// handler and `elabConfig`.
name! {
    VCGEN_CONFIG = "Lean.Elab.Tactic.Do.VCGen.Config",
    CFG_TRIVIAL = "Lean.Elab.Tactic.Do.VCGen.Config.trivial",
    CFG_LEAVE = "Lean.Elab.Tactic.Do.VCGen.Config.leave",
    CFG_ELIM_LETS = "Lean.Elab.Tactic.Do.VCGen.Config.elimLets",
    CFG_JP = "Lean.Elab.Tactic.Do.VCGen.Config.jp",
    CFG_STEP_LIMIT = "Lean.Elab.Tactic.Do.VCGen.Config.stepLimit",
    CFG_ERROR_ON_MISSING_SPEC = "Lean.Elab.Tactic.Do.VCGen.Config.errorOnMissingSpec",
    CFG_DEBUG = "Lean.Elab.Tactic.Do.VCGen.Config.debug",
    CFG_INTERNALIZE = "Lean.Elab.Tactic.Do.VCGen.Config.internalize",
}

mod config_imports {
    lean_obj::import! {
        /// `evalTermOrExprWithElab (α := Option Nat)`, as `evalConfigItem` specializes it.
        pub fn eval_option_nat(m: &mut lean_types::monad::TermM<'_>, stx: lean_types::init::prelude::Syntax) -> Result<lean_types::Option<lean_obj::Nat>, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Elab_Tactic_Do_VCGen_Basic_0__Lean_Elab_Tactic_Do_elabConfig_evalConfigItem_spec__0"(stx, m..6);
        /// `evalExprWithElab (α := VCGen.Config)`, as `evalConfigItem` specializes it.
        pub fn eval_config(m: &mut lean_types::monad::TermM<'_>, stx: lean_types::init::prelude::Syntax) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Elab_Tactic_Do_VCGen_Basic_0__Lean_Elab_Tactic_Do_elabConfig_evalConfigItem_spec__1"(stx, m..6);
        /// `evalConfigItem` (`EvalConfigItem VCGen.Config`, its `set`).
        pub pap fn eval_config_item_pap() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Tactic_Do_VCGen_Basic_0__Lean_Elab_Tactic_Do_elabConfig_evalConfigItem___lam__0___boxed" / 9;
        /// `EvalConfigItem.defaultOnErr (cfgType? := mkConst ``VCGen.Config)`.
        pub pap fn on_err_pap() -> lean_obj::closure::Closure =
            "l_Lean_Elab_Tactic_Do_elabConfig___redArg___lam__0___boxed" / 9;
    }
}

/// `elabConfig.evalConfigItem.set config item`: the option `item` names set in `config` (each
/// Boolean field through `evalBoolItem`, `stepLimit` through `evalTermOrExprWithElab`, `config`
/// replacing the whole structure through `evalExprWithElab`), with the option's completion and
/// field info; an unknown or over-long key is an invalid option.
pub fn eval_config_item_set(
    m: &mut lean_types::monad::TermM<'_>,
    config: lean_types::lean_std::tactic::r#do::syntax::Config,
    item: lean_types::lean::elab::config_eval::types::ConfigItem,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::config_eval::types::ConfigItemApi;
    use lean_types::lean_std::tactic::r#do::syntax::ConfigApi;
    use slean_elab::config_eval::basic as ce;
    let invalid = |m: &mut lean_types::monad::TermM<'_>,
                   it: &lean_types::lean::elab::config_eval::types::ConfigItem| {
        ce::throw_invalid_option::<lean_obj::Obj>(m, it, Some(VCGEN_CONFIG.get()))
    };
    ce::add_completion_info(m, &item, VCGEN_CONFIG.get())?;
    if ce::is_anonymous(&item) {
        return invalid(m, &item);
    }
    let root = ce::get_root_str(&item);
    let rest = ce::shift(item.clone());
    let bool_field = |name: &str| -> Option<(
        &'static Name,
        fn(
            lean_types::lean_std::tactic::r#do::syntax::Config,
            bool,
        ) -> lean_types::lean_std::tactic::r#do::syntax::Config,
    )> {
        Some(match name {
            "trivial" => (CFG_TRIVIAL.get(), |c, v| c.with_trivial(v)),
            "leave" => (CFG_LEAVE.get(), |c, v| c.with_leave(v)),
            "elimLets" => (CFG_ELIM_LETS.get(), |c, v| c.with_elim_lets(v)),
            "jp" => (CFG_JP.get(), |c, v| c.with_jp(v)),
            "errorOnMissingSpec" => (CFG_ERROR_ON_MISSING_SPEC.get(), |c, v| {
                c.with_error_on_missing_spec(v)
            }),
            "debug" => (CFG_DEBUG.get(), |c, v| c.with_debug(v)),
            "internalize" => (CFG_INTERNALIZE.get(), |c, v| c.with_internalize(v)),
            _ => return None,
        })
    };
    if let Some((proj_fn, set)) = bool_field(root.as_str()) {
        ce::add_const_info(m, &item, proj_fn)?;
        if !ce::is_anonymous(&rest) {
            return invalid(m, &rest);
        }
        let v = slean_elab::config_eval::derive_eval_config_item::eval_bool_item(m, &item)?;
        return Ok(lean_obj::Value::into_obj(set(config, v)));
    }
    match root.as_str() {
        "stepLimit" => {
            ce::add_const_info(m, &item, CFG_STEP_LIMIT.get())?;
            if !ce::is_anonymous(&rest) {
                return invalid(m, &rest);
            }
            ce::check_not_bool(m, &item)?;
            let v = config_imports::eval_option_nat(m, item.value().clone())?;
            Ok(lean_obj::Value::into_obj(config.with_step_limit(v)))
        }
        "config" => {
            if !ce::is_anonymous(&rest) {
                return invalid(m, &rest);
            }
            config_imports::eval_config(m, item.value().clone())
        }
        _ => invalid(m, &rest),
    }
}

/// `elabConfig.evalConfigItem`'s `set` as compiled (its `_lam_0`, untyped).
pub fn eval_config_item_lam_0(
    m: &mut lean_types::monad::TermM<'_>,
    config: lean_obj::Obj,
    item: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::util::init();
    eval_config_item_set(
        m,
        lean_obj::Value::from_obj(config),
        lean_obj::Value::from_obj(item),
    )
}

/// `elabConfig`'s error handler `EvalConfigItem.defaultOnErr (cfgType? := mkConst ``VCGen.Config)`
/// (its `_lam_0`, untyped).
pub fn elab_config_lam_0(
    m: &mut lean_types::monad::TermM<'_>,
    cfg: lean_obj::Obj,
    cfg_item: &lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    crate::util::init();
    let ty = lean_calls::lean::expr::mk_const(VCGEN_CONFIG.get().clone(), lean_types::List::nil());
    slean_elab::config_eval::basic::default_on_err(
        m,
        cfg,
        &<lean_types::init::prelude::Syntax as lean_obj::Value>::from_obj(cfg_item.clone()),
        Some(&ty),
    )
}

/// `elabConfig cfg init logExceptions`: `setConfig'` with `evalConfigItem`, the default error
/// handler and exceptions logged when asked and the tactic framework recovers.
pub fn elab_config(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: lean_types::init::prelude::Syntax,
    init: lean_types::lean_std::tactic::r#do::syntax::Config,
    log_exceptions: bool,
) -> Result<
    lean_types::lean_std::tactic::r#do::syntax::Config,
    lean_types::lean::exception::Exception,
> {
    use lean_types::lean::elab::tactic::basic::ContextApi as TacticContextApi;
    let log = log_exceptions && t.ctx().recover();
    let eval = config_imports::eval_config_item_pap();
    let on_err = config_imports::on_err_pap();
    let core = t.inner_mut().inner_mut().inner_mut();
    slean_elab::config_eval::basic::set_config_prime(
        core,
        lean_obj::Value::into_obj(eval),
        lean_obj::Value::into_obj(init),
        cfg,
        lean_obj::Value::into_obj(on_err),
        log,
    )
    .map(lean_obj::Value::from_obj)
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    pub fn elab_config(
        t: &mut lean_types::monad::TacticM<'_>,
        cfg: lean_types::init::prelude::Syntax,
        init: lean_types::lean_std::tactic::r#do::syntax::Config,
        log_exceptions: bool,
    ) -> Result<
        lean_types::lean_std::tactic::r#do::syntax::Config,
        lean_types::lean::exception::Exception,
    > {
        crate::util::init();
        super::elab_config(t, cfg, init, log_exceptions)
    }

    use super::*;

    pub fn known_jp_q(
        v: &mut DoVCGenM<'_>,
        jp: &lean_types::lean::expr::FVarId,
    ) -> MetaResult<
        lean_types::Option<lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo>,
    > {
        crate::util::init();
        Ok(lean_types::Option::from_option(super::known_jp_q(v, jp)))
    }

    pub fn mk_spec_context(
        t: &mut lean_types::monad::TacticM<'_>,
        opt_config: lean_types::init::prelude::Syntax,
        lemmas: &lean_types::init::prelude::Syntax,
        ignore_star_arg: bool,
    ) -> MetaResult<lean_types::lean::elab::tactic::r#do::vc_gen::basic::Context> {
        crate::util::init();
        super::mk_spec_context(t, &opt_config, lemmas, ignore_star_arg)
    }
    use lean_types::Option as LOption;

    pub fn burn_one(v: &mut DoVCGenM<'_>) -> MetaResult<()> {
        super::burn_one(v);
        Ok(())
    }

    pub fn add_sub_goal_as_vc(v: &mut DoVCGenM<'_>, goal: MVarId) -> MetaResult<()> {
        crate::util::init();
        super::add_sub_goal_as_vc(v, &goal)
    }

    pub fn emit_vc(v: &mut DoVCGenM<'_>, sub_goal: Expr, name: Name) -> MetaResult<Expr> {
        crate::util::init();
        super::emit_vc(v, &sub_goal, &name)
    }

    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    pub fn is_jp(n: &Name) -> bool {
        super::is_jp(n)
    }

    pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: Expr, res_ty: &Expr) -> MetaResult<Nat> {
        Ok(Nat::small(super::get_num_join_params(m, &join_ty, res_ty)?))
    }

    pub fn reduce_proj_beta_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::reduce_proj_beta_q(m, &e)?))
    }
}
