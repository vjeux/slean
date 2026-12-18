//! `Lean.Elab.Tactic.Do.VCGen.Basic` (`Lean/Elab/Tactic/Do/VCGen/Basic.lean`): the legacy
//! `mvcgen`'s `VCGenM` and its helpers: fuel, verification conditions, shareable `let`s, join
//! points and projection/beta reduction.
//!
//! Stays compiled: the initializers (trace classes, the `mvcgen.warning` option), the derived
//! `DecidableEq Fuel`, `elabConfig` (`declare_config_elab`), the join-point map accessors
//! (`withJP`, `knownJP?`, over a `TreeMap`), the monad-generic `withLocalSpecs`, the `MonadLift`
//! instance, `mkSpecContext` (built from a `simp` syntax quotation), and the `α`-polymorphic
//! combinators `ifOutOfFuel`, `liftSimpM` and `withLetDeclShared`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic_do::util::{get_app_fn, has_macro_scopes, is_app_of, mk_app_n};
use crate::tactic_do_name;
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

tactic_do_name! {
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
    let decls = crate::data::data::persistent_array::to_array(lctx.decls());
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
    m.set_mctx(crate::data::vocab::metavar_context::modify_expr_mvar_lctx(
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
    if crate::tactic_do::do_::attr::exports::is_spec_invariant_type(env, &ty) {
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
    add_sub_goal_as_vc(v, &crate::tactic_do::util::mvar_id_bang(&m))?;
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

/// `({} : VCGen.Config)`: the defaults of `Std/Tactic/Do/Syntax.lean`, in declaration order.
pub fn default_config() -> lean_types::lean_std::tactic::r#do::syntax::Config {
    use lean_types::lean_std::tactic::r#do::syntax::{Config, ConfigApi as _};
    Config::mk(
        true,                          // trivial
        true,                          // leave
        true,                          // elimLets
        false,                         // jp
        lean_types::Option::none(),    // stepLimit
        true,                          // errorOnMissingSpec
        false,                         // debug
        true,                          // internalize
        true,                          // simp
        lean_obj::Nat::small(100_000), // simpMaxSteps
        lean_obj::Nat::small(2),       // simpMaxDischargeDepth
    )
}

/// `isJP n`: whether `n` names a `do` join point.
pub fn is_jp(n: &Name) -> bool {
    crate::tactic_do::util::name_eq(
        &slean_init::core_data::init::prelude::name_erase_macro_scopes(n),
        DO_JP.get(),
    )
}

/// `getNumJoinParams joinTy resTy`: the number of parameters of a join point of type `joinTy`
/// returning `resTy`.
pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: &Expr, res_ty: &Expr) -> MetaResult<usize> {
    if let ExprView::Mdata { .. } = join_ty.view() {
        return get_num_join_params(m, &crate::tactic_do::util::consume_mdata(join_ty), res_ty);
    }
    if calls::expr_eqv(join_ty, res_ty) {
        return Ok(0);
    }
    if let ExprView::ForallE { .. } = join_ty.view() {
        let body = match crate::tactic_do::util::consume_mdata(join_ty).view() {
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
    let mut v = crate::tactic_do::util::get_app_args(e);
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
            let e2 = crate::tactic_do::util::beta_rev(f.clone(), &rargs);
            let f2 = get_app_fn(&e2).clone();
            let r2 = get_app_rev_args(&e2);
            reduce_proj_beta_go(m, Some(e2), f2, r2)
        }
        ExprView::Const { decl_name, .. } => {
            let env = m.env();
            let s = crate::core::proj_fns::get_projection_structure_name_q(env, decl_name.clone());
            match s.get() {
                // only reduce fst and snd for now
                Some(n) if crate::tactic_do::util::name_eq(n, PROD.get()) => {
                    match crate::meta::whnf::unfold_definition_q(m, &mk_app_rev(&f, &rargs), false)?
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
        ExprView::Proj { .. } => match crate::meta::whnf::reduce_proj_q(m, &f)? {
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

tactic_do_name! {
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
    let info = slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
    let ident = |s: &str, n: &Name| {
        Syntax::ident(
            info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(s),
            ),
            slean_init::core_data::init::prelude::add_macro_scope(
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
    let sep = slean_init::core_data::init::meta::defs::sep_array_of_elems(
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
    use crate::tactic::runtime::TacticOps;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
    use lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheoremApi;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
        Context as DoContext, ContextApi as DoContextApi,
    };
    use lean_types::lean::elab::tactic::simp::MkSimpContextResultApi;
    let config = crate::tactic_do::do_::vc_gen::basic::exports::elab_config(
        t,
        opt_config.clone(),
        default_config(),
        true,
    )?;
    let mut spec_thms = crate::tactic_do::do_::attr::do_get_spec_theorems(meta_t(t).inner_mut());
    let mut simp_stuff: Vec<Syntax> = Vec::new();
    let mut star_arg = false;
    let prio = Nat::small(1000);
    for a in slean_init::core_data::init::meta::defs::syntax_get_sep_args(
        &crate::tactic_do::util::arg(lemmas, 1),
    )
    .iter()
    {
        let kind = slean_init::core_data::init::prelude::syntax_get_kind(a.clone());
        if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_ERASE.get()) {
            let erased = t.try_catch_restore(
                |t| {
                    let id = crate::tactic_do::util::arg(a, 1);
                    let local = crate::elab::term::term_elab_m::is_local_ident_q(term_t(t), id.clone())?;
                    let thm = match local.get() {
                        Some(e) => {
                            let fvar_id = crate::data::vocab::expr::fvar_id_bang(e);
                            crate::tactic_do::do_::attr::do_mk_spec_theorem_from_local(meta_t(t), &fvar_id, &prio)?
                        }
                        None => {
                            let r = t.observing(|t| {
                                crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                                    meta_t(t).inner_mut(),
                                    id.clone(),
                                    lean_types::Option::none(),
                                )
                            })?;
                            match r {
                                Some(decl_name) => {
                                    crate::tactic_do::do_::attr::do_mk_spec_theorem_from_const(meta_t(t), &decl_name, &prio)?
                                }
                                None => {
                                    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
                                        &slean_init::core_data::init::prelude::syntax_get_id(&id),
                                    );
                                    return crate::tactic::runtime::TacticCtxOps::with_ref_tactic(t, &id, |t| {
                                        crate::core::rt::monad_env::throw_unknown_constant(t, n)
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
                    spec_thms =
                        crate::tactic_do::do_::attr::do_spec_theorems_erase(spec_thms, proof);
                }
                None => simp_stuff.push(a.clone()),
            }
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_LEMMA.get()) {
            if !(slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(a, 0),
            ) && slean_init::core_data::init::meta::defs::syntax_is_none(
                &crate::tactic_do::util::arg(a, 1),
            )) {
                simp_stuff.push(a.clone());
                continue;
            }
            let term = crate::tactic_do::util::arg(a, 2);
            // `Term.resolveId? term (withInfo := true) <|> Term.elabCDotFunctionAlias? ⟨term⟩`
            let saved = crate::meta::basic_state::exports::save_state(meta_t(t))?;
            let resolved = match crate::elab::term::term_elab_m::resolve_id_q(
                term_t(t),
                term.clone(),
                lean_obj::LString::new("term"),
                true,
            ) {
                Ok(r) => r,
                Err(e) => {
                    if crate::env::exception::is_interrupt(&e)
                        || crate::env::core_m::is_runtime(e.clone())
                    {
                        return Err(e);
                    }
                    crate::meta::basic_state::exports::saved_state_restore(meta_t(t), saved)?;
                    crate::elab::builtin_notation::elab_cdot_function_alias_q(
                        term_t(t),
                        TSyntax::mk(term.clone()),
                    )?
                }
            };
            match resolved.get().map(|e| e.view()) {
                Some(ExprView::Const { decl_name, .. }) => {
                    let decl_name = decl_name.clone();
                    let _info = crate::core::rt::monad_env::get_const_info(t, decl_name.clone())?;
                    let thm = t.try_catch_restore(
                        |t| {
                            crate::tactic_do::do_::attr::do_mk_spec_theorem_from_const(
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
                            spec_thms =
                                crate::tactic_do::do_::attr::do_spec_theorems_insert(spec_thms, thm)
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                Some(ExprView::Fvar { fvar_id }) => {
                    let fvar_id = fvar_id.clone();
                    let _decl = crate::meta::meta_basic::exports::get_fvar_local_decl(
                        meta_t(t),
                        &Expr::fvar(fvar_id.clone()),
                    )?;
                    let thm = t.try_catch_restore(
                        |t| {
                            crate::tactic_do::do_::attr::do_mk_spec_theorem_from_local(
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
                            spec_thms =
                                crate::tactic_do::do_::attr::do_spec_theorems_insert(spec_thms, thm)
                        }
                        None => simp_stuff.push(a.clone()),
                    }
                }
                _ => {
                    return crate::tactic::runtime::TacticCtxOps::with_ref_tactic(t, &term, |t| {
                        throw_error(
                            meta_t(t),
                            m!(
                                "Could not resolve spec theorem `",
                                crate::data::vocab::message_format::of_syntax(term.clone()),
                                "`"
                            ),
                        )
                    });
                }
            }
        } else if crate::tactic_do::util::name_eq(&kind, KIND_SIMP_STAR.get()) {
            star_arg = true;
            simp_stuff.push(a.clone());
        } else {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
    }
    let stx = mk_simp_call_stx(t, &simp_stuff);
    let simp_theorems = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |c, _| {
        crate::tactic_do::do_::attr::get_spec_simp_theorems(c)
            .map(lean_obj::Value::into_obj)
            .map_err(lean_obj::Value::into_obj)
    });
    let res = crate::tactic::elab::tactic::simp::exports::mk_simp_context(
        t,
        &stx,
        false,
        lean_types::lean::elab::tactic::simp::SimpKind::from_repr(0),
        ignore_star_arg,
        lean_obj::Value::into_obj(simp_theorems),
    )?;
    if star_arg && !ignore_star_arg {
        let fvars = crate::tactic::meta::tactic::util::get_prop_hyps(meta_t(t))?;
        for fvar in fvars.iter() {
            use lean_types::lean::elab::tactic::r#do::attr::{
                DoSpecAttrSpecProof, DoSpecAttrSpecProofApi,
            };
            if crate::tactic_do::do_::attr::do_spec_theorems_is_erased(
                &spec_thms,
                &DoSpecAttrSpecProof::local(fvar.clone()),
            ) {
                continue;
            }
            let thm = t.try_catch_restore(
                |t| {
                    crate::tactic_do::do_::attr::do_mk_spec_theorem_from_local(
                        meta_t(t),
                        fvar,
                        &prio,
                    )
                    .map(Some)
                },
                |_t, _e| Ok(None),
            )?;
            if let Some(thm) = thm {
                spec_thms = crate::tactic_do::do_::attr::do_spec_theorems_insert(spec_thms, thm);
            }
        }
    }
    let lctx = meta_t(t).ctx().lctx().clone();
    let initial_ctx_size = crate::data::vocab::local_context::num_indices(lctx);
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
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{
        ContextApi as DContextApi, JumpSiteInfo,
    };
    use lean_types::lean::expr::FVarIdApi;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::tree_map::TreeMapExt;
    let jps: TreeMap<lean_types::lean::expr::FVarId, JumpSiteInfo> =
        lean_obj::Value::from_obj(v.ctx().jps().clone());
    jps.get(
        |a: &lean_types::lean::expr::FVarId, b: &lean_types::lean::expr::FVarId| {
            slean_rt::containers::name::quick_cmp(a.name(), b.name())
        },
        jp,
    )
    .cloned()
}

// `declare_config_elab elabConfig VCGen.Config` (Lean/Elab/ConfigEval/Builtins.lean
// `mkElabConfigCmd`): the shared configuration elaborator (slean-elab's config_eval engine, spec 002
// FR20) over lean-derive's descriptor of `VCGen.Config`.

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
    let core = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        core,
        &<lean_types::lean_std::tactic::r#do::syntax::Config as lean_types::derive_config::LeanConfigTy>::TY,
        &crate::elab::config_eval::engine::View::default(),
        cfg,
        lean_obj::Value::into_obj(init),
        log,
    )
    .map(lean_obj::Value::from_obj)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
/// `liftSimpM x`: `x` run at `Simp.mkDefaultMethodsCore ctx.simprocs` and the context's simp
/// context, from the state's simp state, which it then replaces (an exception propagates before
/// the state is set, as `StateRefT.run` and `set` order it).
pub fn lift_simp_m(
    v: &mut DoVCGenM<'_>,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{ContextApi as _, StateApi as _};
    let simp_ctx = v.ctx().simp_ctx().clone();
    let simprocs = v.ctx().simprocs().clone();
    let s0 = v.with_state(|s| s.simp_state().clone());
    let methods = crate::simp::rewrite::exports::mk_default_methods_core(simprocs);
    let m: &mut MetaM<'_> = v.inner_mut();
    let (r, s1) = lean_obj::monad::Layer::run(&simp_ctx, s0, m.reborrow(), |layer| {
        let mut sm = lean_obj::monad::ReaderLayer::new(&methods, layer.reborrow());
        lean_obj::closure::Closure::cast_ref(&x)
            .call(&mut sm, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    });
    let a = r?;
    v.state().update(|s| s.with_simp_state(s1));
    Ok(a)
}

pub mod exports {
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.elabConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn elab_config(
        t: &mut lean_types::monad::TacticM<'_>,
        cfg: lean_types::init::prelude::Syntax,
        init: lean_types::lean_std::tactic::r#do::syntax::Config,
        log_exceptions: bool,
    ) -> Result<
        lean_types::lean_std::tactic::r#do::syntax::Config,
        lean_types::lean::exception::Exception,
    > {
        crate::tactic_do::util::init();
        super::elab_config(t, cfg, init, log_exceptions)
    }

    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.knownJP?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn known_jp_q(
        v: &mut DoVCGenM<'_>,
        jp: &lean_types::lean::expr::FVarId,
    ) -> MetaResult<
        lean_types::Option<lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo>,
    > {
        crate::tactic_do::util::init();
        Ok(lean_types::Option::from_option(super::known_jp_q(v, jp)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.mkSpecContext", boxed)]
    pub fn mk_spec_context(
        t: &mut lean_types::monad::TacticM<'_>,
        opt_config: lean_types::init::prelude::Syntax,
        lemmas: &lean_types::init::prelude::Syntax,
        ignore_star_arg: bool,
    ) -> MetaResult<lean_types::lean::elab::tactic::r#do::vc_gen::basic::Context> {
        crate::tactic_do::util::init();
        super::mk_spec_context(t, &opt_config, lemmas, ignore_star_arg)
    }
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.liftSimpM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn lift_simp_m(
        v: &mut DoVCGenM<'_>,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        super::lift_simp_m(v, x)
    }

    /// `instMonadLiftSimpMVCGenM`'s `monadLift x` (`_lam_0`): `liftSimpM x`.
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.instMonadLiftSimpMVCGenM._lam_0", erased = [0], via = "Lean.Elab.Tactic.Do.VCGenM", boxed)]
    pub fn monad_lift_simp_m(
        v: &mut DoVCGenM<'_>,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        crate::tactic_do::util::init();
        super::lift_simp_m(v, x)
    }

    /// `withJP jp info k` (`ReaderT.adapt`: `k` with `jp ↦ info` added to the context's join
    /// points).
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.withJP", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_jp(
        v: &mut DoVCGenM<'_>,
        jp: lean_types::lean::expr::FVarId,
        info: lean_types::lean::elab::tactic::r#do::vc_gen::basic::JumpSiteInfo,
        k: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        use lean_obj::Value as _;
        use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{ContextApi as _, JumpSiteInfo};
        use lean_types::lean::expr::{FVarId, FVarIdApi as _};
        use lean_types::lean_std::data::tree_map::basic::TreeMap;
        use slean_rt::containers::tree_map::TreeMapExt as _;
        let ctx = v.ctx().clone();
        let jps = TreeMap::<FVarId, JumpSiteInfo>::from_obj(ctx.jps().clone()).insert(
            |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name()),
            jp,
            info,
        );
        let ctx = ctx.with_jps(jps.into_obj());
        let k = lean_obj::closure::Closure::from_obj(k);
        v.with_ctx(&ctx, |v| {
            k.call(v, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.burnOne", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn burn_one(v: &mut DoVCGenM<'_>) -> MetaResult<()> {
        super::burn_one(v);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.addSubGoalAsVC", boxed)]
    pub fn add_sub_goal_as_vc(v: &mut DoVCGenM<'_>, goal: MVarId) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::add_sub_goal_as_vc(v, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.emitVC", boxed)]
    pub fn emit_vc(v: &mut DoVCGenM<'_>, sub_goal: Expr, name: Name) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::emit_vc(v, &sub_goal, &name)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.isDuplicable", boxed)]
    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.isJP", boxed)]
    pub fn is_jp(n: &Name) -> bool {
        super::is_jp(n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.getNumJoinParams", boxed)]
    pub fn get_num_join_params(m: &mut MetaM<'_>, join_ty: Expr, res_ty: &Expr) -> MetaResult<Nat> {
        Ok(Nat::small(super::get_num_join_params(m, &join_ty, res_ty)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.reduceProjBeta?", boxed)]
    pub fn reduce_proj_beta_q(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::reduce_proj_beta_q(m, &e)?))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr6";
        pap fn p_l_lean_elab_tactic_do_instmonadliftsimpmvcgenm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_Do_instMonadLiftSimpMVCGenM___lam__0___boxed" / 9;
        pap fn p_l_private_lean_elab_tactic_do_vcgen_basic_0_lean_elab_tactic_do_instevalexprconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Do_VCGen_Basic_0__Lean_Elab_Tactic_Do_instEvalExprConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.Do.instMonadLiftSimpMVCGenM", module = "Lean.Elab.Tactic.Do.VCGen.Basic")] pub c_l_lean_elab_tactic_do_instmonadliftsimpmvcgenm "Lean.Elab.Tactic.Do.instMonadLiftSimpMVCGenM" = { obj(p_l_lean_elab_tactic_do_instmonadliftsimpmvcgenm_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.instEvalExprConfig", module = "Lean.Elab.Tactic.Do.VCGen.Basic")] pub c_l_private_lean_elab_tactic_do_vcgen_basic_0_lean_elab_tactic_do_instevalexprconfig "_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.instEvalExprConfig" = {
        let v1960_x_1 = boxed(0);
        let v1964_x_1 = s("Config");
        let v1964_x_2 = s("VCGen");
        let v1964_x_3 = s("Do");
        let v1964_x_4 = s("Tactic");
        let v1964_x_5 = s("Elab");
        let v1964_x_6 = s("Lean");
        let v1960_x_2 = f_l_lean_name_mkstr6(v1964_x_6.clone(), v1964_x_5.clone(), v1964_x_4.clone(), v1964_x_3.clone(), v1964_x_2.clone(), v1964_x_1.clone());
        let v1961_x_1 = f_l_lean_expr_const_override(v1960_x_2.clone(), v1960_x_1.clone());
        let v1962_x_1 = ctor(1, [v1961_x_1.clone()], 0).finish();
        let v1962_x_2 = obj(p_l_private_lean_elab_tactic_do_vcgen_basic_0_lean_elab_tactic_do_instevalexprconfig_evalexpr_boxed_0());
        ctor(0, [v1962_x_2.clone(), v1962_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.elabConfig.evalConfigItem", module = "Lean.Elab.Tactic.Do.VCGen.Basic")] pub c_l_vcgen_evalconfigitem "_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.elabConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::lean_std::tactic::r#do::syntax::Config as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
