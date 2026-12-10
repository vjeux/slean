//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/DSimp.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `dsimp` arguments, methods and variants, and the sym-mode
//! `dsimp` tactic.
//!
//! The methods are the closures Lean's compiled code builds (its `addDSimpArgs` and
//! `mkDSimpDefaultMethods` lambdas); the state cache goes through DSimp's compiled
//! `HashMap` specializations.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::{Res, core, meta, throw_error};
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::grind::basic::{DSimpArgs, DSimpArgsApi};
use lean_types::lean::expr::FVarId;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;
use slean_core::m;
use slean_meta::basic::LocalDeclExt;
use slean_meta::basic::MetaOps;

slean_sym::name! {
    IDENT = "ident",
}

/// `elabDSimpArgs args?`: the local declarations to unfold, `*` (every local definition), and
/// the global declarations (definitions to unfold and `rfl`-theorems).
pub fn elab_d_simp_args(
    t: &mut GrindTacticM<'_>,
    args: &lean_types::Option<LArray<TSyntax>>,
) -> Res<DSimpArgs> {
    let Some(args) = args.get().cloned() else {
        return Ok(DSimpArgs::mk(LArray::new(), false, LArray::new()));
    };
    let mut fvar_ids: Vec<FVarId> = Vec::new();
    let mut zeta_delta_all = false;
    let mut decl_names: Vec<Name> = Vec::new();
    let lctx = meta(t).lctx().clone();
    for a in args.iter() {
        let raw = Syntax::from_obj(a.clone().into_obj());
        if &crate::runtime::stx_kind(&raw) == IDENT.get() {
            let id = slean_tactic::syntax::get_id(&raw);
            match lean_calls::lean::local_context::find_from_user_name_q(&lctx, &id).get() {
                Some(decl) => fvar_ids.push(decl.fvar_id().clone()),
                None => decl_names.push(
                    lean_calls::lean::reserved_name_action::realize_global_const_no_overload(
                        core(t),
                        raw,
                    )?,
                ),
            }
        } else {
            zeta_delta_all = true;
        }
    }
    if !fvar_ids.is_empty() && zeta_delta_all {
        return throw_error(
            t,
            m!("invalid `dsimp` arguments, local declarations and `*` have been provided"),
        );
    }
    Ok(DSimpArgs::mk(
        LArray::from_vec(fvar_ids),
        zeta_delta_all,
        LArray::from_vec(decl_names),
    ))
}

lean_obj::import! {
    pap fn add_d_simp_args_lam_0_pap(post: lean_obj::Obj, decls: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_addDSimpArgs___redArg___lam__0___boxed" / 13;
    pap fn add_d_simp_args_lam_1_pap(fvar_ids: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_addDSimpArgs___redArg___lam__1___boxed" / 13;
    pap fn add_d_simp_args_lam_2_pap(pre: lean_obj::Obj, f: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_addDSimpArgs___redArg___lam__2___boxed" / 13;
    pap fn add_d_simp_args_lam_3_pap(pre: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_addDSimpArgs___redArg___lam__3___boxed" / 12;
    pap fn mk_d_simp_default_methods_lam_0_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_mkDSimpDefaultMethods___redArg___lam__0___boxed" / 12;
    pap fn mk_d_simp_default_methods_lam_1_pap(f: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_mkDSimpDefaultMethods___redArg___lam__1___boxed" / 12;
    pap fn eval_ground_pap(config: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_evalGround___boxed" / 12;
    pap fn trivial_d_simproc_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_trivialDSimproc___boxed" / 11;
    pap fn dsimp_pap(e: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimp___boxed" / 11;
}

type DMethods = lean_types::lean::meta::sym::d_simp::d_simp_m::Methods;
type DConfig = lean_types::lean::meta::sym::d_simp::d_simp_m::Config;

/// `addDSimpArgs methods args`: `zetaDeltaAll` and the local definitions to unfold before, the
/// declarations to unfold or rewrite with after.
pub fn add_d_simp_args(
    t: &mut GrindTacticM<'_>,
    methods: DMethods,
    args: &DSimpArgs,
) -> Res<DMethods> {
    use lean_obj::Value;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::MethodsApi;
    let mut pre = methods.pre().clone();
    if args.zeta_delta_all() {
        pre = add_d_simp_args_lam_3_pap(pre).into_obj();
    }
    if !args.fvar_ids().is_empty() {
        let f = add_d_simp_args_lam_1_pap(args.fvar_ids().clone().into_obj());
        pre = add_d_simp_args_lam_2_pap(pre, f.into_obj()).into_obj();
    }
    let mut post = methods.post().clone();
    if !args.decl_names().is_empty() {
        let decls =
            lean_calls::lean::meta::sym::d_simp::rewrite::of_names(meta(t), args.decl_names())?;
        post = add_d_simp_args_lam_0_pap(post, decls.into_obj()).into_obj();
    }
    Ok(DMethods::mk(pre, post))
}

/// `mkDSimpDefaultMethods args`: `beta >> dsimpProj >> dsimpMatch` before, `evalGround` after,
/// then the arguments.
pub fn mk_d_simp_default_methods(t: &mut GrindTacticM<'_>, args: &DSimpArgs) -> Res<DMethods> {
    use lean_obj::Value;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::MethodsApi;
    let pre = mk_d_simp_default_methods_lam_1_pap(mk_d_simp_default_methods_lam_0_pap().into_obj());
    let post = eval_ground_pap(lean_obj::Obj::boxed(255));
    add_d_simp_args(t, DMethods::mk(pre.into_obj(), post.into_obj()), args)
}

/// `elabOptDSimproc stx?`: `trivialDSimproc` without one.
pub fn elab_opt_d_simproc(t: &mut GrindTacticM<'_>, stx: Option<Syntax>) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    match stx {
        None => Ok(trivial_d_simproc_pap().into_obj()),
        Some(stx) => crate::simproc_dsl::elab_sym_d_simproc(t, stx),
    }
}

/// `elabDSimpVariant variantName args`: the variant's methods (with the arguments) and
/// configuration (the default variant's for the anonymous name).
pub fn elab_d_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    args: &DSimpArgs,
) -> Res<(DMethods, DConfig)> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{ConfigApi, MethodsApi};
    use lean_types::lean::meta::sym::d_simp::variant::SymDSimpVariantApi;
    use slean_core::rt::core_m::CoreOps;
    if matches!(
        variant_name.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        let methods = mk_d_simp_default_methods(t, args)?;
        return Ok((methods, DConfig::mk(lean_obj::Nat::small(100_000), false)));
    }
    let env = core(t).env();
    let Some(v) =
        lean_calls::lean::meta::sym::d_simp::variant::get_sym_d_simp_variant_q(env, &variant_name)
            .get()
            .cloned()
    else {
        return throw_error(
            t,
            m!(
                "unknown Sym.dsimp variant `",
                slean_core::rt::message::of_name(&variant_name),
                "`"
            ),
        );
    };
    let pre = elab_opt_d_simproc(t, v.pre_q().get().cloned())?;
    let post = elab_opt_d_simproc(t, v.post_q().get().cloned())?;
    let methods = add_d_simp_args(t, DMethods::mk(pre, post), args)?;
    Ok((methods, v.config().clone()))
}

slean_sym::name! {
    K_SYM_D_SIMP = "Lean.Parser.Tactic.Grind.symDSimp",
    TRUE_INTRO = "True.intro",
}

/// `evalSymDSimp`: `dsimp variant? [args,*]?` in `sym =>` mode, the main goal's target replaced
/// by its definitional simplification (its dsimp state cached per variant and arguments).
pub fn eval_sym_d_simp(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::grind::basic::{
        CacheApi, DSimpCacheKey, DSimpCacheKeyApi, StateApi,
    };
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{
        ResultView, State as DState, StateApi as DStateApi,
    };
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    crate::basic::with_main_context(t, move |t| {
        crate::basic::ensure_sym(t)?;
        if &crate::runtime::stx_kind(&stx) != K_SYM_D_SIMP.get() {
            return slean_tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        let variant_opt = slean_tactic::syntax::arg(&stx, 1);
        let variant_name = if crate::runtime::stx_is_none(&variant_opt) {
            Name::anonymous()
        } else {
            slean_tactic::syntax::get_id(&slean_tactic::syntax::arg(&variant_opt, 0))
        };
        let args_opt = slean_tactic::syntax::arg(&stx, 2);
        let args_stx: lean_types::Option<LArray<TSyntax>> =
            if crate::runtime::stx_is_none(&args_opt) {
                lean_types::Option::none()
            } else {
                let xs: Vec<TSyntax> =
                    slean_tactic::syntax::args(&slean_tactic::syntax::arg(&args_opt, 1))
                        .iter()
                        .step_by(2)
                        .map(|s| TSyntax::from_obj(s.clone().into_obj()))
                        .collect();
                lean_types::Option::some(LArray::from_vec(xs))
            };
        let args = elab_d_simp_args(t, &args_stx)?;
        let cache_key = DSimpCacheKey::mk(variant_name.clone(), args.clone());
        let cache = crate::runtime::get(t).cache().clone();
        let dsimp_state = match lean_calls::lean::elab::tactic::grind::d_simp::dsimp_cache_get_q(
            cache.dsimp_state().as_obj(),
            cache_key.as_obj(),
        )
        .get()
        {
            Some(s) => DState::from_obj(s.clone()),
            None => {
                use lean_containers::PersistentHashMapExt;
                let phm = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                    Name,
                    lean_obj::Obj,
                >::empty();
                DState::mk(lean_obj::Nat::small(0), phm.into_obj())
            }
        };
        let (methods, config) = elab_d_simp_variant(t, variant_name, &args)?;
        let goal = crate::basic::get_main_goal(t)?;
        let mvar_id = goal.mvar_id().clone();
        let mv = mvar_id.clone();
        let res: lean_types::Prod<lean_types::lean::meta::sym::d_simp::d_simp_m::Result, DState> =
            crate::basic::lift_grind_m(t, move |g| {
                use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
                use lean_types::lean::metavar_context::MetavarDeclApi;
                let d = g.inner_mut().inner_mut().inner_mut().get_mvar_decl(&mv)?;
                let ctx = slean_core::rt::core_m::copy_of(g.inner().inner().inner().ctx())
                    .with_lctx(d.lctx().clone())
                    .with_local_instances(d.local_instances().clone());
                let mut g2 =
                    g.map_inner(|l| l.map_inner(|s| s.map_inner(|meta| meta.rebind(&ctx))));
                let target = lean_calls::lean::meta::tactic::util::get_type(
                    g2.inner_mut().inner_mut().inner_mut(),
                    mv.clone(),
                )?;
                lean_calls::lean::meta::sym::d_simp::d_simp_m::run(
                    g2.inner_mut().inner_mut(),
                    dsimp_pap(target.into_obj()).into_obj(),
                    methods,
                    config,
                    dsimp_state,
                )
            })?;
        let (result, dsimp_state) = (res.fst().clone(), res.snd().clone());
        let key = cache_key.clone();
        crate::runtime::modify(t, move |s| {
            let c = s.cache().clone();
            let m = lean_calls::lean::elab::tactic::grind::d_simp::dsimp_cache_insert(
                c.dsimp_state().clone().into_obj(),
                key.into_obj(),
                dsimp_state.into_obj(),
            );
            s.with_cache(c.with_dsimp_state(Value::from_obj(m)))
        });
        match result.view() {
            ResultView::Rfl { .. } => throw_error(t, m!("`Sym.dsimp` made no progress")),
            ResultView::Step { e_prime, .. } => {
                let target2 = e_prime.clone();
                if lean_calls::lean::expr::is_true(target2.clone()) {
                    let true_intro = lean_types::lean::expr::Expr::r#const(
                        TRUE_INTRO.get().clone(),
                        lean_types::List::nil(),
                    );
                    slean_tactic::calls::assign(meta(t), &mvar_id, true_intro);
                    crate::basic::replace_main_goal(t, lean_types::List::nil())
                } else {
                    use lean_types::lean::metavar_context::MetavarDeclApi;
                    let decl = meta(t).get_mvar_decl(&mvar_id)?;
                    let mvar_new = lean_calls::lean::meta::basic::mk_fresh_expr_m_var(
                        meta(t),
                        lean_types::Option::some(target2),
                        2,
                        decl.user_name().clone(),
                    )?;
                    slean_tactic::calls::assign(meta(t), &mvar_id, mvar_new.clone());
                    let lean_types::lean::expr::ExprView::Mvar { mvar_id: new_id } =
                        mvar_new.view()
                    else {
                        unreachable!("a fresh metavariable")
                    };
                    let new_id = new_id.clone();
                    crate::basic::replace_main_goal(
                        t,
                        lean_types::List::cons(goal.with_mvar_id(new_id), lean_types::List::nil()),
                    )
                }
            }
            _ => unreachable!("a DSimp result"),
        }
    })
}

/// The export of `addDSimpArgs`.
pub fn entry_add_d_simp_args(
    t: &mut GrindTacticM<'_>,
    methods: DMethods,
    args: DSimpArgs,
) -> Res<DMethods> {
    add_d_simp_args(t, methods, &args)
}

/// The export of `mkDSimpDefaultMethods`.
pub fn entry_mk_d_simp_default_methods(t: &mut GrindTacticM<'_>, args: DSimpArgs) -> Res<DMethods> {
    mk_d_simp_default_methods(t, &args)
}

/// The export of `elabOptDSimproc`.
pub fn entry_elab_opt_d_simproc(
    t: &mut GrindTacticM<'_>,
    stx: lean_types::Option<Syntax>,
) -> Res<lean_obj::Obj> {
    elab_opt_d_simproc(t, stx.get().cloned())
}

/// The export of `elabDSimpVariant`.
pub fn entry_elab_d_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    args: DSimpArgs,
) -> Res<lean_types::Prod<DMethods, DConfig>> {
    let (m, c) = elab_d_simp_variant(t, variant_name, &args)?;
    Ok(lean_types::Prod::new(m, c))
}
