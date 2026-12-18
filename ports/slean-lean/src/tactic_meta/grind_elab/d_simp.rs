//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/DSimp.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `dsimp` arguments, methods and variants, and the sym-mode
//! `dsimp` tactic.
//!
//! The methods are the closures Lean's compiled code builds (its `addDSimpArgs` and
//! `mkDSimpDefaultMethods` lambdas); the state cache goes through DSimp's compiled
//! `HashMap` specializations.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::meta::basic::LocalDeclExt;
use crate::meta::basic::MetaOps;
use crate::tactic_meta::grind_elab::runtime::{Res, core, meta, throw_error};
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::tactic::grind::basic::{DSimpArgs, DSimpArgsApi};
use lean_types::lean::expr::FVarId;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

crate::name! {
    IDENT = "ident",
}

/// `elabDSimpArgs args?`: the local declarations to unfold, `*` (every local definition), and
/// the global declarations (definitions to unfold and `rfl`-theorems).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.elabDSimpArgs",
    boxed
)]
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
        if &crate::tactic_meta::grind_elab::runtime::stx_kind(&raw) == IDENT.get() {
            let id = crate::tactic::syntax::get_id(&raw);
            match crate::data::vocab::local_context::find_from_user_name_q(&lctx, &id).get() {
                Some(decl) => fvar_ids.push(decl.fvar_id().clone()),
                None => {
                    let decl_name =
                        crate::meta::reserved_name_action::realize_global_const_no_overload(
                            core(t),
                            raw.clone(),
                        )?;
                    crate::tactic_meta::grind_elab::param::check_deprecated_at_unless_defn(
                        meta(t),
                        &raw,
                        &decl_name,
                    )?;
                    decl_names.push(decl_name);
                }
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
    pap fn dsimp_pap(e: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_dsimp___boxed" / 11;
    /// `trivialDSimproc` as a closure (its export below).
    pap fn trivial_d_simproc_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_DSimp_0__Lean_Elab_Tactic_Grind_trivialDSimproc___boxed" / 11;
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
    use crate::tactic_meta::grind_elab::d_simproc_dsl_builtin as b;
    use lean_obj::Value;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::MethodsApi;
    let mut pre = methods.pre().clone();
    if args.zeta_delta_all() {
        pre = b::d_simproc_and_then(pre, b::zeta_delta_all_pap().into_obj());
    }
    if !args.fvar_ids().is_empty() {
        let s = crate::data::vocab::expr_odb::fvar_id_set_of_array(args.fvar_ids());
        pre = b::d_simproc_and_then(pre, b::zeta_delta_pap(s.into_obj()).into_obj());
    }
    let mut post = methods.post().clone();

    if !args.decl_names().is_empty() {
        let decls = crate::sym::d_simp::rewrite::entry_decls_of_names(meta(t), args.decl_names())?;
        post = b::d_simproc_and_then(post, b::decls_to_d_simproc_pap(decls.into_obj()).into_obj());
    }

    let _ = (&t, &mut post);
    Ok(DMethods::mk(pre, post))
}

/// `mkDSimpDefaultMethods args`: `beta >> dsimpProj >> dsimpMatch` before, `evalGround` after,
/// then the arguments.
pub fn mk_d_simp_default_methods(t: &mut GrindTacticM<'_>, args: &DSimpArgs) -> Res<DMethods> {
    use crate::tactic_meta::grind_elab::d_simproc_dsl_builtin as b;
    use lean_obj::Value;
    let pre = b::d_simproc_and_then(
        b::beta_pap().into_obj(),
        b::d_simproc_and_then(
            b::dsimp_proj_pap().into_obj(),
            b::dsimp_match_pap().into_obj(),
        ),
    );
    let post = b::eval_ground_pap({
        use lean_types::lean::meta::sym::d_simp::eval_ground::{
            EvalStepConfig, EvalStepConfigApi as _,
        };
        // v4.37's `{}`: two fields (maxExponent 255, maxShiftLeft 65536), no longer a bare Nat.
        lean_obj::Value::into_obj(EvalStepConfig::mk(
            lean_obj::Nat::small(255),
            lean_obj::Nat::small(65536),
        ))
    });
    add_d_simp_args(t, DMethods::mk(pre, post.into_obj()), args)
}

/// `trivialDSimproc`: `fun _ => return .rfl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.trivialDSimproc",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn trivial_d_simproc(
    _d: &mut lean_types::monad::DSimpM<'_>,
    _e: &lean_types::lean::expr::Expr,
) -> Res<lean_types::lean::meta::sym::d_simp::d_simp_m::Result> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultApi};
    Ok(DResult::rfl(false))
}

/// `elabOptDSimproc stx?`: `trivialDSimproc` without one.
pub fn elab_opt_d_simproc(t: &mut GrindTacticM<'_>, stx: Option<Syntax>) -> Res<lean_obj::Obj> {
    match stx {
        None => Ok(lean_obj::Value::into_obj(trivial_d_simproc_pap())),
        Some(stx) => crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_d_simproc(t, stx),
    }
}

/// `elabDSimpVariant variantName args`: the variant's methods (with the arguments) and
/// configuration (the default variant's for the anonymous name).
pub fn elab_d_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    args: &DSimpArgs,
) -> Res<(DMethods, DConfig)> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{ConfigApi, MethodsApi};
    use lean_types::lean::meta::sym::d_simp::variant::SymDSimpVariantApi;
    if matches!(
        variant_name.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        let methods = mk_d_simp_default_methods(t, args)?;
        return Ok((methods, DConfig::mk(lean_obj::Nat::small(100_000), false)));
    }
    let env = core(t).env();
    let Some(v) = crate::sym::d_simp::variant::get_sym_d_simp_variant_q(env, &variant_name)
        .get()
        .cloned()
    else {
        return throw_error(
            t,
            m!(
                "unknown Sym.dsimp variant `",
                crate::core::rt::message::of_name(&variant_name),
                "`"
            ),
        );
    };
    let pre = elab_opt_d_simproc(t, v.pre_q().get().cloned())?;
    let post = elab_opt_d_simproc(t, v.post_q().get().cloned())?;
    let methods = add_d_simp_args(t, DMethods::mk(pre, post), args)?;
    Ok((methods, v.config().clone()))
}

crate::name! {
    K_SYM_D_SIMP = "Lean.Parser.Tactic.Grind.symDSimp",
    TRUE_INTRO = "True.intro",
}

/// `evalSymDSimp`: `dsimp variant? [args,*]?` in `sym =>` mode, the main goal's target replaced
/// by its definitional simplification (its dsimp state cached per variant and arguments).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symDSimp",
    decl = "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.evalSymDSimp",
    lean_src = "Lean/Elab/Tactic/Grind/DSimp.lean:72"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.evalSymDSimp",
    boxed
)]
pub fn eval_sym_d_simp(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::grind::basic::{
        CacheApi, DSimpCacheKey, DSimpCacheKeyApi, StateApi,
    };
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{
        ResultView, State as DState, StateApi as DStateApi,
    };
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        crate::tactic_meta::grind_elab::basic::ensure_sym(t)?;
        if &crate::tactic_meta::grind_elab::runtime::stx_kind(&stx) != K_SYM_D_SIMP.get() {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        let variant_opt = crate::tactic::syntax::arg(&stx, 1);
        let variant_name = if crate::tactic_meta::grind_elab::runtime::stx_is_none(&variant_opt) {
            Name::anonymous()
        } else {
            crate::tactic::syntax::get_id(&crate::tactic::syntax::arg(&variant_opt, 0))
        };
        let args_opt = crate::tactic::syntax::arg(&stx, 2);
        let args_stx: lean_types::Option<LArray<TSyntax>> =
            if crate::tactic_meta::grind_elab::runtime::stx_is_none(&args_opt) {
                lean_types::Option::none()
            } else {
                let xs: Vec<TSyntax> =
                    crate::tactic::syntax::args(&crate::tactic::syntax::arg(&args_opt, 1))
                        .iter()
                        .step_by(2)
                        .map(|s| TSyntax::from_obj(s.clone().into_obj()))
                        .collect();
                lean_types::Option::some(LArray::from_vec(xs))
            };
        let args = elab_d_simp_args(t, &args_stx)?;
        let cache_key = DSimpCacheKey::mk(variant_name.clone(), args.clone());
        let cache = crate::tactic_meta::grind_elab::runtime::get(t)
            .cache()
            .clone();
        let cached = {
            use slean_rt::containers::HashMapExt;
            cache.dsimp_state().get(&cache_key).cloned()
        };
        let dsimp_state = match cached {
            Some(s) => s,
            None => {
                use slean_rt::containers::PersistentHashMapExt;
                let phm = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
                    Name,
                    lean_obj::Obj,
                >::empty();
                // `{}`: no steps, and both caches empty.
                DState::mk(
                    lean_obj::Nat::small(0),
                    phm.clone().into_obj(),
                    phm.into_obj(),
                )
            }
        };
        let (methods, config) = elab_d_simp_variant(t, variant_name, &args)?;
        let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
        let mvar_id = goal.mvar_id().clone();
        let mv = mvar_id.clone();
        let res: lean_types::Prod<lean_types::lean::meta::sym::d_simp::d_simp_m::Result, DState> =
            ::lean_obj::retype(crate::tactic_meta::grind_elab::basic::lift_grind_m(
                t,
                move |g| {
                    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
                    use lean_types::lean::metavar_context::MetavarDeclApi;
                    let d = g.inner_mut().inner_mut().inner_mut().get_mvar_decl(&mv)?;
                    let ctx = crate::core::rt::core_m::copy_of(g.inner().inner().inner().ctx())
                        .with_lctx(d.lctx().clone())
                        .with_local_instances(d.local_instances().clone());
                    let mut g2 =
                        g.map_inner(|l| l.map_inner(|s| s.map_inner(|meta| meta.rebind(&ctx))));
                    let target = crate::tactic::meta::tactic::util::exports::get_type(
                        g2.inner_mut().inner_mut().inner_mut(),
                        mv.clone(),
                    )?;
                    crate::sym::d_simp::d_simp_m::entry_d_simp_m_run(
                        g2.inner_mut().inner_mut(),
                        dsimp_pap(target.into_obj()).into_obj(),
                        methods,
                        config,
                        dsimp_state,
                    )
                },
            )?);
        let (result, dsimp_state) = (res.fst().clone(), res.snd().clone());
        let key = cache_key.clone();
        // In place: the cache (field 3) and its `Std.HashMap` (field 3) taken out of the state.
        crate::tactic_meta::grind_elab::runtime::modify(t, move |s| {
            use crate::core::rt::fields::modify_field_as;
            use slean_rt::containers::HashMapExt;
            modify_field_as(
                s,
                3,
                |s| s.cache(),
                |c| modify_field_as(c, 3, |c| c.dsimp_state(), |m| m.insert(key, dsimp_state)),
            )
        });
        match result.view() {
            ResultView::Rfl { .. } => throw_error(t, m!("`Sym.dsimp` made no progress")),
            ResultView::Step { e_prime, .. } => {
                let target2 = e_prime.clone();
                if crate::data::vocab::expr2::is_true(target2.clone()) {
                    let true_intro = lean_types::lean::expr::Expr::r#const(
                        TRUE_INTRO.get().clone(),
                        lean_types::List::nil(),
                    );
                    crate::tactic::calls::assign(meta(t), &mvar_id, true_intro);
                    crate::tactic_meta::grind_elab::basic::replace_main_goal(
                        t,
                        lean_types::List::nil(),
                    )
                } else {
                    use lean_types::lean::metavar_context::MetavarDeclApi;
                    let decl = meta(t).get_mvar_decl(&mvar_id)?;
                    let mvar_new = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                        meta(t),
                        lean_types::Option::some(target2),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(2),
                        decl.user_name().clone(),
                    )?;
                    crate::tactic::calls::assign(meta(t), &mvar_id, mvar_new.clone());
                    let lean_types::lean::expr::ExprView::Mvar { mvar_id: new_id } =
                        mvar_new.view()
                    else {
                        unreachable!("a fresh metavariable")
                    };
                    let new_id = new_id.clone();
                    crate::tactic_meta::grind_elab::basic::replace_main_goal(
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
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.addDSimpArgs", boxed, red_arg(x0, x1, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_add_d_simp_args(
    t: &mut GrindTacticM<'_>,
    methods: DMethods,
    args: DSimpArgs,
) -> Res<DMethods> {
    add_d_simp_args(t, methods, &args)
}

/// The export of `mkDSimpDefaultMethods`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.mkDSimpDefaultMethods", boxed, red_arg(x0, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_mk_d_simp_default_methods(t: &mut GrindTacticM<'_>, args: DSimpArgs) -> Res<DMethods> {
    mk_d_simp_default_methods(t, &args)
}

/// The export of `elabOptDSimproc`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.elabOptDSimproc",
    boxed
)]
pub fn entry_elab_opt_d_simproc(
    t: &mut GrindTacticM<'_>,
    stx: lean_types::Option<Syntax>,
) -> Res<lean_obj::Obj> {
    elab_opt_d_simproc(t, stx.get().cloned())
}

/// The export of `elabDSimpVariant`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.DSimp.0.Lean.Elab.Tactic.Grind.elabDSimpVariant",
    boxed
)]
pub fn entry_elab_d_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    args: DSimpArgs,
) -> Res<lean_types::Prod<DMethods, DConfig>> {
    let (m, c) = elab_d_simp_variant(t, variant_name, &args)?;
    Ok(lean_types::Prod::new(m, c))
}
