//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.Main` (Lean/Meta/Tactic/Grind/Main.lean), the
//! `grind` driver: its extension states and parameters.
//!
//! `mkMethods` (tactic-meta track) builds its propagators as Rust closures. Not ported yet (the
//! compiled originals run): `GrindM.run`/`runAtGoal`, `mkGoalCore`, `mkResult`,
//! `checkUnusedActivations`, `traceEMatchDiagsCompact` and `main`.

use crate::core::rt::core_m::CoreOps as _;
use lean_obj::{LArray, Obj};
use lean_types::OptionApi as _;
use lean_types::init::grind::config::Config;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::grind::extension::{ExtensionState, ExtensionStateApi as _};
use lean_types::lean::meta::tactic::grind::main::{Params, ParamsApi as _};
use lean_types::monad::MetaM;
use slean_rt::containers::persistent_array::PersistentArrayExt as _;

type Res<T> = Result<T, Exception>;

/// `ext.getState env` for one of the `grind` attributes' extensions.
pub(crate) fn ext_state(
    ext: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
) -> ExtensionState {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_types::lean::meta::tactic::grind::extension::Entry,
        lean_types::lean::meta::tactic::grind::extension::Entry,
        ExtensionState,
    >::from_obj(ext.clone());
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    crate::core::rt::compat::scoped_ext_get_state(
        crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_EXTENSION_STATE
            .get(),
        &ext,
        env,
        &async_mode,
        false,
    )
}

/// `getDefaultExtensionState`: the default `[grind]` attribute's state.
pub fn get_default_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
    Ok(ext_state(
        crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT.get(),
        m.inner().env(),
    ))
}

/// `getOnlyExtensionState`: the default state's cases types, `funCC` and extensionality
/// theorems, without E-matching or injectivity theorems (`grind only`).
pub fn get_only_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
    let s = get_default_extension_state(m)?;
    Ok(ExtensionState::mk(
        s.cases_types().clone(),
        s.ext_thms().clone(),
        s.fun_cc().clone(),
        lean_types::lean::meta::tactic::grind::theorems::Theorems::from_obj(
            crate::grind::theorems::mk_empty().into_obj(),
        ),
        lean_types::lean::meta::tactic::grind::theorems::Theorems::from_obj(
            crate::grind::theorems::mk_empty().into_obj(),
        ),
    ))
}

/// `getLiaExtensions`: the `grind only` state and the `[lia]` attribute's.
pub fn get_lia_extensions(m: &mut MetaM<'_>) -> Res<LArray<ExtensionState>> {
    let only = get_only_extension_state(m)?;
    let lia = ext_state(
        crate::lean_globals::lean::meta::tactic::grind::attr::LIA_EXT.get(),
        m.inner().env(),
    );
    Ok(LArray::from_vec(vec![only, lia]))
}

/// `mkParams config extensions`.
pub fn mk_params(
    m: &mut MetaM<'_>,
    config: &Config,
    extensions: LArray<ExtensionState>,
) -> Res<Params> {
    let norm = crate::grind::simp_util::get_simp_context(m, config)?;
    let norm_procs = crate::grind::simp_util::get_simprocs(m)?;
    let sym_prios = crate::grind::e_match_theorem::get_global_symbol_priorities(m.inner_mut())?;
    let empty = || PersistentArray::<Obj>::empty().into_obj();
    // v4.37 added `identity := `grind` and `interactive := false` (spec 036 FR4).
    Ok(Params::mk(
        config.clone(),
        {
            use lean_types::init::prelude::{Name, NameApi as _};
            Name::str(Name::anonymous(), lean_obj::LString::new("grind"))
        },
        extensions,
        empty(),
        empty(),
        empty(),
        sym_prios,
        norm,
        norm_procs,
        lean_types::Option::none(),
        false,
    ))
}

/// `mkDefaultParams config`.
pub fn mk_default_params(m: &mut MetaM<'_>, config: &Config) -> Res<Params> {
    let s = get_default_extension_state(m)?;
    mk_params(m, config, LArray::from_vec(vec![s]))
}

/// `mkOnlyParams config`.
pub fn mk_only_params(m: &mut MetaM<'_>, config: &Config) -> Res<Params> {
    let s = get_only_extension_state(m)?;
    mk_params(m, config, LArray::from_vec(vec![s]))
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Grind.getDefaultExtensionState", boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
    pub fn get_default_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
        super::get_default_extension_state(m)
    }

    #[lean_obj::lean_export("Lean.Meta.Grind.getOnlyExtensionState", boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
    pub fn get_only_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
        super::get_only_extension_state(m)
    }

    #[lean_obj::lean_export("Lean.Meta.Grind.getLiaExtensions", boxed, red_arg(x3 borrowed, void), red_arg_boxed)]
    pub fn get_lia_extensions(m: &mut MetaM<'_>) -> Res<LArray<ExtensionState>> {
        super::get_lia_extensions(m)
    }

    #[lean_obj::lean_export("Lean.Meta.Grind.mkParams", boxed)]
    pub fn mk_params(
        m: &mut MetaM<'_>,
        config: Config,
        extensions: LArray<ExtensionState>,
    ) -> Res<Params> {
        super::mk_params(m, &config, extensions)
    }

    #[lean_obj::lean_export("Lean.Meta.Grind.mkDefaultParams", boxed)]
    pub fn mk_default_params(m: &mut MetaM<'_>, config: Config) -> Res<Params> {
        super::mk_default_params(m, &config)
    }

    #[lean_obj::lean_export("Lean.Meta.Grind.mkOnlyParams", boxed)]
    pub fn mk_only_params(m: &mut MetaM<'_>, config: Config) -> Res<Params> {
        super::mk_only_params(m, &config)
    }
}

// ---------------------------------------------------------------------------------------------
// `mkMethods` (tactic-meta track).

/// `propagateUp e`: the structural upward propagators, then (for an application of a constant)
/// the projection and constructor-index ones and the `[grind_propagator ↑]` ones of its head.
fn propagate_up(
    g: &mut lean_types::monad::GoalM<'_>,
    up: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::init::prelude::Name,
        lean_types::List<Obj>,
    >,
    e: &lean_types::lean::expr::Expr,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::HashMapExt as _;
    crate::grind::forall_prop::propagate_forall_prop_up(g, e.clone())?;
    crate::grind::refl_cmp::propagate_refl_cmp(g, e.clone())?;
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(());
    };
    crate::grind::proj::propagate_proj_eq(g, e.clone())?;
    crate::grind::ctor_idx::propagate_ctor_idx_up(g, e.clone())?;
    if let Some(props) = up.get(decl_name) {
        run_propagators(g, props, e)?;
    }
    Ok(())
}

/// `propagateDown e`: the structural downward propagators, then the `[grind_propagator ↓]` ones
/// of the application's head.
fn propagate_down(
    g: &mut lean_types::monad::GoalM<'_>,
    down: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_types::init::prelude::Name,
        lean_types::List<Obj>,
    >,
    e: &lean_types::lean::expr::Expr,
) -> crate::grind::handles::Res<()> {
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::HashMapExt as _;
    crate::grind::forall_prop::propagate_forall_prop_down(g, e.clone())?;
    crate::grind::refl_cmp::propagate_lawful_eq_cmp(g, e.clone())?;
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(());
    };
    if let Some(props) = down.get(decl_name) {
        run_propagators(g, props, e)?;
    }
    Ok(())
}

/// `props.forM fun prop => prop e`.
fn run_propagators(
    g: &mut lean_types::monad::GoalM<'_>,
    props: &lean_types::List<Obj>,
    e: &lean_types::lean::expr::Expr,
) -> crate::grind::handles::Res<()> {
    use lean_obj::Value as _;
    use lean_types::prelude::*;
    for p in props.iter() {
        lean_obj::closure::Closure::cast_ref(p)
            .call(g, vec![e.clone().into_obj()])
            .map_err(Exception::from_obj)?;
    }
    Ok(())
}

/// `mkMethods evalTactic?`: the propagators over the built-in `[grind_propagator]` registry as it
/// is now, and the tactic evaluator (`EvalTactic.skip`, returning the goal, by default). The
/// closures live in `GrindM`'s context for one run, never in the environment.
#[lean_obj::lean_export("Lean.Meta.Grind.mkMethods", boxed, red_arg(x0, void), red_arg_boxed)]
pub fn mk_methods(
    _c: &mut lean_types::monad::CoreM<'_>,
    eval_tactic_q: lean_types::Option<Obj>,
) -> crate::grind::handles::Res<lean_types::lean::meta::tactic::grind::types::Methods> {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::lean::meta::tactic::grind::propagator_attr::BuiltinPropagators;
    use lean_types::lean::meta::tactic::grind::types::Methods;
    use lean_types::prelude::*;
    let builtin: BuiltinPropagators = lean_obj::monad::LeanRef::<BuiltinPropagators>::new(
        crate::lean_globals::lean::meta::tactic::grind::propagator_attr::BUILTIN_PROPAGATORS_REF
            .get()
            .clone(),
    )
    .expect("builtinPropagatorsRef: an IO.Ref")
    .get();
    let up_map = lean_obj::Shared::new(builtin.up().clone());
    let down_map = lean_obj::Shared::new(builtin.down().clone());
    let up = Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(1, move |g, mut args| {
        let e = lean_types::lean::expr::Expr::from_obj(args.pop().expect("one argument"));
        propagate_up(g, up_map.get(), &e)
            .map(|()| Obj::boxed(0))
            .map_err(|ex| ex.into_obj())
    });
    let down = Closure::from_monadic_fn::<lean_types::monad::GoalFamily>(1, move |g, mut args| {
        let e = lean_types::lean::expr::Expr::from_obj(args.pop().expect("one argument"));
        propagate_down(g, down_map.get(), &e)
            .map(|()| Obj::boxed(0))
            .map_err(|ex| ex.into_obj())
    });
    let eval_tactic = match eval_tactic_q.get() {
        Some(f) => f.clone(),
        // `EvalTactic.skip`: `fun goal _ => return [goal]`.
        None => Closure::from_monadic_fn::<lean_types::monad::GrindFamily>(2, |_g, args| {
            let goal = args.into_iter().next().expect("two arguments");
            Ok(lean_types::List::cons(goal, lean_types::List::nil()).into_obj())
        })
        .into_obj(),
    };
    Ok(Methods::mk(up.into_obj(), down.into_obj(), eval_tactic))
}
