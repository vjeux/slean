//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Classical` (Lean/Elab/Tactic/Classical.lean): the
//! `classical` tactic.
//!
//! `evalClassical` runs `classical` at `TacticM` in Rust (with slean-tactic's
//! `withSaveInfoContext` and `withNarrowedArgTacticReuse`); the generic `classical` (any monad,
//! through its dictionaries) is ported for compiled callers.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::{TacticFamily, TacticM};

type Res<T> = Result<T, Exception>;

/// `evalClassical stx`: `classical <| withSaveInfoContext <| Term.withNarrowedArgTacticReuse
/// (argIdx := 1) evalTactic stx`.
pub fn eval_classical(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    classical_tactic(t, |t| {
        crate::tactic::elab::tactic::basic::with_save_info_context(t, |t| {
            let eval = Closure::from_monadic_fn::<TacticFamily>(1, |t, args| {
                crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(
                    t,
                    Syntax::from_obj(args[0].clone()),
                )
                .map_err(Value::into_obj)
            });
            crate::tactic::elab::tactic::builtin_tactic::with_narrowed_arg_tactic_reuse(
                t,
                1,
                eval.into_obj(),
                stx,
            )
        })
    })
}

/// `classical t` at `TacticM`: the instance extension's scope pushed (`modifyEnv`, MetaM's: the
/// Meta cache reset), `Classical.propDecidable` added as a local instance of priority 10, then
/// `t`, the scope popped afterwards whether `t` failed or not (`try … finally`).
fn classical_tactic<R>(t: &mut TacticM<'_>, k: impl FnOnce(&mut TacticM<'_>) -> Res<R>) -> Res<R> {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let ext = || {
        ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
            crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION
                .get()
                .clone(),
        )
    };
    crate::meta::imports::meta_modify_env(t.inner_mut().inner_mut(), |env| {
        crate::env::scoped_env_extension::push_scope(ext(), env)
    });
    crate::meta::instances::exports::add_instance(
        t.inner_mut().inner_mut(),
        N_PROP_DECIDABLE.get().clone(),
        lean_types::lean::attributes::AttributeKind::Local,
        Nat::small(10),
    )?;
    let r = k(t);
    crate::meta::imports::meta_modify_env(t.inner_mut().inner_mut(), |env| {
        crate::env::scoped_env_extension::pop_scope(ext(), env)
    });
    r
}

crate::name! {
    N_PROP_DECIDABLE = "Classical.propDecidable",
}

/// `modifyEnv f` through the `MonadEnv` dictionary, `f` the instance extension's
/// `pushScope`/`popScope`.
fn modify_instance_scope(menv: &lean_types::lean::environment::MonadEnv<Obj>, push: bool) -> Obj {
    use lean_types::lean::environment::{LeanEnvironment, MonadEnvApi};
    let f = Closure::from_fn(1, move |mut args| {
        use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
        let ext = ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
            crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION
                .get()
                .clone(),
        );
        let env = LeanEnvironment::from_obj(args.pop().expect("one argument"));
        let env = if push {
            crate::env::scoped_env_extension::push_scope(ext, env)
        } else {
            crate::env::scoped_env_extension::pop_scope(ext, env)
        };
        env.into_obj()
    });
    Closure::from_obj(menv.modify_env().clone()).apply(vec![f.into_obj()])
}

/// `classical t` at any monad (`[Monad m] [MonadEnv m] [MonadFinally m] [MonadLiftT MetaM m]`):
/// the binds compiled Lean runs, `modifyEnv pushScope >>= fun _ => liftM (addInstance …) >>=
/// fun _ => (·.1) <$> tryFinally' t (fun _ => modifyEnv popScope)`.
pub fn classical(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    finally: Obj,
    lift: Obj,
    t: Obj,
) -> Obj {
    use crate::tactic::generic::Monad;
    use lean_types::prelude::*;
    let m = Monad(monad.clone());
    let push = modify_instance_scope(&menv, true);
    let caps = vec![monad.into_obj(), menv.into_obj(), finally, lift, t];
    m.bind_with(push, caps, |c, _| {
        let m = Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone()));
        // `Meta.addInstance ``Classical.propDecidable .local 10`, lifted to `m`.
        let add = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, |meta, _| {
            crate::meta::instances::exports::add_instance(
                meta,
                N_PROP_DECIDABLE.get().clone(),
                lean_types::lean::attributes::AttributeKind::Local,
                Nat::small(10),
            )
            .map(|()| Obj::boxed(0))
            .map_err(|e| e.into_obj())
        });
        let lifted = Closure::from_obj(c[3].clone()).apply(vec![Obj::boxed(0), add.into_obj()]);
        m.bind_with(lifted, c.to_vec(), |c, _| {
            let m = Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone()));
            let menv = lean_types::lean::environment::MonadEnv::from_obj(c[1].clone());
            let pop = modify_instance_scope(&menv, false);
            let fin = Closure::from_fn_with(vec![pop], 1, |c, _| c[0].clone());
            let y = Closure::from_obj(c[2].clone()).apply(vec![
                Obj::boxed(0),
                Obj::boxed(0),
                c[4].clone(),
                fin.into_obj(),
            ]);
            m.map_with(y, Vec::new(), |_, p| {
                lean_types::Prod::<Obj, Obj>::from_obj(p).fst().clone()
            })
        })
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.classical",
        decl = "Lean.Elab.Tactic.evalClassical",
        lean_src = "Lean/Elab/Tactic/Classical.lean:32"
    )]
    #[lean_obj::builtin_registrar(
        "Lean.Elab.addBuiltinIncrementalElab",
        names = "Lean.Elab.Tactic.evalClassical",
        decl = "Lean.Elab.Tactic.evalClassical",
        lean_src = "Lean/Elab/Tactic/Classical.lean:32",
        ordinal = "1"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalClassical", boxed)]
    pub fn eval_classical(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_classical(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.classical", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn classical(
        monad: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        finally: lean_types::init::control::except::MonadFinally<Obj>,
        lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
        t: Obj,
    ) -> Obj {
        super::classical(monad, menv, finally.into_obj(), lift.into_obj(), t)
    }
}
