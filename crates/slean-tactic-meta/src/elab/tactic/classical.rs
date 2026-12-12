//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Classical` (Lean/Elab/Tactic/Classical.lean): the
//! `classical` tactic.
//!
//! `evalClassical` runs the module's compiled `TacticM` specialization of `classical` (with
//! `withSaveInfoContext` and `withNarrowedArgTacticReuse`'s); the generic `classical` (any monad,
//! through its dictionaries) is ported for compiled callers.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::{TacticFamily, TacticM};

use lean_calls::lean::elab::tactic::classical as orig;

type Res<T> = Result<T, Exception>;

/// `evalClassical stx`: `classical <| withSaveInfoContext <| Term.withNarrowedArgTacticReuse
/// (argIdx := 1) evalTactic stx`.
pub fn eval_classical(t: &mut TacticM<'_>, stx: &Syntax) -> Res<()> {
    let stx = stx.clone();
    let inner = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
        let stx = stx.clone();
        let reuse = Closure::from_monadic_fn_local::<TacticFamily>(0, move |t, _| {
            let eval = Closure::from_monadic_fn::<TacticFamily>(1, |t, args| {
                lean_calls::lean::elab::tactic::basic::eval_tactic(
                    t,
                    Syntax::from_obj(args[0].clone()),
                )
                .map_err(Value::into_obj)
            });
            orig::with_narrowed_arg_tactic_reuse_at_eval_classical(
                t,
                Nat::small(1),
                eval.into_obj(),
                stx.clone(),
            )
            .map_err(Value::into_obj)
        });
        orig::with_save_info_context_at_eval_classical(t, reuse.into_obj()).map_err(Value::into_obj)
    });
    let _: Obj = orig::classical_at_eval_classical(t, inner.into_obj())?;
    Ok(())
}

slean_sym::name! {
    N_PROP_DECIDABLE = "Classical.propDecidable",
}

/// `modifyEnv f` through the `MonadEnv` dictionary, `f` the instance extension's
/// `pushScope`/`popScope`.
fn modify_instance_scope(menv: &lean_types::lean::environment::MonadEnv<Obj>, push: bool) -> Obj {
    use lean_types::lean::environment::{LeanEnvironment, MonadEnvApi};
    let f = Closure::from_fn(1, move |mut args| {
        use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
        let ext = ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
            lean_calls::lean::meta::instances::INSTANCE_EXTENSION
                .get()
                .clone(),
        );
        let env = LeanEnvironment::from_obj(args.pop().expect("one argument"));
        let env = if push {
            lean_calls::lean::scoped_env_extension::scoped_env_extension_push_scope(ext, env)
        } else {
            lean_calls::lean::scoped_env_extension::scoped_env_extension_pop_scope(ext, env)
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
    use lean_types::prelude::*;
    use slean_tactic::generic::Monad;
    let m = Monad(monad.clone());
    let push = modify_instance_scope(&menv, true);
    let caps = vec![monad.into_obj(), menv.into_obj(), finally, lift, t];
    m.bind_with(push, caps, |c, _| {
        let m = Monad(lean_types::init::prelude::Monad::from_obj(c[0].clone()));
        // `Meta.addInstance ``Classical.propDecidable .local 10`, lifted to `m`.
        let add = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, |meta, _| {
            lean_calls::lean::meta::instances::add_instance(
                meta,
                N_PROP_DECIDABLE.get().clone(),
                lean_types::lean::attributes::AttributeKind::Local as u8,
                Nat::small(10),
            )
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

    pub fn eval_classical(t: &mut TacticM<'_>, stx: Syntax) -> Res<()> {
        super::eval_classical(t, &stx)
    }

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
