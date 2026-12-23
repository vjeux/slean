//! Port of `Lean.Compiler.LCNF.ScopeM` (`src/Lean/Compiler/LCNF/ScopeM.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the scope of the `fun` declaration being processed, an
//! `FVarIdSet` held by `ScopeM := StateRefT FVarIdSet CompilerM` (the `LcnfScopeM` handle).
//! `withBackTrackingScope` and `withNewScope` are monad-generic: they build their monad's action
//! from its instance dictionaries, with ScopeM's own actions as monadic closures over the handle.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::except::MonadFinally;
use lean_types::init::prelude::{Monad, MonadLiftT};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{LcnfScopeFamily, LcnfScopeM};
use lean_types::prelude::*;
use slean_rt::containers::tree_set::TreeSetExt;
use std::cmp::Ordering;

type Res<T> = Result<T, Exception>;

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `getScope`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.getScope", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_scope(m: &mut LcnfScopeM<'_>) -> Res<TreeSet<FVarId>> {
    Ok(m.with_state(|s| s.clone()))
}

/// `setScope newScope`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.setScope", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn set_scope(m: &mut LcnfScopeM<'_>, new_scope: TreeSet<FVarId>) -> Res<()> {
    m.state().update(|_| new_scope);
    Ok(())
}

/// `clearScope`: `setScope {}`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.clearScope", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn clear_scope(m: &mut LcnfScopeM<'_>) -> Res<()> {
    set_scope(m, TreeSet::empty())
}

/// `isInScope fvarId`: whether `fvarId` was declared within the current `fun` declaration.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.isInScope", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
pub fn is_in_scope(m: &mut LcnfScopeM<'_>, fvar_id: &FVarId) -> Res<bool> {
    Ok(m.with_state(|s| s.contains(fvar_cmp, fvar_id)))
}

/// `addToScope fvarId`: `modify fun scope => scope.insert fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.addToScope", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn add_to_scope(m: &mut LcnfScopeM<'_>, fvar_id: FVarId) -> Res<()> {
    m.state().update(|s| s.insert(fvar_cmp, fvar_id));
    Ok(())
}

/// A ScopeM action as a Lean value: a monadic closure over the `LcnfScopeM` handle, its captures
/// passed to `f`.
fn scope_action(
    captures: Vec<Obj>,
    f: impl Fn(&mut LcnfScopeM<'_>, &[Obj]) -> Res<Obj> + Send + Sync + 'static,
) -> Obj {
    Closure::from_monadic_fn_with::<LcnfScopeFamily>(captures, 0, move |m, caps, _| {
        f(m, caps).map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `liftM x` with the `MonadLiftT ScopeM m` dictionary (a one-field class: the closure
/// `{α} → ScopeM α → m α` itself).
fn lift(lift: &Obj, x: Obj) -> Obj {
    Closure::cast_ref(lift).apply2(Obj::boxed(0), x)
}

/// `ScopeM.withBackTrackingScope x` (`[MonadLiftT ScopeM m] [Monad m] [MonadFinally m]`):
/// `let scope ← getScope; try x finally setScope scope`. `try … finally` is `tryFinally`,
/// `(·.1) <$> tryFinally' x (fun _ => setScope scope)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.withBackTrackingScope", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_back_tracking_scope(
    lift_t: MonadLiftT<Obj, Obj>,
    monad: Monad<Obj>,
    fin: MonadFinally<Obj>,
    x: Obj,
) -> Obj {
    use crate::compiler::lcnf::monad_dict::{bind, map};
    let (lift_t, monad) = (lift_t.into_obj(), monad.into_obj());
    let get = lift(
        &lift_t,
        scope_action(Vec::new(), |m, _| Ok(get_scope(m)?.into_obj())),
    );
    let k = Closure::from_fn_with(
        vec![lift_t, monad.clone(), fin.into_obj(), x],
        1,
        |caps, mut args| {
            let set = lift(
                &caps[0],
                scope_action(vec![args[0].take()], |m, c| {
                    set_scope(m, TreeSet::from_obj(c[0].clone()))?;
                    Ok(Obj::boxed(0))
                }),
            );
            let finalizer = Closure::from_fn_with(vec![set], 1, |c, _| c[0].take());
            let y = Closure::from_obj(caps[2].take()).into_apply4(
                Obj::boxed(0),
                Obj::boxed(0),
                caps[3].take(),
                finalizer.into_obj(),
            );
            let fst = Closure::from_fn(1, |a| {
                a[0].ctor()
                    .expect("tryFinally' returns a pair")
                    .field(0)
                    .clone()
            });
            map(&caps[1], fst.into_obj(), y)
        },
    );
    bind(&monad, get, k.into_obj())
}

/// `ScopeM.withNewScope x`: `withBackTrackingScope do clearScope; x`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ScopeM.withNewScope", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn with_new_scope(
    lift_t: MonadLiftT<Obj, Obj>,
    monad: Monad<Obj>,
    fin: MonadFinally<Obj>,
    x: Obj,
) -> Obj {
    use crate::compiler::lcnf::monad_dict::bind;
    let (lift_t, monad) = (lift_t.into_obj(), monad.into_obj());
    let clear = lift(
        &lift_t,
        scope_action(Vec::new(), |m, _| {
            clear_scope(m)?;
            Ok(Obj::boxed(0))
        }),
    );
    let then_x = Closure::from_fn_with(vec![x], 1, |c, _| c[0].take());
    let body = bind(&monad, clear, then_x.into_obj());
    with_back_tracking_scope(
        MonadLiftT::from_obj(lift_t),
        Monad::from_obj(monad),
        fin,
        body,
    )
}
