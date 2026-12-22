//! Port of `Lean.Compiler.LCNF.MonadScope` (`src/Lean/Compiler/LCNF/MonadScope.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API. Every declaration is monad-generic: it builds a
//! monadic value from its instance dictionaries (`Monad`, `MonadScope`, `MonadLift`,
//! `MonadFunctor`) and never runs it. The ports apply the dictionaries' fields as the compiled code
//! does. A one-field class (`Pure`, `Bind`, `MonadLift`, `MonadFunctor`, `MonadFinally`) is a
//! trivial structure, so its dictionary is the field's closure itself.

use crate::compiler::lcnf::monad_dict::{bind, erased, pure};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Monad, MonadFunctor, MonadLift};
use lean_types::lean::compiler::lcnf::basic::{Param, Purity};
use lean_types::lean::compiler::lcnf::monad_scope::{MonadScope, MonadScopeApi as _};
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::tree_set::TreeSetExt;
use std::cmp::Ordering;

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `withScope f x` with the `MonadScope m` dictionary (its field `withScope`,
/// `{α} → (Scope → Scope) → m α → m α`).
fn with_scope(ms: &MonadScope<Obj>, f: Closure, x: Obj) -> Obj {
    Closure::cast_ref(ms.with_scope()).apply3(erased(), f.into_obj(), x)
}

/// `inScope fvarId`: `return (← getScope).contains fvarId`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.inScope", erased = [0], red_arg(x1, x2, x3))]
pub fn in_scope(ms: MonadScope<Obj>, monad: Monad<Obj>, fvar_id: FVarId) -> Obj {
    let monad = monad.into_obj();
    let k = Closure::from_fn_with(vec![monad.clone(), fvar_id.into_obj()], 1, |caps, args| {
        let s = TreeSet::<FVarId>::cast_ref(&args[0]);
        let b = s.contains(fvar_cmp, FVarId::cast_ref(&caps[1]));
        pure(&caps[0], Obj::boxed(usize::from(b)))
    });
    bind(&monad, ms.get_scope().clone(), k.into_obj())
}

/// `withParams ps x`: `x` with `ps`' variables added to the scope.
#[lean_obj::lean_export("Lean.Compiler.LCNF.withParams", erased = [0, 2], boxed, red_arg(x3, x5, x6), repr(x1 = u8))]
pub fn with_params(
    _pu: Purity,
    ms: MonadScope<Obj>,
    _monad: &Monad<Obj>,
    ps: LArray<Param>,
    x: Obj,
) -> Obj {
    let f = Closure::from_fn_with(vec![ps.into_obj()], 1, |caps, mut args| {
        let ps = LArray::<Param>::cast_ref(&caps[0]);
        let mut s = TreeSet::<FVarId>::from_obj(args[0].take());
        for p in ps.iter() {
            s = s.insert(fvar_cmp, p.fvar_id().clone());
        }
        s.into_obj()
    });
    with_scope(&ms, f, x)
}

/// `withFVar fvarId x`: `x` with `fvarId` added to the scope.
#[lean_obj::lean_export("Lean.Compiler.LCNF.withFVar", erased = [0, 1], boxed, red_arg(x2, x4, x5))]
pub fn with_fvar(ms: MonadScope<Obj>, _monad: &Monad<Obj>, fvar_id: FVarId, x: Obj) -> Obj {
    let f = Closure::from_fn_with(vec![fvar_id.into_obj()], 1, |caps, mut args| {
        let s = TreeSet::<FVarId>::from_obj(args[0].take());
        s.insert(fvar_cmp, FVarId::cast_ref(&caps[0]).clone())
            .into_obj()
    });
    with_scope(&ms, f, x)
}

/// `withNewScope x`: `x` in an empty scope.
#[lean_obj::lean_export("Lean.Compiler.LCNF.withNewScope", erased = [0, 1], boxed, red_arg(x2, x4))]
pub fn with_new_scope(ms: MonadScope<Obj>, _monad: &Monad<Obj>, x: Obj) -> Obj {
    let f = Closure::from_fn_with(Vec::new(), 1, |_, _| TreeSet::<FVarId>::empty().into_obj());
    with_scope(&ms, f, x)
}

/// `instance [Monad m] : MonadScope (ScopeT m)`: `getScope := read` (`fun s => pure s`) and
/// `withScope := withReader` (`fun f x s => x (f s)`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadScopeScopeTOfMonad", erased = [0], red_arg(x1))]
pub fn inst_monad_scope_scope_t_of_monad(monad: Monad<Obj>) -> MonadScope<Obj> {
    let read = Closure::from_fn_with(vec![monad.into_obj()], 1, |caps, mut args| {
        pure(&caps[0], args[0].take())
    });
    // `withReader {α} f x s`: the erased `α` first.
    let with_reader = Closure::from_fn(4, |mut args| {
        let s = Closure::from_obj(args[1].take()).into_apply1(args[3].take());
        Closure::from_obj(args[2].take()).into_apply1(s)
    });
    MonadScope::mk(read.into_obj(), with_reader.into_obj())
}

/// `instance [MonadLift m n] [MonadFunctor m n] [MonadScope m] : MonadScope n`:
/// `getScope := liftM (getScope : m _)` and `withScope f := monadMap (withScope f)`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instMonadScopeOfMonadLiftOfMonadFunctor", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn inst_monad_scope_of_monad_lift_of_monad_functor(
    lift: MonadLift<Obj>,
    functor: MonadFunctor<Obj>,
    ms: MonadScope<Obj>,
) -> MonadScope<Obj> {
    let get_scope = Closure::cast_ref(&lift.into_obj()).apply2(erased(), ms.get_scope().clone());
    // `withScope {α} f x`: `monadMap {α} (fun {β} y => withScope_m {β} f y) x`.
    let with_scope_n = Closure::from_fn_with(
        vec![functor.into_obj(), ms.into_obj()],
        3,
        |caps, mut args| {
            let inner =
                Closure::from_fn_with(vec![caps[1].take(), args[1].take()], 2, |c, mut a| {
                    let f = c[1].take();
                    let ms = MonadScope::<Obj>::cast_ref(&c[0]);
                    Closure::cast_ref(ms.with_scope()).apply3(a[0].take(), f, a[1].take())
                });
            Closure::from_obj(caps[0].take()).into_apply3(
                args[0].take(),
                inner.into_obj(),
                args[2].take(),
            )
        },
    );
    MonadScope::mk(get_scope, with_scope_n.into_obj())
}
