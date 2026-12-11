//! Port of `Lean.Compiler.LCNF.MonadScope` (`src/Lean/Compiler/LCNF/MonadScope.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API. Every declaration is monad-generic: it builds a
//! monadic value from its instance dictionaries (`Monad`, `MonadScope`, `MonadLift`,
//! `MonadFunctor`) and never runs it. The ports apply the dictionaries' fields as the compiled code
//! does. A one-field class (`Pure`, `Bind`, `MonadLift`, `MonadFunctor`, `MonadFinally`) is a
//! trivial structure, so its dictionary is the field's closure itself.

use lean_containers::tree_set::TreeSetExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Monad, MonadFunctor, MonadLift};
use lean_types::lean::compiler::lcnf::basic::{Param, Purity};
use lean_types::lean::compiler::lcnf::monad_scope::{MonadScope, MonadScopeApi as _};
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use std::cmp::Ordering;

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

/// An erased (type) argument, as compiled code passes it.
fn erased() -> Obj {
    Obj::boxed(0)
}

/// Object field `i` of a structure instance (a class dictionary).
fn field(o: &Obj, i: usize) -> Obj {
    o.ctor()
        .expect("a class dictionary is a structure instance")
        .field(i)
        .clone()
}

/// `pure v` with the `Monad m` dictionary: `Applicative` is its field 0, `Pure.pure` field 1 of
/// that.
pub(crate) fn pure(monad: &Obj, v: Obj) -> Obj {
    Closure::cast_ref(&field(&field(monad, 0), 1)).apply2(erased(), v)
}

/// `x >>= k` with the `Monad m` dictionary: `Bind.bind` is its field 1.
pub(crate) fn bind(monad: &Obj, x: Obj, k: Obj) -> Obj {
    Closure::cast_ref(&field(monad, 1)).apply4(erased(), erased(), x, k)
}

/// `f <$> x` with the `Monad m` dictionary: `Functor` is field 0 of `Applicative`, `Functor.map`
/// its field 0.
pub(crate) fn map(monad: &Obj, f: Obj, x: Obj) -> Obj {
    Closure::cast_ref(&field(&field(&field(monad, 0), 0), 0)).apply4(erased(), erased(), f, x)
}

/// `withScope f x` with the `MonadScope m` dictionary (its field `withScope`,
/// `{α} → (Scope → Scope) → m α → m α`).
fn with_scope(ms: &MonadScope<Obj>, f: Closure, x: Obj) -> Obj {
    Closure::cast_ref(ms.with_scope()).apply3(erased(), f.into_obj(), x)
}

/// `inScope fvarId`: `return (← getScope).contains fvarId`.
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
pub fn with_params(
    _pu: Purity,
    ms: MonadScope<Obj>,
    _monad: &Monad<Obj>,
    ps: LArray<Param>,
    x: Obj,
) -> Obj {
    let f = Closure::from_fn_with(vec![ps.into_obj()], 1, |caps, args| {
        let ps = LArray::<Param>::cast_ref(&caps[0]);
        let mut s = TreeSet::<FVarId>::from_obj(args[0].clone());
        for p in ps.iter() {
            s = s.insert(fvar_cmp, p.fvar_id().clone());
        }
        s.into_obj()
    });
    with_scope(&ms, f, x)
}

/// `withFVar fvarId x`: `x` with `fvarId` added to the scope.
pub fn with_fvar(ms: MonadScope<Obj>, _monad: &Monad<Obj>, fvar_id: FVarId, x: Obj) -> Obj {
    let f = Closure::from_fn_with(vec![fvar_id.into_obj()], 1, |caps, args| {
        let s = TreeSet::<FVarId>::from_obj(args[0].clone());
        s.insert(fvar_cmp, FVarId::cast_ref(&caps[0]).clone())
            .into_obj()
    });
    with_scope(&ms, f, x)
}

/// `withNewScope x`: `x` in an empty scope.
pub fn with_new_scope(ms: MonadScope<Obj>, _monad: &Monad<Obj>, x: Obj) -> Obj {
    let f = Closure::from_fn_with(Vec::new(), 1, |_, _| TreeSet::<FVarId>::empty().into_obj());
    with_scope(&ms, f, x)
}

/// `instance [Monad m] : MonadScope (ScopeT m)`: `getScope := read` (`fun s => pure s`) and
/// `withScope := withReader` (`fun f x s => x (f s)`).
pub fn inst_monad_scope_scope_t_of_monad(monad: Monad<Obj>) -> MonadScope<Obj> {
    let read = Closure::from_fn_with(vec![monad.into_obj()], 1, |caps, args| {
        pure(&caps[0], args[0].clone())
    });
    // `withReader {α} f x s`: the erased `α` first.
    let with_reader = Closure::from_fn(4, |args| {
        let s = Closure::cast_ref(&args[1]).apply1(args[3].clone());
        Closure::cast_ref(&args[2]).apply1(s)
    });
    MonadScope::mk(read.into_obj(), with_reader.into_obj())
}

/// `instance [MonadLift m n] [MonadFunctor m n] [MonadScope m] : MonadScope n`:
/// `getScope := liftM (getScope : m _)` and `withScope f := monadMap (withScope f)`.
pub fn inst_monad_scope_of_monad_lift_of_monad_functor(
    lift: MonadLift<Obj>,
    functor: MonadFunctor<Obj>,
    ms: MonadScope<Obj>,
) -> MonadScope<Obj> {
    let get_scope = Closure::cast_ref(&lift.into_obj()).apply2(erased(), ms.get_scope().clone());
    // `withScope {α} f x`: `monadMap {α} (fun {β} y => withScope_m {β} f y) x`.
    let with_scope_n =
        Closure::from_fn_with(vec![functor.into_obj(), ms.into_obj()], 3, |caps, args| {
            let inner = Closure::from_fn_with(vec![caps[1].clone(), args[1].clone()], 2, |c, a| {
                let ms = MonadScope::<Obj>::cast_ref(&c[0]);
                Closure::cast_ref(ms.with_scope()).apply3(a[0].clone(), c[1].clone(), a[1].clone())
            });
            Closure::cast_ref(&caps[0]).apply3(args[0].clone(), inner.into_obj(), args[2].clone())
        });
    MonadScope::mk(get_scope, with_scope_n.into_obj())
}
