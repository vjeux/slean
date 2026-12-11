//! Monad-generic code: the `Monad m` instance a monad-generic Lean function receives, used through
//! its `bind` and `pure` (Init/Prelude.lean's `Monad`, `Bind`, `Pure`). Each field is a closure
//! over the erased type arguments first (`bind : {α β} → m α → (α → m β) → m β`, `pure : {α} → α →
//! m α`), as compiled code calls it.
//!
//! Continuations are Lean closures whose Lean values are their captures (the closure's own fixed
//! arguments, `Closure::from_fn_with`), so `mark_mt`/`mark_persistent` reach them when a monadic
//! value crosses threads (spec 003 FR13): a continuation's Rust code holds no Lean value of its
//! own, and rebuilds the dictionary from the instance it captures ([`Dict::of`]).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Monad;
use lean_types::prelude::*;

/// A `Monad m` instance's operations.
#[derive(Clone)]
pub struct Dict {
    inst: Obj,
    bind: Closure,
    pure: Closure,
}

/// A step of [`Dict::fold_with`]: the computation of the next accumulator from the dictionary, the
/// fold's captures, the accumulator and the item.
pub type FoldStep = fn(&Dict, &[Obj], Obj, &Obj) -> Obj;

impl Dict {
    pub fn new(inst: &Monad<Obj>) -> Dict {
        Dict {
            inst: inst.as_obj().clone(),
            bind: Closure::cast_ref(inst.to_bind().bind()).clone(),
            pure: Closure::cast_ref(inst.to_applicative().to_pure().pure()).clone(),
        }
    }

    /// The dictionary of a captured `Monad m` instance.
    pub fn of(inst: &Obj) -> Dict {
        Dict::new(Monad::<Obj>::cast_ref(inst))
    }

    /// The `Monad m` instance, to capture in a continuation.
    pub fn inst(&self) -> Obj {
        self.inst.clone()
    }

    /// `pure a`.
    pub fn pure(&self, a: Obj) -> Obj {
        self.pure.apply2(Obj::boxed(0), a)
    }

    /// `x >>= f`: `f` gets `caps` (the continuation's Lean values) borrowed and the result.
    pub fn bind_with(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        f: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let k = Closure::from_fn_with(caps, 1, move |c, mut args| f(c, args.remove(0)));
        self.bind
            .apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }

    /// `items.foldlM step init` (from item `i`): `step d caps acc item` is a computation of the
    /// next accumulator, run in order.
    pub fn fold_with(
        &self,
        items: LArray<Obj>,
        i: usize,
        acc: Obj,
        caps: Vec<Obj>,
        step: FoldStep,
    ) -> Obj {
        if i >= items.len() {
            return self.pure(acc);
        }
        let x = step(self, &caps, acc, items.get(i).expect("an item"));
        let mut all = vec![self.inst(), items.into_obj()];
        all.extend(caps);
        self.bind_with(x, all, move |c, acc| {
            Dict::of(&c[0]).fold_with(
                LArray::<Obj>::from_obj(c[1].clone()),
                i + 1,
                acc,
                c[2..].to_vec(),
                step,
            )
        })
    }

    /// `x >>= f` over a Rust continuation that may hold Lean values of its own: kept for the
    /// other tracks' callers until they move to [`Dict::bind_with`] (spec 003 FR13's coming
    /// `Send + Sync` bound retires it).
    pub fn bind(&self, x: Obj, f: impl Fn(Obj) -> Obj + 'static) -> Obj {
        let k = Closure::from_fn(1, move |mut args| f(args.remove(0)));
        self.bind
            .apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }

    /// `items.foldlM step init` over Rust items and step, as [`Dict::bind`]: kept for the other
    /// tracks' callers until they move to [`Dict::fold_with`].
    pub fn fold<T: 'static>(
        self: &std::rc::Rc<Self>,
        items: std::rc::Rc<Vec<T>>,
        i: usize,
        acc: Obj,
        step: std::rc::Rc<dyn Fn(&std::rc::Rc<Dict>, Obj, &T) -> Obj>,
    ) -> Obj {
        if i >= items.len() {
            return self.pure(acc);
        }
        let x = step(self, acc, &items[i]);
        let d = self.clone();
        self.bind(x, move |acc| {
            d.fold(items.clone(), i + 1, acc, step.clone())
        })
    }
}

/// Key-value pairs as the items of a [`Dict::fold_with`] (each a `Prod`).
pub fn pair_items(ps: Vec<(Obj, Obj)>) -> LArray<Obj> {
    LArray::from_vec(
        ps.into_iter()
            .map(|(k, v)| lean_types::Prod::<Obj, Obj>::new(k, v).into_obj())
            .collect(),
    )
}

/// The fold step `f acc k v` over a pair (`foldM` of a map; `f` the first capture).
pub fn step_kv(_: &Dict, c: &[Obj], acc: Obj, kv: &Obj) -> Obj {
    let p = lean_types::Prod::<Obj, Obj>::cast_ref(kv);
    Closure::cast_ref(&c[0]).apply3(acc, p.fst().clone(), p.snd().clone())
}

/// The fold step `f k v` over a pair, its accumulator unit (`forM` of a map).
pub fn step_kv_unit(_: &Dict, c: &[Obj], _: Obj, kv: &Obj) -> Obj {
    let p = lean_types::Prod::<Obj, Obj>::cast_ref(kv);
    Closure::cast_ref(&c[0]).apply2(p.fst().clone(), p.snd().clone())
}

/// The fold step `f acc a` (`foldM` of a set or array; `f` the first capture).
pub fn step_item(_: &Dict, c: &[Obj], acc: Obj, a: &Obj) -> Obj {
    Closure::cast_ref(&c[0]).apply2(acc, a.clone())
}

/// The fold step `f a`, its accumulator unit (`forM` of a set or array).
pub fn step_item_unit(_: &Dict, c: &[Obj], _: Obj, a: &Obj) -> Obj {
    Closure::cast_ref(&c[0]).apply1(a.clone())
}

/// The right-fold step `f a acc` (`foldrM`; `f` the first capture).
pub fn step_item_r(_: &Dict, c: &[Obj], acc: Obj, a: &Obj) -> Obj {
    Closure::cast_ref(&c[0]).apply2(a.clone(), acc)
}

/// The right-fold step over an `Option`: `pure acc` for `none`, `f a acc` for `some a`.
pub fn step_opt_item_r(d: &Dict, c: &[Obj], acc: Obj, o: &Obj) -> Obj {
    match lean_types::Option::<Obj>::cast_ref(o).get() {
        None => d.pure(acc),
        Some(a) => Closure::cast_ref(&c[0]).apply2(a.clone(), acc),
    }
}

/// The left-fold step over an `Option`: `pure acc` for `none`, `f acc a` for `some a`.
pub fn step_opt_item(d: &Dict, c: &[Obj], acc: Obj, o: &Obj) -> Obj {
    match lean_types::Option::<Obj>::cast_ref(o).get() {
        None => d.pure(acc),
        Some(a) => Closure::cast_ref(&c[0]).apply2(acc, a.clone()),
    }
}
