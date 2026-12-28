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
use lean_types::Prod;
use lean_types::init::core::{ForInStep, ForInStepApi, ForInStepView, Sum, SumView};
use lean_types::init::prelude::{Except, ExceptView, Monad, SeqRightApi};
use lean_types::prelude::*;
use slean_init::core_data::init::data::array::basic::array_for_in_prime_unsafe;

/// A `Monad m` instance's operations.
#[derive(Clone)]
pub struct Dict {
    inst: Obj,
    bind: Closure,
    pure: Closure,
}

/// A step of [`Dict::for_with`] and [`Dict::rounds`]: from the dictionary, the loop's captures, the item (or the round's number)
/// and the loop's state, a computation of what comes next: [`done`] or [`go_on`] with a state.
pub type LoopStep<T> = fn(&Dict, &[Obj], T, Obj) -> Obj;

/// `ForInStep.done b`: the loop ends with `b`.
pub fn done(b: Obj) -> Obj {
    ForInStep::done(b).into_obj()
}
/// `ForInStep.yield b`: the loop goes on from `b`.
pub fn go_on(b: Obj) -> Obj {
    ForInStep::r#yield(b).into_obj()
}
/// The state of a loop with a `return` in it: what is returned, once something is, and the loop's own state `b`.
pub fn state(r: Option<Obj>, b: Obj) -> Obj {
    Prod::<Obj, Obj>::new(lean_types::Option::from_option(r).into_obj(), b).into_obj()
}
/// The two parts of a [`state`].
pub fn state_parts(s: Obj) -> (Option<Obj>, Obj) {
    let (r, b) = Prod::<Obj, Obj>::from_obj(s).into_pair();
    (lean_types::Option::<Obj>::from_obj(r).get().cloned(), b)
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

    /// `f <$> x`, for a function `f` that holds nothing.
    pub fn map(&self, f: impl Fn(Obj) -> Obj + Send + Sync + 'static, x: Obj) -> Obj {
        let f = Closure::from_fn_with([], 1, move |_, mut args| f(args.remove(0)));
        let map = Monad::<Obj>::cast_ref(&self.inst).to_applicative();
        let map = Closure::cast_ref(map.to_functor().map());
        map.apply4(Obj::boxed(0), Obj::boxed(0), f.into_obj(), x)
    }

    /// `x *> y`: `y` gets `caps` when it's asked for.
    pub fn seq_right(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        y: impl Fn(&mut [Obj]) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let y = Closure::from_fn_with(caps, 1, move |c, _| y(c));
        let then = Monad::<Obj>::cast_ref(&self.inst).to_applicative();
        let then = Closure::cast_ref(then.to_seq_right().seq_right());
        then.apply4(Obj::boxed(0), Obj::boxed(0), x, y.into_obj())
    }

    /// `x >>= f`: `f` gets `caps` (the continuation's Lean values), to take or to look at, and the
    /// result.
    pub fn bind_with(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        f: impl Fn(&mut [Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        // (a closure holds a limited number of objects: more go in one array)
        let k = if caps.len() < Closure::MAX {
            Closure::from_fn_with(caps, 1, move |c, mut args| f(c, args.remove(0)))
        } else {
            let caps = vec![LArray::from_vec(caps).into_obj()];
            Closure::from_fn_with(caps, 1, move |c, mut args| {
                let mut held = LArray::<Obj>::from_obj(c[0].take());
                f(held.make_mut().as_mut_slice(), args.remove(0))
            })
        };
        self.bind
            .apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }

    /// `return v` inside of a `try`. Where Lean's `do` has a `return` in a `try` or its handler, both hand on an `Except` (`EarlyReturnT`):
    /// `.error v` for what's returned, `.ok v` ([`Dict::falls_through`]) where the block ends without. [`Dict::after_try`] takes either.
    pub fn returns(&self, v: Obj) -> Obj {
        self.pure(Except::<Obj, Obj>::error(v).into_obj())
    }

    /// The end of a `try` or its handler with the value `v`, where another way out of them is a `return` ([`Dict::returns`]).
    pub fn falls_through(&self, v: Obj) -> Obj {
        self.pure(Except::<Obj, Obj>::ok(v).into_obj())
    }

    /// What comes after the `try` `x` with a `return` in it, where nothing else does: the value of either way out (`EarlyReturn.runK`).
    pub fn after_try(&self, x: Obj) -> Obj {
        self.bind_with(x, vec![self.inst()], |c, e| {
            let e = Except::<Obj, Obj>::from_obj(e);
            Dict::of(&c[0]).pure(match e.view() {
                ExceptView::Error { a0 } | ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::_Phantom(..) => unreachable!(),
            })
        })
    }

    /// `step x; step y; …` for `xs` from the `i`th on (there is one): each bound to the next, the last one as it is.
    pub fn in_turn(
        &self,
        xs: LArray<Obj>,
        i: usize,
        caps: Vec<Obj>,
        step: fn(&[Obj], Obj) -> Obj,
    ) -> Obj {
        let first = step(&caps, xs.as_slice()[i].clone());
        if i + 1 == xs.len() {
            return first;
        }
        let all = [vec![self.inst(), xs.into_obj()], caps].concat();
        self.bind_with(first, all, move |c, _| {
            let (d, caps) = (Dict::of(&c[0]), c[2..].to_vec());
            d.in_turn(LArray::from_obj(c[1].take()), i + 1, caps, step)
        })
    }

    /// `for x in items do ..` over an array or a list, from the state `b`: `step d caps x b`, each round bound to the next.
    /// A program's monad sees the states: they are to be those of Lean's loop.
    pub fn for_with(&self, items: LArray<Obj>, b: Obj, caps: Vec<Obj>, step: LoopStep<Obj>) -> Obj {
        let mut all = vec![self.inst()];
        all.extend(caps);
        let f = Closure::from_fn_with(all, 3, move |c, mut args| {
            let (x, b) = (args[0].take(), args[2].take());
            step(&Dict::of(&c[0]), &c[1..], x, b)
        });
        array_for_in_prime_unsafe(Monad::cast_ref(&self.inst).clone(), items, b, f.into_obj())
    }

    /// `for i in *...n do ..`, from round `i` and the state `b`: `step d caps i b`, what it gives bound to a `pure` (Lean's
    /// iterators put it there), and that to the next round.
    pub fn rounds(&self, i: usize, n: usize, b: Obj, caps: Vec<Obj>, step: LoopStep<usize>) -> Obj {
        if i >= n {
            return self.pure(b);
        }
        let x = step(self, &caps, i, b);
        let x = self.bind_with(x, vec![self.inst()], |c, next| Dict::of(&c[0]).pure(next));
        let mut all = vec![self.inst()];
        all.extend(caps);
        self.bind_with(x, all, move |c, next| {
            let next = ForInStep::<Obj>::from_obj(next);
            let d = Dict::of(&c[0]);
            match next.view() {
                ForInStepView::Done { a0: b } => d.pure(b.clone()),
                ForInStepView::Yield { a0: b } => {
                    let caps = c[1..].iter_mut().map(Obj::take).collect();
                    d.rounds(i + 1, n, b.clone(), caps, step)
                }
            }
        })
    }

    /// `while c do ..` and `repeat ..` from the state `b` (`repeatM`): `step d caps n b` for the `n`th round. What comes next is
    /// handed on as a `Sum`: `inl b` for another round, `inr b` for the end.
    pub fn repeat(&self, n: usize, b: Obj, caps: Vec<Obj>, step: LoopStep<usize>) -> Obj {
        let x = step(self, &caps, n, b);
        let x = self.bind_with(x, vec![self.inst()], |c, next| {
            let next = ForInStep::<Obj>::from_obj(next);
            Dict::of(&c[0]).pure(match next.view() {
                ForInStepView::Done { a0: b } => Sum::<Obj, Obj>::inr(b.clone()).into_obj(),
                ForInStepView::Yield { a0: b } => Sum::<Obj, Obj>::inl(b.clone()).into_obj(),
            })
        });
        let mut all = vec![self.inst()];
        all.extend(caps);
        self.bind_with(x, all, move |c, next| {
            let next = Sum::<Obj, Obj>::from_obj(next);
            let d = Dict::of(&c[0]);
            match next.view() {
                SumView::Inl { val } => {
                    let caps = c[1..].iter_mut().map(Obj::take).collect();
                    d.repeat(n + 1, val.clone(), caps, step)
                }
                SumView::Inr { val } => d.pure(val.clone()),
                SumView::_Phantom(..) => unreachable!(),
            }
        })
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
                LArray::<Obj>::from_obj(c[1].take()),
                i + 1,
                acc,
                c[2..].iter_mut().map(Obj::take).collect(),
                step,
            )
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
