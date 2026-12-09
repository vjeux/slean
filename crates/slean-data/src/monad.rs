//! Monad-generic code: the `Monad m` instance a monad-generic Lean function receives, used through
//! its `bind` and `pure` (Init/Prelude.lean's `Monad`, `Bind`, `Pure`). Each field is a closure
//! over the erased type arguments first (`bind : {α β} → m α → (α → m β) → m β`, `pure : {α} → α →
//! m α`), as compiled code calls it.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Monad;
use lean_types::prelude::*;
use std::rc::Rc;

/// A `Monad m` instance's operations.
#[derive(Clone)]
pub struct Dict {
    bind: Closure,
    pure: Closure,
}

impl Dict {
    pub fn new(inst: &Monad<Obj>) -> Dict {
        Dict {
            bind: Closure::cast_ref(inst.to_bind().bind()).clone(),
            pure: Closure::cast_ref(inst.to_applicative().to_pure().pure()).clone(),
        }
    }

    /// `pure a`.
    pub fn pure(&self, a: Obj) -> Obj {
        self.pure.apply2(Obj::boxed(0), a)
    }

    /// `x >>= f`.
    pub fn bind(&self, x: Obj, f: impl Fn(Obj) -> Obj + 'static) -> Obj {
        let k = Closure::from_fn(1, move |mut args| f(args.remove(0)));
        self.bind
            .apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
    }

    /// `items.foldlM step init`: `step acc item` is a computation of the next accumulator, run in
    /// order.
    pub fn fold<T: 'static>(
        self: &Rc<Self>,
        items: Rc<Vec<T>>,
        i: usize,
        acc: Obj,
        step: Rc<dyn Fn(&Rc<Dict>, Obj, &T) -> Obj>,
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
