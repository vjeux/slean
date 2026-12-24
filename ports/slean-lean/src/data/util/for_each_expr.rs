//! Port of Lean v4.36.0's `src/Lean/Util/ForEachExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `ForEachExpr.visit` at a generic monad (`[STWorld ω m]
//! [MonadLiftT (ST ω) m] [Monad m]`), in `MonadCacheT Expr Unit m` (a function of the cache's
//! reference), through the caller's dictionaries.

#![forbid(unsafe_code)]

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::{Monad, MonadLiftT};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use slean_init::system::init::control::state_ref;
use slean_rt::containers::HashMapExt as _;

type Cache = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Obj>;
type CacheRef = lean_types::init::system::st::Ref<Obj, Cache>;

/// What every step holds: `MonadLiftT (ST ω) m`, `Monad m`, `g` and the cache's reference.
const LIFT: usize = 0;
const MONAD: usize = 1;
const G: usize = 2;
const CACHE: usize = 3;

/// `visit g e` (`c`: [`LIFT`] to [`CACHE`]). `checkCache e fun _ => ..`: what is cached for `e`, or else its subterms gone
/// through and `e` put there.
fn visit_in(c: &[Obj], e: Obj) -> Obj {
    let d = Dict::of(&c[MONAD]);
    let lift = || MonadLiftT::<Obj, Obj>::from_obj(c[LIFT].clone());
    // `findCached? e`: `do let c ← get; pure (c.get? e)`
    let get = state_ref::get(
        lift(),
        ::lean_obj::retype_ref(CacheRef::cast_ref(&c[CACHE])),
    );
    let found = d.bind_with(get, vec![d.inst(), e.clone()], |c, cache| {
        let cache = Cache::cast_ref(&cache);
        let found = cache.get(Expr::cast_ref(&c[1])).cloned();
        Dict::of(&c[0]).pure(lean_types::Option::from_option(found).into_obj())
    });
    let with = [c.to_vec(), vec![e]].concat();
    d.bind_with(found, with, |c, found| {
        let d = Dict::of(&c[MONAD]);
        if let Some(b) = lean_types::Option::<Obj>::cast_ref(&found).get() {
            return d.pure(b.clone());
        }
        // `if (← g e) then .. else pure ()`
        let asked = Closure::cast_ref(&c[G]).apply1(c[E].clone());
        let gone = d.bind_with(asked, c.to_vec(), |c, b| match b.unbox() {
            Some(1) => each_child(
                &Dict::of(&c[MONAD]),
                Expr::cast_ref(&c[E]),
                &c[..E],
                visit_in,
            ),
            _ => Dict::of(&c[MONAD]).pure(Obj::boxed(0)),
        });
        // `do let b ← f (); cache e b; pure b`
        d.bind_with(gone, c.to_vec(), |c, b| {
            let insert = Closure::from_fn_with([c[E].take(), b.clone()], 1, |c, mut args| {
                let cache = Cache::from_obj(args[0].take());
                let cache = cache.insert(Expr::from_obj(c[0].take()), c[1].take());
                Prod::<Obj, Obj>::new(Obj::boxed(0), cache.into_obj()).into_obj()
            });
            let lift = MonadLiftT::<Obj, Obj>::from_obj(c[LIFT].take());
            let cache = ::lean_obj::retype_ref(CacheRef::cast_ref(&c[CACHE]));
            let put = state_ref::modify_get(lift, insert.into_obj(), cache);
            Dict::of(&c[MONAD]).bind_with(put, vec![c[MONAD].clone(), b], |c, _| {
                Dict::of(&c[0]).pure(c[1].take())
            })
        })
    })
}
/// The expression, after what every step holds.
const E: usize = 4;

/// The subterms that `visit` goes on in: binder domains then bodies, a `let`'s type, value and body, an application's
/// function then argument, metadata's and projections' terms.
pub fn children_of(e: &Expr) -> Vec<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => vec![binder_type.clone(), body.clone()],
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => vec![r#type.clone(), value.clone(), body.clone()],
        ExprView::App { r#fn, arg } => vec![r#fn.clone(), arg.clone()],
        ExprView::Mdata { expr, .. } => vec![expr.clone()],
        ExprView::Proj { r#struct, .. } => vec![r#struct.clone()],
        _ => Vec::new(),
    }
}

/// `step` of each of `e`'s subterms, one after the other, in `d`'s monad, or `pure ()`.
pub(super) fn each_child(d: &Dict, e: &Expr, caps: &[Obj], step: fn(&[Obj], Obj) -> Obj) -> Obj {
    let children: Vec<Obj> = children_of(e).into_iter().map(Value::into_obj).collect();
    if children.is_empty() {
        return d.pure(Obj::boxed(0));
    }
    d.in_turn(LArray::from_vec(children), 0, caps.to_vec(), step)
}

/// `ForEachExpr.visit g e` (`checkCache e fun _ => do if (← g e) then …children…`): the cached
/// expressions (up to `Expr.eqv`) are skipped; otherwise `g e`, the children when it returns
/// `true`, then `e` cached.
#[lean_obj::lean_export("Lean.ForEachExpr.visit", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6, x7 borrowed), red_arg_boxed)]
pub fn visit(
    _world: lean_types::init::system::st::STWorld<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    monad: Monad<Obj>,
    g: Obj,
    e: Expr,
    cache: &CacheRef,
) -> Obj {
    let c = [lift.into_obj(), monad.into_obj(), g, cache.as_obj().clone()];
    visit_in(&c, e.into_obj())
}
