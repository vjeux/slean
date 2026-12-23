//! Port of Lean v4.37.0's `src/Lean/Util/ForEachExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `ForEachExpr.visit` at a generic monad (`[STWorld ω m]
//! [MonadLiftT (ST ω) m] [Monad m]`), in `MonadCacheT Expr Unit m` (a function of the cache's
//! reference), through the caller's dictionaries.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Monad, MonadLiftT};
use lean_types::lean::expr::{Expr, ExprView};
use slean_rt::containers::HashMapExt as _;

type Cache = lean_types::lean_std::data::hash_map::basic::HashMap<Expr, Obj>;
type CacheRef = lean_types::init::system::st::Ref<Obj, Cache>;

fn pure(monad: &Monad<Obj>, a: Obj) -> Obj {
    match monad.obj().ctor() {
        // `Monad.toApplicative.toPure` (`Pure` is a one-field class).
        Some(m) => match m.field(0).ctor() {
            Some(app) => Closure::cast_ref(app.field(1)).apply2(Obj::boxed(0), a),
            None => unreachable!("an Applicative dictionary"),
        },
        None => unreachable!("a Monad dictionary"),
    }
}

fn bind(monad: &Monad<Obj>, x: Obj, f: Closure) -> Obj {
    match monad.obj().ctor() {
        // `Monad.toBind` (`Bind` is a one-field class).
        Some(m) => {
            Closure::cast_ref(m.field(1)).apply4(Obj::boxed(0), Obj::boxed(0), x, f.into_obj())
        }
        None => unreachable!("a Monad dictionary"),
    }
}

/// `liftM (x : ST ω α)` through the `MonadLiftT (ST ω) m` dictionary (a one-field class).
fn lift_st(lift: &Obj, x: Obj) -> Obj {
    Closure::cast_ref(lift).apply2(Obj::boxed(0), x)
}

/// An `ST` action (a function of the world returning its value) over captured Lean values.
fn st_action(caps: Vec<Obj>, f: fn(&[Obj]) -> Obj) -> Obj {
    Closure::from_fn_with(caps, 1, move |caps, _world| f(caps)).into_obj()
}

/// The visit of `e` as an `m Unit` action, the dictionaries, `g` and the cache reference captured.
fn visit_m(lift: &Obj, monad: &Monad<Obj>, g: &Obj, e: Expr, cache: &Obj) -> Obj {
    // `findCached? e`: `(← get).get? e`.
    let find = lift_st(
        lift,
        st_action(vec![cache.clone(), e.clone().into_obj()], |c| {
            let m: Cache =
                lean_types::externs::init::system::st::r_ref_get_(CacheRef::cast_ref(&c[0]));
            Obj::boxed(m.get(Expr::cast_ref(&c[1])).is_some() as usize)
        }),
    );
    let k = Closure::from_fn_with(
        vec![
            lift.clone(),
            monad.clone().into_obj(),
            g.clone(),
            e.into_obj(),
            cache.clone(),
        ],
        1,
        |caps, args| {
            let monad = Monad::cast_ref(&caps[1]);
            if args.into_iter().next().and_then(|o| o.unbox()) == Some(1) {
                return pure(monad, Obj::boxed(0));
            }
            // `let b ← f (); cache e b`: `g e`, the children when it says so, then the insert.
            let ge = Closure::cast_ref(&caps[2]).apply1(caps[3].clone());
            let children = Closure::from_fn_with(caps.to_vec(), 1, |caps, args| {
                let monad = Monad::cast_ref(&caps[1]);
                if args.into_iter().next().and_then(|o| o.unbox()) != Some(1) {
                    return pure(monad, Obj::boxed(0));
                }
                visit_children(
                    &caps[0],
                    monad,
                    &caps[2],
                    Expr::cast_ref(&caps[3]),
                    &caps[4],
                )
            });
            let body = bind(monad, ge, children);
            let insert = Closure::from_fn_with(
                vec![
                    caps[0].clone(),
                    caps[1].clone(),
                    caps[3].clone(),
                    caps[4].clone(),
                ],
                1,
                |caps, _| {
                    let (cache, e) = (caps[3].take(), caps[2].take());
                    let act = lift_st(
                        &caps[0],
                        st_action(vec![cache, e], |c| {
                            let r = CacheRef::cast_ref(&c[0]);
                            let m: Cache = lean_types::externs::init::system::st::r_ref_take(r);
                            let m = m.insert(Expr::cast_ref(&c[1]).clone(), Obj::boxed(0));
                            let _ = lean_types::externs::init::system::st::r_ref_put_(r, m);
                            Obj::boxed(0)
                        }),
                    );
                    let monad = Monad::cast_ref(&caps[1]).clone();
                    let k = Closure::from_fn_with(vec![monad.clone().into_obj()], 1, |c, _| {
                        pure(Monad::cast_ref(&c[0]), Obj::boxed(0))
                    });
                    bind(&monad, act, k)
                },
            );
            bind(monad, body, insert)
        },
    );
    bind(monad, find, k)
}

/// `visit g a; visit g b` (the second when the first's action has run).
fn seq(lift: &Obj, monad: &Monad<Obj>, g: &Obj, a: &Expr, rest: Vec<Expr>, cache: &Obj) -> Obj {
    let first = visit_m(lift, monad, g, a.clone(), cache);
    if rest.is_empty() {
        return first;
    }
    let k = Closure::from_fn_with(
        vec![
            lift.clone(),
            monad.clone().into_obj(),
            g.clone(),
            lean_obj::LArray::from_vec(rest).into_obj(),
            cache.clone(),
        ],
        1,
        |caps, _| {
            let rest: Vec<Expr> = lean_obj::LArray::<Expr>::cast_ref(&caps[3])
                .iter()
                .cloned()
                .collect();
            let (head, tail) = rest.split_first().expect("a nonempty rest");
            seq(
                &caps[0],
                Monad::cast_ref(&caps[1]),
                &caps[2],
                head,
                tail.to_vec(),
                &caps[4],
            )
        },
    );
    bind(monad, first, k)
}

/// The children `visit` enters when `g` says so: binder domains then bodies, a `let`'s type,
/// value and body, an application's function then argument, metadata's and projections' terms.
fn visit_children(lift: &Obj, monad: &Monad<Obj>, g: &Obj, e: &Expr, cache: &Obj) -> Obj {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => seq(lift, monad, g, binder_type, vec![body.clone()], cache),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => seq(
            lift,
            monad,
            g,
            r#type,
            vec![value.clone(), body.clone()],
            cache,
        ),
        ExprView::App { r#fn, arg } => seq(lift, monad, g, r#fn, vec![arg.clone()], cache),
        ExprView::Mdata { expr, .. } => visit_m(lift, monad, g, expr.clone(), cache),
        ExprView::Proj { r#struct, .. } => visit_m(lift, monad, g, r#struct.clone(), cache),
        _ => pure(monad, Obj::boxed(0)),
    }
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
    visit_m(lift.obj(), &monad, &g, e, cache.as_obj())
}
