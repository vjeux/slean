//! Lean/Util/ForEachExprWhere.lean: `e.forEachWhere p f`, `f` on each distinct subterm satisfying
//! the (pure) predicate `p`, with `FindExpr`'s pointer cache over the subterms already visited.
//!
//! In a program's monad each step is asked for as Lean's `do` blocks ask; slean's own code goes
//! through a term with [`for_each_where`].

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Monad, MonadLiftT};
use lean_types::init::system::st::{Ref, STWorld};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::util::for_each_expr_where::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_init::system::init::control::state_ref;
use slean_rt::containers::HashSetExt as _;

/// `cacheSize`: the visited cache's slots, `8192 - 1`.
#[lean_obj::lean_export(
    "Lean.ForEachExprWhere.cacheSize",
    module = "Lean.Util.ForEachExprWhere"
)]
pub fn cache_size() -> usize {
    8191
}

/// `notAnExpr` (private): the visited cache's initial entries, a value that is no expression.
#[lean_obj::lean_export(
    "_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.notAnExpr",
    module = "Lean.Util.ForEachExprWhere"
)]
pub fn not_an_expr() -> lean_types::Prod<Obj, Obj> {
    lean_types::Prod::new(Obj::boxed(0), Obj::boxed(0))
}

/// `initCache`: an empty visited cache and no checked subterms.
#[lean_obj::lean_export(
    "Lean.ForEachExprWhere.initCache",
    module = "Lean.Util.ForEachExprWhere"
)]
pub fn init_cache() -> State {
    let not_an_expr = not_an_expr().into_obj();
    let visited: Vec<Expr> = (0..cache_size())
        .map(|_| Expr::from_obj(not_an_expr.clone()))
        .collect();
    State::mk(LArray::from_vec(visited), HashSet::empty())
}

/// `visited e` on the cache itself: whether `e`'s slot holds `e` (by address), else `e` put there.
fn visited_slot(visited: &mut LArray<Expr>, e: &Expr) -> bool {
    let h = e.as_obj().addr();
    let i = h % cache_size();
    if visited.get(i).expect("a cache slot").as_obj().addr() == h {
        return true;
    }
    visited.make_mut().set(i, e.clone());
    false
}

/// `checked e` on the set itself: whether `e` was checked already, else `e` added.
fn checked_set(checked: &mut HashSet<Expr>, e: &Expr) -> bool {
    if checked.contains(e) {
        return true;
    }
    let set = std::mem::replace(checked, HashSet::empty());
    *checked = set.insert(e.clone());
    false
}

/// What every step of a traversal holds: `MonadLiftT (ST ω) m`, `Monad m` and the state's reference; then `p`, `f` and
/// `stopWhenVisited` where it goes through terms.
const LIFT: usize = 0;
const MONAD: usize = 1;
const STATE: usize = 2;
const P: usize = 3;
const F: usize = 4;
const STOP: usize = 5;

/// `do let s ← get; if has s e then return true else modify (put · e); return false`: whether `e` is in the state.
fn test_and_put(
    c: &[Obj],
    e: &Obj,
    has: fn(&State, &Expr) -> bool,
    put: fn(State, Expr) -> State,
) -> Obj {
    let d = Dict::of(&c[MONAD]);
    let yes = |b: bool| lean_types::Boxed::new(b).into_obj();
    let lift = |c: &[Obj]| MonadLiftT::<Obj, Obj>::from_obj(c[LIFT].clone());
    let get = state_ref::get(lift(c), Ref::cast_ref(&c[STATE]));
    let with = vec![
        c[LIFT].clone(),
        c[MONAD].clone(),
        c[STATE].clone(),
        e.clone(),
    ];
    d.bind_with(get, with, move |c, s| {
        let d = Dict::of(&c[MONAD]);
        if has(State::cast_ref(&s), Expr::cast_ref(&c[P])) {
            return d.pure(yes(true));
        }
        drop(s);
        let lift = lift(c);
        let put = Closure::from_fn_with([c[P].take()], 1, move |c, mut args| {
            let state = put(State::from_obj(args[0].take()), Expr::from_obj(c[0].take()));
            lean_types::Prod::<Obj, Obj>::new(Obj::boxed(0), state.into_obj()).into_obj()
        });
        let put = state_ref::modify_get(lift, put.into_obj(), Ref::cast_ref(&c[STATE]));
        d.bind_with(put, vec![d.inst()], move |c, _| {
            Dict::of(&c[0]).pure(yes(false))
        })
    })
}

/// `visited e`: whether `e`'s slot holds `e` (by its address), else `e` put there.
fn visited_in(c: &[Obj], e: &Obj) -> Obj {
    fn slot(e: &Expr) -> usize {
        e.as_obj().addr() % cache_size()
    }
    test_and_put(
        c,
        e,
        |s, e| {
            // (Lean's `uget`: a state of a program's own may have fewer slots)
            let held = s.visited().get(slot(e));
            held.is_some_and(|held| held.as_obj().addr() == e.as_obj().addr())
        },
        |s, e| {
            let mut visited = s.visited().clone();
            let s = s.with_visited(LArray::new());
            let i = slot(&e);
            if i < visited.len() {
                visited.make_mut().set(i, e);
            }
            s.with_visited(visited)
        },
    )
}

/// `checked e`: whether `e` was checked before, else `e` added.
fn checked_in(c: &[Obj], e: &Obj) -> Obj {
    test_and_put(
        c,
        e,
        |s, e| s.checked().contains(e),
        |s, e| {
            let checked = s.checked().clone();
            let s = s.with_checked(HashSet::empty());
            s.with_checked(checked.insert(e))
        },
    )
}

/// `visited e : ForEachM m Bool`.
#[lean_obj::lean_export("Lean.ForEachExprWhere.visited", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn visited(
    _world: STWorld<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    visited_in(
        &[lift.into_obj(), inst.into_obj(), r.as_obj().clone()],
        e.as_obj(),
    )
}

/// `checked e : ForEachM m Bool`.
#[lean_obj::lean_export("Lean.ForEachExprWhere.checked", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn checked(
    _world: STWorld<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    checked_in(
        &[lift.into_obj(), inst.into_obj(), r.as_obj().clone()],
        e.as_obj(),
    )
}

/// `visit.go e` (`c`: [`LIFT`] to [`STOP`]).
fn go_in(c: &[Obj], e: Obj) -> Obj {
    let d = Dict::of(&c[MONAD]);
    let visited = visited_in(c, &e);
    let with = [c.to_vec(), vec![e]].concat();
    d.bind_with(visited, with, |c, b| {
        let d = Dict::of(&c[MONAD]);
        if b.unbox() == Some(1) {
            return d.pure(Obj::boxed(0));
        }
        if Closure::cast_ref(&c[P]).apply1(c[E].clone()).unbox() != Some(1) {
            return go_on_below(c);
        }
        d.bind_with(checked_in(&c[..P], &c[E]), c.to_vec(), |c, b| {
            if b.unbox() == Some(1) {
                return go_on_below(c);
            }
            let x = Closure::cast_ref(&c[F]).apply1(c[E].clone());
            Dict::of(&c[MONAD]).bind_with(x, c.to_vec(), |c, _| match c[STOP].unbox() {
                Some(1) => Dict::of(&c[MONAD]).pure(Obj::boxed(0)),
                _ => go_on_below(c),
            })
        })
    })
}
/// The expression, after what every step holds.
const E: usize = 6;

/// `e`'s subterms in the order `go` visits them, pushed so the first is on top.
fn push_children(stack: &mut Vec<Expr>, e: &Expr) {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            stack.push(body.clone());
            stack.push(binder_type.clone());
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            stack.push(body.clone());
            stack.push(value.clone());
            stack.push(r#type.clone());
        }
        ExprView::App { r#fn, arg } => {
            stack.push(arg.clone());
            stack.push(r#fn.clone());
        }
        ExprView::Mdata { expr, .. } => stack.push(expr.clone()),
        ExprView::Proj { r#struct, .. } => stack.push(r#struct.clone()),
        _ => {}
    }
}

/// `go` on the subterms of the expression at [`E`], one bound to the next.
fn go_on_below(c: &[Obj]) -> Obj {
    let mut parts = Vec::new();
    push_children(&mut parts, Expr::cast_ref(&c[E]));
    let parts = parts.into_iter().rev().map(Value::into_obj).collect();
    fn from(c: &[Obj], parts: LArray<Obj>, i: usize) -> Obj {
        let d = Dict::of(&c[MONAD]);
        let Some(e) = parts.get(i).cloned() else {
            return d.pure(Obj::boxed(0));
        };
        let x = go_in(c, e);
        if i + 1 == parts.len() {
            return x;
        }
        d.bind_with(
            x,
            [c.to_vec(), vec![parts.into_obj()]].concat(),
            move |c, _| from(&c[..E], LArray::from_obj(c[E].clone()), i + 1),
        )
    }
    from(&c[..E], LArray::from_vec(parts), 0)
}

/// `visit.go e : StateRefT' ω State m Unit`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.visit.go", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6, x7, x8, x9 borrowed), red_arg_boxed)]
pub fn go(
    _world: STWorld<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    p: Obj,
    f: Obj,
    stop_when_visited: bool,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    let stop = lean_types::Boxed::new(stop_when_visited).into_obj();
    let state = r.as_obj().clone();
    go_in(
        &[lift.into_obj(), inst.into_obj(), state, p, f, stop],
        e.into_obj(),
    )
}

/// `visit p f e stopWhenVisited` (`Expr.forEachWhere`'s implementation): `go e |>.run' initCache`.
#[lean_obj::lean_export("Lean.ForEachExprWhere.visit", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn visit(
    _world: STWorld<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    p: Obj,
    f: Obj,
    e: Expr,
    stop_when_visited: bool,
) -> Obj {
    let stop = lean_types::Boxed::new(stop_when_visited).into_obj();
    let caps = [
        lift.as_obj().clone(),
        inst.as_obj().clone(),
        p,
        f,
        stop,
        e.into_obj(),
    ];
    let walk = Closure::from_fn_with(caps, 1, |c, mut r| {
        let c = c.iter_mut().map(Obj::take).collect::<Vec<_>>();
        let held = [
            c[0].clone(),
            c[1].clone(),
            r[0].take(),
            c[2].clone(),
            c[3].clone(),
            c[4].clone(),
        ];
        go_in(&held, c[5].clone())
    });
    let init = init_cache().into_obj();
    slean_init::core_data::init::control::state_ref::run_prime(inst, lift, walk.into_obj(), init)
}

/// `(ForEachExprWhere.visit p f e stopWhenVisited).run' initCache` with Rust callbacks
/// (`e.forEachWhere p f stopWhenVisited` on a fresh cache): `f` on each subterm satisfying `p`,
/// once per structurally equal subterm, in `visit`'s order (a subterm satisfying `p` is passed to
/// `f` before the rest of the traversal; its children are visited unless `stop_when_visited`).
pub fn for_each_where<E>(
    e: &Expr,
    p: impl Fn(&Expr) -> bool,
    mut f: impl FnMut(&Expr) -> Result<(), E>,
    stop_when_visited: bool,
) -> Result<(), E> {
    let st = init_cache();
    let mut visited = st.visited().clone();
    let mut checked = st.checked().clone();
    drop(st);
    let mut stack = vec![e.clone()];
    while let Some(e) = stack.pop() {
        if visited_slot(&mut visited, &e) {
            continue;
        }
        if p(&e) && !checked_set(&mut checked, &e) {
            if !stop_when_visited {
                push_children(&mut stack, &e);
            }
            f(&e)?;
            continue;
        }
        push_children(&mut stack, &e);
    }
    Ok(())
}
