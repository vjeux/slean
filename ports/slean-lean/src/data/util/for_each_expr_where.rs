//! Lean/Util/ForEachExprWhere.lean: `e.forEachWhere p f`, `f` on each distinct subterm satisfying
//! the (pure) predicate `p`, with `FindExpr`'s pointer cache over the subterms already visited.
//!
//! The traversal runs when its action runs (each run with a fresh state, as `run' initCache`
//! gives): the visited cache and the set of subterms already checked live in the run's `ST.Ref`,
//! updated in place in the order compiled code updates them, and the pending subterms are a Rust
//! stack between the calls of `f`, each call's continuation resuming it (its remaining subterms an
//! array it captures).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Monad, MonadLiftT};
use lean_types::init::system::st::{Ref, STWorld};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::util::for_each_expr_where::State;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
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

/// `f` of the run's state, taken out of its cell (its fields exclusive when it is) and put back.
fn with_state<R>(r: &Obj, f: impl FnOnce(&mut LArray<Expr>, &mut HashSet<Expr>) -> R) -> R {
    let cell = LeanRef::<State>::new(r.clone()).expect("the forEachWhere state: an ST.Ref");
    let mut out = None;
    cell.modify(|s| {
        let mut visited = s.visited().clone();
        let mut checked = s.checked().clone();
        drop(s);
        out = Some(f(&mut visited, &mut checked));
        State::mk(visited, checked)
    });
    out.expect("the state")
}

/// `visited e : ForEachM m Bool`: [`visited_slot`] when the action runs.
#[lean_obj::lean_export("Lean.ForEachExprWhere.visited", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn visited(
    _world: STWorld<Obj>,
    _lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    let d = Dict::new(&inst);
    d.bind_with(
        d.pure(Obj::boxed(0)),
        vec![d.inst(), e.into_obj(), r.r#ref().clone()],
        |c, _| {
            let hit = with_state(&c[2], |visited, _| {
                visited_slot(visited, Expr::cast_ref(&c[1]))
            });
            Dict::of(&c[0]).pure(lean_types::Boxed::new(hit).into_obj())
        },
    )
}

/// `checked e : ForEachM m Bool`: [`checked_set`] when the action runs.
#[lean_obj::lean_export("Lean.ForEachExprWhere.checked", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6 borrowed), red_arg_boxed)]
pub fn checked(
    _world: STWorld<Obj>,
    _lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    let d = Dict::new(&inst);
    d.bind_with(
        d.pure(Obj::boxed(0)),
        vec![d.inst(), e.into_obj(), r.r#ref().clone()],
        |c, _| {
            let seen = with_state(&c[2], |_, checked| {
                checked_set(checked, Expr::cast_ref(&c[1]))
            });
            Dict::of(&c[0]).pure(lean_types::Boxed::new(seen).into_obj())
        },
    )
}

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

/// `go`'s traversal from the pending subterms `stack` (the next on top): each unvisited subterm,
/// `f` on it when it satisfies `p` and was not checked yet (then its subterms unless
/// `stopWhenVisited`), else its subterms; up to the next call of `f`, whose continuation resumes it.
fn run(d: &Dict, p: &Obj, f: &Obj, stop: bool, r: &Obj, mut stack: Vec<Expr>) -> Obj {
    let next = with_state(r, |visited, checked| {
        while let Some(e) = stack.pop() {
            if visited_slot(visited, &e) {
                continue;
            }
            let sat = lean_types::Boxed::<bool>::from_obj(
                Closure::cast_ref(p).apply1(e.clone().into_obj()),
            )
            .get();
            if sat && !checked_set(checked, &e) {
                if !stop {
                    push_children(&mut stack, &e);
                }
                return Some((e, std::mem::take(&mut stack)));
            }
            push_children(&mut stack, &e);
        }
        None
    });
    let Some((e, rest)) = next else {
        return d.pure(Obj::boxed(0));
    };
    let x = Closure::cast_ref(f).apply1(e.into_obj());
    let rest = LArray::from_vec(rest).into_obj();
    let caps = vec![
        d.inst(),
        p.clone(),
        f.clone(),
        lean_types::Boxed::new(stop).into_obj(),
        r.clone(),
        rest,
    ];
    d.bind_with(x, caps, |c, _| {
        let stack: Vec<Expr> = LArray::<Expr>::cast_ref(&c[5]).iter().cloned().collect();
        let stop = lean_types::Boxed::<bool>::cast_ref(&c[3]).get();
        run(&Dict::of(&c[0]), &c[1], &c[2], stop, &c[4], stack)
    })
}

/// `visit.go e : StateRefT' ω State m Unit` (`go d; go b` over binders, applications, `let`s,
/// metadata and projections): [`run`] from `e` when the action runs.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Util.ForEachExprWhere.0.Lean.ForEachExprWhere.visit.go", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6, x7, x8, x9 borrowed), red_arg_boxed)]
pub fn go(
    _world: STWorld<Obj>,
    _lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    p: Obj,
    f: Obj,
    stop_when_visited: bool,
    e: Expr,
    r: &Ref<Obj, State>,
) -> Obj {
    let d = Dict::new(&inst);
    let caps = vec![
        d.inst(),
        p,
        f,
        lean_types::Boxed::new(stop_when_visited).into_obj(),
        r.r#ref().clone(),
        e.into_obj(),
    ];
    d.bind_with(d.pure(Obj::boxed(0)), caps, |c, _| {
        let stop = lean_types::Boxed::<bool>::cast_ref(&c[3]).get();
        run(
            &Dict::of(&c[0]),
            &c[1],
            &c[2],
            stop,
            &c[4],
            vec![Expr::cast_ref(&c[5]).clone()],
        )
    })
}

/// `visit p f e stopWhenVisited` (`Expr.forEachWhere`'s implementation): `go e |>.run' initCache`,
/// a fresh state cell for each run.
#[lean_obj::lean_export("Lean.ForEachExprWhere.visit", erased = [0, 1], boxed, red_arg(x3, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn visit(
    _world: STWorld<Obj>,
    _lift: MonadLiftT<Obj, Obj>,
    inst: Monad<Obj>,
    p: Obj,
    f: Obj,
    e: Expr,
    stop_when_visited: bool,
) -> Obj {
    let d = Dict::new(&inst);
    let caps = vec![
        d.inst(),
        p,
        f,
        lean_types::Boxed::new(stop_when_visited).into_obj(),
        e.into_obj(),
    ];
    d.bind_with(d.pure(Obj::boxed(0)), caps, |c, _| {
        let cell = LeanRef::<State>::alloc(init_cache());
        let stop = lean_types::Boxed::<bool>::cast_ref(&c[3]).get();
        run(
            &Dict::of(&c[0]),
            &c[1],
            &c[2],
            stop,
            cell.as_obj(),
            vec![Expr::cast_ref(&c[4]).clone()],
        )
    })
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
