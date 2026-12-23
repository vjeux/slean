//! Lean/Util/CollectFVars.lean (Lean 4, Apache 2.0): the free variables of an expression, in the order they are first met,
//! for programs with the state that they see ([`collect_fvars`]), and for the ports without one ([`fvar_ids`]).

use lean_obj::{LArray, Value};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::util::collect_f_vars::State;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::{HashSetExt, TreeSetExt};

/// `CollectFVars.visit`: what is in `e`, if it has free variables and `first` says that it wasn't met before.
fn walk(e: &Expr, first: &mut impl FnMut(&Expr) -> bool, add: &mut impl FnMut(&FVarId)) {
    if e.has_fvar() && first(e) {
        walk_in(e, first, add);
    }
}

/// `CollectFVars.main`.
fn walk_in(e: &Expr, first: &mut impl FnMut(&Expr) -> bool, add: &mut impl FnMut(&FVarId)) {
    match e.view() {
        ExprView::Proj { r#struct, .. } => walk(r#struct, first, add),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            walk(binder_type, first, add);
            walk(body, first, add);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            walk(r#type, first, add);
            walk(value, first, add);
            walk(body, first, add);
        }
        ExprView::App { r#fn, arg } => {
            walk(r#fn, first, add);
            walk(arg, first, add);
        }
        ExprView::Mdata { expr, .. } => walk(expr, first, add),
        ExprView::Fvar { fvar_id } => add(fvar_id),
        _ => {}
    }
}

/// `(collectFVars {} e).fvarIds`: the free variables of `e`, each once, in the order they are first met. The subterms that
/// were met are known by their addresses, as `e` holds them all.
pub fn fvar_ids(e: &Expr) -> Vec<FVarId> {
    let (mut met, mut found, mut ids) = (FxHashSet::default(), FxHashSet::default(), Vec::new());
    walk(e, &mut |e| met.insert(e.as_obj().addr()), &mut |id| {
        if found.insert(id.clone()) {
            ids.push(id.clone());
        }
    });
    ids
}

/// The state's fields, owned (in place when the state is exclusive).
struct St {
    /// Up to v4.36: the visited subterms, compared structurally (`Std.HashSet Expr`).
    visited: HashSet<Expr>,
    set: TreeSet<FVarId>,
    ids: LArray<FVarId>,
}

impl St {
    fn of(s: State) -> St {
        let mut o = s.into_obj();
        let mut m = o.make_mut().expect("a CollectFVars.State");
        St {
            visited: HashSet::from_obj(m.take(0)),
            set: TreeSet::from_obj(m.take(1)),
            ids: LArray::from_obj(m.take(2)),
        }
    }

    fn state(self) -> State {
        State::mk(self.visited, self.set, self.ids)
    }

    /// `walk` or `walk_in`, with what the state has met and adding to it (`State.add`).
    fn run(self, walk: impl FnOnce(&mut dyn FnMut(&Expr) -> bool, &mut dyn FnMut(&FVarId))) -> St {
        let St {
            mut visited,
            mut set,
            mut ids,
        } = self;
        walk(
            &mut |e| {
                let first = !visited.contains(e);
                if first {
                    let v = std::mem::replace(&mut visited, HashSet::empty());
                    visited = v.insert(e.clone());
                }
                first
            },
            &mut |id| {
                let s = std::mem::replace(&mut set, TreeSet::empty());
                set = s.insert(fvar_cmp, id.clone());
                let v = std::mem::replace(&mut ids, LArray::new());
                ids = v.push(id.clone());
            },
        );
        St { visited, set, ids }
    }
}

/// `State.add s fvarId`.
#[lean_obj::lean_export("Lean.CollectFVars.State.add")]
pub fn state_add(s: State, fvar_id: FVarId) -> State {
    St::of(s).run(|_, add| add(&fvar_id)).state()
}
/// `visit e s`.
#[lean_obj::lean_export("Lean.CollectFVars.visit")]
pub fn visit(e: Expr, s: State) -> State {
    St::of(s)
        .run(|mut first, mut add| walk(&e, &mut first, &mut add))
        .state()
}
/// `main e s`.
#[lean_obj::lean_export("Lean.CollectFVars.main")]
pub fn main(e: Expr, s: State) -> State {
    St::of(s)
        .run(|mut first, mut add| walk_in(&e, &mut first, &mut add))
        .state()
}
/// `collectFVars s e`: `main e s`.
#[lean_obj::lean_export("Lean.collectFVars")]
pub fn collect_fvars(s: State, e: Expr) -> State {
    main(e, s)
}
