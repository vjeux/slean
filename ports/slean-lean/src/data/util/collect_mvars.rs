//! Lean/Util/CollectMVars.lean: the expression metavariables of an expression, in first-visit
//! order (with repetitions only across separate calls), skipping subterms without metavariables
//! and subterms already visited.

use lean_obj::{LArray, Value};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::util::collect_m_vars::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

/// Up to v4.36: the visited subterms, compared structurally (`Std.HashSet Expr`).
type Visited = HashSet<Expr>;
fn key(e: &Expr) -> &Expr {
    e
}
/// Up to v4.36 the state has no set of the collected metavariables.
type MVarSet = ();

/// The state's fields, owned (in place when the state is exclusive).
struct St {
    visited: Visited,
    mvar_set: MVarSet,
    result: LArray<MVarId>,
}

impl St {
    fn of(s: State) -> St {
        let mut o = s.into_obj();
        let mut m = o.make_mut().expect("a CollectMVars.State");

        St {
            visited: HashSet::from_obj(m.take(0)),
            mvar_set: (),
            result: LArray::from_obj(m.take(1)),
        }
    }
    fn state(self) -> State {
        {
            let () = self.mvar_set;
            State::mk(self.visited, self.result)
        }
    }
    fn visit(&mut self, e: &Expr) {
        if !e.has_expr_mvar() || self.visited.contains(key(e)) {
            return;
        }
        let v = std::mem::replace(&mut self.visited, HashSet::empty());
        self.visited = v.insert(key(e).clone());
        self.main(e);
    }
    fn main(&mut self, e: &Expr) {
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                self.visit(binder_type);
                self.visit(body);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.visit(r#type);
                self.visit(value);
                self.visit(body);
            }
            ExprView::App { r#fn, arg } => {
                self.visit(r#fn);
                self.visit(arg);
            }
            ExprView::Mdata { expr, .. } => self.visit(expr),
            ExprView::Mvar { mvar_id } => {
                // v4.37 visits equal metavariables that are different objects, so it skips the
                // ones already in `result` (`mvarSet`); up to v4.36 the structural visited set
                // did.
                let r = std::mem::replace(&mut self.result, LArray::new());
                self.result = r.push(mvar_id.clone());
            }
            _ => {}
        }
    }
}

/// `visit e s`.
#[lean_obj::lean_export("Lean.CollectMVars.visit")]
pub fn visit(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.visit(&e);
    st.state()
}
/// `main e s`.
#[lean_obj::lean_export("Lean.CollectMVars.main")]
pub fn main(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.main(&e);
    st.state()
}
/// `Expr.collectMVars s e`: `visit e s`.
#[lean_obj::lean_export("Lean.Expr.collectMVars")]
pub fn collect_mvars(s: State, e: Expr) -> State {
    visit(e, s)
}

/// `(e.collectMVars {}).result`: the metavariables of `e` in first-occurrence order.
pub fn collect_mvars_of(e: &Expr) -> Vec<MVarId> {
    let s = collect_mvars(State::mk(HashSet::empty(), LArray::new()), e.clone());
    s.result().iter().cloned().collect()
}

/// `instance : Inhabited State := ⟨{}⟩`: an empty visited set (`Std.HashSet.empty`, 16 buckets),
/// in v4.37 an empty `mvarSet` (a `TreeSet`'s leaf), and no result.
#[lean_obj::lean_export(
    "Lean.CollectMVars.instInhabitedState",
    module = "Lean.Util.CollectMVars"
)]
pub fn inst_inhabited_state() -> lean_obj::Obj {
    let buckets: LArray<lean_obj::Obj> = LArray::from_vec(vec![lean_obj::Obj::boxed(0); 16]);
    let set = lean_obj::Obj::new_ctor(
        0,
        [lean_obj::Nat::small(0).into_obj(), buckets.into_obj()],
        0,
    )
    .finish();
    let empty: LArray<lean_obj::Obj> = LArray::new();

    lean_obj::Obj::new_ctor(0, [set, empty.into_obj()], 0).finish()
}
