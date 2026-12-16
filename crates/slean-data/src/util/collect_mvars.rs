//! Lean/Util/CollectMVars.lean: the expression metavariables of an expression, in first-visit
//! order (with repetitions only across separate calls), skipping subterms without metavariables
//! and subterms already visited.

use lean_containers::HashSetExt;
use lean_obj::{LArray, Value};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::util::collect_m_vars::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;

slean_version::if_ge_4_37! {
    use lean_containers::TreeSetExt;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;

    /// v4.37: the visited subterms, compared by pointer (`Std.HashSet Meta.Sym.ExprPtr`).
    type Visited = HashSet<lean_types::lean::meta::sym::expr_ptr::ExprPtr>;
    /// `{ expr := e }`: an `ExprPtr` is represented by its expression.
    fn key(e: &Expr) -> &lean_types::lean::meta::sym::expr_ptr::ExprPtr {
        Value::cast_ref(e.as_obj())
    }
    /// v4.37's `MVarIdSet` order: `Name.quickCmp` on the ids' names.
    fn mvar_cmp(a: &MVarId, b: &MVarId) -> std::cmp::Ordering {
        lean_containers::name::quick_cmp(
            lean_types::init::prelude::Name::cast_ref(a.as_obj()),
            lean_types::init::prelude::Name::cast_ref(b.as_obj()),
        )
    }
    /// v4.37's `mvarSet`: the metavariables in `result`.
    type MVarSet = TreeSet<MVarId>;
}
slean_version::if_lt_4_37! {
    /// Up to v4.36: the visited subterms, compared structurally (`Std.HashSet Expr`).
    type Visited = HashSet<Expr>;
    fn key(e: &Expr) -> &Expr {
        e
    }
    /// Up to v4.36 the state has no set of the collected metavariables.
    type MVarSet = ();
}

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
        slean_version::if_else_ge_4_37!({
            St {
                visited: HashSet::from_obj(m.take(0)),
                mvar_set: TreeSet::from_obj(m.take(1)),
                result: LArray::from_obj(m.take(2)),
            }
        } else {
            St {
                visited: HashSet::from_obj(m.take(0)),
                mvar_set: (),
                result: LArray::from_obj(m.take(1)),
            }
        })
    }
    fn state(self) -> State {
        slean_version::if_else_ge_4_37!({
            State::mk(self.visited, self.mvar_set, self.result)
        } else {
            {
                let () = self.mvar_set;
                State::mk(self.visited, self.result)
            }
        })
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
                slean_version::if_else_ge_4_37!({
                    if self.mvar_set.contains(mvar_cmp, mvar_id) {
                        return;
                    }
                    let s = std::mem::replace(&mut self.mvar_set, TreeSet::empty());
                    self.mvar_set = s.insert(mvar_cmp, mvar_id.clone());
                } else {});
                let r = std::mem::replace(&mut self.result, LArray::new());
                self.result = r.push(mvar_id.clone());
            }
            _ => {}
        }
    }
}

/// `visit e s`.
pub fn visit(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.visit(&e);
    st.state()
}
/// `main e s`.
pub fn main(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.main(&e);
    st.state()
}
/// `Expr.collectMVars s e`: `visit e s`.
pub fn collect_mvars(s: State, e: Expr) -> State {
    visit(e, s)
}

/// `instance : Inhabited State := ⟨{}⟩`: an empty visited set (`Std.HashSet.empty`, 16 buckets),
/// in v4.37 an empty `mvarSet` (a `TreeSet`'s leaf), and no result.
pub fn inst_inhabited_state() -> lean_obj::Obj {
    let buckets: LArray<lean_obj::Obj> = LArray::from_vec(vec![lean_obj::Obj::boxed(0); 16]);
    let set = lean_obj::Obj::new_ctor(
        0,
        [lean_obj::Nat::small(0).into_obj(), buckets.into_obj()],
        0,
    )
    .finish();
    let empty: LArray<lean_obj::Obj> = LArray::new();
    slean_version::if_else_ge_4_37!({
        lean_obj::Obj::new_ctor(
            0,
            [set, TreeSet::<MVarId>::empty().into_obj(), empty.into_obj()],
            0,
        )
        .finish()
    } else {
        lean_obj::Obj::new_ctor(0, [set, empty.into_obj()], 0).finish()
    })
}
