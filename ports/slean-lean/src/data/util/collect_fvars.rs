//! Lean/Util/CollectFVars.lean: the free variables of an expression, in first-visit order,
//! skipping subterms without free variables and subterms already visited.

use lean_obj::{LArray, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::util::collect_f_vars::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{HashSetExt, TreeSetExt};

/// `FVarIdSet`'s order: `Name.quickCmp` on the ids' names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

/// v4.37: the visited subterms, compared by pointer (`Std.HashSet Meta.Sym.ExprPtr`).
type Visited = HashSet<lean_types::lean::meta::sym::expr_ptr::ExprPtr>;
/// `{ expr := e }`: an `ExprPtr` is represented by its expression.
fn key(e: &Expr) -> &lean_types::lean::meta::sym::expr_ptr::ExprPtr {
    Value::cast_ref(e.as_obj())
}

/// The state's fields, owned (in place when the state is exclusive).
struct St {
    visited: Visited,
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
    /// `State.add`.
    fn add(&mut self, id: FVarId) {
        let set = std::mem::replace(&mut self.set, TreeSet::empty());
        self.set = set.insert(fvar_cmp, id.clone());
        let ids = std::mem::replace(&mut self.ids, LArray::new());
        self.ids = ids.push(id);
    }
    fn visit(&mut self, e: &Expr) {
        if !e.has_fvar() || self.visited.contains(key(e)) {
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
            // v4.37 visits equal free variables that are different objects, so it skips the
            // ones already collected; up to v4.36 the structural visited set did.
            ExprView::Fvar { fvar_id } => {
                if !self.set.contains(fvar_cmp, fvar_id) {
                    self.add(fvar_id.clone())
                }
            }
            _ => {}
        }
    }
}

/// `State.ofFVarSet fvarSet fvarIds`: a state that already contains `fvarSet` and `fvarIds` (the
/// variables of `fvarSet` are not collected again), nothing visited.
#[lean_obj::lean_export("Lean.CollectFVars.State.ofFVarSet")]
pub fn state_of_fvar_set(fvar_set: TreeSet<FVarId>, fvar_ids: LArray<FVarId>) -> State {
    State::mk(HashSet::empty(), fvar_set, fvar_ids)
}

/// `instance : EmptyCollection State := ⟨State.ofFVarSet {}⟩`.
#[lean_obj::lean_export(
    "Lean.CollectFVars.instEmptyCollectionState",
    module = "Lean.Util.CollectFVars"
)]
pub fn inst_empty_collection_state() -> State {
    state_of_fvar_set(TreeSet::empty(), LArray::new())
}

/// `instance : Inhabited State := ⟨{}⟩`.
#[lean_obj::lean_export(
    "Lean.CollectFVars.instInhabitedState",
    module = "Lean.Util.CollectFVars"
)]
pub fn inst_inhabited_state() -> State {
    inst_empty_collection_state()
}

/// `State.add s fvarId`.
#[lean_obj::lean_export("Lean.CollectFVars.State.add")]
pub fn state_add(s: State, fvar_id: FVarId) -> State {
    let mut st = St::of(s);
    st.add(fvar_id);
    st.state()
}
/// `visit e s`.
#[lean_obj::lean_export("Lean.CollectFVars.visit")]
pub fn visit(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.visit(&e);
    st.state()
}
/// `main e s`.
#[lean_obj::lean_export("Lean.CollectFVars.main")]
pub fn main(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.main(&e);
    st.state()
}
/// `collectFVars s e`: `main e s`.
#[lean_obj::lean_export("Lean.collectFVars")]
pub fn collect_fvars(s: State, e: Expr) -> State {
    main(e, s)
}
