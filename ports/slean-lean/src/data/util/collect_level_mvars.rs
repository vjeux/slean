//! Lean/Util/CollectLevelMVars.lean: the universe metavariables of an expression, in first-visit
//! order, skipping levels and subterms without metavariables and those already visited.

use lean_obj::{LArray, Value};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelMVarId as LMVarId, LevelView};
use lean_types::lean::util::collect_level_m_vars::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

/// `Level.hasMVar`: bit 32 of the cached data.
fn level_has_mvar(u: &Level) -> bool {
    (u.data() >> 32) & 1 == 1
}

/// The state's fields, owned (in place when the state is exclusive).
struct St {
    visited_level: HashSet<Level>,
    visited_expr: HashSet<Expr>,
    result: LArray<LMVarId>,
}

impl St {
    fn of(s: State) -> St {
        let mut o = s.into_obj();
        let mut m = o.make_mut().expect("a CollectLevelMVars.State");
        St {
            visited_level: HashSet::from_obj(m.take(0)),
            visited_expr: HashSet::from_obj(m.take(1)),
            result: LArray::from_obj(m.take(2)),
        }
    }
    fn state(self) -> State {
        State::mk(self.visited_level, self.visited_expr, self.result)
    }
    fn visit_level(&mut self, u: &Level) {
        if !level_has_mvar(u) || self.visited_level.contains(u) {
            return;
        }
        let v = std::mem::replace(&mut self.visited_level, HashSet::empty());
        self.visited_level = v.insert(u.clone());
        self.collect(u);
    }
    fn collect(&mut self, u: &Level) {
        match u.view() {
            LevelView::Succ { a0 } => self.visit_level(a0),
            LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
                self.visit_level(a0);
                self.visit_level(a1);
            }
            LevelView::Mvar { a0 } => {
                let r = std::mem::replace(&mut self.result, LArray::new());
                self.result = r.push(a0.clone());
            }
            _ => {}
        }
    }
    fn visit_expr(&mut self, e: &Expr) {
        // `Expr.hasMVar`: expression or universe metavariables.
        if !(e.has_expr_mvar() || e.has_level_mvar()) || self.visited_expr.contains(e) {
            return;
        }
        let v = std::mem::replace(&mut self.visited_expr, HashSet::empty());
        self.visited_expr = v.insert(e.clone());
        self.main(e);
    }
    fn main(&mut self, e: &Expr) {
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit_expr(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                self.visit_expr(binder_type);
                self.visit_expr(body);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.visit_expr(r#type);
                self.visit_expr(value);
                self.visit_expr(body);
            }
            ExprView::App { r#fn, arg } => {
                self.visit_expr(r#fn);
                self.visit_expr(arg);
            }
            ExprView::Mdata { expr, .. } => self.visit_expr(expr),
            ExprView::Const { us, .. } => {
                for u in us.iter() {
                    self.visit_level(u);
                }
            }
            ExprView::Sort { u } => self.visit_level(u),
            _ => {}
        }
    }
}

/// `visitLevel u s`.
#[lean_obj::lean_export("Lean.CollectLevelMVars.visitLevel")]
pub fn visit_level(u: Level, s: State) -> State {
    let mut st = St::of(s);
    st.visit_level(&u);
    st.state()
}
/// `collect u s`.
#[lean_obj::lean_export("Lean.CollectLevelMVars.collect")]
pub fn collect(u: Level, s: State) -> State {
    let mut st = St::of(s);
    st.collect(&u);
    st.state()
}
/// `visitExpr e s`.
#[lean_obj::lean_export("Lean.CollectLevelMVars.visitExpr")]
pub fn visit_expr(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.visit_expr(&e);
    st.state()
}
/// `main e s`.
#[lean_obj::lean_export("Lean.CollectLevelMVars.main")]
pub fn main(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.main(&e);
    st.state()
}
/// `collectLevelMVars s e`: `main e s`.
#[lean_obj::lean_export("Lean.collectLevelMVars")]
pub fn collect_level_mvars(s: State, e: Expr) -> State {
    main(e, s)
}

/// `instance : Inhabited State := ⟨{}⟩` (src/Lean/Util/CollectLevelMVars.lean): empty visited level
/// and expression sets (`Std.HashSet.empty`, 16 buckets) and no result.
#[lean_obj::lean_export(
    "Lean.CollectLevelMVars.instInhabitedState",
    module = "Lean.Util.CollectLevelMVars"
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
    lean_obj::Obj::new_ctor(0, [set.clone(), set, empty.into_obj()], 0).finish()
}
