//! Lean/Util/CollectLevelParams.lean: the universe parameters of an expression, in first-visit
//! order, skipping levels and subterms without parameters and those already visited.

use lean_obj::{LArray, Nat, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelView};
use lean_types::lean::util::collect_level_params::{State, StateApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

/// `Level.hasParam`: bit 33 of the cached data.
fn has_param(u: &Level) -> bool {
    (u.data() >> 33) & 1 == 1
}

/// The state's fields, owned (in place when the state is exclusive).
struct St {
    visited_level: HashSet<Level>,
    visited_expr: HashSet<Expr>,
    params: LArray<Name>,
}

impl St {
    fn of(s: State) -> St {
        let mut o = s.into_obj();
        let mut m = o.make_mut().expect("a CollectLevelParams.State");
        St {
            visited_level: HashSet::from_obj(m.take(0)),
            visited_expr: HashSet::from_obj(m.take(1)),
            params: LArray::from_obj(m.take(2)),
        }
    }
    fn state(self) -> State {
        State::mk(self.visited_level, self.visited_expr, self.params)
    }
    fn visit_level(&mut self, u: &Level) {
        if !has_param(u) || self.visited_level.contains(u) {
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
            LevelView::Param { a0 } => {
                let p = std::mem::replace(&mut self.params, LArray::new());
                self.params = p.push(a0.clone());
            }
            _ => {}
        }
    }
    fn visit_levels(&mut self, us: &List<Level>) {
        for u in us.iter() {
            self.visit_level(u);
        }
    }
    fn visit_expr(&mut self, e: &Expr) {
        if !e.has_level_param() || self.visited_expr.contains(e) {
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
            ExprView::Const { us, .. } => self.visit_levels(us),
            ExprView::Sort { u } => self.visit_level(u),
            _ => {}
        }
    }
}

/// `visitLevel u s`.
#[lean_obj::lean_export("Lean.CollectLevelParams.visitLevel")]
pub fn visit_level(u: Level, s: State) -> State {
    let mut st = St::of(s);
    st.visit_level(&u);
    st.state()
}
/// `collect u s`.
#[lean_obj::lean_export("Lean.CollectLevelParams.collect")]
pub fn collect(u: Level, s: State) -> State {
    let mut st = St::of(s);
    st.collect(&u);
    st.state()
}
/// `visitLevels us s`.
#[lean_obj::lean_export("Lean.CollectLevelParams.visitLevels")]
pub fn visit_levels(us: List<Level>, s: State) -> State {
    let mut st = St::of(s);
    st.visit_levels(&us);
    st.state()
}
/// `visitExpr e s`.
#[lean_obj::lean_export("Lean.CollectLevelParams.visitExpr")]
pub fn visit_expr(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.visit_expr(&e);
    st.state()
}
/// `main e s`.
#[lean_obj::lean_export("Lean.CollectLevelParams.main")]
pub fn main(e: Expr, s: State) -> State {
    let mut st = St::of(s);
    st.main(&e);
    st.state()
}
/// `collectLevelParams s e`: `main e s`.
#[lean_obj::lean_export("Lean.collectLevelParams")]
pub fn collect_level_params(s: State, e: Expr) -> State {
    main(e, s)
}
/// `State.collect s e`.
#[lean_obj::lean_export("Lean.CollectLevelParams.State.collect")]
pub fn state_collect(s: State, e: Expr) -> State {
    main(e, s)
}
/// `State.getUnusedLevelParam s pre`: `pre`, else `pre_1`, `pre_2`, … (`appendIndexAfter`),
/// the first not among the visited levels.
#[lean_obj::lean_export("Lean.CollectLevelParams.State.getUnusedLevelParam", boxed)]
pub fn get_unused_level_param(s: &State, pre: Name) -> Level {
    let visited = s.visited_level();
    let v = Level::param(pre.clone());
    if !visited.contains(&v) {
        return v;
    }
    let mut i = 1u64;
    loop {
        let v = Level::param(append_index_after(&pre, i));
        if !visited.contains(&v) {
            return v;
        }
        i += 1;
    }
}

/// `Name.appendIndexAfter n idx` (Init/Meta, Lean's).
fn append_index_after(n: &Name, idx: u64) -> Name {
    slean_init::core_data::init::meta::defs::name_append_index_after(n.clone(), Nat::from_u64(idx))
}

/// `instance : Inhabited State := ⟨{}⟩`: empty visited level and expression sets (one
/// `Std.HashSet.empty`, 16 buckets, in both) and no parameters.
#[lean_obj::lean_export(
    "Lean.CollectLevelParams.instInhabitedState",
    module = "Lean.Util.CollectLevelParams"
)]
pub fn inst_inhabited_state() -> lean_obj::Obj {
    let buckets: LArray<lean_obj::Obj> = LArray::from_vec(vec![lean_obj::Obj::boxed(0); 16]);
    let set =
        lean_obj::Obj::new_ctor(0, [Nat::small(0).into_obj(), buckets.into_obj()], 0).finish();
    let empty: LArray<lean_obj::Obj> = LArray::new();
    lean_obj::Obj::new_ctor(0, [set.clone(), set, empty.into_obj()], 0).finish()
}
