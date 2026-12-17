//! Lean/Util/ReplaceLevel.lean: `Level.replace` and `Expr.replaceLevel` (whose implementation,
//! `replaceUnsafe`, caches results by subterm address: a subterm seen again returns its first
//! result, so shared subterms stay shared).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelView};
use lean_types::prelude::*;
use slean_leanobj::fx::FxHashMap as HashMap;

type LOption<T> = lean_types::Option<T>;

fn replace_level_(f: &Closure, u: &Level) -> Level {
    let r = LOption::<Level>::from_obj(f.apply1(u.clone().into_obj()));
    if let Some(v) = r.get() {
        return v.clone();
    }
    match u.view() {
        LevelView::Max { a0, a1 } => crate::data::vocab::level::mk_level_max_prime(
            replace_level_(f, a0),
            replace_level_(f, a1),
        ),
        LevelView::Imax { a0, a1 } => crate::data::vocab::level::mk_level_imax_prime(
            replace_level_(f, a0),
            replace_level_(f, a1),
        ),
        LevelView::Succ { a0 } => crate::data::vocab::level::mk_level_succ(replace_level_(f, a0)),
        _ => u.clone(),
    }
}
/// `Level.replace f? u`.
#[lean_obj::lean_export("Lean.Level.replace")]
pub fn level_replace(f: Obj, u: Level) -> Level {
    replace_level_(&Closure::from_obj(f), &u)
}

struct Replacer<'a> {
    f: &'a Closure,
    cache: HashMap<usize, Expr>,
}

impl Replacer<'_> {
    fn visit(&mut self, e: &Expr) -> Expr {
        let key = e.as_obj().addr();
        if let Some(r) = self.cache.get(&key) {
            return r.clone();
        }
        let r = match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(binder_type);
                let b = self.visit(body);
                crate::data::vocab::expr3::update_forall_e_bang(e.clone(), d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(binder_type);
                let b = self.visit(body);
                crate::data::vocab::expr3::update_lambda_e_bang(e.clone(), d, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(expr);
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(r#type);
                let v = self.visit(value);
                let b = self.visit(body);
                crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.visit(r#fn);
                let a = self.visit(arg);
                crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(e, f, a)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(r#struct);
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), b)
            }
            ExprView::Sort { u } => {
                crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(
                    e,
                    replace_level_(self.f, u),
                )
            }
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().map(|u| replace_level_(self.f, u)).collect();
                crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(
                    e.clone(),
                    List::from_vec(us),
                )
            }
            _ => return e.clone(),
        };
        self.cache.insert(key, r.clone());
        r
    }
}

/// `Expr.replaceLevel f? e` (`replaceUnsafe`).
#[lean_obj::lean_export("Lean.Expr.replaceLevel")]
pub fn replace_level(f: Obj, e: Expr) -> Expr {
    let f = Closure::from_obj(f);
    Replacer {
        f: &f,
        cache: HashMap::default(),
    }
    .visit(&e)
}
/// `ReplaceLevelImpl.replaceUnsafe f? e` (the implementation of `Expr.replaceLevel`).
#[lean_obj::lean_export("Lean.Expr.ReplaceLevelImpl.replaceUnsafe")]
pub fn replace_unsafe(f: Obj, e: Expr) -> Expr {
    replace_level(f, e)
}

/// `ReplaceLevelImpl`'s cache at Lean's ABI (`ReplaceM := StateM State`, results `(a, state)`):
/// slots indexed by `ptrAddrUnsafe e % size`, a hit when the slot's key is `e` itself.
pub mod impl_entries {
    use super::*;
    use lean_obj::LArray;
    use lean_types::lean::util::replace_level::{State, StateApi};
    use lean_types::{Prod, ProdApi};

    fn closed<T: Value>(
        cell: &'static std::sync::OnceLock<lean_obj::Shared<T>>,
        init: impl FnOnce() -> T,
    ) -> T {
        cell.get_or_init(|| lean_obj::Shared::new(init()))
            .get()
            .clone()
    }

    /// `cacheSize`: `8192 - 1`.
    #[lean_obj::lean_export(
        "Lean.Expr.ReplaceLevelImpl.cacheSize",
        module = "Lean.Util.ReplaceLevel"
    )]
    pub fn cache_size() -> usize {
        8191
    }

    /// `notAnExpr`: `((), ())`, an object no `Expr` can be.
    #[lean_obj::lean_export(
        "_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.notAnExpr",
        module = "Lean.Util.ReplaceLevel"
    )]
    pub fn not_an_expr() -> Obj {
        static CELL: std::sync::OnceLock<lean_obj::Shared<Obj>> = std::sync::OnceLock::new();
        closed(&CELL, || {
            Prod::<Obj, Obj>::new(Obj::boxed(0), Obj::boxed(0)).into_obj()
        })
    }

    /// `initCache`: every key `notAnExpr`, every result `default` (`mkConst `_inhabitedExprDummy`).
    #[lean_obj::lean_export(
        "Lean.Expr.ReplaceLevelImpl.initCache",
        module = "Lean.Util.ReplaceLevel"
    )]
    pub fn init_cache() -> State {
        static CELL: std::sync::OnceLock<lean_obj::Shared<State>> = std::sync::OnceLock::new();
        closed(&CELL, || {
            let key = Expr::from_obj(not_an_expr());
            let dummy = crate::data::vocab::expr::mk_const(
                slean_init::core_data::init::prelude::name_mk_str1(lean_obj::LString::new(
                    "_inhabitedExprDummy",
                )),
                List::nil(),
            );
            State::mk(
                LArray::from_vec(vec![key; cache_size()]),
                LArray::from_vec(vec![dummy; cache_size()]),
            )
        })
    }

    fn pair(e: Expr, s: State) -> Obj {
        Prod::<Expr, State>::new(e, s).into_obj()
    }

    fn cache_r(i: usize, key: Expr, result: &Expr, s: State) -> State {
        let keys = s.keys().clone().set(i, key);
        let results = s.results().clone().set(i, result.clone());
        State::mk(keys, results)
    }

    /// `cache i key result`.
    #[lean_obj::lean_export("Lean.Expr.ReplaceLevelImpl.cache", boxed)]
    pub fn cache(i: usize, key: Expr, result: Expr, s: State) -> Obj {
        let s = cache_r(i, key, &result, s);
        pair(result, s)
    }

    fn visit_r(f: &Closure, size: usize, e: &Expr, s: &mut State) -> Expr {
        let h = e.as_obj().addr();
        let i = h % size;
        if s.keys().get(i).is_some_and(|k| k.as_obj().addr() == h) {
            return s.results().get(i).cloned().expect("i < results.size");
        }
        let r = match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = visit_r(f, size, binder_type, s);
                let b = visit_r(f, size, body, s);
                crate::data::vocab::expr3::update_forall_e_bang(e.clone(), d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = visit_r(f, size, binder_type, s);
                let b = visit_r(f, size, body, s);
                crate::data::vocab::expr3::update_lambda_e_bang(e.clone(), d, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = visit_r(f, size, expr, s);
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = visit_r(f, size, r#type, s);
                let v = visit_r(f, size, value, s);
                let b = visit_r(f, size, body, s);
                crate::data::vocab::expr3::update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::App { r#fn, arg } => {
                let g = visit_r(f, size, r#fn, s);
                let a = visit_r(f, size, arg, s);
                crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(e, g, a)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = visit_r(f, size, r#struct, s);
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), b)
            }
            ExprView::Sort { u } => {
                crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(
                    e,
                    replace_level_(f, u),
                )
            }
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().map(|u| replace_level_(f, u)).collect();
                crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(
                    e.clone(),
                    List::from_vec(us),
                )
            }
            _ => return e.clone(),
        };
        let st = std::mem::replace(
            s,
            State::mk(LArray::from_vec(vec![]), LArray::from_vec(vec![])),
        );
        *s = cache_r(i, e.clone(), &r, st);
        r
    }

    /// `replaceUnsafeM.visit f? size e`.
    #[lean_obj::lean_export(
        "_private.Lean.Util.ReplaceLevel.0.Lean.Expr.ReplaceLevelImpl.replaceUnsafeM.visit",
        boxed
    )]
    pub fn visit(f: Obj, size: usize, e: Expr, s: State) -> Obj {
        let f = Closure::from_obj(f);
        let mut s = s;
        let r = visit_r(&f, size, &e, &mut s);
        pair(r, s)
    }

    /// `replaceUnsafeM f? size e`.
    #[lean_obj::lean_export("Lean.Expr.ReplaceLevelImpl.replaceUnsafeM", boxed)]
    pub fn replace_unsafe_m(f: Obj, size: usize, e: Expr, s: State) -> Obj {
        visit(f, size, e, s)
    }
}
