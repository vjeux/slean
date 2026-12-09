//! Lean/Util/ReplaceLevel.lean: `Level.replace` and `Expr.replaceLevel` (whose implementation,
//! `replaceUnsafe`, caches results by subterm address: a subterm seen again returns its first
//! result, so shared subterms stay shared).

use lean_calls::lean::expr as lexpr;
use lean_calls::lean::level as llevel;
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
        LevelView::Max { a0, a1 } => {
            llevel::mk_level_max_prime(replace_level_(f, a0), replace_level_(f, a1))
        }
        LevelView::Imax { a0, a1 } => {
            llevel::mk_level_i_max_prime(replace_level_(f, a0), replace_level_(f, a1))
        }
        LevelView::Succ { a0 } => llevel::mk_level_succ(replace_level_(f, a0)),
        _ => u.clone(),
    }
}
/// `Level.replace f? u`.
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
                lexpr::update_forall_e_bang(e.clone(), d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(binder_type);
                let b = self.visit(body);
                lexpr::update_lambda_e_bang(e.clone(), d, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(expr);
                lexpr::update_m_data_bang_impl(e.clone(), b)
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
                lexpr::update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.visit(r#fn);
                let a = self.visit(arg);
                lexpr::update_app_bang_impl(e, f, a)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(r#struct);
                lexpr::update_proj_bang_impl(e.clone(), b)
            }
            ExprView::Sort { u } => lexpr::update_sort_bang_impl(e, replace_level_(self.f, u)),
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().map(|u| replace_level_(self.f, u)).collect();
                lexpr::update_const_bang_impl(e.clone(), List::from_vec(us))
            }
            _ => return e.clone(),
        };
        self.cache.insert(key, r.clone());
        r
    }
}

/// `Expr.replaceLevel f? e` (`replaceUnsafe`).
pub fn replace_level(f: Obj, e: Expr) -> Expr {
    let f = Closure::from_obj(f);
    Replacer {
        f: &f,
        cache: HashMap::default(),
    }
    .visit(&e)
}
/// `ReplaceLevelImpl.replaceUnsafe f? e` (the implementation of `Expr.replaceLevel`).
pub fn replace_unsafe(f: Obj, e: Expr) -> Expr {
    replace_level(f, e)
}
