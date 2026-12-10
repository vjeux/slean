//! Lean/Util/FoldConsts.lean: `Expr.foldConsts` (its implementation `foldUnsafe`: each subterm
//! visited once by address, each constant once by name, in depth-first order) and the used
//! constants of an expression.

use lean_containers::name::quick_cmp;
use lean_containers::{HashSetExt, TreeSetExt};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_set::basic::TreeSet;

/// The constants of `e` in `foldUnsafe`'s order, each once.
pub fn constants(e: &Expr) -> Vec<Name> {
    struct V {
        visited: slean_leanobj::fx::FxHashSet<usize>,
        consts: HashSet<Name>,
        out: Vec<Name>,
    }
    impl V {
        fn constant(&mut self, c: &Name) {
            if self.consts.contains(c) {
                return;
            }
            let s = std::mem::replace(&mut self.consts, HashSet::empty());
            self.consts = s.insert(c.clone());
            self.out.push(c.clone());
        }
        fn visit(&mut self, e: &Expr) {
            if !self.visited.insert(e.as_obj().addr()) {
                return;
            }
            match e.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    self.visit(binder_type);
                    self.visit(body);
                }
                ExprView::Mdata { expr, .. } => self.visit(expr),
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
                ExprView::Proj {
                    type_name,
                    r#struct,
                    ..
                } => {
                    self.constant(type_name);
                    self.visit(r#struct);
                }
                ExprView::Const { decl_name, .. } => self.constant(decl_name),
                _ => {}
            }
        }
    }
    let mut v = V {
        visited: slean_leanobj::fx::FxHashSet::default(),
        consts: HashSet::empty(),
        out: Vec::new(),
    };
    v.visit(e);
    v.out
}

/// `Expr.foldConsts e init f`: `f c acc` for each constant `c`, in order.
pub fn fold_consts(e: Expr, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    constants(&e)
        .into_iter()
        .fold(init, |acc, c| f.apply2(c.into_obj(), acc))
}
/// `Expr.getUsedConstants e`.
pub fn get_used_constants(e: Expr) -> LArray<Name> {
    LArray::from_vec(constants(&e))
}
/// `Expr.getUsedConstantsAsSet e`.
pub fn get_used_constants_as_set(e: Expr) -> TreeSet<Name> {
    constants(&e)
        .into_iter()
        .fold(TreeSet::empty(), |s, c| s.insert(quick_cmp, c))
}
