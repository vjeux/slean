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

/// `FoldConstsImpl.fold f e acc : FoldM α` (`StateM State`, src/Lean/Util/FoldConsts.lean): `f`
/// applied to each constant of `e` not yet in `visitedConsts`, each subterm visited once by
/// address (`visited`), depth first; the state threaded through and returned.
pub fn fold_impl(
    f: Obj,
    e: Expr,
    acc: Obj,
    st: lean_types::lean::util::fold_consts::State,
) -> lean_types::Prod<Obj, lean_types::lean::util::fold_consts::State> {
    use lean_types::lean::util::fold_consts::{State, StateApi as _};
    use lean_types::{Prod, ProdApi as _};
    struct V {
        f: Closure,
        visited: Obj,
        consts: HashSet<Name>,
    }
    impl V {
        fn constant(&mut self, c: &Name, acc: Obj) -> Obj {
            if self.consts.contains(c) {
                return acc;
            }
            let s = std::mem::replace(&mut self.consts, HashSet::empty());
            self.consts = s.insert(c.clone());
            self.f.apply2(c.clone().into_obj(), acc)
        }
        fn visit(&mut self, e: &Expr, acc: Obj) -> Obj {
            if super::ptr_set::ptr_set_contains(&self.visited, e.clone().into_obj()) {
                return acc;
            }
            let v = std::mem::replace(&mut self.visited, Obj::boxed(0));
            self.visited = super::ptr_set::ptr_set_insert(v, e.clone().into_obj());
            match e.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    let acc = self.visit(binder_type, acc);
                    self.visit(body, acc)
                }
                ExprView::Mdata { expr, .. } => self.visit(expr, acc),
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    let acc = self.visit(r#type, acc);
                    let acc = self.visit(value, acc);
                    self.visit(body, acc)
                }
                ExprView::App { r#fn, arg } => {
                    let acc = self.visit(r#fn, acc);
                    self.visit(arg, acc)
                }
                ExprView::Proj {
                    type_name,
                    r#struct,
                    ..
                } => {
                    let acc = self.constant(type_name, acc);
                    self.visit(r#struct, acc)
                }
                ExprView::Const { decl_name, .. } => self.constant(decl_name, acc),
                _ => acc,
            }
        }
    }
    let mut v = V {
        f: Closure::from_obj(f),
        visited: st.visited().clone(),
        consts: st.visited_consts().clone(),
    };
    drop(st);
    let acc = v.visit(&e, acc);
    Prod::new(acc, State::mk(v.visited, v.consts))
}

/// `ConstantInfo.getUsedConstantsAsSet c` (src/Lean/Util/FoldConsts.lean): the constants of the
/// type, appended with those of the value (opaque values too), else an inductive's constructors,
/// a constructor's own name or a recursor's `all`.
pub fn constant_info_get_used_constants_as_set(
    c: lean_types::lean::declaration::ConstantInfo,
) -> TreeSet<Name> {
    use crate::data::name_map::basic::{name_set_append, name_set_insert, name_set_of_list};
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::prelude::*;
    let ty = get_used_constants_as_set(
        crate::vocab::declaration::to_constant_val(&c)
            .r#type()
            .clone(),
    );
    let rest = match crate::vocab::declaration::value_q(c.clone(), true).get() {
        Some(v) => get_used_constants_as_set(v.clone()),
        None => match c.view() {
            ConstantInfoView::InductInfo { val } => name_set_of_list(val.ctors()),
            ConstantInfoView::CtorInfo { val } => {
                name_set_insert(TreeSet::empty(), val.to_constant_val().name().clone())
            }
            ConstantInfoView::RecInfo { val } => name_set_of_list(val.all()),
            _ => TreeSet::empty(),
        },
    };
    name_set_append(ty, rest)
}
