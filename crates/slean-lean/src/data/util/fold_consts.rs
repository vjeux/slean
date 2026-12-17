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

/// What one traversal of an expression finds (spec 023 FR9): `foldUnsafe`'s constants in its
/// order, each once (the `.const` names and the projections' structure names), which of them occur
/// as `.const` subterms, and whether an `mdata` node occurs.
pub struct Summary {
    /// The constants in `foldUnsafe`'s order (`Expr.getUsedConstants`).
    pub used: Vec<Name>,
    /// Per constant of `used`: whether it occurs as a `.const` subterm (not only as a
    /// projection's structure name).
    const_flags: Vec<bool>,
    /// Whether an `mdata` node occurs.
    pub has_mdata: bool,
}

impl Summary {
    /// Whether a `.const` subterm's name satisfies `p`: `(e.find? fun e => e.isConst && p
    /// e.constName!).isSome`, and `hasSorry` with `p` naming `sorryAx`.
    pub fn has_const(&self, mut p: impl FnMut(&Name) -> bool) -> bool {
        self.used
            .iter()
            .zip(&self.const_flags)
            .any(|(n, &c)| c && p(n))
    }
}

/// A name keyed by its value (`Name.hash`, then `Name.quickCmp`).
struct NameKey(Name);
impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_containers::name::hash_of(self.0.obj()));
    }
}
impl PartialEq for NameKey {
    fn eq(&self, o: &Self) -> bool {
        quick_cmp(&self.0, &o.0) == std::cmp::Ordering::Equal
    }
}
impl Eq for NameKey {}

/// The traversal of `foldUnsafe` (each subterm visited once by address, each constant once by name,
/// depth first) recording a [`Summary`]. A leaf is not remembered as visited (a constant is found
/// again by name; the other leaves hold none), nor a node with a single reference (it has one parent
/// in the term, so the walk never reaches it twice): the same constants, in the same order.
fn compute(e: &Expr) -> Summary {
    struct V {
        visited: slean_leanobj::fx::FxHashSet<usize>,
        index: slean_leanobj::fx::FxHashMap<NameKey, usize>,
        s: Summary,
    }
    impl V {
        fn constant(&mut self, c: &Name, as_const: bool) {
            if let Some(&i) = self.index.get(&NameKey(c.clone())) {
                self.s.const_flags[i] |= as_const;
                return;
            }
            self.index.insert(NameKey(c.clone()), self.s.used.len());
            self.s.used.push(c.clone());
            self.s.const_flags.push(as_const);
        }
        fn visit(&mut self, e: &Expr) {
            let view = e.view();
            match view {
                ExprView::Const { decl_name, .. } => return self.constant(decl_name, true),
                ExprView::Bvar { .. }
                | ExprView::Fvar { .. }
                | ExprView::Mvar { .. }
                | ExprView::Sort { .. }
                | ExprView::Lit { .. } => return,
                _ => {}
            }
            if !e.as_obj().is_likely_unshared() && !self.visited.insert(e.as_obj().addr()) {
                return;
            }
            match view {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    self.visit(binder_type);
                    self.visit(body);
                }
                ExprView::Mdata { expr, .. } => {
                    self.s.has_mdata = true;
                    self.visit(expr)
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
                ExprView::Proj {
                    type_name,
                    r#struct,
                    ..
                } => {
                    // v4.34 visits a projection's structure name too; v4.33 does not
                    if slean_version::LEAN_MINOR >= 34 {
                        self.constant(type_name, false);
                    }
                    self.visit(r#struct);
                }
                _ => {}
            }
        }
    }
    let mut v = V {
        visited: slean_leanobj::fx::FxHashSet::default(),
        index: slean_leanobj::fx::FxHashMap::default(),
        s: Summary {
            used: Vec::new(),
            const_flags: Vec::new(),
            has_mdata: false,
        },
    };
    v.visit(e);
    v.s
}

thread_local! {
    static SUMMARY_MEMO: std::cell::RefCell<lean_containers::id_memo::IdMemo<std::rc::Rc<Summary>>> =
        const { std::cell::RefCell::new(lean_containers::id_memo::IdMemo::new()) };
}

/// The memo's map: one for every expression (the memo is keyed by the expression alone).
fn summary_map() -> Obj {
    Obj::boxed(0x5ab5)
}

/// The [`Summary`] of `e`, memoized by `e`'s identity (spec 023 FR9). The pre-definition
/// pipeline asks one value whether it mentions the clique's names (`betaReduceLetRecApps`), which
/// constants it uses (the clique partition), whether it mentions its own name (`isNonRecursive`),
/// whether it has recursive-application annotations and whether it uses `sorry` (`addDecl`): each
/// a traversal of the whole term with its own set of visited subterms, 6.3% of lean-bench
/// core/simp's instructions.
pub fn summary(e: &Expr) -> std::rc::Rc<Summary> {
    lean_containers::id_memo::id_memoized(&SUMMARY_MEMO, &summary_map(), e.as_obj(), || {
        std::rc::Rc::new(compute(e))
    })
}

/// The memoized [`Summary`] of `e`, if one was computed; computes none.
pub fn summary_if_known(e: &Expr) -> Option<std::rc::Rc<Summary>> {
    lean_containers::id_memo::id_memo_peek(
        &SUMMARY_MEMO,
        &summary_map(),
        e.as_obj(),
        std::rc::Rc::clone,
    )
}

/// The constants of `e` in `foldUnsafe`'s order, each once.
pub fn constants(e: &Expr) -> Vec<Name> {
    summary(e).used.clone()
}

/// `Expr.foldConsts e init f`: `f c acc` for each constant `c`, in order.
#[lean_obj::lean_export("Lean.Expr.FoldConstsImpl.foldUnsafe", erased = [0], red_arg(x1, x2, x3))]
pub fn fold_consts(e: Expr, init: Obj, f: Obj) -> Obj {
    let f = Closure::from_obj(f);
    constants(&e)
        .into_iter()
        .fold(init, |acc, c| f.apply2(c.into_obj(), acc))
}
/// `Expr.getUsedConstants e`.
#[lean_obj::lean_export("Lean.Expr.getUsedConstants")]
pub fn get_used_constants(e: Expr) -> LArray<Name> {
    LArray::from_vec(constants(&e))
}
/// `Expr.getUsedConstantsAsSet e`.
#[lean_obj::lean_export("Lean.Expr.getUsedConstantsAsSet")]
pub fn get_used_constants_as_set(e: Expr) -> TreeSet<Name> {
    constants(&e)
        .into_iter()
        .fold(TreeSet::empty(), |s, c| s.insert(quick_cmp, c))
}

/// `FoldConstsImpl.fold f e acc : FoldM α` (`StateM State`, src/Lean/Util/FoldConsts.lean): `f`
/// applied to each constant of `e` not yet in `visitedConsts`, each subterm visited once by
/// address (`visited`), depth first; the state threaded through and returned.
#[lean_obj::lean_export("Lean.Expr.FoldConstsImpl.fold", erased = [0], red_arg(x1, x2, x3, x4))]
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
                    // v4.34 visits a projection's structure name too (`visitConst typeName`); v4.33
                    // does not
                    let acc = if slean_version::LEAN_MINOR >= 34 {
                        self.constant(type_name, acc)
                    } else {
                        acc
                    };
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
#[lean_obj::lean_export("Lean.ConstantInfo.getUsedConstantsAsSet")]
pub fn constant_info_get_used_constants_as_set(
    c: lean_types::lean::declaration::ConstantInfo,
) -> TreeSet<Name> {
    use crate::data::data::name_map::basic::{name_set_append, name_set_insert, name_set_of_list};
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::prelude::*;
    let ty = get_used_constants_as_set(
        crate::data::vocab::declaration::to_constant_val(&c)
            .r#type()
            .clone(),
    );
    let rest = match crate::data::vocab::declaration::value_q(c.clone(), true).get() {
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
