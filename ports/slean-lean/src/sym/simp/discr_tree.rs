//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Simp/DiscrTree.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): discrimination tree keys of `Sym` patterns (proof and instance
//! arguments and offset terms become wildcards) and retrieval that sees through assigned
//! metavariables.
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::meta::discr_tree::types::TrieCase;
use crate::sym::eta::eta_reduce;
use crate::sym::offset::{is_offset2, is_quasi_offset};
use lean_obj::{LArray, Nat, Obj};
use lean_types::Prod;
use lean_types::init::prelude::{BEq, Name};
use lean_types::lean::data::assoc_list::{AssocList, AssocListView};
use lean_types::lean::expr::{Expr, ExprView};
#[allow(unused_imports)]
use lean_types::lean::meta::discr_tree::types::TrieView;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, KeyView, Trie};
use lean_types::lean::meta::sym::pattern::Pattern;
use lean_types::lean::meta::sym::sym_m::{ProofInstArgInfo, ProofInstInfo};
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

/// `ignoreArg infos i`: argument `i` is a proof or an instance.
fn ignore_arg(infos: &LArray<ProofInstArgInfo>, i: usize) -> bool {
    infos
        .get(i)
        .is_some_and(|info| info.is_instance() || info.is_proof())
}

/// `pushAllArgs e todo`: the arguments, last first.
fn push_all_args(mut e: &Expr, todo: &mut Vec<Expr>) {
    while let ExprView::App { r#fn, arg } = e.view() {
        todo.push(arg.clone());
        e = r#fn;
    }
}

/// `pushArgsUsingInfo infos i e todo`: as `pushAllArgs`, proof and instance arguments replaced
/// by `.bvar 1000000` (a wildcard).
fn push_args_using_info(
    infos: &LArray<ProofInstArgInfo>,
    mut i: usize,
    mut e: &Expr,
    todo: &mut Vec<Expr>,
) {
    while let ExprView::App { r#fn, arg } = e.view() {
        if ignore_arg(infos, i) {
            todo.push(Expr::bvar(Nat::small(1000000)));
        } else {
            todo.push(arg.clone());
        }
        i = i.saturating_sub(1);
        e = r#fn;
    }
}

fn get_app_fn(mut e: &Expr) -> &Expr {
    while let ExprView::App { r#fn, .. } = e.view() {
        e = r#fn;
    }
    e
}

fn get_app_num_args(mut e: &Expr) -> usize {
    let mut n = 0;
    while let ExprView::App { r#fn, .. } = e.view() {
        n += 1;
        e = r#fn;
    }
    n
}

/// `fnInfos.find? declName`.
fn find_info<'a>(mut l: &'a AssocList<Name, ProofInstInfo>, n: &Name) -> Option<&'a ProofInstInfo> {
    loop {
        match l.view() {
            AssocListView::Nil => return None,
            AssocListView::Cons { key, value, tail } => {
                if key == n {
                    return Some(value);
                }
                l = tail;
            }
        }
    }
}

/// `pushArgs root fnInfos todo e`: `e`'s key, its subterms pushed onto `todo`.
fn push_args(
    root: bool,
    fn_infos: &AssocList<Name, ProofInstInfo>,
    todo: &mut Vec<Expr>,
    e: &Expr,
) -> Key {
    if crate::meta::discr_tree::basic::exports::has_noindex_annotation(e) {
        return Key::star();
    }
    let f = get_app_fn(e);
    match f.view() {
        ExprView::Lit { a0 } => Key::lit(a0.clone()),
        ExprView::Bvar { .. } => Key::star(),
        ExprView::ForallE {
            binder_type, body, ..
        } => {
            todo.push(body.clone());
            todo.push(binder_type.clone());
            Key::arrow()
        }
        ExprView::Const { decl_name, .. } => {
            if !root && (is_offset2(decl_name, e) || is_quasi_offset(e)) {
                return Key::star();
            }
            let n = get_app_num_args(e);
            match find_info(fn_infos, decl_name) {
                Some(info) => push_args_using_info(info.args_info(), n.saturating_sub(1), e, todo),
                None => push_all_args(e, todo),
            }
            Key::r#const(decl_name.clone(), Nat::small(n))
        }
        ExprView::Fvar { fvar_id } => {
            let n = get_app_num_args(e);
            push_all_args(e, todo);
            Key::fvar(fvar_id.clone(), Nat::small(n))
        }
        _ => Key::other(),
    }
}

/// `initCapacity` (private): the starting capacity of `mkDiscrTreeKeys`'s work list and keys.
const INIT_CAPACITY: usize = 8;

/// `initCapacity`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.DiscrTree.0.Lean.Meta.Sym.initCapacity",
    module = "Lean.Meta.Sym.Simp.DiscrTree"
)]
pub fn init_capacity() -> lean_obj::Nat {
    lean_obj::Nat::from_u64(INIT_CAPACITY as u64)
}

/// `Pattern.mkDiscrTreeKeys p`: the key sequence of `p` (`mkPathAux` from its root).
#[lean_obj::lean_export("Lean.Meta.Sym.Pattern.mkDiscrTreeKeys")]
pub fn mk_discr_tree_keys(p: Pattern) -> LArray<Key> {
    let mut todo = Vec::with_capacity(INIT_CAPACITY);
    todo.push(p.pattern().clone());
    let mut keys = Vec::with_capacity(INIT_CAPACITY);
    let mut root = true;
    while let Some(e) = todo.pop() {
        keys.push(push_args(root, p.fn_infos(), &mut todo, &e));
        root = false;
    }
    LArray::from_vec(keys)
}

/// `insertPattern d p v` (`DiscrTree.insertKeyValue`, which builds v4.37's compact `.suffix`
/// nodes).
#[lean_obj::lean_export("Lean.Meta.Sym.insertPattern", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn insert_pattern(inst: BEq<Obj>, d: DiscrTree<Obj>, p: Pattern, v: Obj) -> DiscrTree<Obj> {
    let keys = mk_discr_tree_keys(p);
    crate::meta::discr_tree::basic::exports::insert_key_value(inst, d, keys, v)
}

/// `findKey? cs k`: `Array.binSearch` by `Key.lt` (the children are sorted).
fn find_key<'a>(cs: &'a LArray<Prod<Key, Trie<Obj>>>, k: &Key) -> Option<&'a Prod<Key, Trie<Obj>>> {
    if cs.is_empty() {
        return None;
    }
    let (mut lo, mut hi) = (0usize, cs.len() - 1);
    while lo <= hi {
        let m = (lo + hi) / 2;
        let a = cs.get(m)?;
        if crate::meta::discr_tree::basic::exports::lt(a.fst(), k) {
            lo = m + 1;
        } else if crate::meta::discr_tree::basic::exports::lt(k, a.fst()) {
            if m == 0 {
                return None;
            }
            hi = m - 1;
        } else {
            return Some(a);
        }
    }
    None
}

/// `getKey e`: the key of `e`'s head, looking through annotations.
fn get_key(e: &Expr) -> Key {
    let mut f = e;
    let mut n = 0usize;
    loop {
        match f.view() {
            ExprView::App { r#fn, .. } => {
                n += 1;
                f = r#fn;
            }
            ExprView::Mdata { expr, .. } => f = expr,
            _ => break,
        }
    }
    match f.view() {
        ExprView::Lit { a0 } => Key::lit(a0.clone()),
        ExprView::Const { decl_name, .. } => Key::r#const(decl_name.clone(), Nat::small(n)),
        ExprView::Fvar { fvar_id } => Key::fvar(fvar_id.clone(), Nat::small(n)),
        ExprView::ForallE { .. } => Key::arrow(),
        _ => Key::other(),
    }
}

/// `resolveAssignedMVars mctx e`: an assigned metavariable at the head replaced by its value,
/// beta-reduced, repeatedly.
fn resolve_assigned_mvars(mctx: &MetavarContext, e: Expr) -> Expr {
    let mut e = e;
    loop {
        if !e.has_expr_mvar() {
            return e;
        }
        let ExprView::Mvar { mvar_id } = get_app_fn(&e).view() else {
            return e;
        };
        let v = crate::data::vocab::metavar_context::get_expr_assignment_core_q(mctx, mvar_id);
        let Some(v) = v.get() else {
            return e;
        };
        let args = crate::data::vocab::expr::get_app_rev_args(e.clone());
        e = crate::data::vocab::expr2::beta_rev(v.clone(), &args, false, false);
    }
}

/// `pushArgsTodo todo e`: `e`'s arguments or binder parts.
fn push_args_todo(todo: &mut Vec<Expr>, mut e: &Expr) {
    loop {
        match e.view() {
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                e = r#fn;
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
                return;
            }
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return,
        }
    }
}

/// `Trie.nodeValues`.
fn node_values(c: &Trie<Obj>) -> Vec<Obj> {
    match crate::meta::discr_tree::types::discr_trie_view(
        &crate::meta::discr_tree::types::discr_trie_force(c),
    ) {
        TrieCase::Node { vs, .. } => vs.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `Trie.hasChildren` of a forced trie.
fn has_children(c: &Trie<Obj>) -> bool {
    match crate::meta::discr_tree::types::discr_trie_view(c) {
        TrieCase::Node { children, .. } => !children.is_empty(),
        _ => true,
    }
}

/// `Trie.starChild?` of a forced trie: the child for `Key.star`, the minimal key.
fn star_child(c: &Trie<Obj>) -> Option<Trie<Obj>> {
    match crate::meta::discr_tree::types::discr_trie_view(c) {
        TrieCase::Chain { key, child } => {
            matches!(key.view(), KeyView::Star).then(|| child.clone())
        }
        TrieCase::Node { children, .. } => children
            .get(0)
            .filter(|first| matches!(first.fst().view(), KeyView::Star))
            .map(|first| first.snd().clone()),
        _ => None,
    }
}

/// `Trie.findChild? k` of a forced trie.
fn find_child(c: &Trie<Obj>, k: &Key) -> Option<Trie<Obj>> {
    match crate::meta::discr_tree::types::discr_trie_view(c) {
        TrieCase::Chain { key, child } => (key == k).then(|| child.clone()),
        TrieCase::Node { children, .. } => find_key(children, k).map(|c| c.snd().clone()),
        _ => None,
    }
}

/// `getMatchLoop`'s `key e`: the key of `e` eta-reduced with its assigned metavariable heads
/// resolved, and that term.
fn match_key(mctx: &MetavarContext, e: &Expr) -> (Key, Expr) {
    let e = resolve_assigned_mvars(mctx, eta_reduce(e));
    (get_key(&e), e)
}

/// `Trie.matchesSuffix key pushArgsTodo todo ks i` (Lean/Meta/DiscrTree/Util.lean, new in v4.37):
/// whether the subterms `todo` match a suffix's remaining keys `ks[i:]`; a `Key.star` key takes
/// its subterm without computing the subterm's key.
fn matches_suffix(mctx: &MetavarContext, mut todo: Vec<Expr>, ks: &LArray<Key>, i: &Nat) -> bool {
    let mut i = i.to_u64().map_or(usize::MAX, |i| i as usize);
    while let Some(k) = ks.get(i) {
        let Some(e) = todo.pop() else {
            return false;
        };
        if !matches!(k.view(), KeyView::Star) {
            let (ke, e) = match_key(mctx, &e);
            if *k != ke {
                return false;
            }
            push_args_todo(&mut todo, &e);
        }
        i += 1;
    }
    todo.is_empty()
}

/// `getMatchLoop mctx todo c result`: v4.37's `Trie.getMatchLoop` (Lean/Meta/DiscrTree/Util.lean)
/// with Sym's keys (`resolveAssignedMVars` of the eta-reduced subterm) and `pushArgsTodo`. A
/// subterm with key `Key.star` only matches `Key.star` patterns.
fn get_match_loop(
    mctx: &MetavarContext,
    mut todo: Vec<Expr>,
    c: &Trie<Obj>,
    mut result: Vec<Obj>,
) -> Vec<Obj> {
    if let TrieCase::Suffix { keys, i, v } = crate::meta::discr_tree::types::discr_trie_view(c) {
        if matches_suffix(mctx, todo, keys, i) {
            result.push(v.clone());
        }
        return result;
    }
    let c = crate::meta::discr_tree::types::discr_trie_force(c);
    let Some(e) = todo.pop() else {
        result.extend(node_values(&c));
        return result;
    };
    if !has_children(&c) {
        return result;
    }
    let (k, e) = match_key(mctx, &e);
    // `Key.star` children are wildcards, so `todo` is used again for the child for `k`.
    if let Some(star) = star_child(&c) {
        result = get_match_loop(mctx, todo.clone(), &star, result);
    }
    if matches!(k.view(), KeyView::Star) {
        return result;
    }
    match find_child(&c, &k) {
        Some(child) => {
            push_args_todo(&mut todo, &e);
            get_match_loop(mctx, todo, &child, result)
        }
        None => result,
    }
}

fn get_match_vec(mctx: &MetavarContext, d: &DiscrTree<Obj>, e: &Expr) -> Vec<Obj> {
    let result = match d.root().find(&Key::star()) {
        None => Vec::new(),
        Some(c) => node_values(c),
    };
    let e = resolve_assigned_mvars(mctx, eta_reduce(e));
    match d.root().find(&get_key(&e)) {
        None => result,
        Some(c) => {
            let mut todo = Vec::new();
            push_args_todo(&mut todo, &e);
            get_match_loop(mctx, todo, c, result)
        }
    }
}

/// `getMatch mctx d e`: the values of every pattern matching `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.getMatch", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn get_match(mctx: &MetavarContext, d: &DiscrTree<Obj>, e: &Expr) -> LArray<Obj> {
    LArray::from_vec(get_match_vec(mctx, d, e))
}

/// `getMatchWithExtra.mayMatchPrefix k`.
fn may_match_prefix(d: &DiscrTree<Obj>, k: &Key) -> bool {
    let mut k = k.clone();
    loop {
        let shorter = match k.view() {
            KeyView::Const { a0, a1 } if !a1.is_zero() => {
                Key::r#const(a0.clone(), a1.sub(&Nat::small(1)))
            }
            KeyView::Fvar { a0, a1 } if !a1.is_zero() => {
                Key::fvar(a0.clone(), a1.sub(&Nat::small(1)))
            }
            _ => return false,
        };
        if d.root().find(&shorter).is_some() {
            return true;
        }
        k = shorter;
    }
}

fn app_fn(e: &Expr) -> &Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn,
        _ => unreachable!("an application"),
    }
}

/// `getMatchWithExtra mctx d e`: the values of the patterns matching a prefix of `e`'s
/// application, with the number of extra arguments.
#[lean_obj::lean_export("Lean.Meta.Sym.getMatchWithExtra", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn get_match_with_extra(
    mctx: &MetavarContext,
    d: &DiscrTree<Obj>,
    e: &Expr,
) -> LArray<Prod<Obj, Nat>> {
    let e = resolve_assigned_mvars(mctx, eta_reduce(e));
    let e = crate::data::vocab::expr::consume_mdata(&e);
    let mut result: Vec<Prod<Obj, Nat>> = get_match_vec(mctx, d, &e)
        .into_iter()
        .map(|v| Prod::new(v, Nat::small(0)))
        .collect();
    if !matches!(e.view(), ExprView::App { .. }) || !may_match_prefix(d, &get_key(&e)) {
        return LArray::from_vec(result);
    }
    // `go`.
    let mut e = app_fn(&e).clone();
    let mut extra = 1usize;
    loop {
        result.extend(
            get_match_vec(mctx, d, &e)
                .into_iter()
                .map(|v| Prod::new(v, Nat::small(extra))),
        );
        let c = crate::data::vocab::expr::consume_mdata(&e);
        if !matches!(c.view(), ExprView::App { .. }) {
            return LArray::from_vec(result);
        }
        e = app_fn(&c).clone();
        extra += 1;
    }
}
