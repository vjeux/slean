//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/DiscrTree.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): discrimination tree keys of `Sym` patterns (proof and instance
//! arguments and offset terms become wildcards) and retrieval that sees through assigned
//! metavariables.
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::eta::eta_reduce;
use crate::offset::is_offset2;
use lean_containers::PersistentHashMapExt;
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
    if slean_meta::discr_tree::basic::exports::has_noindex_annotation(e) {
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
            // v4.35 keys a quasi-offset term by its head (spec 036 FR4).
            if !root
                && (is_offset2(decl_name, e)
                    || slean_version::if_else_ge_4_36!({ crate::offset::is_quasi_offset(e) } else { false }))
            {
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
pub fn init_capacity() -> lean_obj::Nat {
    lean_obj::Nat::from_u64(INIT_CAPACITY as u64)
}

/// `Pattern.mkDiscrTreeKeys p`: the key sequence of `p` (`mkPathAux` from its root).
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

/// `insertPattern d p v`.
#[allow(unreachable_code)]
pub fn insert_pattern(inst: BEq<Obj>, d: DiscrTree<Obj>, p: Pattern, v: Obj) -> DiscrTree<Obj> {
    // spec 036 FR4: v4.37's `DiscrTree.Trie` gains compact `.suffix` nodes and its retrieval
    // changed (Lean/Meta/DiscrTree/Util.lean): Sym's DiscrTree ports are held there and Rust
    // callers reach the compiled originals, so the tries stay in v4.37's shape.
    slean_version::if_ge_4_37! {
        return insert_pattern_v437(inst, d, p, v);
    }
    let keys = mk_discr_tree_keys(p);
    slean_meta::discr_tree::basic::exports::insert_key_value(inst, d, keys, v)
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
        if slean_meta::discr_tree::basic::exports::lt(a.fst(), k) {
            lo = m + 1;
        } else if slean_meta::discr_tree::basic::exports::lt(k, a.fst()) {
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
        let v = slean_data::vocab::metavar_context::get_expr_assignment_core_q(mctx, mvar_id);
        let Some(v) = v.get() else {
            return e;
        };
        let args = slean_data::vocab::expr::get_app_rev_args(e.clone());
        e = slean_data::vocab::expr2::beta_rev(v.clone(), &args, false, false);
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
    match lean_types::compat::discr_trie_view(&lean_types::compat::discr_trie_force(c)) {
        lean_types::compat::CompatTrieView::Chain { .. } => Vec::new(),
        lean_types::compat::CompatTrieView::Node { vs, .. } => vs.iter().cloned().collect(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `getMatchLoop mctx todo c result`.
fn get_match_loop(
    mctx: &MetavarContext,
    mut todo: Vec<Expr>,
    c: &Trie<Obj>,
    mut result: Vec<Obj>,
) -> Vec<Obj> {
    let forced = lean_types::compat::discr_trie_force(c);
    match lean_types::compat::discr_trie_view(&forced) {
        lean_types::compat::CompatTrieView::Chain { key, child } => {
            let Some(e) = todo.pop() else {
                return result;
            };
            let e = resolve_assigned_mvars(mctx, eta_reduce(&e));
            if matches!(key.view(), KeyView::Star) {
                get_match_loop(mctx, todo, child, result)
            } else if *key == get_key(&e) {
                push_args_todo(&mut todo, &e);
                get_match_loop(mctx, todo, child, result)
            } else {
                result
            }
        }
        lean_types::compat::CompatTrieView::Node { vs, children } => {
            if todo.is_empty() {
                result.extend(vs.iter().cloned());
                return result;
            }
            let Some(first) = children.get(0) else {
                return result;
            };
            let e = todo.pop().expect("todo is not empty");
            let e = resolve_assigned_mvars(mctx, eta_reduce(&e));
            // `Key.star` is the minimal key, and its edge is always visited.
            if matches!(first.fst().view(), KeyView::Star) {
                result = get_match_loop(mctx, todo.clone(), first.snd(), result);
            }
            match find_key(children, &get_key(&e)) {
                None => result,
                Some(c) => {
                    push_args_todo(&mut todo, &e);
                    get_match_loop(mctx, todo, c.snd(), result)
                }
            }
        }
        #[allow(unreachable_patterns)]
        _ => unreachable!("a forced trie is a chain or a node"),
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
pub fn get_match(mctx: &MetavarContext, d: &DiscrTree<Obj>, e: &Expr) -> LArray<Obj> {
    // spec 036 FR4: held on v4.37 (see `insert_pattern`).
    slean_version::if_else_ge_4_37!({ get_match_v437(mctx, d, e) } else {
        LArray::from_vec(get_match_vec(mctx, d, e))
    })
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
#[allow(unreachable_code)]
pub fn get_match_with_extra(
    mctx: &MetavarContext,
    d: &DiscrTree<Obj>,
    e: &Expr,
) -> LArray<Prod<Obj, Nat>> {
    // spec 036 FR4: held on v4.37 (see `insert_pattern`).
    slean_version::if_ge_4_37! {
        return get_match_with_extra_v437(mctx, d, e);
    }
    let e = resolve_assigned_mvars(mctx, eta_reduce(e));
    let e = slean_data::vocab::expr::consume_mdata(&e);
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
        let c = slean_data::vocab::expr::consume_mdata(&e);
        if !matches!(c.view(), ExprView::App { .. }) {
            return LArray::from_vec(result);
        }
        e = app_fn(&c).clone();
        extra += 1;
    }
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `insertPattern d p v`: v4.37's compiled original.
        fn insert_pattern_v437(inst1: BEq<Obj>, d2: DiscrTree<Obj>, p3: Pattern, v4: Obj) -> DiscrTree<Obj> = "l_Lean_Meta_Sym_insertPattern"(_, inst1, d2, p3, v4);
        /// `getMatch d e`: v4.37's compiled original.
        fn get_match_v437(mctx1: &MetavarContext, d2: &DiscrTree<Obj>, e3: &Expr) -> LArray<Obj> = "l_Lean_Meta_Sym_getMatch"(_, mctx1, d2, e3);
        /// `getMatchWithExtra d e`: v4.37's compiled original.
        fn get_match_with_extra_v437(mctx1: &MetavarContext, d2: &DiscrTree<Obj>, e3: &Expr) -> LArray<Prod<Obj, Nat>> = "l_Lean_Meta_Sym_getMatchWithExtra"(_, mctx1, d2, e3);
    }
}
