//! A term looked up in a discrimination tree (Lean v4.37.0's `src/Lean/Meta/DiscrTree/Main.lean`, Copyright Microsoft
//! Corporation, and `Util.lean`, Copyright Lean FRO, Apache 2.0), once for Lean's terms and the engine's (spec 027 FR66). The tree is Lean's object for both, so
//! nobody has a second one of it; how a term becomes keys is `slean_meta_arena::discr`.

#![forbid(unsafe_code)]

use super::basic::key_lt;
use super::types::{TrieCase as TrieView, discr_trie_force, discr_trie_view};
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::derive_hand::const_key_hash;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{FVarId, Literal, LiteralApi as _};
use lean_types::lean::meta::discr_tree::types::{
    DiscrTree, DiscrTreeApi as _, Key, KeyApi as _, KeyView, Trie,
};
use lean_types::{Prod, ProdApi as _};
use slean_meta_arena::Transparency;
use slean_meta_arena::discr::{self, Key as K, KeyOf, key_args, lookup_key};
use slean_meta_arena::form::MetaForm;
use slean_rt::containers::PersistentHashMapExt as _;
use std::rc::Rc;

/// A form whose keys are looked up in Lean's trees: what the parts of a key are there.
pub trait KeyObjects: MetaForm {
    /// The name `n`.
    fn name_obj(&mut self, n: Self::Name) -> Name;
    /// Its hash.
    fn name_hash(&self, n: Self::Name) -> u64;
    /// The variable `x`; one that Lean doesn't know has a name that no variable of Lean's has.
    fn fvar_obj(&mut self, x: Self::FVar) -> FVarId;
    /// The field `i` of a projection.
    fn index_obj(&mut self, i: Self::Index) -> Nat;
    /// The number `n`.
    fn nat_obj(&mut self, n: Self::Nat) -> Nat;
    /// The string `s`.
    fn str_obj(&mut self, s: Self::Str) -> LString;
}

/// Lean's object of the type `$key` for the key `$k`: `DiscrTree.Key`, or a lazy tree's, which has the same constructors in
/// another order.
macro_rules! lean_key {
    ($key:ident, $m:expr, $k:expr) => {{
        use slean_meta_arena::discr::Key as K;
        let (m, k) = ($m, $k);
        match *k {
            K::Const(n, a) => $key::r#const(m.name_obj(n), lean_obj::Nat::small(a)),
            K::FVar(x, a) => $key::fvar(m.fvar_obj(x), lean_obj::Nat::small(a)),
            K::Nat(..) | K::Str(_) => {
                $key::lit($crate::meta::discr_tree::lookup::literal_obj(m, k))
            }
            K::Star => $key::star(),
            K::Other => $key::other(),
            K::Arrow => $key::arrow(),
            K::Proj(s, i, a) => $key::proj(m.name_obj(s), m.index_obj(i), lean_obj::Nat::small(a)),
        }
    }};
}
pub(crate) use lean_key;

/// Lean's object for the key `k`.
pub fn key_obj<M: KeyObjects>(m: &mut M, k: &KeyOf<M>) -> Key {
    lean_key!(Key, m, k)
}

/// Lean's literal of the literal's key `k`.
pub fn literal_obj<M: KeyObjects>(m: &mut M, k: &KeyOf<M>) -> Literal {
    match *k {
        K::Nat(n, more) => {
            let n = n.map(|n| m.nat_obj(n));
            nat_lit(n, more)
        }
        K::Str(s) => Literal::str_val(m.str_obj(s)),
        _ => unreachable!("a literal's key"),
    }
}

/// `toNatLit? e`
pub fn nat_literal(e: &lean_types::lean::expr::Expr) -> Option<Literal> {
    let mut kept = slean_leanobj::form::Kept::default();
    let mut terms = slean_leanobj::form::Objects::new(&mut kept);
    match discr::to_nat_lit(&mut terms, slean_leanobj::form::Term(e))? {
        K::Nat(n, more) => Some(nat_lit(n.cloned(), more)),
        _ => None,
    }
}

/// The literal of `n`, or of 0, and so many more.
fn nat_lit(n: Option<Nat>, more: u64) -> Literal {
    Literal::nat_val(match (n, more) {
        (Some(n), 0) => n,
        (n, more) => n.unwrap_or(Nat::small(0)).add(&Nat::from_u64(more)),
    })
}

/// `Key.arity`
fn key_arity(k: &Key) -> usize {
    let small = |n: &Nat| n.to_small().unwrap_or(usize::MAX);
    match k.view() {
        KeyView::Const { a1, .. } | KeyView::Fvar { a1, .. } => small(a1),
        KeyView::Arrow => 1,
        KeyView::Proj { a2, .. } => small(a2).saturating_add(1),
        _ => 0,
    }
}

fn is_star(k: &Key) -> bool {
    matches!(k.view(), KeyView::Star)
}

type Child<V> = Prod<Key, Trie<V>>;

/// `findKey cs k`: the child under `k`; `cs` is in the order of `Key.lt`.
pub(crate) fn find_key<'c, V: Value>(cs: &'c LArray<Child<V>>, k: &Key) -> Option<&'c Trie<V>> {
    crate::compiler_ir::bin_search_by(cs, k, |c| c.fst(), key_lt).map(|c| c.snd())
}

/// The terms still to be matched, the next one on top (`todo`). The branches of a lookup share it.
struct Todo<E>(Option<Rc<(E, Todo<E>)>>);

impl<E> Clone for Todo<E> {
    fn clone(&self) -> Self {
        Todo(self.0.clone())
    }
}

impl<E: Copy> Todo<E> {
    /// `todo ++ args`, the arguments of the reduced term `e` with the key `k`.
    fn with_args<M: MetaForm<Expr = E>>(mut self, m: &M, k: &KeyOf<M>, e: E) -> Self {
        key_args(m, k, e, |a| {
            let rest = Todo(self.0.take());
            self.0 = Some(Rc::new((a, rest)));
        });
        self
    }

    /// `(todo.back!, todo.pop)`
    fn pop(&self) -> Option<(E, Self)> {
        self.0.as_ref().map(|c| (c.0, c.1.clone()))
    }
}

/// `d.root.find? k`. (Of a constant's key, as most are, an object is made only where the tree has one with its hash.)
fn find_root<'d, M: KeyObjects, V: Value>(
    m: &mut M,
    d: &'d DiscrTree<V>,
    k: &KeyOf<M>,
) -> Option<&'d Trie<V>> {
    let &K::Const(n, arity) = k else {
        return d.root().find(&key_obj(m, k));
    };
    let h = const_key_hash(m.name_hash(n), arity as u64);
    d.root().find_by(h, |stored| *stored == key_obj(m, k))
}

/// `getStarResult d`
fn star_result<V: Value>(d: &DiscrTree<V>) -> Vec<V> {
    let mut result = Vec::new();
    if let Some(c) = d.root().find(&Key::star()) {
        node_values(c, &mut result);
    }
    result
}

/// `result ++ c.nodeValues`
fn node_values<V: Value>(c: &Trie<V>, result: &mut Vec<V>) {
    if let TrieView::Node { vs, .. } = discr_trie_view(&discr_trie_force(c)) {
        result.extend(vs.iter().cloned());
    }
}

/// The keys `ks[i:]` of a suffix.
pub(crate) fn rest_of_path<'k>(ks: &'k LArray<Key>, i: &Nat) -> impl Iterator<Item = &'k Key> {
    ks.iter().skip(i.cut().min(ks.len()))
}

/// `matchesSuffix todo ks i`: whether the terms `todo` match the keys `ks[i:]`, the rest of a path that no other pattern
/// shares. A star takes its term there without the term's key.
fn matches_suffix<M: KeyObjects>(
    m: &mut M,
    mut todo: Todo<M::Expr>,
    ks: &LArray<Key>,
    i: &Nat,
) -> Result<bool, M::Error> {
    for key in rest_of_path(ks, i) {
        let Some((e, rest)) = todo.pop() else {
            return Ok(false);
        };
        todo = rest;
        if !is_star(key) {
            let (k, e) = lookup_key(m, e, false, true)?;
            if *key != key_obj(m, &k) {
                return Ok(false);
            }
            todo = todo.with_args(m, &k, e);
        }
    }
    Ok(todo.0.is_none())
}

/// `processSuffix`: whether the terms `todo`, and `skip` more before them that match anything, may unify with the keys `ks[i:]`,
/// the rest of a path that no other pattern shares.
fn unifies_suffix<M: KeyObjects>(
    m: &mut M,
    mut skip: usize,
    mut todo: Todo<M::Expr>,
    ks: &LArray<Key>,
    i: &Nat,
) -> Result<bool, M::Error> {
    for key in rest_of_path(ks, i) {
        if skip > 0 {
            skip = (skip - 1).saturating_add(key_arity(key));
            continue;
        }
        let Some((e, rest)) = todo.pop() else {
            return Ok(false);
        };
        todo = rest;
        let (k, e) = lookup_key(m, e, false, false)?;
        if let K::Star = k {
            skip = key_arity(key);
        } else if !is_star(key) {
            if *key != key_obj(m, &k) {
                return Ok(false);
            }
            todo = todo.with_args(m, &k, e);
        }
    }
    Ok(skip == 0 && todo.0.is_none())
}

/// `getMatchLoop todo c result`
fn match_loop<M: KeyObjects, V: Value>(
    m: &mut M,
    todo: Todo<M::Expr>,
    c: &Trie<V>,
    result: &mut Vec<V>,
) -> Result<(), M::Error> {
    if let TrieView::Suffix { keys, i, v } = discr_trie_view(c) {
        if matches_suffix(m, todo, keys, i)? {
            result.push(v.clone());
        }
        return Ok(());
    }
    let c = discr_trie_force(c);
    let Some((e, todo)) = todo.pop() else {
        node_values(&c, result);
        return Ok(());
    };
    match discr_trie_view(&c) {
        TrieView::Chain { key, child } => {
            // (Under a star, too, though nobody reads it there: that can take names, throw, unfold and save values.)
            let (k, e) = lookup_key(m, e, false, true)?;
            if is_star(key) {
                match_loop(m, todo, child, result)
            } else if *key == key_obj(m, &k) {
                let todo = todo.with_args(m, &k, e);
                match_loop(m, todo, child, result)
            } else {
                Ok(())
            }
        }
        TrieView::Node { children, .. } => {
            let Some(first) = children.get(0) else {
                return Ok(());
            };
            let (k, e) = lookup_key(m, e, false, true)?;
            // `visitStar`: the star is the least key.
            if is_star(first.fst()) {
                match_loop(m, todo.clone(), first.snd(), result)?;
            }
            let ko = key_obj(m, &k);
            match find_key(children, &ko) {
                Some(c) => {
                    let todo = todo.with_args(m, &k, e);
                    match_loop(m, todo, c, result)
                }
                None => Ok(()),
            }
        }
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `getMatchCore d e`
fn match_core<M: KeyObjects, V: Value>(
    m: &mut M,
    d: &DiscrTree<V>,
    e: M::Expr,
) -> Result<(KeyOf<M>, Vec<V>), M::Error> {
    m.with_transparency(Transparency::Reducible, |m| {
        let mut result = star_result(d);
        let (k, e) = lookup_key(m, e, true, true)?;
        if let Some(c) = find_root(m, d, &k) {
            let todo = Todo(None).with_args(m, &k, e);
            match_loop(m, todo, c, &mut result)?;
        }
        Ok((k, result))
    })
}

/// `getMatch d e`: the values whose keys match `e`.
pub fn matches<M: KeyObjects, V: Value>(
    m: &mut M,
    d: &DiscrTree<V>,
    e: M::Expr,
) -> Result<Vec<V>, M::Error> {
    Ok(match_core(m, d, e)?.1)
}

/// `getMatchWithExtra d e`: also the matches of `e`'s application prefixes, each with the number of arguments left out.
pub fn matches_with_extra<M: KeyObjects, V: Value>(
    m: &mut M,
    d: &DiscrTree<V>,
    e: M::Expr,
) -> Result<Vec<(V, usize)>, M::Error> {
    let (k, result) = match_core(m, d, e)?;
    let mut out: Vec<(V, usize)> = result.into_iter().map(|v| (v, 0)).collect();
    let mut f = e;
    let mut extra = 0;
    if !may_match_prefix(m, d, k) {
        return Ok(out);
    }
    while let slean_term::form::View::App(g, _) = m.view(f) {
        (f, extra) = (g, extra + 1);
        let (_, r) = match_core(m, d, f)?;
        out.extend(r.into_iter().map(|v| (v, extra)));
    }
    Ok(out)
}

/// `mayMatchPrefix k`: whether the tree has the key `k` with fewer arguments.
fn may_match_prefix<M: KeyObjects, V: Value>(m: &mut M, d: &DiscrTree<V>, k: KeyOf<M>) -> bool {
    let (K::Const(_, n) | K::FVar(_, n) | K::Proj(_, _, n)) = k else {
        return false;
    };
    (0..n).rev().any(|n| {
        let k = match k {
            K::Const(c, _) => K::Const(c, n),
            K::FVar(x, _) => K::FVar(x, n),
            K::Proj(s, i, _) => K::Proj(s, i, n),
            k => k,
        };
        find_root(m, d, &k).is_some()
    })
}

/// `getMatchLiberal d e`: the values under `e`'s root key, and `e`'s number of arguments once reduced.
pub fn matches_liberal<M: KeyObjects, V: Value>(
    m: &mut M,
    d: &DiscrTree<V>,
    e: M::Expr,
) -> Result<(Vec<V>, usize), M::Error> {
    m.with_transparency(Transparency::Reducible, |m| {
        let mut result = star_result(d);
        let (k, n) = discr::root_key(m, e)?;
        if let Some(c) = find_root(m, d, &k) {
            all_values(c, &mut result);
        }
        Ok((result, n))
    })
}

/// The values below a node's `children` come in the order of their keys, a variable's among them by its name's hash.
fn goes_by<V: Value>(children: &LArray<Prod<Key, Trie<V>>>) {
    if children.len() > 1 {
        lean_obj::numbers::show(children.iter().map(|c| c.fst().as_obj()));
    }
}

/// `getAllValuesForKey`'s `go c result`
fn all_values<V: Value>(c: &Trie<V>, result: &mut Vec<V>) {
    if let TrieView::Suffix { v, .. } = discr_trie_view(c) {
        return result.push(v.clone());
    }
    match discr_trie_view(&discr_trie_force(c)) {
        TrieView::Chain { child, .. } => all_values(child, result),
        TrieView::Node { vs, children } => {
            result.extend(vs.iter().cloned());
            goes_by(children);
            children.iter().for_each(|c| all_values(c.snd(), result));
        }
        _ => unreachable!("a forced trie is a chain or a node"),
    }
}

/// `getUnify d e`: the values whose keys may unify with `e`.
pub fn unifiers<M: KeyObjects, V: Value>(
    m: &mut M,
    d: &DiscrTree<V>,
    e: M::Expr,
) -> Result<Vec<V>, M::Error> {
    m.with_transparency(Transparency::Reducible, |m| {
        let (k, e) = lookup_key(m, e, true, false)?;
        if let K::Star = k {
            return d.root().foldl(Ok(Vec::new()), |found, k, c| {
                let mut result = found?;
                unify_loop(m, key_arity(k), Todo(None), c, &mut result)?;
                Ok(result)
            });
        }
        let mut result = star_result(d);
        if let Some(c) = find_root(m, d, &k) {
            let todo = Todo(None).with_args(m, &k, e);
            unify_loop(m, 0, todo, c, &mut result)?;
        }
        Ok(result)
    })
}

/// `getUnify`'s `process skip todo c result`
fn unify_loop<M: KeyObjects, V: Value>(
    m: &mut M,
    skip: usize,
    todo: Todo<M::Expr>,
    c: &Trie<V>,
    result: &mut Vec<V>,
) -> Result<(), M::Error> {
    if let TrieView::Suffix { keys, i, v } = discr_trie_view(c) {
        if unifies_suffix(m, skip, todo, keys, i)? {
            result.push(v.clone());
        }
        return Ok(());
    }
    let c = discr_trie_force(c);
    let c = discr_trie_view(&c);
    // Every child, with the terms its key takes left out (`skip` of them besides).
    let mut each = |m: &mut M, skip: usize, todo: &Todo<M::Expr>| match &c {
        TrieView::Chain { key, child } => {
            unify_loop(m, skip + key_arity(key), todo.clone(), child, result)
        }
        TrieView::Node { children, .. } => {
            goes_by(children);
            children.iter().try_for_each(|c| {
                unify_loop(m, skip + key_arity(c.fst()), todo.clone(), c.snd(), result)
            })
        }
        _ => unreachable!("a forced trie is a chain or a node"),
    };
    if skip > 0 {
        return each(m, skip - 1, &todo);
    }
    let Some((e, todo)) = todo.pop() else {
        if let TrieView::Node { vs, .. } = c {
            result.extend(vs.iter().cloned());
        }
        return Ok(());
    };
    if matches!(&c, TrieView::Node { children, .. } if children.is_empty()) {
        return Ok(());
    }
    let (k, e) = lookup_key(m, e, false, false)?;
    if let K::Star = k {
        return each(m, 0, &todo);
    }
    let ko = key_obj(m, &k);
    let (star, child) = match &c {
        TrieView::Chain { key, child } => (
            is_star(key).then_some(*child),
            (**key == ko).then_some(*child),
        ),
        TrieView::Node { children, .. } => (
            children
                .get(0)
                .filter(|c| is_star(c.fst()))
                .map(|c| c.snd()),
            find_key(children, &ko),
        ),
        _ => unreachable!("a forced trie is a chain or a node"),
    };
    // `visitStar`, then `visitNonStar`.
    if let Some(c) = star {
        unify_loop(m, 0, todo.clone(), c, result)?;
    }
    if let Some(c) = child {
        let todo = todo.with_args(m, &k, e);
        unify_loop(m, 0, todo, c, result)?;
    }
    Ok(())
}
