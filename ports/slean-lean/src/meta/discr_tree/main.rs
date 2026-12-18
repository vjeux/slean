//! Port of Lean v4.37.0's `src/Lean/Meta/DiscrTree/Main.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the keys of expressions (`mkPath`) and the queries of
//! discrimination trees (`getMatch`, `getMatchWithExtra`, `getMatchLiberal`, `getUnify`), on
//! lean-types' `&mut MetaM` handles. The work lists of the traversals are plain Rust vectors; the
//! trees, keys and results are Lean objects. No `unsafe`.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use slean_rt::containers::PersistentHashMapExt;
// `discr_trie_force`: v4.37's lazily merged module roots (`Trie.lazy`) are forced before a view.
use crate::core::rt::views::*;
use crate::meta::discr_tree::types::{TrieCase as TrieView, discr_trie_force, discr_trie_view};
use lean_types::lean::expr::LiteralView;
use lean_types::lean::meta::basic::ParamInfo;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key, KeyView, Trie};

crate::static_name! {
    N_DISCR_TREE_TMP = "_discr_tree_tmp";
    N_NAT = "Nat";
    N_NAT_SUCC = "Nat.succ";
    N_NAT_ZERO = "Nat.zero";
    N_NAT_ADD = "Nat.add";
    N_OF_NAT_OF_NAT = "OfNat.ofNat";
    N_ADD_ADD = "Add.add";
    N_HADD_HADD = "HAdd.hAdd";
    N_EQ = "Eq";
}

/// `Key.arity`.
pub fn key_arity(k: &Key) -> usize {
    match k.view() {
        KeyView::Const { a1, .. } | KeyView::Fvar { a1, .. } => small(a1),
        KeyView::Arrow => 1,
        KeyView::Proj { a2, .. } => 1 + small(a2),
        _ => 0,
    }
}

fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

use super::basic::{has_noindex_annotation, key_lt, mk_noindex_annotation};

fn is_star(k: &Key) -> bool {
    matches!(k.view(), KeyView::Star)
}

/// The `_discr_tree_tmp` metavariable, `tmpStar`: the mark of ignored arguments.
pub(crate) fn tmp_mvar_id() -> MVarId {
    MVarId::mk(N_DISCR_TREE_TMP.get().clone())
}

pub(crate) fn tmp_star() -> Expr {
    Expr::mvar(tmp_mvar_id())
}

/// `ignoreArg a i infos`.
pub(crate) fn ignore_arg(
    m: &mut MetaM<'_>,
    a: &Expr,
    i: usize,
    infos: &LArray<ParamInfo>,
) -> MetaResult<bool> {
    if let Some(info) = infos.get(i) {
        let bi = info.binder_info();
        if info.is_instance() {
            Ok(true)
        } else if bi == BinderInfo::Implicit || bi == BinderInfo::StrictImplicit {
            Ok(!is_type(m, a)?)
        } else {
            is_proof(m, a)
        }
    } else {
        is_proof(m, a)
    }
}

/// `pushArgsAux infos i e todo` (`i` counts down as a `Nat`: `0 - 1 = 0`).
pub(crate) fn push_args_aux(
    m: &mut MetaM<'_>,
    infos: &LArray<ParamInfo>,
    mut i: usize,
    e: &Expr,
    todo: &mut Vec<Expr>,
) -> MetaResult<()> {
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        if ignore_arg(m, arg, i, infos)? {
            todo.push(tmp_star());
        } else {
            todo.push(arg.clone());
        }
        i = i.saturating_sub(1);
        e = r#fn;
    }
    Ok(())
}

/// `isNumeral e`.
pub(crate) fn is_numeral(e: &Expr) -> bool {
    if matches!(e.view(), ExprView::Lit { a0 } if matches!(a0.view(), LiteralView::NatVal { .. })) {
        return true;
    }
    let f = e.get_app_fn();
    let Some(f_name) = f.const_name() else {
        return false;
    };
    let n = e.get_app_num_args();
    // Arity tests first (pure; they skip most name comparisons).
    if n == 1 && f_name == N_NAT_SUCC.get() {
        is_numeral(app_arg(e))
    } else if n == 3 && f_name == N_OF_NAT_OF_NAT.get() {
        is_numeral(&get_arg(e, 1))
    } else {
        n == 0 && f_name == N_NAT_ZERO.get()
    }
}

/// `e.appArg!`.
fn app_arg(e: &Expr) -> &Expr {
    match e.view() {
        ExprView::App { arg, .. } => arg,
        _ => panic!("application expected"),
    }
}

/// `e.getArg! i` (of the application's arguments, left to right).
fn get_arg(e: &Expr, i: usize) -> Expr {
    e.get_app_args()[i].clone()
}

/// `toNatLit? e`: the natural number literal a numeral denotes.
pub(crate) fn to_nat_lit(e: &Expr) -> Option<Literal> {
    if !is_numeral(e) {
        return None;
    }
    fn go(e: &Expr) -> Option<Nat> {
        let f = e.get_app_fn();
        match f.view() {
            ExprView::Lit { a0 } => match a0.view() {
                LiteralView::NatVal { val } => Some(val.clone()),
                _ => None,
            },
            ExprView::Const { decl_name, .. } => {
                let n = e.get_app_num_args();
                if decl_name == N_NAT_SUCC.get() && n == 1 {
                    Some(go(app_arg(e))?.add(&Nat::small(1)))
                } else if decl_name == N_OF_NAT_OF_NAT.get() && n == 3 {
                    go(&get_arg(e, 1))
                } else if decl_name == N_NAT_ZERO.get() && n == 0 {
                    Some(Nat::small(0))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    go(e).map(Literal::nat_val)
}

/// `isNatType e`.
pub(crate) fn is_nat_type(m: &mut MetaM<'_>, e: Expr) -> MetaResult<bool> {
    let t = m.whnf(e)?;
    Ok(t.const_name() == Some(N_NAT.get()) && t.is_const())
}

/// `isOffset fName e` (`e` an application of `fName`).
pub(crate) fn is_offset(m: &mut MetaM<'_>, f_name: &Name, e: &Expr) -> MetaResult<bool> {
    let n = e.get_app_num_args();
    if f_name == N_NAT_ADD.get() && n == 2 {
        Ok(is_numeral(app_arg(e)))
    } else if f_name == N_ADD_ADD.get() && n == 4 {
        Ok(is_nat_type(m, get_arg(e, 0))? && is_numeral(app_arg(e)))
    } else if f_name == N_HADD_HADD.get() && n == 6 {
        Ok(is_nat_type(m, get_arg(e, 1))? && is_numeral(app_arg(e)))
    } else {
        Ok(f_name == N_NAT_SUCC.get() && n == 1)
    }
}

// The Meta core's ports directly.
fn is_type(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    crate::meta::infer_type::is_type(m, e)
}

fn is_proof(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    crate::meta::infer_type::is_proof(m, e)
}

fn whnf_core(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    crate::meta::whnf::whnf_core(m, e)
}

fn unfold_definition_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    crate::meta::whnf::unfold_definition_q(m, e, false)
}

/// `reduce e`: weak head normal form with reducible unfolding and strict eta.
pub fn reduce(m: &mut MetaM<'_>, mut e: Expr) -> MetaResult<Expr> {
    loop {
        e = whnf_core(m, e)?;
        if let Some(e2) = unfold_definition_q(m, &e)? {
            e = e2;
            continue;
        }
        // `etaExpandedStrict?` is `none` unless `e` is a lambda: only a lambda takes the call.
        if !matches!(e.view(), ExprView::Lam { .. }) {
            return Ok(e);
        }
        match crate::data::vocab::expr2::eta_expanded_strict_q(e.clone()).get() {
            Some(e2) => e = e2.clone(),
            None => return Ok(e),
        }
    }
}

/// `isBadKey fn`.
fn is_bad_key(f: &Expr) -> bool {
    !matches!(
        f.view(),
        ExprView::Lit { .. }
            | ExprView::Const { .. }
            | ExprView::Fvar { .. }
            | ExprView::Proj { .. }
            | ExprView::ForallE { .. }
    )
}

/// `reduceUntilBadKey e`.
fn reduce_until_bad_key(m: &mut MetaM<'_>, mut e: Expr) -> MetaResult<Expr> {
    loop {
        // `step`.
        loop {
            e = whnf_core(m, e)?;
            match unfold_definition_q(m, &e)? {
                Some(e2) if !is_bad_key(e2.get_app_fn()) => e = e2,
                _ => break,
            }
        }
        // `etaExpandedStrict?` is `none` unless `e` is a lambda: only a lambda takes the call.
        if !matches!(e.view(), ExprView::Lam { .. }) {
            return Ok(e);
        }
        match crate::data::vocab::expr2::eta_expanded_strict_q(e.clone()).get() {
            Some(e2) => e = e2.clone(),
            None => return Ok(e),
        }
    }
}

/// `reduceDT e root`.
pub fn reduce_dt(m: &mut MetaM<'_>, e: Expr, root: bool) -> MetaResult<Expr> {
    if root {
        reduce_until_bad_key(m, e)
    } else {
        reduce(m, e)
    }
}

/// `pushArgs root todo e noIndexAtArgs`: the key of `e`, its arguments pushed onto `todo`.
fn push_args(
    m: &mut MetaM<'_>,
    root: bool,
    todo: &mut Vec<Expr>,
    e: Expr,
    no_index_at_args: bool,
) -> MetaResult<Key> {
    if has_noindex_annotation(&e) {
        return Ok(Key::star());
    }
    let e = reduce_dt(m, e, root)?;
    let f = e.get_app_fn().clone();
    let push = |m: &mut MetaM<'_>, k: Key, nargs: usize, todo: &mut Vec<Expr>| -> MetaResult<Key> {
        let info =
            crate::meta::fun_info::exports::get_fun_info_n_args(m, f.clone(), Nat::small(nargs))?;
        if no_index_at_args {
            for _ in 0..nargs {
                todo.push(tmp_star());
            }
        } else {
            push_args_aux(m, info.param_info(), nargs.saturating_sub(1), &e, todo)?;
        }
        Ok(k)
    };
    match f.view() {
        ExprView::Lit { a0 } => Ok(Key::lit(a0.clone())),
        ExprView::Const { decl_name, .. } => {
            if !root {
                if let Some(v) = to_nat_lit(&e) {
                    return Ok(Key::lit(v));
                }
                // `shouldAddAsStar`.
                if is_offset(m, decl_name, &e)? {
                    return Ok(Key::star());
                }
            }
            let nargs = e.get_app_num_args();
            push(
                m,
                Key::r#const(decl_name.clone(), Nat::small(nargs)),
                nargs,
                todo,
            )
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let a = if crate::meta::imports::is_class(&m.env(), type_name) {
                mk_noindex_annotation(r#struct.clone())
            } else {
                r#struct.clone()
            };
            let nargs = e.get_app_num_args();
            todo.push(a);
            push(
                m,
                Key::proj(type_name.clone(), idx.clone(), Nat::small(nargs)),
                nargs,
                todo,
            )
        }
        ExprView::Fvar { fvar_id } => {
            let nargs = e.get_app_num_args();
            push(
                m,
                Key::fvar(fvar_id.clone(), Nat::small(nargs)),
                nargs,
                todo,
            )
        }
        ExprView::Mvar { mvar_id } => {
            if *mvar_id == tmp_mvar_id() {
                Ok(Key::star())
            } else if crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
                m,
                mvar_id.clone(),
            )? {
                Ok(Key::other())
            } else {
                Ok(Key::star())
            }
        }
        ExprView::ForallE { binder_type, .. } => {
            todo.push(binder_type.clone());
            Ok(Key::arrow())
        }
        _ => Ok(Key::other()),
    }
}

/// `mkPathAux root todo keys noIndexAtArgs`.
///
/// spec 001 FR5: Lean's loop allocates per key it computes (the `Key`, `getKeyArgs`'s arrays,
/// `pushArgs`'s closures and the `todo`/`keys` steps), 16 to 22 small objects measured on sums,
/// pairs and list literals, of which this loop allocates 3 to 9; each key charges 10 more
/// (`KEY_HEARTBEATS`), under Lean's counts.
pub fn mk_path_aux(
    m: &mut MetaM<'_>,
    mut root: bool,
    mut todo: Vec<Expr>,
    mut keys: Vec<Key>,
    no_index_at_args: bool,
) -> MetaResult<Vec<Key>> {
    const KEY_HEARTBEATS: u64 = 10;
    let start = keys.len();
    while let Some(e) = todo.pop() {
        let k = push_args(m, root, &mut todo, e, no_index_at_args)?;
        keys.push(k);
        root = false;
    }
    slean_leanobj::abi::add_heartbeats(KEY_HEARTBEATS * (keys.len() - start) as u64);
    Ok(keys)
}

/// `mkPath e noIndexAtArgs`.
pub fn mk_path(m: &mut MetaM<'_>, e: Expr, no_index_at_args: bool) -> MetaResult<LArray<Key>> {
    let keys = m.with_reducible(|m| mk_path_aux(m, true, vec![e], Vec::new(), no_index_at_args))?;
    Ok(array(keys))
}

fn array<T: Value>(v: Vec<T>) -> LArray<T> {
    let mut a = LArray::new();
    for x in v {
        a = a.push(x);
    }
    a
}

/// The arguments `getKeyArgs` returns with the key `k` of the reduced term `e`, last first, `f` on
/// each in order: the application's arguments of a constant or free variable key, the structure
/// then the arguments of a projection key, the domain of an arrow key.
fn for_each_key_arg<'e>(k: &Key, e: &'e Expr, mut f: impl FnMut(&'e Expr)) {
    let rev_args = |mut e: &'e Expr, f: &mut dyn FnMut(&'e Expr)| {
        while let ExprView::App { r#fn, arg } = e.view() {
            f(arg);
            e = r#fn;
        }
    };
    match k.view() {
        KeyView::Const { .. } | KeyView::Fvar { .. } => rev_args(e, &mut f),
        KeyView::Proj { .. } => {
            if let ExprView::Proj { r#struct, .. } = e.get_app_fn().view() {
                f(r#struct);
            }
            rev_args(e, &mut f)
        }
        KeyView::Arrow => {
            if let ExprView::ForallE { binder_type, .. } = e.view() {
                f(binder_type);
            }
        }
        _ => {}
    }
}

/// `getKeyArgs e isMatch root` without its arguments: the key, and the reduced term whose
/// arguments [`for_each_key_arg`] reads (the same reductions, checks and exceptions).
fn get_key(m: &mut MetaM<'_>, e: Expr, is_match: bool, root: bool) -> MetaResult<(Key, Expr)> {
    let e = reduce_dt(m, e, root)?;
    if !root && let Some(v) = to_nat_lit(&e) {
        return Ok((Key::lit(v), e));
    }
    let k = match e.get_app_fn().view() {
        ExprView::Lit { a0 } => Key::lit(a0.clone()),
        ExprView::Const { decl_name, .. } => {
            if m.config_ref().is_def_eq_stuck_ex() && e.has_expr_mvar() {
                let env = m.env();
                if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                    env.clone(),
                    decl_name.clone(),
                ) as u8)
                    == REDUCIBILITY_REDUCIBLE
                {
                    crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                } else if let Some(info) =
                    crate::meta_match::match_::matcher_info::exports::is_matcher_app_core_q(
                        env.clone(),
                        &e,
                    )
                    .get()
                {
                    // A matcher application is stuck if one of its discriminants has a
                    // metavariable.
                    let args = e.get_app_args();
                    let first = small(
                        &crate::meta_match::match_::matcher_info::exports::get_first_discr_pos(
                            info,
                        ),
                    );
                    let num = small(info.num_discrs());
                    for arg in args.iter().skip(first).take(num) {
                        if arg.has_expr_mvar() {
                            crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                        }
                    }
                } else if crate::env::monad_env::is_rec_core(env, decl_name.clone()) {
                    crate::meta::basic_misc::exports::throw_is_def_eq_stuck_obj(m)?;
                }
            }
            Key::r#const(decl_name.clone(), Nat::small(e.get_app_num_args()))
        }
        ExprView::Fvar { fvar_id } => Key::fvar(fvar_id.clone(), Nat::small(e.get_app_num_args())),
        ExprView::Mvar { mvar_id } => {
            if is_match {
                Key::other()
            } else if m.config_ref().is_def_eq_stuck_ex() {
                // Read-only metavariables are regular ones here: `isDefEq` throws when it tries
                // to assign them, so the caller can retry after assigning them.
                Key::star()
            } else if crate::meta::meta_basic::exports::mvar_id_is_read_only_or_synthetic_opaque(
                m,
                mvar_id.clone(),
            )? {
                Key::other()
            } else {
                Key::star()
            }
        }
        ExprView::Proj { type_name, idx, .. } => Key::proj(
            type_name.clone(),
            idx.clone(),
            Nat::small(e.get_app_num_args()),
        ),
        ExprView::ForallE { .. } => Key::arrow(),
        _ => Key::other(),
    };
    Ok((k, e))
}

/// `ReducibilityStatus.reducible`.
const REDUCIBILITY_REDUCIBLE: u8 = 0;

/// `e.getAppRevArgs`.
pub(crate) fn app_rev_args(e: &Expr) -> Vec<Expr> {
    let mut args = e.get_app_args();
    args.reverse();
    args
}

fn node_values<V: Value>(c: &Trie<V>) -> Vec<V> {
    match discr_trie_view(&discr_trie_force(c)) {
        TrieView::Node { vs, .. } => vs.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `getStarResult d`.
fn get_star_result<V: Value>(d: &DiscrTree<V>) -> Vec<V> {
    match d.root().find(&Key::star()) {
        None => Vec::new(),
        Some(c) => node_values(c),
    }
}

/// `findKey cs k`: the child under `k` (`cs` is sorted by `Key.lt`).
fn find_key<'c, V: Value>(
    cs: &'c LArray<Prod<Key, Trie<V>>>,
    k: &Key,
) -> Option<&'c Prod<Key, Trie<V>>> {
    let (mut lo, mut hi) = (0usize, cs.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        let a = cs.get(mid).expect("in range");
        if key_lt(a.fst(), k) {
            lo = mid + 1;
        } else if key_lt(k, a.fst()) {
            hi = mid;
        } else {
            return Some(a);
        }
    }
    None
}

/// A traversal's work list: Lean's `todo` array as a persistent stack (its last element on top),
/// so a branch shares it instead of copying it.
#[derive(Clone, Default)]
struct Todo(Option<std::rc::Rc<(Expr, Todo)>>);

impl Todo {
    /// `todo ++ args` with the key's arguments of `e` ([`for_each_key_arg`]), pushed in order.
    fn with_key_args(self, k: &Key, e: &Expr) -> Todo {
        let mut t = self;
        for_each_key_arg(k, e, |a| {
            let rest = std::mem::take(&mut t);
            t = Todo(Some(std::rc::Rc::new((a.clone(), rest))));
        });
        t
    }

    /// `(todo.back!, todo.pop)`.
    fn pop(&self) -> Option<(Expr, Todo)> {
        self.0.as_ref().map(|c| (c.0.clone(), c.1.clone()))
    }
}

/// `getMatchLoop todo c result`. A key's arguments go onto the work list only when a child
/// matches the key (lean4#17032's first half: no argument vector for a branch that misses). The
/// key of a term met by a wildcard-only edge is still computed, as in Lean: its reduction can mint
/// fresh names (`reduceMatcher?`'s telescope), which later names and the .olean.private bytes
/// depend on.
fn get_match_loop<V: Value>(
    m: &mut MetaM<'_>,
    todo: Todo,
    c: &Trie<V>,
    result: &mut Vec<V>,
) -> MetaResult<()> {
    // v4.37: a `suffix ks i v` node (one pattern's remaining keys) is matched by `matchesSuffix`
    // (Lean/Meta/DiscrTree/Util.lean), which takes the subterm at a `Key.star` key without computing
    // its key: no `reduceDT` there, nor its side effects. Unfolding the suffix to `chain`s would
    // compute it, as v4.36's `.chain` case does (tests/elab/grind_bitvec_huge_width: a `reduceDT`
    // stock skips reached `toCtorWhenK`'s unification and the maximum recursion depth).
    {
        if let TrieView::Suffix { keys, i, v } = discr_trie_view(c) {
            if matches_suffix(m, todo, keys, i)? {
                result.push(v.clone());
            }
            return Ok(());
        }
    }
    match discr_trie_view(&discr_trie_force(c)) {
        TrieView::Chain { key, child } => {
            let Some((e, todo)) = todo.pop() else {
                return Ok(());
            };
            let (k, e) = get_key(m, e, true, false)?;
            if is_star(key) {
                get_match_loop(m, todo, child, result)
            } else if *key == k {
                get_match_loop(m, todo.with_key_args(&k, &e), child, result)
            } else {
                Ok(())
            }
        }
        TrieView::Node { vs, children } => {
            let Some((e, todo)) = todo.pop() else {
                result.extend(vs.iter().cloned());
                return Ok(());
            };
            if children.len() == 0 {
                return Ok(());
            }
            let first = children.get(0).expect("non-empty");
            let (k, e) = get_key(m, e, true, false)?;
            // `Key.star` is the least key, so a star edge comes first.
            if is_star(first.fst()) {
                get_match_loop(m, todo.clone(), first.snd(), result)?;
            }
            if is_star(&k) {
                return Ok(());
            }
            if let Some(c) = find_key(children, &k) {
                get_match_loop(m, todo.with_key_args(&k, &e), c.snd(), result)?;
            }
            Ok(())
        }
        _ => unreachable!("Trie: a constructor"),
    }
}

/// v4.37's `matchesSuffix key push todo ks i` (Lean/Meta/DiscrTree/Util.lean) as `getMatchLoop`
/// uses it: whether the subterms `todo` match the remaining keys `ks[i:]` of a suffix. A `Key.star`
/// key takes its subterm without computing the subterm's key.
#[allow(dead_code)] // v4.37 only
fn matches_suffix(
    m: &mut MetaM<'_>,
    mut todo: Todo,
    ks: &LArray<Key>,
    i: &lean_obj::Nat,
) -> MetaResult<bool> {
    let mut i = i.to_small().unwrap_or(usize::MAX);
    while let Some(key) = ks.get(i) {
        let Some((e, rest)) = todo.pop() else {
            return Ok(false);
        };
        if is_star(key) {
            todo = rest;
        } else {
            let (k, e) = get_key(m, e, true, false)?;
            if *key != k {
                return Ok(false);
            }
            todo = rest.with_key_args(&k, &e);
        }
        i += 1;
    }
    Ok(todo.pop().is_none())
}

/// `getMatchCore d e`.
fn get_match_core<V: Value>(
    m: &mut MetaM<'_>,
    d: &DiscrTree<V>,
    e: Expr,
) -> MetaResult<(Key, Vec<V>)> {
    m.with_reducible(|m| {
        let mut result = get_star_result(d);
        let (k, e) = get_key(m, e, true, true)?;
        if is_star(&k) {
            return Ok((k, result));
        }
        // `getMatchRoot`.
        if let Some(c) = d.root().find(&k) {
            get_match_loop(m, Todo::default().with_key_args(&k, &e), c, &mut result)?;
        }
        Ok((k, result))
    })
}

/// `getMatch d e`: the values whose keys match `e`.
pub fn get_match<V: Value>(m: &mut MetaM<'_>, d: &DiscrTree<V>, e: Expr) -> MetaResult<LArray<V>> {
    Ok(array(get_match_core(m, d, e)?.1))
}

/// `getMatchWithExtra d e`: also the matches of `e`'s application prefixes, with the number of
/// arguments left out.
pub fn get_match_with_extra<V: Value>(
    m: &mut MetaM<'_>,
    d: &DiscrTree<V>,
    e: Expr,
) -> MetaResult<LArray<Prod<V, Nat>>> {
    let (k, result) = get_match_core(m, d, e.clone())?;
    let mut out: Vec<Prod<V, Nat>> = result
        .into_iter()
        .map(|v| Prod::new(v, Nat::small(0)))
        .collect();
    if !matches!(e.view(), ExprView::App { .. }) || !may_match_prefix(d, &k) {
        return Ok(array(out));
    }
    let ExprView::App { r#fn, .. } = e.view() else {
        unreachable!("an application")
    };
    let mut e = r#fn.clone();
    let mut num_extra = 1usize;
    loop {
        let (_, r) = get_match_core(m, d, e.clone())?;
        out.extend(r.into_iter().map(|v| Prod::new(v, Nat::small(num_extra))));
        match e.view() {
            ExprView::App { r#fn, .. } => {
                let f = r#fn.clone();
                e = f;
                num_extra += 1;
            }
            _ => return Ok(array(out)),
        }
    }
}

/// `mayMatchPrefix k` in `getMatchWithExtra`.
fn may_match_prefix<V: Value>(d: &DiscrTree<V>, k: &Key) -> bool {
    let mut k = k.clone();
    loop {
        let next = match k.view() {
            KeyView::Const { a0, a1 } if small(a1) > 0 => {
                Key::r#const(a0.clone(), Nat::small(small(a1) - 1))
            }
            KeyView::Fvar { a0, a1 } if small(a1) > 0 => {
                Key::fvar(a0.clone(), Nat::small(small(a1) - 1))
            }
            KeyView::Proj { a0, a1, a2 } if small(a2) > 0 => {
                Key::proj(a0.clone(), a1.clone(), Nat::small(small(a2) - 1))
            }
            _ => return false,
        };
        if d.root().find(&next).is_some() {
            return true;
        }
        k = next;
    }
}

/// `getMatchKeyRootFor e`: the root key of `e` and its number of arguments, after `reduceDT`.
pub fn get_match_key_root_for(m: &mut MetaM<'_>, e: Expr) -> MetaResult<(Key, usize)> {
    let e = reduce_dt(m, e, true)?;
    let num_args = e.get_app_num_args();
    let key = match e.get_app_fn().view() {
        ExprView::Lit { a0 } => Key::lit(a0.clone()),
        ExprView::Fvar { fvar_id } => Key::fvar(fvar_id.clone(), Nat::small(num_args)),
        ExprView::Mvar { .. } => Key::other(),
        ExprView::Proj { type_name, idx, .. } => {
            Key::proj(type_name.clone(), idx.clone(), Nat::small(num_args))
        }
        ExprView::ForallE { .. } => Key::arrow(),
        ExprView::Const { decl_name, .. } => Key::r#const(decl_name.clone(), Nat::small(num_args)),
        _ => Key::other(),
    };
    Ok((key, num_args))
}

/// `getAllValuesForKey d k result`.
fn get_all_values_for_key<V: Value>(d: &DiscrTree<V>, k: &Key, result: &mut Vec<V>) {
    fn go<V: Value>(trie: &Trie<V>, result: &mut Vec<V>) {
        match discr_trie_view(&discr_trie_force(trie)) {
            TrieView::Chain { child, .. } => go(child, result),
            TrieView::Node { vs, children } => {
                result.extend(vs.iter().cloned());
                for c in children.iter() {
                    go(c.snd(), result);
                }
            }
            _ => unreachable!("Trie: a constructor"),
        }
    }
    if let Some(trie) = d.root().find(k) {
        go(trie, result);
    }
}

/// `getMatchLiberal d e`: the values under `e`'s root key, and `e`'s number of arguments.
pub fn get_match_liberal<V: Value>(
    m: &mut MetaM<'_>,
    d: &DiscrTree<V>,
    e: Expr,
) -> MetaResult<(LArray<V>, usize)> {
    m.with_reducible(|m| {
        let mut result = get_star_result(d);
        let (k, num_args) = get_match_key_root_for(m, e)?;
        if !is_star(&k) {
            get_all_values_for_key(d, &k, &mut result);
        }
        Ok((array(result), num_args))
    })
}

/// `getUnify d e`: the values whose keys may unify with `e`.
pub fn get_unify<V: Value>(m: &mut MetaM<'_>, d: &DiscrTree<V>, e: Expr) -> MetaResult<LArray<V>> {
    Ok(array(get_unify_vec(m, d, e)?))
}

/// [`get_unify`]'s candidates as a vector, for Rust callers (type class resolution).
///
/// spec 001 FR5: a `getUnify` call allocates 26 to 58 small objects in Lean on the instance index
/// (`Add Nat`, `Inhabited (List Nat)`, `HAdd Nat Nat ?`, `Decidable (a = a)`, `CoeT Bool b Nat`:
/// the key, `getUnifyKeyArgs`'s arrays, the loop's todo and result arrays, its closures) and 6 or 7
/// here, so each call charges 18 more, under Lean's counts; type class resolution calls it once
/// per new goal.
pub fn get_unify_vec<V: Value>(m: &mut MetaM<'_>, d: &DiscrTree<V>, e: Expr) -> MetaResult<Vec<V>> {
    slean_leanobj::abi::add_heartbeats(18);
    m.with_reducible(|m| {
        let (k, e) = get_key(m, e, false, true)?;
        let mut result = Vec::new();
        if is_star(&k) {
            let mut err = None;
            d.root().foldl((), |(), k, c| {
                if err.is_none()
                    && let Err(ex) = process(m, key_arity(k), Todo::default(), c, &mut result)
                {
                    err = Some(ex);
                }
            });
            if let Some(ex) = err {
                return Err(ex);
            }
            return Ok(result);
        }
        result = get_star_result(d);
        if let Some(c) = d.root().find(&k) {
            process(m, 0, Todo::default().with_key_args(&k, &e), c, &mut result)?;
        }
        Ok(result)
    })
}

/// `process skip todo c result` in `getUnify`.
fn process<V: Value>(
    m: &mut MetaM<'_>,
    skip: usize,
    todo: Todo,
    c: &Trie<V>,
    result: &mut Vec<V>,
) -> MetaResult<()> {
    if skip > 0 {
        return match discr_trie_view(&discr_trie_force(c)) {
            TrieView::Chain { key, child } => {
                process(m, skip - 1 + key_arity(key), todo, child, result)
            }
            TrieView::Node { children, .. } => {
                for kc in children.iter() {
                    process(
                        m,
                        skip - 1 + key_arity(kc.fst()),
                        todo.clone(),
                        kc.snd(),
                        result,
                    )?;
                }
                Ok(())
            }
            _ => unreachable!("Trie: a constructor"),
        };
    }
    let Some((e, todo)) = todo.pop() else {
        if let TrieView::Node { vs, .. } = discr_trie_view(&discr_trie_force(c)) {
            result.extend(vs.iter().cloned());
        }
        return Ok(());
    };
    // `c.nodeChildren`: a chain's one child, or a node's children.
    match discr_trie_view(&discr_trie_force(c)) {
        TrieView::Chain { key, child } => {
            let (k, e) = get_key(m, e, false, false)?;
            if is_star(&k) {
                process(m, key_arity(key), todo, child, result)
            } else if is_star(key) {
                // `visitStar`; `findKey` then finds `k` only if it is the chain's key, which it
                // is not (`k` is not a star).
                process(m, 0, todo, child, result)
            } else if *key == k {
                process(m, 0, todo.with_key_args(&k, &e), child, result)
            } else {
                Ok(())
            }
        }
        TrieView::Node { children: cs, .. } => {
            if cs.len() == 0 {
                return Ok(());
            }
            let (k, e) = get_key(m, e, false, false)?;
            if is_star(&k) {
                for kc in cs.iter() {
                    process(m, key_arity(kc.fst()), todo.clone(), kc.snd(), result)?;
                }
                return Ok(());
            }
            // `visitStar`, then `visitNonStar`.
            let first = cs.get(0).expect("non-empty");
            if is_star(first.fst()) {
                process(m, 0, todo.clone(), first.snd(), result)?;
            }
            if let Some(c) = find_key(cs, &k) {
                process(m, 0, todo.with_key_args(&k, &e), c.snd(), result)?;
            }
            Ok(())
        }
        _ => unreachable!("Trie: a constructor"),
    }
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `DiscrTree.insert d e v noIndexAtArgs` (with its `BEq` instance): `e`'s path gets `v`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.insert", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn insert_e(
        m: &mut MetaM<'_>,
        beq: lean_types::init::prelude::BEq<lean_obj::Obj>,
        d: lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Obj>,
        e: Expr,
        v: lean_obj::Obj,
        no_index_at_args: bool,
    ) -> MetaResult<lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Obj>> {
        let keys = super::mk_path(m, e, no_index_at_args)?;
        Ok(crate::meta::discr_tree::basic::insert_key_value(
            lean_obj::Value::into_obj(beq),
            d,
            &keys,
            v,
        ))
    }

    /// `Key.arity k`: the key's argument count as Lean's `Nat` (a projection counts its
    /// structure).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.arity", boxed)]
    pub fn key_arity_e(k: &Key) -> Nat {
        match k.view() {
            KeyView::Const { a1, .. } | KeyView::Fvar { a1, .. } => a1.clone(),
            KeyView::Arrow => Nat::small(1),
            KeyView::Proj { a2, .. } => Nat::small(1).add(a2),
            _ => Nat::small(0),
        }
    }
    /// `insertIfSpecific d e v noIndexAtArgs` (with its `BEq` instance): `e`'s path, unless it is
    /// `[*]` or `[Eq, *, *, *]`, gets `v`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.insertIfSpecific", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn insert_if_specific(
        m: &mut MetaM<'_>,
        beq: lean_types::init::prelude::BEq<lean_obj::Obj>,
        d: lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Obj>,
        e: Expr,
        v: lean_obj::Obj,
        no_index_at_args: bool,
    ) -> MetaResult<lean_types::lean::meta::discr_tree::types::DiscrTree<lean_obj::Obj>> {
        let keys = super::mk_path(m, e, no_index_at_args)?;
        let ks: Vec<Key> = keys.iter().cloned().collect();
        let only_star = ks.len() == 1 && super::is_star(&ks[0]);
        let eq_stars = ks.len() == 4
            && matches!(ks[0].view(), KeyView::Const { a0, a1 } if a0 == N_EQ.get() && a1.to_small() == Some(3))
            && ks[1..].iter().all(super::is_star);
        if only_star || eq_stars {
            return Ok(d);
        }
        Ok(crate::meta::discr_tree::basic::insert_key_value(
            lean_obj::Value::into_obj(beq),
            d,
            &keys,
            v,
        ))
    }
    use super::*;

    /// `getMatch d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatch", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match(m: &mut MetaM<'_>, d: &DiscrTree<Obj>, e: Expr) -> MetaResult<LArray<Obj>> {
        super::get_match(m, d, e)
    }

    /// `getUnify d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getUnify", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_unify(m: &mut MetaM<'_>, d: DiscrTree<Obj>, e: Expr) -> MetaResult<LArray<Obj>> {
        super::get_unify(m, &d, e)
    }

    /// `getMatchWithExtra d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatchWithExtra", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match_with_extra(
        m: &mut MetaM<'_>,
        d: &DiscrTree<Obj>,
        e: Expr,
    ) -> MetaResult<LArray<Prod<Obj, Nat>>> {
        super::get_match_with_extra(m, d, e)
    }

    /// `getMatchLiberal d e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatchLiberal", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_match_liberal(
        m: &mut MetaM<'_>,
        d: &DiscrTree<Obj>,
        e: Expr,
    ) -> MetaResult<Prod<LArray<Obj>, Nat>> {
        let (vs, n) = super::get_match_liberal(m, d, e)?;
        Ok(Prod::new(vs, Nat::small(n)))
    }

    /// `getMatchKeyRootFor e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.getMatchKeyRootFor", boxed)]
    pub fn get_match_key_root_for(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Prod<Key, Nat>> {
        let (k, n) = super::get_match_key_root_for(m, e)?;
        Ok(Prod::new(k, Nat::small(n)))
    }

    /// `mkPath e noIndexAtArgs`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.mkPath", boxed)]
    pub fn mk_path(m: &mut MetaM<'_>, e: Expr, no_index_at_args: bool) -> MetaResult<LArray<Key>> {
        super::mk_path(m, e, no_index_at_args)
    }

    /// `mkPathAux root todo keys noIndexAtArgs`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.mkPathAux", boxed)]
    pub fn mk_path_aux(
        m: &mut MetaM<'_>,
        root: bool,
        todo: LArray<Expr>,
        keys: LArray<Key>,
        no_index_at_args: bool,
    ) -> MetaResult<LArray<Key>> {
        let todo = todo.iter().cloned().collect();
        let keys = keys.iter().cloned().collect();
        Ok(array(super::mk_path_aux(
            m,
            root,
            todo,
            keys,
            no_index_at_args,
        )?))
    }

    /// `reduce e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.reduce", boxed)]
    pub fn reduce(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::reduce(m, e)
    }

    /// `reduceDT e root`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.reduceDT", boxed)]
    pub fn reduce_dt(m: &mut MetaM<'_>, e: Expr, root: bool) -> MetaResult<Expr> {
        super::reduce_dt(m, e, root)
    }
}
