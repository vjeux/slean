//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/DiscrTree.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): discrimination-tree keys of `Sym` patterns, insertion and
//! retrieval (`getMatch`, `getMatchWithExtra`).
//!
//! Trees are Lean's `DiscrTree` (its root a `PersistentHashMap Key (Trie α)`); the work lists of
//! the traversals never escape and are Rust vectors.

use crate::offset::{is_offset2, is_quasi_offset};
use lean_abi::lean::meta::discr_tree::types::{Key, Trie, TrieView};
use lean_abi::lean::meta::sym::pattern::Pattern;
use lean_abi::lean::meta::sym::sym_m::ProofInstArgInfo;
use lean_abi::{Array, Handle, Obj};
use slean_leanobj::compiled::O;
use slean_leanobj::containers::{KeyOps, phash_map};
use slean_leanobj::obj::{ObjRef, mk_bvar};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Simp.DiscrTree";

unsafe extern "C" {
    fn l_Lean_Meta_DiscrTree_instBEqKey_beq(a: O, b: O) -> u8;
    fn l_Lean_Meta_DiscrTree_Key_hash(k: O) -> u64;
    fn l_Lean_Meta_DiscrTree_Key_lt(a: O, b: O) -> u8;
    fn l_Lean_Meta_DiscrTree_insertKeyValue(alpha: O, inst: O, d: O, keys: O, v: O) -> O;
    fn l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e: O) -> u8;
    fn l_Lean_Meta_Sym_etaReduce(e: O) -> O;
    fn l_Lean_MetavarContext_getExprAssignmentCore_x3f(mctx: O, mvar_id: O) -> O;
    fn l_Lean_Expr_betaRev(f: O, rev_args: O, use_zeta: u8, preserve_mdata: u8) -> O;
}

fn tag(e: O) -> u32 {
    unsafe { lean_obj_tag(e) }
}

fn field(e: O, i: u32) -> O {
    unsafe { lean_ctor_get(e, i) }
}

fn own(o: O) -> ObjRef {
    unsafe {
        lean_inc(o);
        ObjRef::from_owned(o)
    }
}

fn key_eq(a: &Key, b: &Key) -> bool {
    unsafe { l_Lean_Meta_DiscrTree_instBEqKey_beq(a.as_raw(), b.as_raw()) != 0 }
}

fn is_star(k: &Key) -> bool {
    key_eq(k, &Key::star())
}

unsafe fn key_hash_ops(k: O) -> u64 {
    unsafe { l_Lean_Meta_DiscrTree_Key_hash(k) }
}
unsafe fn key_eq_ops(a: O, b: O) -> bool {
    unsafe { l_Lean_Meta_DiscrTree_instBEqKey_beq(a, b) != 0 }
}

/// `Key`'s `Hashable` and `BEq`.
const KEY: KeyOps = KeyOps {
    hash: key_hash_ops,
    eq: key_eq_ops,
};

/// The application's head (`Expr.getAppFn`).
fn get_app_fn(mut e: O) -> O {
    while tag(e) == 5 {
        e = field(e, 0);
    }
    e
}

/// The application's head through annotations (`Expr.getAppFn'`).
fn get_app_fn_mdata(mut e: O) -> O {
    loop {
        match tag(e) {
            5 => e = field(e, 0),
            10 => e = field(e, 1),
            _ => return e,
        }
    }
}

/// `Expr.getAppNumArgs`.
fn get_app_num_args(mut e: O) -> usize {
    let mut n = 0;
    while tag(e) == 5 {
        n += 1;
        e = field(e, 0);
    }
    n
}

/// `Expr.getAppNumArgs'` (through annotations).
fn get_app_num_args_mdata(mut e: O) -> usize {
    let mut n = 0;
    loop {
        match tag(e) {
            5 => {
                n += 1;
                e = field(e, 0);
            }
            10 => e = field(e, 1),
            _ => return n,
        }
    }
}

fn nat(n: usize) -> lean_abi::Nat {
    unsafe { lean_abi::Nat::from_raw(lean_usize_to_nat(n)) }
}

fn name(o: O) -> lean_abi::init::prelude::Name {
    unsafe {
        lean_inc(o);
        lean_abi::init::prelude::Name::from_raw(o)
    }
}

/// `ignoreArg infos i`: whether argument `i` is a proof or an instance.
fn ignore_arg(infos: &Array<ProofInstArgInfo>, i: usize) -> bool {
    infos
        .get(i)
        .is_some_and(|info| info.is_instance() || info.is_proof())
}

/// `pushAllArgs e todo`: the arguments, last first.
fn push_all_args(mut e: O, todo: &mut Vec<ObjRef>) {
    while tag(e) == 5 {
        todo.push(own(field(e, 1)));
        e = field(e, 0);
    }
}

/// `pushArgsUsingInfo infos i e todo`: the arguments, last first, proofs and instances replaced
/// by `.bvar 1000000` (a wildcard).
fn push_args_using_info(
    infos: &Array<ProofInstArgInfo>,
    mut i: usize,
    mut e: O,
    todo: &mut Vec<ObjRef>,
) {
    while tag(e) == 5 {
        if ignore_arg(infos, i) {
            let idx = unsafe { ObjRef::from_owned(lean_usize_to_nat(1000000)) };
            todo.push(unsafe { ObjRef::from_owned(mk_bvar(&idx).into_raw()) });
        } else {
            todo.push(own(field(e, 1)));
        }
        i = i.saturating_sub(1);
        e = field(e, 0);
    }
}

/// The `ProofInstInfo` of `decl_name` in `fn_infos` (an `AssocList Name ProofInstInfo`; the info
/// is its `argsInfo` array).
fn find_fn_info(mut l: O, decl_name: O) -> Option<O> {
    unsafe {
        while !lean_is_scalar(l) {
            if lean_name_eq(field(l, 0), decl_name) != 0 {
                return Some(field(l, 1));
            }
            l = field(l, 2);
        }
    }
    None
}

/// `pushArgs root fnInfos todo e`: `e`'s key, its subterms pushed onto `todo`.
fn push_args(root: bool, fn_infos: O, todo: &mut Vec<ObjRef>, e: O) -> Key {
    if unsafe { l_Lean_Meta_DiscrTree_hasNoindexAnnotation(e) } != 0 {
        return Key::star();
    }
    let f = get_app_fn(e);
    match tag(f) {
        9 => Key::lit(unsafe {
            lean_abi::lean::expr::Literal::from_raw(own(field(f, 0)).into_raw())
        }),
        0 => Key::star(),
        7 => {
            todo.push(own(field(f, 2)));
            todo.push(own(field(f, 1)));
            Key::arrow()
        }
        4 => {
            let decl_name = field(f, 0);
            // SAFETY: `e` and its head's name are borrowed for the call.
            let (dn, ex): (
                &lean_types::init::prelude::Name,
                &lean_types::lean::expr::Expr,
            ) = unsafe { (lean_obj::ffi::borrow(&decl_name), lean_obj::ffi::borrow(&e)) };
            if !root && (is_offset2(dn, ex) || is_quasi_offset(ex)) {
                return Key::star();
            }
            let num_args = get_app_num_args(e);
            match find_fn_info(fn_infos, decl_name) {
                Some(info) => {
                    let infos = unsafe { &*(&info as *const O as *const Array<ProofInstArgInfo>) };
                    push_args_using_info(infos, num_args.saturating_sub(1), e, todo);
                }
                None => push_all_args(e, todo),
            }
            Key::r#const(name(decl_name), nat(num_args))
        }
        1 => {
            let num_args = get_app_num_args(e);
            push_all_args(e, todo);
            let fvar_id =
                unsafe { lean_abi::lean::expr::FVarId::from_raw(own(field(f, 0)).into_raw()) };
            Key::fvar(fvar_id, nat(num_args))
        }
        _ => Key::other(),
    }
}

/// `mkPathAux root fnInfos todo keys`.
fn mk_path(fn_infos: O, mut todo: Vec<ObjRef>) -> Vec<Key> {
    let mut keys = Vec::new();
    let mut root = true;
    while let Some(e) = todo.pop() {
        keys.push(push_args(root, fn_infos, &mut todo, e.raw()));
        root = false;
    }
    keys
}

fn array_of(items: Vec<O>) -> O {
    unsafe {
        let mut a = lean_mk_empty_array_with_capacity(lean_usize_to_nat(items.len().max(8)));
        for o in items {
            a = lean_array_push(a, o);
        }
        a
    }
}

/// `Pattern.mkDiscrTreeKeys p`.
pub fn mk_discr_tree_keys(p: &Pattern) -> O {
    let keys = mk_path(p.fn_infos().as_raw(), vec![own(p.pattern().as_raw())]);
    array_of(keys.into_iter().map(Key::into_raw).collect())
}

/// `getKey e`.
fn get_key(e: O) -> Key {
    let f = get_app_fn_mdata(e);
    match tag(f) {
        9 => Key::lit(unsafe {
            lean_abi::lean::expr::Literal::from_raw(own(field(f, 0)).into_raw())
        }),
        4 => Key::r#const(name(field(f, 0)), nat(get_app_num_args_mdata(e))),
        1 => {
            let fvar_id =
                unsafe { lean_abi::lean::expr::FVarId::from_raw(own(field(f, 0)).into_raw()) };
            Key::fvar(fvar_id, nat(get_app_num_args_mdata(e)))
        }
        7 => Key::arrow(),
        _ => Key::other(),
    }
}

fn has_expr_mvar(e: O) -> bool {
    let e = unsafe { &*(&e as *const O as *const slean_leanobj::obj::Expr) };
    e.has_expr_mvar()
}

/// `resolveAssignedMVars mctx e`: an assigned metavariable at the head replaced by its value,
/// beta-reduced with the arguments.
fn resolve_assigned_mvars(mctx: O, e: ObjRef) -> ObjRef {
    let mut e = e;
    loop {
        if !has_expr_mvar(e.raw()) {
            return e;
        }
        let f = get_app_fn(e.raw());
        if tag(f) != 2 {
            return e;
        }
        let v = unsafe { l_Lean_MetavarContext_getExprAssignmentCore_x3f(mctx, field(f, 0)) };
        if lean_is_scalar(v) {
            return e;
        }
        let val = own(field(v, 0));
        unsafe { lean_dec(v) };
        // `e.getAppRevArgs`: the arguments, last first.
        let mut rev = Vec::new();
        let mut a = e.raw();
        while tag(a) == 5 {
            rev.push(own(field(a, 1)).into_raw());
            a = field(a, 0);
        }
        let rev_args = array_of_exact(rev);
        e = unsafe { ObjRef::from_owned(l_Lean_Expr_betaRev(val.into_raw(), rev_args, 0, 0)) };
        unsafe { lean_dec(rev_args) };
    }
}

fn array_of_exact(items: Vec<O>) -> O {
    unsafe {
        let mut a = lean_mk_empty_array_with_capacity(lean_usize_to_nat(items.len()));
        for o in items {
            a = lean_array_push(a, o);
        }
        a
    }
}

/// `resolveAssignedMVars mctx (etaReduce e)`.
fn normalize(mctx: O, e: O) -> ObjRef {
    let r = unsafe { ObjRef::from_owned(l_Lean_Meta_Sym_etaReduce(e)) };
    resolve_assigned_mvars(mctx, r)
}

/// `pushArgsTodo todo e`.
fn push_args_todo(todo: &mut Vec<ObjRef>, mut e: O) {
    loop {
        match tag(e) {
            5 => {
                todo.push(own(field(e, 1)));
                e = field(e, 0);
            }
            7 => {
                todo.push(own(field(e, 2)));
                todo.push(own(field(e, 1)));
                return;
            }
            10 => e = field(e, 1),
            _ => return,
        }
    }
}

/// `findKey? cs k` (`binSearch` on the children, ordered by `Key.lt`).
fn find_key<'a>(cs: &'a Array<lean_abi::Prod<Key, Trie<Obj>>>, k: &Key) -> Option<&'a Trie<Obj>> {
    let lt =
        |a: &Key, b: &Key| unsafe { l_Lean_Meta_DiscrTree_Key_lt(a.as_raw(), b.as_raw()) != 0 };
    let (mut lo, mut hi) = (0usize, cs.len());
    while lo < hi {
        let m = (lo + hi) / 2;
        let c = cs.get(m)?;
        if lt(c.fst(), k) {
            lo = m + 1;
        } else if lt(k, c.fst()) {
            hi = m;
        } else {
            return Some(c.snd());
        }
    }
    None
}

/// `getMatchLoop mctx todo c result`.
fn get_match_loop(mctx: O, mut todo: Vec<ObjRef>, mut c: &Trie<Obj>, result: &mut Vec<O>) {
    loop {
        match c.view() {
            TrieView::Chain { key: k, child } => {
                let Some(e) = todo.pop() else { return };
                let e = normalize(mctx, e.raw());
                if is_star(k) {
                    c = child;
                } else if key_eq(k, &get_key(e.raw())) {
                    push_args_todo(&mut todo, e.raw());
                    c = child;
                } else {
                    return;
                }
            }
            TrieView::Node { vs, children: cs } => {
                if todo.is_empty() {
                    result.extend(vs.iter().map(|v| own(v.as_raw()).into_raw()));
                    return;
                }
                if cs.is_empty() {
                    return;
                }
                let e = normalize(mctx, todo.pop().unwrap().raw());
                let first = cs.get(0).unwrap();
                if is_star(first.fst()) {
                    get_match_loop(mctx, todo.clone(), first.snd(), result);
                }
                match find_key(cs, &get_key(e.raw())) {
                    None => return,
                    Some(child) => {
                        push_args_todo(&mut todo, e.raw());
                        c = child;
                    }
                }
            }
            _ => return,
        }
    }
}

/// The trie of key `k` in the root.
fn root_find(d: O, k: &Key) -> Option<Trie<Obj>> {
    unsafe {
        let r = phash_map::find(&KEY, d, k.as_raw());
        if lean_is_scalar(r) {
            return None;
        }
        let t = own(field(r, 0));
        lean_dec(r);
        Some(Trie::from_raw(t.into_raw()))
    }
}

/// `getMatch mctx d e`: the values of the patterns matching `e`.
pub fn get_match(mctx: O, d: O, e: O) -> Vec<O> {
    let mut result = Vec::new();
    if let Some(c) = root_find(d, &Key::star())
        && let TrieView::Node { vs, .. } = c.view()
    {
        result.extend(vs.iter().map(|v| own(v.as_raw()).into_raw()));
    }
    let e = normalize(mctx, e);
    if let Some(c) = root_find(d, &get_key(e.raw())) {
        let mut todo = Vec::new();
        push_args_todo(&mut todo, e.raw());
        get_match_loop(mctx, todo, &c, &mut result);
    }
    result
}

fn consume_mdata(mut e: O) -> O {
    while tag(e) == 10 {
        e = field(e, 1);
    }
    e
}

/// `getMatchWithExtra.mayMatchPrefix k`.
fn may_match_prefix(d: O, k: &Key) -> bool {
    use lean_abi::lean::meta::discr_tree::types::KeyView;
    let shorter = match k.view() {
        KeyView::Const { a0, a1 } if a1.small() != Some(0) => Key::r#const(a0.clone(), unsafe {
            lean_abi::Nat::from_raw(lean_nat_sub(a1.as_raw(), lean_box(1)))
        }),
        KeyView::Fvar { a0, a1 } if a1.small() != Some(0) => Key::fvar(a0.clone(), unsafe {
            lean_abi::Nat::from_raw(lean_nat_sub(a1.as_raw(), lean_box(1)))
        }),
        _ => return false,
    };
    root_find(d, &shorter).is_some() || may_match_prefix(d, &shorter)
}

/// `(v, n)` (owned).
fn pair(v: O, n: usize) -> O {
    unsafe {
        let p = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p, 0, v);
        lean_ctor_set(p, 1, lean_usize_to_nat(n));
        p
    }
}

/// `getMatchWithExtra mctx d e`: the values of the patterns matching a prefix of `e`, with the
/// number of extra arguments.
pub fn get_match_with_extra(mctx: O, d: O, e: O) -> Vec<O> {
    let e = normalize(mctx, e);
    let e = own(consume_mdata(e.raw()));
    let mut result: Vec<O> = get_match(mctx, d, e.raw())
        .into_iter()
        .map(|v| pair(v, 0))
        .collect();
    if tag(e.raw()) != 5 || !may_match_prefix(d, &get_key(e.raw())) {
        return result;
    }
    let mut e = own(field(e.raw(), 0));
    let mut num_extra = 1;
    loop {
        result.extend(
            get_match(mctx, d, e.raw())
                .into_iter()
                .map(|v| pair(v, num_extra)),
        );
        let c = consume_mdata(e.raw());
        if tag(c) != 5 {
            return result;
        }
        e = own(field(c, 0));
        num_extra += 1;
    }
}

/// `getMatch` and `getMatchWithExtra` results: `result` starts with capacity 8 (`initCapacity`).
fn result_array(items: Vec<O>) -> O {
    array_of(items)
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Pattern.mkDiscrTreeKeys",
    fn l_Lean_Meta_Sym_Pattern_mkDiscrTreeKeys(p: O) -> O, owned [p],
    mk_discr_tree_keys(&Pattern::from_raw(p)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.insertPattern",
fn l_Lean_Meta_Sym_insertPattern(alpha: O, inst: O, d: O, p: O, v: O) -> O, owned [inst, d, p, v],
{
    let keys = mk_discr_tree_keys(&Pattern::from_raw(p));
    l_Lean_Meta_DiscrTree_insertKeyValue(alpha, inst, d, keys, v)
});
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.insertPattern._redArg",
fn l_Lean_Meta_Sym_insertPattern___redArg(inst: O, d: O, p: O, v: O) -> O, owned [inst, d, p, v],
{
    let keys = mk_discr_tree_keys(&Pattern::from_raw(p));
    l_Lean_Meta_DiscrTree_insertKeyValue(lean_box(0), inst, d, keys, v)
});
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getMatch",
    fn l_Lean_Meta_Sym_getMatch(alpha: O, mctx: O, d: O, e: O) -> O, owned [],
    { let _ = alpha; result_array(get_match(mctx, d, e)) });
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getMatch._redArg",
    fn l_Lean_Meta_Sym_getMatch___redArg(mctx: O, d: O, e: O) -> O, owned [], result_array(get_match(mctx, d, e)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getMatchWithExtra",
    fn l_Lean_Meta_Sym_getMatchWithExtra(alpha: O, mctx: O, d: O, e: O) -> O, owned [],
    { let _ = alpha; result_array(get_match_with_extra(mctx, d, e)) });
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getMatchWithExtra._redArg",
    fn l_Lean_Meta_Sym_getMatchWithExtra___redArg(mctx: O, d: O, e: O) -> O, owned [],
    result_array(get_match_with_extra(mctx, d, e)));

macro_rules! boxed {
    ($boxed:ident, $name:ident, ($($a:ident),*), dec: [$($d:ident),*]) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O),*) -> O {
            unsafe {
                let r = $name($($a),*);
                $(lean_dec($d);)*
                r
            }
        }
    };
}
boxed!(l_Lean_Meta_Sym_getMatch___boxed, l_Lean_Meta_Sym_getMatch, (alpha, mctx, d, e), dec: [mctx, d, e]);
boxed!(l_Lean_Meta_Sym_getMatch___redArg___boxed, l_Lean_Meta_Sym_getMatch___redArg, (mctx, d, e), dec: [mctx, d, e]);
boxed!(l_Lean_Meta_Sym_getMatchWithExtra___boxed, l_Lean_Meta_Sym_getMatchWithExtra, (alpha, mctx, d, e),
    dec: [mctx, d, e]);
boxed!(l_Lean_Meta_Sym_getMatchWithExtra___redArg___boxed, l_Lean_Meta_Sym_getMatchWithExtra___redArg, (mctx, d, e),
    dec: [mctx, d, e]);

/// `initCapacity` (private, `8`), which compiled code reads by name: defined here and set by the
/// port's initializer, as Lean's initializer sets it.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity: O =
    std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Simp_DiscrTree, meta_initialize_Lean_Meta_Sym_Simp_DiscrTree, initialize_Lean_Meta_Sym_Simp_DiscrTree;
    imports: [
        Lean_Meta_Sym_Pattern: runtime_initialize_Lean_Meta_Sym_Pattern, initialize_Lean_Meta_Sym_Pattern,
        Lean_Meta_DiscrTree_Util: runtime_initialize_Lean_Meta_DiscrTree_Util, initialize_Lean_Meta_DiscrTree_Util,
        Lean_Meta_Sym_Offset: runtime_initialize_Lean_Meta_Sym_Offset, initialize_Lean_Meta_Sym_Offset,
        Lean_Meta_Sym_Eta: runtime_initialize_Lean_Meta_Sym_Eta, initialize_Lean_Meta_Sym_Eta,
        Init_Omega: runtime_initialize_Init_Omega, initialize_Init_Omega,
    ];
    globals: [l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity];
    aliases: [];
    runtime: |_| {
        // SAFETY: initialization is single-threaded and runs before any reader.
        unsafe { l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity = lean_box(8) };
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_Pattern_mkDiscrTreeKeys as *const (),
        l_Lean_Meta_Sym_insertPattern as *const (),
        l_Lean_Meta_Sym_insertPattern___redArg as *const (),
        l_Lean_Meta_Sym_getMatch as *const (),
        l_Lean_Meta_Sym_getMatch___boxed as *const (),
        l_Lean_Meta_Sym_getMatch___redArg as *const (),
        l_Lean_Meta_Sym_getMatch___redArg___boxed as *const (),
        l_Lean_Meta_Sym_getMatchWithExtra as *const (),
        l_Lean_Meta_Sym_getMatchWithExtra___boxed as *const (),
        l_Lean_Meta_Sym_getMatchWithExtra___redArg as *const (),
        l_Lean_Meta_Sym_getMatchWithExtra___redArg___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_Simp_DiscrTree as *const (),
        meta_initialize_Lean_Meta_Sym_Simp_DiscrTree as *const (),
        initialize_Lean_Meta_Sym_Simp_DiscrTree as *const (),
    ]
}
