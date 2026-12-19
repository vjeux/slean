//! Port of Lean v4.36.0's `src/Lean/Meta/DiscrTree/Basic.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) on SAFETY.md's safe API: the order of keys (`Key.lt`), the `noindex`
//! annotation, and insertion (`empty`, `insertKeyValue` and its `createNodes`/`insertAux`/
//! `insertVal`), which the unspecialized callers (every start-up registration) reach. Insertion
//! updates exclusive nodes, child arrays and pairs in place, as Lean's compiled code reuses them.
//! The formatting functions and `keysAsPattern` stay Lean's.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_types::lean::meta::discr_tree::types::{Key, KeyView};

crate::static_name! {
    N_NOINDEX = "noindex";
}

/// `mkNoindexAnnotation e`.
pub fn mk_noindex_annotation(e: Expr) -> Expr {
    crate::data::vocab::expr3::mk_annotation(N_NOINDEX.get().clone(), e)
}

/// `hasNoindexAnnotation e`.
pub fn has_noindex_annotation(e: &Expr) -> bool {
    crate::data::vocab::expr3::annotation_q(N_NOINDEX.get(), e)
        .get()
        .is_some()
}

/// The constructor index of a key (`Key.ctorIdx`).
fn key_ctor_idx(k: &Key) -> u8 {
    match k.view() {
        KeyView::Star => 0,
        KeyView::Other => 1,
        KeyView::Lit { .. } => 2,
        KeyView::Fvar { .. } => 3,
        KeyView::Const { .. } => 4,
        KeyView::Arrow => 5,
        KeyView::Proj { .. } => 6,
        _ => unreachable!("Key: a constructor"),
    }
}

/// `Key.lt`: the order of a node's children.
pub fn key_lt(a: &Key, b: &Key) -> bool {
    match (a.view(), b.view()) {
        (KeyView::Lit { a0: v1 }, KeyView::Lit { a0: v2 }) => lit_lt(v1, v2),
        (KeyView::Fvar { a0: n1, a1: x1 }, KeyView::Fvar { a0: n2, a1: x2 }) => {
            name_quick_lt(n1.name(), n2.name()) || (n1 == n2 && x1 < x2)
        }
        (KeyView::Const { a0: n1, a1: x1 }, KeyView::Const { a0: n2, a1: x2 }) => {
            name_quick_lt(n1, n2) || (n1 == n2 && x1 < x2)
        }
        (
            KeyView::Proj {
                a0: s1,
                a1: i1,
                a2: x1,
            },
            KeyView::Proj {
                a0: s2,
                a1: i2,
                a2: x2,
            },
        ) => name_quick_lt(s1, s2) || (s1 == s2 && i1 < i2) || (s1 == s2 && i1 == i2 && x1 < x2),
        _ => key_ctor_idx(a) < key_ctor_idx(b),
    }
}

/// `v₁ < v₂` on literals (`Literal.lt`).
fn lit_lt(a: &Literal, b: &Literal) -> bool {
    crate::data::vocab::expr_odb::entries::literal_lt(a, b)
}

// -------------------------------------------------------------------------------------------------
// Insertion

use lean_obj::{LArray, Obj, Value};
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Trie};

type Child = lean_types::Prod<Key, Trie<Obj>>;

/// `k₁ == k₂` for keys (the derived `BEq Key`).
fn key_beq(a: &Key, b: &Key) -> bool {
    use slean_rt::containers::Key as _;
    a.key_eq(b)
}

/// `createNodes keys v i`: the chain of `keys[i:]` ending in the node holding `v`.
fn create_nodes(keys: &LArray<Key>, v: &Obj, i: usize) -> Trie<Obj> {
    // v4.37: `.suffix keys i v`, one node for the whole tail. `getMatch` takes the subterm at a
    // star key of a suffix without computing the subterm's key (`matchesSuffix`), so the trie's
    // shape decides which keys a lookup computes, as well as what it finds.
    {
        let mut t =
            lean_types::compat::discr_trie_node(LArray::from_vec(vec![v.clone()]), LArray::new());
        for j in (i..keys.len()).rev() {
            t = lean_types::compat::discr_trie_chain(
                keys.get(j).cloned().unwrap_or_else(|| unreachable!()),
                t,
            );
        }
        t
    }
}

/// `Name.quickLt a b`: lean-containers' `quickCmp` directly (the same function slean-data's
/// export wraps), without an export crossing per key comparison.
fn name_quick_lt(a: &lean_types::init::prelude::Name, b: &lean_types::init::prelude::Name) -> bool {
    slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Less
}

/// The values' `BEq`: Lean's instance (the closure `BEq.beq`, a trivial structure) or a Rust
/// equality with the same meaning.
type Beq<'a> = &'a dyn Fn(&Obj, &Obj) -> bool;

/// `insertVal vs v`: `v` replaces the first element `v == vs[i]`, or is pushed.
fn insert_val(beq: Beq<'_>, vs: LArray<Obj>, v: Obj) -> LArray<Obj> {
    for i in 0..vs.len() {
        let e = vs.get(i).unwrap_or_else(|| unreachable!());
        if beq(&v, e) {
            return vs.set(i, v);
        }
    }
    vs.push(v)
}

/// `as.insertIdx i v` (push, then swap down to `i`).
fn insert_idx(arr: LArray<Child>, i: usize, v: Child) -> LArray<Child> {
    let mut arr = arr;
    arr.make_mut().insert(i, v);
    arr
}

/// `as.modifyM i f`: the element taken out (exclusive while `f` runs), then put back.
fn modify(arr: LArray<Child>, i: usize, f: impl FnOnce(Child) -> Child) -> LArray<Child> {
    let mut arr = arr;
    {
        let mut m = arr.make_mut();
        let e = m.take(i);
        m.set(i, f(e));
    }
    arr
}

/// `Array.binInsertM (fun a b => a.1 < b.1) merge add as (k, _)`, at `Id`. The search compares
/// borrowed keys (no reference-count traffic on the children it reads), then updates the array.
fn bin_insert_m(
    arr: LArray<Child>,
    k: &Key,
    merge: impl FnOnce(Child) -> Child,
    add: impl FnOnce() -> Child,
) -> LArray<Child> {
    enum Act {
        Push,
        Insert(usize),
        Modify(usize),
    }
    let act = {
        use lean_types::ProdApi as _;
        let key_at = |i: usize| -> &Key {
            arr.get(i)
                .map(|p| p.fst())
                .unwrap_or_else(|| unreachable!())
        };
        let n = arr.len();
        if n == 0 {
            Act::Push
        } else if key_lt(k, key_at(0)) {
            Act::Insert(0)
        } else if !key_lt(key_at(0), k) {
            Act::Modify(0)
        } else if key_lt(key_at(n - 1), k) {
            Act::Push
        } else if !key_lt(k, key_at(n - 1)) {
            Act::Modify(n - 1)
        } else {
            // `binInsertAux`: `as[lo] < k < as[hi]`.
            let (mut lo, mut hi) = (0usize, n - 1);
            loop {
                let mid = (lo + hi) / 2;
                let mid_key = key_at(mid);
                if key_lt(mid_key, k) {
                    if mid == lo {
                        break Act::Insert(lo + 1);
                    }
                    lo = mid;
                } else if key_lt(k, mid_key) {
                    hi = mid;
                } else {
                    break Act::Modify(mid);
                }
            }
        }
    };
    match act {
        Act::Push => arr.push(add()),
        Act::Insert(i) => insert_idx(arr, i, add()),
        Act::Modify(i) => modify(arr, i, merge),
    }
}

/// The two object fields of an exclusive (or freshly copied) constructor, moved out.
fn take2(o: Obj) -> (Obj, Obj) {
    let mut o = o;
    let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
    (c.take(0), c.take(1))
}

/// `insertAux keys v i t`. An exclusive node is updated in place (its fields moved out and
/// back), as compiled code reuses the matched constructor's memory (`reset`/`reuse`); a shared one
/// is copied first (`make_mut`).
fn insert_aux(beq: Beq<'_>, keys: &LArray<Key>, v: &Obj, i: usize, t: Trie<Obj>) -> Trie<Obj> {
    use lean_types::compat::{
        CompatTrieView as TrieView, discr_trie_force, discr_trie_node, discr_trie_view,
    };
    // v4.37's lazily merged module roots (`Trie.lazy`) are forced first; an expanded trie is
    // already a chain or a node and stays as it is.
    let forced = match discr_trie_force(&t) {
        std::borrow::Cow::Borrowed(_) => None,
        std::borrow::Cow::Owned(forced) => Some(forced),
    };
    let t = forced.unwrap_or(t);
    let chain_key_matches = match discr_trie_view(&t) {
        TrieView::Chain { key: k, .. } => Some(
            i < keys.len() && {
                let ki = keys.get(i).unwrap_or_else(|| unreachable!());
                key_beq(ki, k)
            },
        ),
        _ => None,
    };
    match chain_key_matches {
        Some(true) => {
            // `.chain k c` with `keys[i] == k`: `.chain k (insertAux keys v (i+1) c)`.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                let child = Trie::<Obj>::from_obj(c.take(1));
                c.set(1, insert_aux(beq, keys, v, i + 1, child).into_obj());
            }
            Trie::from_obj(o)
        }
        Some(false) => {
            let (k, c) = take2(t.into_obj());
            let (k, c) = (Key::from_obj(k), Trie::<Obj>::from_obj(c));
            if i < keys.len() {
                let ki = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                let x = || Child::new(ki.clone(), create_nodes(keys, v, i + 1));
                let arr = bin_insert_m(LArray::from_vec(vec![Child::new(k, c)]), &ki, |_| x(), x);
                discr_trie_node(LArray::new(), arr)
            } else {
                discr_trie_node(
                    LArray::from_vec(vec![v.clone()]),
                    LArray::from_vec(vec![Child::new(k, c)]),
                )
            }
        }
        None => {
            // `.node vs cs`: the child for `keys[i]` merged or added, or `v` inserted at the end.
            let mut o = t.into_obj();
            {
                let mut c = o.make_mut().unwrap_or_else(|| unreachable!());
                if i < keys.len() {
                    let k = keys.get(i).cloned().unwrap_or_else(|| unreachable!());
                    let k2 = k.clone();
                    let cs = LArray::<Child>::from_obj(c.take(1));
                    let cs = bin_insert_m(
                        cs,
                        &k,
                        |p| {
                            // `(k, insertAux keys v (i+1) s)`, the pair updated in place. It gets
                            // `k`, the inserted path's own key object, as in Lean (equal to the
                            // old key, but another object).
                            let mut p = p.into_obj();
                            {
                                let mut pc = p.make_mut().unwrap_or_else(|| unreachable!());
                                let s = Trie::<Obj>::from_obj(pc.take(1));
                                pc.set(0, k2.into_obj());
                                pc.set(1, insert_aux(beq, keys, v, i + 1, s).into_obj());
                            }
                            Child::from_obj(p)
                        },
                        || Child::new(k.clone(), create_nodes(keys, v, i + 1)),
                    );
                    c.set(1, cs.into_obj());
                } else {
                    let vs = LArray::<Obj>::from_obj(c.take(0));
                    c.set(0, insert_val(beq, vs, v.clone()).into_obj());
                }
            }
            Trie::from_obj(o)
        }
    }
}

/// `DiscrTree.empty`: `{ root := {} }`.
pub fn empty() -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    DiscrTree::mk(lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty())
}

/// `d.insertKeyValue keys v` with `[BEq α]` given as `beq`: the root's entry for `keys[0]`
/// created, or the rest of the keys inserted below it. An empty key sequence panics with Lean's
/// message and gives the empty tree (`default`).
pub fn insert_key_value(beq: Obj, d: DiscrTree<Obj>, keys: &LArray<Key>, v: Obj) -> DiscrTree<Obj> {
    let beq = lean_obj::closure::Closure::from_obj(beq);
    let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
    insert_key_value_with(&eq, d, keys, v)
}

/// `d.insertKeyValue keys v` with a Rust equality for the values (`BEq.beq` of the caller's
/// instance, which compiled callers specialize).
pub fn insert_key_value_with(
    beq: Beq<'_>,
    d: DiscrTree<Obj>,
    keys: &LArray<Key>,
    v: Obj,
) -> DiscrTree<Obj> {
    use slean_rt::containers::PersistentHashMapExt as _;
    if keys.is_empty() {
        let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
            lean_obj::LString::new(
                "PANIC at Lean.Meta.DiscrTree.insertKeyValue Lean.Meta.DiscrTree.Basic:177:23: invalid key sequence",
            ),
        );
        return empty();
    }
    let k = keys.get(0).cloned().unwrap_or_else(|| unreachable!());
    let root =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Key, Trie<Obj>>::from_obj(
            d.into_obj(),
        );
    let root = root.alter(k, |o| match o {
        None => Some(create_nodes(keys, &v, 1)),
        Some(c) => Some(insert_aux(beq, keys, &v, 1, c)),
    });
    DiscrTree::mk(root)
}

/// `keysAsPattern.go parenIfNonAtomic` over the remaining keys (`next?` pops the front).
fn keys_as_pattern_go(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &mut std::slice::Iter<'_, Key>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::message::{MessageData, of_expr, of_format};
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let Some(key) = keys.next() else {
        return Ok(of_format(Format::nil()));
    };
    let text = |s: &str| of_format(Format::text(lean_obj::LString::new(s)));
    let go_n = |m: &mut crate::core::rt::core_m::CoreM<'_>,
                keys: &mut std::slice::Iter<'_, Key>,
                n: &lean_obj::Nat|
     -> crate::core::rt::core_m::CoreResult<Vec<MessageData>> {
        let mut r = Vec::new();
        let n = n.to_small().unwrap_or(usize::MAX);
        for _ in 0..n {
            r.push(keys_as_pattern_go(m, keys, true)?);
        }
        Ok(r)
    };
    match key.view() {
        KeyView::Const { a0, a1 } => {
            // `mkConstWithLevelParams declName`.
            use lean_types::lean::declaration::ConstantValApi as _;
            let Some(cval) =
                m.with_env_ref(|env| crate::env::environment::find_const_val_info(env, a0, false))
            else {
                // `getConstInfo`'s unknown-constant error.
                return crate::core::rt::monad_env::throw_unknown_constant(m, a0.clone());
            };
            let ps = cval.level_params();
            let us =
                lean_types::List::from_vec(ps.iter().map(|p| Level::param(p.clone())).collect());
            let f = of_expr(&Expr::r#const(a0.clone(), us));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Fvar { a0, a1 } => {
            let f = of_expr(&Expr::fvar(a0.clone()));
            let args = go_n(m, keys, a1)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Proj { a1, a2, .. } => {
            let s = keys_as_pattern_go(m, keys, true)?;
            let i = slean_init::core_data::init::data::repr::nat_repr_fast(
                a1.add(&lean_obj::Nat::small(1)),
            );
            let f = crate::m!(s, ".", of_format(Format::text(i)));
            let args = go_n(m, keys, a2)?;
            Ok(keys_as_pattern_mk_app(f, args, paren_if_non_atomic))
        }
        KeyView::Arrow => {
            let args = go_n(m, keys, &lean_obj::Nat::small(1))?;
            Ok(keys_as_pattern_mk_app(
                text("∀ "),
                args,
                paren_if_non_atomic,
            ))
        }
        KeyView::Star => Ok(text("_")),
        KeyView::Other => Ok(text("<other>")),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => Ok(of_format(Format::text(
                slean_init::core_data::init::data::repr::nat_repr_fast(val.clone()),
            ))),
            lean_types::lean::expr::LiteralView::StrVal { val } => {
                Ok(crate::data::vocab::message_format::string_to_message_data_port(val.clone()))
            }
        },
        _ => unreachable!("Key: not a key"),
    }
}

/// `keysAsPattern.mkApp f args parenIfNonAtomic`: `f` alone, or `f` with the arguments each
/// after a line break, nested by 2, in parentheses or a group.
fn keys_as_pattern_mk_app(
    f: crate::core::rt::message::MessageData,
    args: Vec<crate::core::rt::message::MessageData>,
    paren_if_non_atomic: bool,
) -> crate::core::rt::message::MessageData {
    use crate::core::rt::message::of_format;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    if args.is_empty() {
        return f;
    }
    let mut r = of_format(Format::text(lean_obj::LString::new("")));
    for arg in args {
        r = MessageData::compose(MessageData::compose(r, of_format(Format::line())), arg);
    }
    let r = MessageData::compose(f, MessageData::nest(lean_obj::Nat::small(2), r));
    if paren_if_non_atomic {
        crate::data::vocab::message::message_paren(r)
    } else {
        MessageData::group(r)
    }
}

/// `keysAsPattern keys`: the keys read back as a pattern (`go` on the whole list, unparenthesized).
pub fn keys_as_pattern(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    keys: &[Key],
) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
    keys_as_pattern_go(m, &mut keys.iter(), false)
}

/// `Key.format k`: `*`, `◾`, the literal (a string quoted), the constant or free variable name,
/// `S.i` for a projection, `∀` for an arrow.
pub fn key_format(k: &Key) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::meta::discr_tree::types::KeyView;
    let text = |s: &str| Format::text(lean_obj::LString::new(s));
    let name = |n: &Name| {
        Format::text(
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true),
        )
    };
    match k.view() {
        KeyView::Star => text("*"),
        KeyView::Other => text("◾"),
        KeyView::Lit { a0 } => match a0.view() {
            lean_types::lean::expr::LiteralView::NatVal { val } => text(&val.to_string()),
            lean_types::lean::expr::LiteralView::StrVal { val } => Format::text(
                slean_init::core_data::init::data::repr::string_quote(val.clone()),
            ),
        },
        KeyView::Const { a0, .. } => name(a0),
        KeyView::Proj { a0, a1, .. } => {
            Format::append(Format::append(name(a0), text(".")), text(&a1.to_string()))
        }
        KeyView::Fvar { a0, .. } => name(a0.name()),
        KeyView::Arrow => text("∀"),
        _ => unreachable!("Key: not a key"),
    }
}

/// The ported declarations with the signatures of their compiled code (type parameters erased
/// to `Obj`), for the generated exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `instInhabitedTrie`: `⟨.node #[] #[]⟩` (a one-field class, so the object is the value).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instInhabitedTrie", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited_trie() -> lean_types::init::prelude::Inhabited<Trie<Obj>> {
        Value::from_obj(
            lean_types::compat::discr_trie_node::<Obj>(LArray::new(), LArray::new()).into_obj(),
        )
    }
    /// `Trie.format t` with the values' `ToFormat` dictionary (a one-field class: the
    /// function itself).
    fn trie_format(tofmt: &Obj, t: &Trie<Obj>) -> lean_types::init::data::format::basic::Format {
        use lean_types::compat::{CompatTrieView as TrieView, discr_trie_force, discr_trie_view};
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let group = |f: Format| Format::group(f, FlattenBehavior::AllOrNone);
        let paren = slean_init::core_data::init::data::format::basic::paren;
        match discr_trie_view(&discr_trie_force(t)) {
            TrieView::Chain { key, child } => group(paren(Format::append(
                Format::append(
                    Format::append(text("chain "), super::key_format(key)),
                    text(" => "),
                ),
                trie_format(tofmt, child),
            ))),
            TrieView::Node { vs, children } => {
                let vs_fmt = if vs.is_empty() {
                    Format::nil()
                } else {
                    let arr =
                        slean_init::core_data::init::data::format::instances::inst_to_format_array(
                            Value::from_obj(tofmt.clone()),
                        );
                    let f = lean_obj::closure::Closure::from_obj(arr.into_obj())
                        .apply1(vs.clone().into_obj());
                    Format::append(text(" "), Format::from_obj(f))
                };
                let parts: Vec<Format> = children
                    .iter()
                    .map(|p| {
                        Format::append(
                            Format::line(),
                            paren(Format::append(
                                Format::append(super::key_format(p.fst()), text(" => ")),
                                trie_format(tofmt, p.snd()),
                            )),
                        )
                    })
                    .collect();
                group(paren(Format::append(
                    Format::append(text("node"), vs_fmt),
                    slean_init::core_data::init::data::format::basic::join(
                        lean_types::List::from_vec(parts),
                    ),
                )))
            }
            _ => unreachable!("Trie: a constructor"),
        }
    }
    /// `DiscrTree.format d`: each root entry `(k => t)`, in the root map's order, on its own
    /// line, the whole grouped.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.format", erased = [0], red_arg(x1, x2))]
    pub fn format_e(
        tofmt: lean_types::init::data::format::basic::ToFormat<Obj>,
        d: DiscrTree<Obj>,
    ) -> lean_types::init::data::format::basic::Format {
        use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
        use lean_types::lean::meta::discr_tree::types::DiscrTreeApi as _;
        use slean_rt::containers::PersistentHashMapExt as _;
        let tofmt = tofmt.into_obj();
        let text = |s: &str| Format::text(lean_obj::LString::new(s));
        let (_, r) = d.root().foldl((true, Format::nil()), |(first, acc), k, c| {
            let sep = if first { Format::nil() } else { Format::line() };
            let entry = slean_init::core_data::init::data::format::basic::paren(Format::append(
                Format::append(super::key_format(k), text(" => ")),
                trie_format(&tofmt, c),
            ));
            (false, Format::append(Format::append(acc, sep), entry))
        });
        Format::group(r, FlattenBehavior::AllOrNone)
    }

    /// `keysAsPattern keys`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.keysAsPattern", boxed)]
    pub fn keys_as_pattern(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        keys: LArray<Key>,
    ) -> crate::core::rt::core_m::CoreResult<crate::core::rt::message::MessageData> {
        let keys: Vec<Key> = keys.iter().cloned().collect();
        super::keys_as_pattern(m, &keys)
    }

    /// `DiscrTree.instInhabited`: `⟨{}⟩` (the empty tree).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.instInhabited", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn inst_inhabited() -> lean_types::init::prelude::Inhabited<DiscrTree<Obj>> {
        use lean_types::init::prelude::InhabitedApi as _;
        lean_types::init::prelude::Inhabited::mk(super::empty())
    }

    /// `Key.format k`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.format")]
    pub fn key_format(k: Key) -> lean_types::init::data::format::basic::Format {
        super::key_format(&k)
    }

    /// `mkNoindexAnnotation e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.mkNoindexAnnotation")]
    pub fn mk_noindex_annotation(e: Expr) -> Expr {
        super::mk_noindex_annotation(e)
    }

    /// `DiscrTree.empty` (its type argument erased).
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.empty", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn empty() -> DiscrTree<Obj> {
        super::empty()
    }
    /// `DiscrTree.insertKeyValue d keys v` with `[BEq α]`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.insertKeyValue", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn insert_key_value(
        beq: lean_types::init::prelude::BEq<Obj>,
        d: DiscrTree<Obj>,
        keys: LArray<Key>,
        v: Obj,
    ) -> DiscrTree<Obj> {
        super::insert_key_value(beq.into_obj(), d, &keys, v)
    }
    /// `createNodes keys v i`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.createNodes", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed), red_arg_boxed)]
    pub fn create_nodes(keys: &LArray<Key>, v: Obj, i: &lean_obj::Nat) -> Trie<Obj> {
        super::create_nodes(keys, &v, i.to_u64().map_or(usize::MAX, |n| n as usize))
    }
    /// `insertAux keys v i t` with `[BEq α]`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertAux", erased = [0], red_arg(x1, x2, x3, x4, x5))]
    pub fn insert_aux(
        beq: lean_types::init::prelude::BEq<Obj>,
        keys: LArray<Key>,
        v: Obj,
        i: lean_obj::Nat,
        t: Trie<Obj>,
    ) -> Trie<Obj> {
        let beq = lean_obj::closure::Closure::from_obj(beq.into_obj());
        let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
        super::insert_aux(
            &eq,
            &keys,
            &v,
            i.to_u64().map_or(usize::MAX, |n| n as usize),
            t,
        )
    }
    /// `insertVal vs v` with `[BEq α]`.
    #[lean_obj::lean_export("_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertVal", erased = [0], red_arg(x1, x2, x3))]
    pub fn insert_val(
        beq: lean_types::init::prelude::BEq<Obj>,
        vs: LArray<Obj>,
        v: Obj,
    ) -> LArray<Obj> {
        let beq = lean_obj::closure::Closure::from_obj(beq.into_obj());
        let eq = |a: &Obj, b: &Obj| beq.apply2(a.clone(), b.clone()).unbox() == Some(1);
        super::insert_val(&eq, vs, v)
    }
    use super::*;

    /// `Key.lt a b`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.Key.lt", boxed)]
    pub fn lt(a: &Key, b: &Key) -> bool {
        key_lt(a, b)
    }

    /// `hasNoindexAnnotation e`.
    #[lean_obj::lean_export("Lean.Meta.DiscrTree.hasNoindexAnnotation", boxed)]
    pub fn has_noindex_annotation(e: &Expr) -> bool {
        super::has_noindex_annotation(e)
    }
}
