//! spec 043 FR38: whether an object has one of the fresh names in it that the command being elaborated has made: those with the number that its own begin with,
//! or a higher one ([`slean_base::numbers`]); and whether it's one of a map's in which such a name is a key.

use crate::graph::{Node, node};
use crate::threads::Persistent;
use crate::{LString, Nat, Obj, Value as _};
use slean_base::hash::table::FxHashSet;
use slean_base::numbers;
use slean_rt::lean::LeanMPZ;

/// How many objects are looked at: one that has more in it counts as one that has such a name.
const LOOKED_AT: usize = 10_000;

/// The two parts of a name's constructor `tag`.
fn name_of(o: &Obj, tag: u8) -> Option<[&Obj; 2]> {
    let c = (o.ctor()).filter(|c| c.tag() == tag && c.scalar_size() == 8)?;
    match c.fields() {
        [a, b] => Some([a, b]),
        _ => None,
    }
}

/// Whether the name `o` ends in this word.
fn ends_in(o: &Obj, word: &str) -> bool {
    let last = name_of(o, 1).map(|[_, last]| last);
    last.is_some_and(|last| last.is_string() && LString::cast_ref(last).as_str() == word)
}

fn is_from(n: &Obj, first: u64) -> bool {
    is_number(n) && Nat::cast_ref(n).to_u64().is_none_or(|n| n >= first)
}

/// Whether the object `o` is itself a name that Lean's generator made, with the number `first` or a higher one: `_uniq.557`, or the one that a program put
/// behind a prefix (`foo._uniq.557`). `_uniq.557.1`, a task's, has it below itself. Or whether it's the generator ([`is_fresh`]), which has the next one.
pub fn is_numbered(o: &Obj, first: u64) -> bool {
    let is = |[prefix, n]: [&Obj; 2]| is_from(n, first) && ends_in(prefix, "_uniq");
    name_of(o, 2).is_some_and(is) || is_fresh(o, first)
}

/// Whether `o` is the generator of these names (`NameGenerator`), whose next number is `first` or a higher one.
fn is_fresh(o: &Obj, first: u64) -> bool {
    match o.ctor().map(|c| (c.tag(), c.scalar_size(), c.fields())) {
        Some((0, 0, [prefix, n])) => is_from(n, first) && ends_in(prefix, "_uniq"),
        _ => false,
    }
}

/// Whether `o` is the generator that the file's own auxiliary declarations are counted with (`DeclNameGenerator`), or one that a task got of it: its names begin with
/// the module's private prefix (`_private.M.0`), not with a declaration's name, below which each counts from 1.
pub fn is_auxiliary(o: &Obj) -> bool {
    let Some((0, 0, [prefix, n, _])) = o.ctor().map(|c| (c.tag(), c.scalar_size(), c.fields()))
    else {
        return false;
    };
    is_number(n) && is_private(prefix)
}

/// Of a name: whether fresh names begin with it, `_uniq`, and whether the file's own auxiliary declarations' do.
pub fn begins_names(prefix: &Obj) -> [bool; 2] {
    [ends_in(prefix, "_uniq"), is_private(prefix)]
}

/// Whether `prefix` is `_private.M.0`.
fn is_private(prefix: &Obj) -> bool {
    let mut rest = match name_of(prefix, 2) {
        Some([module, zero]) if zero.unbox() == Some(0) => module,
        _ => return false,
    };
    while let Some([of, _]) = name_of(rest, 1).or_else(|| name_of(rest, 2)) {
        if of.is_scalar() {
            break;
        }
        rest = of;
    }
    ends_in(rest, "_private")
}

/// Whether `o` has such a name in it. What's never freed was there before: an import's, an initializer's, a compiled constant. (One that can't be looked into
/// counts as one that has: a thunk that nobody has asked, a task, a value of a program's own.)
pub fn has_number(o: &Obj, first: u64) -> bool {
    is_in(vec![o], first)
}

/// The same of any of `todo`, each of which is looked at.
fn is_in(mut todo: Vec<&Obj>, first: u64) -> bool {
    let most = todo.len() + LOOKED_AT;
    let mut left = most;
    let mut seen = FxHashSet::default();
    let is = 'is: {
        while let Some(o) = todo.pop() {
            let is_old = || Persistent::of(o).is_some();
            if o.is_scalar() || is_old() || o.rc() != 1 && !seen.insert(o.addr()) {
                continue;
            }
            if left == 0 || is_numbered(o, first) {
                break 'is true;
            }
            if is_auxiliary(o) {
                numbers::auxiliary_shows();
            }
            left -= 1;
            match node(o) {
                Node::Ctor { .. } => todo.extend(o.ctor().expect("a constructor").own_fields()),
                Node::Array(fields) => todo.extend(fields),
                Node::Closure { fixed, .. } => todo.extend(fixed),
                Node::Ref(inside) | Node::Thunk(Some(inside)) => todo.push(inside),
                Node::Scalar(_) | Node::ScalarArray { .. } | Node::String(_) => {}
                Node::Opaque(tag) if tag == LeanMPZ => {}
                Node::Thunk(None) | Node::Opaque(_) => break 'is true,
            }
        }
        false
    };
    numbers::looked(most - left);
    is
}

/// The function at `f` begins, in the form that a closure has, and what it says goes by the hashes of `given`, or their numbers: that shows, unless whoever has
/// called it asks by himself ([`numbers::asks_itself`]).
pub fn show_to_whom<'a>(f: usize, given: impl IntoIterator<Item = &'a Obj>) {
    if numbers::from().is_some() && !numbers::is_asked(|called| called == f) {
        show(given);
    }
}

/// Somebody sees something that goes by the hashes of `keys`, or their numbers: where one has such a name in it, its number shows.
pub fn show<'a>(keys: impl IntoIterator<Item = &'a Obj>) {
    if let Some(first) = numbers::from()
        && keys.into_iter().any(|key| has_number(key, first))
    {
        numbers::shows();
    }
}

/// Somebody gets at a part of the map `o` that says where a key is ([`is_a_key`]): where such a name is one, its number shows.
pub fn looks_into(o: &Obj) {
    if let Some(first) = numbers::from()
        && is_a_key(o, first)
    {
        numbers::shows();
    }
}

/// How many entries each node of a persistent map has (`PersistentHashMap.branching`): what an action gives, an array, is made like one of these but for that.
const ENTRIES: usize = 32;

/// Of which of Lean's maps an object is, whose keys' places in it go by their hashes, or by how they compare.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Of {
    /// `Std.DHashMap.Raw`: how many keys it has, and its array of lists.
    Table,
    /// `Std.DTreeMap.Internal.Impl`.
    Tree,
    /// `Lean.PersistentHashMap.Node`.
    Node,
    /// `Lean.RBNode`.
    Red,
    /// `Lean.Meta.DiscrTree.Trie`: a node's children lie by their keys.
    Trie,
}

/// Whether the object `o` is one of a map's, by its form, and a key has such a name in it that's in the map from there on: whoever reads what `o` holds can see
/// where that key is, or that it's in front of another one, also where he never comes to it. (Another type's object that's made like a map's counts as one: if it has
/// such a name where a map has its keys, the answer is yes.) Or whether it's the generator of these names, whose number is there to be read.
pub fn is_a_key(o: &Obj, first: u64) -> bool {
    let Some(c) = o.ctor() else { return false };
    if is_fresh(o, first) {
        return true;
    }
    let of: &[Of] = match (c.tag(), c.fields().len(), c.scalar_size() > 0) {
        (0, 2, false) => &[Of::Table, Of::Trie],
        (0, 5, false) => &[Of::Tree],
        (0, 1, false) => &[Of::Node],
        (1, 2, false) => &[Of::Node, Of::Trie],
        (1, 4, true) => &[Of::Red],
        _ => return false,
    };
    of.iter().any(|of| has_key(o, *of, first) == Some(true))
}

/// The same of an object of `of`. `None` where it isn't one.
fn has_key(o: &Obj, of: Of, first: u64) -> Option<bool> {
    let mut todo = vec![o];
    // (these are asked once all that's around them is made as a map)
    let mut keys = Vec::new();
    while let Some(o) = todo.pop() {
        // (an import's has none, nor has anything in it)
        if !o.is_scalar() && Persistent::of(o).is_some() {
            continue;
        }
        let c = o.ctor();
        match (of, c.as_ref().map(|c| (c.tag(), c.fields()))) {
            (Of::Table, Some((0, [n, lists]))) if is_number(n) => {
                if n.unbox() == Some(0) {
                    continue;
                }
                let lists = array(lists)?;
                // (an empty one costs next to nothing)
                numbers::looked(lists.len() / 16);
                for list in lists {
                    let mut rest = list;
                    while let Some(c) = rest.ctor() {
                        let (1, [key, _, tail]) = (c.tag(), c.fields()) else {
                            return None;
                        };
                        keys.push(key);
                        rest = tail;
                    }
                    is_leaf(rest, 0)?;
                }
            }
            (Of::Tree, None) => is_leaf(o, 1)?,
            (Of::Tree, Some((0, [n, key, _, left, right]))) if is_number(n) => {
                keys.push(key);
                todo.extend([left, right]);
            }
            (Of::Red, None) => is_leaf(o, 0)?,
            (Of::Red, Some((1, [left, key, _, right]))) => {
                keys.push(key);
                todo.extend([left, right]);
            }
            (Of::Node, Some((0, [entries]))) => {
                let entries = array(entries).filter(|all| all.len() == ENTRIES)?;
                for e in entries {
                    match e.ctor().map(|c| (c.tag(), c.fields())) {
                        None => is_leaf(e, 2)?,
                        Some((0, [key, _])) => keys.push(key),
                        Some((1, [node])) => todo.push(node),
                        _ => return None,
                    }
                }
            }
            (Of::Node, Some((1, [its, values]))) => {
                let its = array(its)?;
                (its.len() == array(values)?.len()).then_some(())?;
                keys.extend(its);
            }
            // (where there's one child, no order shows)
            (Of::Trie, Some((0 | 1, [values, children]))) if values.is_array() => {
                let children = array(children)?;
                for child in children {
                    let [key, trie] = child.ctor()?.fields() else {
                        return None;
                    };
                    keys.extend((children.len() > 1).then_some(key));
                    todo.push(trie);
                }
            }
            (Of::Trie, Some((0, [_, child]))) => todo.push(child),
            _ => return None,
        }
    }
    Some(is_in(keys, first))
}

/// Whether `o` is the constructor number `n` of its type, which has no fields: `None` where it isn't.
fn is_leaf(o: &Obj, n: usize) -> Option<()> {
    (o.unbox() == Some(n)).then_some(())
}

fn is_number(o: &Obj) -> bool {
    o.is_scalar() || o.tag() == Some(LeanMPZ)
}

fn array(o: &Obj) -> Option<&[Obj]> {
    match node(o) {
        Node::Array(all) => Some(all),
        _ => None,
    }
}
