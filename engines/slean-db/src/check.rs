//! spec 003 FR14, FR18: a database's tables, checked against what their ids point into, before
//! any accessor reads them. The ids come from disk; every accessor of [`crate::Db`] indexes with
//! them, so a damaged or crafted file must be refused when it opens rather than make one panic,
//! loop or read past a table.

use crate::dtree::{self, KeyRec, Trie};
use crate::error::{Error, Result};
use slean_olean::decode::ConstantInfo;
use slean_term::{ExprId, NameId, TermCounts};

/// Whether `len` records from `off` lie inside a table of `n`.
pub(crate) fn within(off: u32, len: u32, n: usize) -> bool {
    (off as usize)
        .checked_add(len as usize)
        .is_some_and(|e| e <= n)
}

/// A discrimination-tree key's ids inside the term store: a constant's, a free variable's or a
/// projection's name, a big natural number literal's or a string literal's id; and its kind one
/// of the seven.
pub(crate) fn key_ok(k: &KeyRec, c: &TermCounts) -> bool {
    match k.kind {
        dtree::K_STAR | dtree::K_OTHER | dtree::K_ARROW => true,
        dtree::K_LIT => match k.lit {
            0 => true,
            1 => k.a < c.nats,
            _ => k.a < c.strs,
        },
        dtree::K_CONST | dtree::K_FVAR | dtree::K_PROJ => k.a < c.names,
        _ => false,
    }
}

/// Every key of a key table ([`key_ok`]).
pub(crate) fn keys(keys: &[KeyRec], c: &TermCounts, what: &str) -> Result<()> {
    match keys.iter().position(|k| !key_ok(k, c)) {
        Some(i) => Err(Error::Corrupt(format!("{what} key {i}"))),
        None => Ok(()),
    }
}

/// A trie's nodes: each node's key ([`key_ok`]), its children, values and modules inside their
/// arrays, each child a later node than its parent (the builder numbers children after their
/// parents, so that no walk of the trie loops), each value an entry below `entries` that
/// `value_ok` accepts; and each root a node.
pub(crate) fn trie(
    t: &Trie<'_>,
    entries: usize,
    value_ok: impl Fn(u32) -> bool,
    c: &TermCounts,
    what: &str,
) -> Result<()> {
    for (n, r) in t.nodes.iter().enumerate() {
        let ok = key_ok(&r.key, c)
            && within(r.children, r.nchildren, t.children.len())
            && within(r.values, r.nvalues, t.values.len())
            && within(r.mods, r.nmods, t.mods.len())
            && t.children[r.children as usize..][..r.nchildren as usize]
                .iter()
                .all(|&ch| ch as usize > n && (ch as usize) < t.nodes.len())
            && t.values[r.values as usize..][..r.nvalues as usize]
                .iter()
                .all(|&v| (v as usize) < entries && value_ok(v));
        if !ok {
            return Err(Error::Corrupt(format!("{what} trie node {n}")));
        }
    }
    if t.roots.iter().any(|&r| r as usize >= t.nodes.len()) {
        return Err(Error::Corrupt(format!("{what} trie roots")));
    }
    Ok(())
}

/// The names and terms a constant record's extra words decode to inside the term store: its
/// universe parameters, the names of its mutual block, constructors, inductive type and
/// recursor rules, and each rule's right-hand side. (Its own name, type and value are the
/// record's fields, checked with it.)
pub(crate) fn constant_refs(ci: &ConstantInfo<NameId, ExprId>, c: &TermCounts) -> bool {
    let name = |n: &NameId| n.0 < c.names;
    let names = |ns: &[NameId]| ns.iter().all(name);
    let expr = |e: &ExprId| e.0 < c.exprs;
    let cv_ok = names(&ci.cv().level_params);
    cv_ok
        && match ci {
            ConstantInfo::Defn { all, .. }
            | ConstantInfo::Thm { all, .. }
            | ConstantInfo::Opaque { all, .. } => names(all),
            ConstantInfo::Induct { all, ctors, .. } => names(all) && names(ctors),
            ConstantInfo::Ctor { induct, .. } => name(induct),
            ConstantInfo::Rec { all, rules, .. } => {
                names(all) && rules.iter().all(|r| name(&r.ctor) && expr(&r.rhs))
            }
            ConstantInfo::Axiom { .. } | ConstantInfo::Quot { .. } => true,
        }
}
