//! The prefix tree of a module's names (Lean's src/Lean/ConstTrie.lean, Copyright (c) 2026 Lean FRO, LLC; Apache 2.0), which `writeModule` stores beside them: for all who make
//! one. A pack has none, so its reader makes them, and so does its adapter for the `.olean` files that it writes; slean-rt makes those of names that are objects.

use crate::names;

/// What the names, the values and the nodes of a tree are to whoever makes it.
pub trait Trees {
    /// What tells one name from another: its row in a pack, or its object.
    type Name;
    type Val;
    type Tree;
    type Error;

    /// The prefix of `name`. The anonymous name has none.
    fn above(&self, name: &Self::Name) -> Result<Option<Self::Name>, Self::Error>;

    /// The hash that Lean gives `name`, whose prefix has the hash `above`.
    fn hash(&self, name: &Self::Name, above: u64) -> Result<u64, Self::Error>;

    /// Where `name` is in the list of this tree's names, as [`tree_of`] said it. 0 where it isn't in there yet, and for the anonymous name.
    fn place(&mut self, name: &Self::Name) -> &mut u32;

    /// `ConstTrie.mk`: the node of `name`, with the trees `below` it in the order of their names' hashes.
    fn make(
        &mut self,
        name: &Self::Name,
        val: Option<Self::Val>,
        below: &[Self::Tree],
    ) -> Result<Self::Tree, Self::Error>;

    /// An error if two of these, which have one prefix and one hash, are one name. (Not where `Name` can't take a name for two.)
    fn are_apart(&self, _names: &[&Self::Name]) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// A name that a tree has: one of the module's, or a prefix of one.
struct Node<T: Trees> {
    name: T::Name,
    hash: u64,
    /// The place of its prefix, which is before its own.
    above: u32,
    /// The first of its children, and of a child the next one: 0 (the anonymous name, which is nobody's child) where there's none.
    first: u32,
    next: u32,
    val: Option<T::Val>,
    /// Its tree, from when it's made until it's in its prefix's.
    tree: Option<T::Tree>,
}

/// `ConstTrie.ofArrays`: the tree of the names of `named`, each with the value beside it, of a name that's there twice the last one.
///
/// Lean goes by three tables of names: each one's value, those whose edge from their prefix is known, and each one's children in the order in which these came. Here
/// a name has a place in one list, after its prefix, which says all three. So from the list's end on each node is made after all below it, without a recursion: names can
/// be deep, and this runs on small stacks too. The children are sorted from Lean's order by Lean's sort, which looks at their hashes alone. (That it's Lean's tree,
/// node by node: proofs/TreesByRows.lean.)
pub fn tree_of<T: Trees>(
    t: &mut T,
    anonymous: T::Name,
    named: impl IntoIterator<Item = (T::Name, T::Val)>,
) -> Result<T::Tree, T::Error> {
    let node = |name, hash, above| Node::<T> {
        name,
        hash,
        above,
        first: 0,
        next: 0,
        val: None,
        tree: None,
    };
    let mut nodes = vec![node(anonymous, names::ANONYMOUS_HASH, 0)];
    let mut new = Vec::new();
    for (mut name, val) in named {
        // `Builder.addName`: up to the first one that's in the list, then those that aren't, from there on
        let mut at = loop {
            let at = *t.place(&name);
            if at != 0 {
                break at;
            }
            let Some(above) = t.above(&name)? else {
                break 0;
            };
            new.push(std::mem::replace(&mut name, above));
        };
        while let Some(name) = new.pop() {
            let (above, hash) = (at, t.hash(&name, nodes[at as usize].hash)?);
            at = u32::try_from(nodes.len()).expect("fewer names than a pack has rows");
            *t.place(&name) = at;
            nodes.push(node(name, hash, above));
        }
        nodes[at as usize].val = Some(val);
    }
    // `Builder.toTrie`
    let (mut children, mut below) = (Vec::new(), Vec::new());
    for i in (0..nodes.len()).rev() {
        let mut child = nodes[i].first as usize;
        while child != 0 {
            children.push((nodes[child].hash, child));
            child = nodes[child].next as usize;
        }
        crate::sort::qsort(&mut children, |a, b| a.0 < b.0);
        for same in children.chunk_by(|a, b| a.0 == b.0) {
            if same.len() > 1 {
                let names: Vec<_> = same.iter().map(|(_, c)| &nodes[*c].name).collect();
                t.are_apart(&names)?;
            }
        }
        below.extend(children.drain(..).filter_map(|(_, c)| nodes[c].tree.take()));
        let val = nodes[i].val.take();
        let tree = t.make(&nodes[i].name, val, &below)?;
        below.clear();
        if i == 0 {
            return Ok(tree);
        }
        nodes[i].tree = Some(tree);
        // (before those of its prefix's children that came after it)
        let above = nodes[i].above as usize;
        nodes[i].next = std::mem::replace(&mut nodes[above].first, i as u32);
    }
    unreachable!("the anonymous name's place is 0")
}
