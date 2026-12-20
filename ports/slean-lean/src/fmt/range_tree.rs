//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Util/RangeTree.lean`
//! (Copyright Lean FRO, Apache 2.0): binary searches and nested syntax-range tree.

#![forbid(unsafe_code)]

use lean_types::init::prelude::PosRawApi as _;
use lean_types::lean::syntax::{Range, RangeApi as _};
use std::cmp::Ordering;

/// Binary search for the rightmost entry in `xs` with `key(v) <= query`.
pub fn bin_search_rightmost<'a, A, B>(
    xs: &'a [A],
    query: &B,
    key: impl Fn(&A) -> B,
    lt: impl Fn(&B, &B) -> bool,
) -> Option<(usize, &'a A)> {
    let mut l = 0usize;
    let mut r = xs.len();
    while l < r {
        let m = l + (r - l) / 2;
        if lt(query, &key(&xs[m])) {
            r = m;
        } else {
            l = m + 1;
        }
    }
    if r == 0 {
        return None;
    }
    let i = r - 1;
    let v = &xs[i];
    if lt(query, &key(v)) {
        None
    } else {
        Some((i, v))
    }
}

/// Binary search for the leftmost entry in `xs` with `query <= key(v)`.
pub fn bin_search_leftmost<'a, A, B>(
    xs: &'a [A],
    query: &B,
    key: impl Fn(&A) -> B,
    lt: impl Fn(&B, &B) -> bool,
) -> Option<(usize, &'a A)> {
    let mut l = 0usize;
    let mut r = xs.len();
    while l < r {
        let m = l + (r - l) / 2;
        if lt(&key(&xs[m]), query) {
            l = m + 1;
        } else {
            r = m;
        }
    }
    let v = xs.get(l)?;
    if lt(&key(v), query) {
        None
    } else {
        Some((l, v))
    }
}

pub fn range_start(r: &Range) -> usize {
    r.start().byte_idx().to_u64().unwrap_or(0) as usize
}

pub fn range_stop(r: &Range) -> usize {
    r.stop().byte_idx().to_u64().unwrap_or(0) as usize
}

pub fn range_includes(outer: &Range, inner: &Range) -> bool {
    range_start(outer) <= range_start(inner) && range_stop(inner) <= range_stop(outer)
}

pub fn compare_ranges(a: &Range, b: &Range) -> Ordering {
    range_start(a)
        .cmp(&range_start(b))
        .then_with(|| range_stop(b).cmp(&range_stop(a)))
}

#[derive(Clone, Debug)]
pub struct RustRangeTreeNode<T> {
    pub range: Range,
    pub value: T,
    pub children: Vec<RustRangeTreeNode<T>>,
}

#[derive(Clone, Debug)]
pub struct RustRangeTree<T> {
    pub roots: Vec<RustRangeTreeNode<T>>,
}

impl<T: Clone> RustRangeTree<T> {
    pub fn of_entries(mut entries: Vec<(Range, T)>) -> Self {
        entries.sort_by(|(a, _), (b, _)| compare_ranges(a, b));
        let mut roots = Vec::new();
        let mut i = 0;
        while i < entries.len() {
            let (next_i, node) = Self::build(&entries, i);
            roots.push(node);
            i = next_i;
        }
        Self { roots }
    }

    fn build(entries: &[(Range, T)], i: usize) -> (usize, RustRangeTreeNode<T>) {
        let (ref range, ref value) = entries[i];
        let mut children = Vec::new();
        let mut cur = i + 1;
        while cur < entries.len() && range_includes(range, &entries[cur].0) {
            let (next_i, child) = Self::build(entries, cur);
            children.push(child);
            cur = next_i;
        }
        (
            cur,
            RustRangeTreeNode {
                range: range.clone(),
                value: value.clone(),
                children,
            },
        )
    }

    pub fn find_smallest_containing(&self, range: &Range) -> Option<(&Range, &T)> {
        let child = Self::find_child(&self.roots, range)?;
        Self::go(child, range)
    }

    fn go<'a>(node: &'a RustRangeTreeNode<T>, range: &Range) -> Option<(&'a Range, &'a T)> {
        if !range_includes(&node.range, range) {
            return None;
        }
        if let Some(child) = Self::find_child(&node.children, range) {
            if let Some(found) = Self::go(child, range) {
                return Some(found);
            }
        }
        Some((&node.range, &node.value))
    }

    fn find_child<'a>(
        children: &'a [RustRangeTreeNode<T>],
        range: &Range,
    ) -> Option<&'a RustRangeTreeNode<T>> {
        let q = range_start(range);
        bin_search_rightmost(children, &q, |n| range_start(&n.range), |a, b| a < b).map(|(_, n)| n)
    }
}
