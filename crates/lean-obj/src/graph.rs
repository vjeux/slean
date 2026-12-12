//! Structural digests and comparisons of Lean object graphs, for slean-record's content versions
//! (INCREMENTAL.md 6) and the cross-check: what an object is made of, not where it lives. A
//! constructor is its tag, object fields and scalar bytes; arrays, scalar arrays and strings
//! their contents; a scalar its value. Shared subobjects are walked once per call (memoized by
//! address), so a DAG costs its size, not its paths. Closures, thunks and references have an
//! identity only, unless [`Walk::contents`] digests them by function pointer and captured
//! arguments, and by the value they hold; tasks, promises, big numbers and external objects
//! always do.
//!
//! The walk reads objects of every kind, so its reader ([`node`]) is tier 1 (SAFETY.md); the
//! walks themselves are safe code over its [`Node`]s.

use crate::obj::Obj;
use slean_rt::lean::{
    LeanArray, LeanClosure, LeanMaxCtorTag, LeanRef, LeanScalarArray, LeanString, LeanThunk,
    lean_array_object, lean_closure_object, lean_ctor_obj_cptr, lean_ctor_scalar_cptr, lean_object,
    lean_ref_object, lean_sarray_object, lean_string_object, lean_thunk_get, lean_thunk_object,
};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::Ordering;

/// What an object is made of, borrowed from it ([`node`]): the safe reader of every object kind
/// that structural comparisons walk (slean-leanobj's check mode digests results with it).
pub enum Node<'a> {
    /// A boxed scalar: its raw word (`n << 1 | 1`).
    Scalar(usize),
    Ctor {
        tag: u8,
        fields: &'a [Obj],
        scalars: &'a [u8],
    },
    Array(&'a [Obj]),
    ScalarArray {
        elem: u8,
        data: &'a [u8],
    },
    /// A string's bytes, with the terminating NUL (`m_size`).
    String(&'a [u8]),
    Closure {
        fun: usize,
        arity: u16,
        fixed: &'a [Obj],
    },
    /// A thunk's value once computed.
    Thunk(Option<&'a Obj>),
    Ref(&'a Obj),
    /// Tasks, promises, big numbers, external objects: an identity only.
    Opaque(u8),
}

/// Reads `o`'s layout by its tag (lean.h, v4.36.0, whose names the tag constants keep). A thunk
/// not computed yet reads as `Thunk(None)` (nothing is forced).
pub fn node(o: &Obj) -> Node<'_> {
    node_in(o, false)
}

/// [`node`]; with `force`, a thunk not computed yet is computed first ([`Walk::force_thunks`]).
#[allow(non_upper_case_globals)]
fn node_in(o: &Obj, force: bool) -> Node<'_> {
    let Some(tag) = o.tag() else {
        return Node::Scalar(o.addr());
    };
    let p: *mut lean_object = o.as_raw();
    match tag {
        0..=LeanMaxCtorTag => {
            let c = o.ctor().expect("a constructor tag");
            // SAFETY: a constructor's `num_objs` fields follow its header, each a valid object
            // the constructor owns (alive for `o`'s borrow; `Obj` is `repr(transparent)` over the
            // pointer), and its scalar area of `scalar_size` bytes follows them (`Obj::ctor`
            // computes both from the header; the allocator zeroes the padding word).
            let (fields, scalars) = unsafe {
                (
                    std::slice::from_raw_parts(lean_ctor_obj_cptr(p) as *const Obj, c.num_objs()),
                    std::slice::from_raw_parts(lean_ctor_scalar_cptr(p), c.scalar_size()),
                )
            };
            Node::Ctor {
                tag,
                fields,
                scalars,
            }
        }
        LeanArray => {
            // SAFETY: an array object holds `m_size` valid element objects in `m_data`, owned
            // by the array.
            let fields = unsafe {
                let a = p as *const lean_array_object;
                std::slice::from_raw_parts((*a).m_data.as_ptr() as *const Obj, (*a).m_size)
            };
            Node::Array(fields)
        }
        LeanScalarArray => {
            // SAFETY: a scalar array holds `m_size` elements of `m_other` bytes each in
            // `m_data`.
            unsafe {
                let a = p as *const lean_sarray_object;
                let elem = (*p).m_other;
                Node::ScalarArray {
                    elem,
                    data: std::slice::from_raw_parts(
                        (*a).m_data.as_ptr(),
                        (*a).m_size * elem as usize,
                    ),
                }
            }
        }
        LeanString => {
            // SAFETY: a string object holds `m_size` bytes (its UTF-8 text and a NUL) in
            // `m_data`.
            let bytes = unsafe {
                let s = p as *const lean_string_object;
                std::slice::from_raw_parts((*s).m_data.as_ptr(), (*s).m_size)
            };
            Node::String(bytes)
        }
        LeanClosure => {
            // SAFETY: a closure holds its function pointer, arity and `m_num_fixed` captured
            // objects, which it owns.
            unsafe {
                let c = p as *const lean_closure_object;
                Node::Closure {
                    fun: (*c).m_fun as usize,
                    arity: (*c).m_arity,
                    fixed: std::slice::from_raw_parts(
                        (*c).m_objs.as_ptr() as *const Obj,
                        (*c).m_num_fixed as usize,
                    ),
                }
            }
        }
        LeanThunk => {
            // SAFETY: a thunk's `m_value` is null until computed, then a valid object it owns
            // and never changes again; `lean_thunk_get` (the runtime's forcing: the closure runs
            // once, concurrent forcers wait for it) borrows the live thunk and computes it.
            let value = unsafe {
                let t = p as *const lean_thunk_object;
                if force {
                    lean_thunk_get(p);
                }
                let v = (*t).m_value.load(Ordering::Acquire);
                (!v.is_null()).then(|| &*(std::ptr::addr_of!((*t).m_value) as *const Obj))
            };
            Node::Thunk(value)
        }
        LeanRef => {
            // SAFETY: a reference holds a valid object in `m_value`, which it owns; the walk
            // reads it within one call, as Lean code holding the reference would.
            let value = unsafe {
                let r = p as *const lean_ref_object;
                &*(std::ptr::addr_of!((*r).m_value) as *const Obj)
            };
            Node::Ref(value)
        }
        t => Node::Opaque(t),
    }
}

/// BLAKE3 of `bytes`, truncated to 128 bits.
fn digest(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(blake3::hash(bytes).as_bytes()[..16].try_into().unwrap())
}

/// A scalar's digest, from its raw word.
fn scalar_digest(raw: usize) -> u128 {
    let mut v = Vec::with_capacity(48);
    for x in [1u128, raw as u128, 0] {
        v.extend_from_slice(&x.to_le_bytes());
    }
    digest(&v)
}

/// One walk: its memo (digests by address) and its remaining budget of distinct objects, shared
/// by every digest it computes.
pub struct Walk {
    memo: HashMap<usize, u128>,
    budget: usize,
    contents: bool,
    closures: bool,
    force_thunks: bool,
    /// The nodes of a diff's `before` met along the diffed paths (each node walked and its
    /// fields), by address: their path of field indices from `before`'s root.
    before_paths: HashMap<usize, Vec<u32>>,
    /// Digests of new subtrees in which those nodes are references (see [`Walk::diff`]).
    ref_memo: HashMap<usize, u128>,
}

impl Walk {
    /// A walk of at most `budget` distinct objects.
    pub fn new(budget: usize) -> Walk {
        Walk {
            memo: HashMap::new(),
            budget,
            contents: false,
            closures: false,
            force_thunks: false,
            before_paths: HashMap::new(),
            ref_memo: HashMap::new(),
        }
    }

    /// Digests closures by function pointer, arity and captured arguments, and thunks and
    /// references by the value they hold, instead of giving up on them (the cross-check's
    /// comparisons of results that carry closures).
    pub fn contents(mut self) -> Walk {
        self.contents = true;
        self
    }

    /// Digests closures by function and captured arguments, the function as its offset from a
    /// fixed point of this binary (so the digest is the same in every run of the binary), while
    /// thunks and references keep their identity: an extension state that holds closures (an
    /// attribute's table of handlers) can then be compared with the state before a command.
    pub fn closures(mut self) -> Walk {
        self.closures = true;
        self
    }

    /// Computes the thunks not computed yet (the runtime's own forcing: the value any reader gets)
    /// and digests every thunk by its value, a diff comparing thunks by their values: an extension
    /// state built lazily (a `Thunk (NameMap α)` changed by `Thunk.map`) versions by content.
    /// For recording only: forcing runs the thunk's code earlier than a reader would.
    pub fn force_thunks(mut self) -> Walk {
        self.force_thunks = true;
        self
    }

    /// `o`'s structural digest; `None` past the budget, or for an object with an identity only.
    pub fn fingerprint(&mut self, o: &Obj) -> Option<u128> {
        self.fingerprint_in(o, false)
    }

    /// [`Walk::fingerprint`], or with `by_ref` a digest in which every node of the current diff's
    /// `before` met so far ([`Walk::before_paths`]) is the reference to its path.
    fn fingerprint_in(&mut self, o: &Obj, by_ref: bool) -> Option<u128> {
        let n = node_in(o, self.force_thunks);
        if let Node::Scalar(raw) = n {
            return Some(scalar_digest(raw));
        }
        if by_ref {
            if let Some(p) = self.before_paths.get(&o.addr()) {
                let mut b = vec![5u8];
                for i in p {
                    b.extend_from_slice(&i.to_le_bytes());
                }
                return Some(digest(&b));
            }
            if let Some(&f) = self.ref_memo.get(&o.addr()) {
                return Some(f);
            }
        } else if let Some(&f) = self.memo.get(&o.addr()) {
            return Some(f);
        }
        if self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        let mut b: Vec<u8> = Vec::new();
        match n {
            Node::Scalar(_) => unreachable!(),
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                b.push(tag);
                b.push(fields.len() as u8);
                for f in fields {
                    b.extend_from_slice(&self.fingerprint_in(f, by_ref)?.to_le_bytes());
                }
                b.extend_from_slice(scalars);
            }
            Node::Array(fields) => {
                b.push(LeanArray);
                b.extend_from_slice(&fields.len().to_le_bytes());
                for f in fields {
                    b.extend_from_slice(&self.fingerprint_in(f, by_ref)?.to_le_bytes());
                }
            }
            Node::ScalarArray { elem, data } => {
                b.push(LeanScalarArray);
                b.push(elem);
                b.extend_from_slice(data);
            }
            Node::String(bytes) => {
                b.push(LeanString);
                b.extend_from_slice(bytes);
            }
            Node::Closure { fun, arity, fixed } if self.closures => {
                b.push(LeanClosure);
                b.extend_from_slice(&fun.wrapping_sub(code_anchor()).to_le_bytes());
                b.extend_from_slice(&arity.to_le_bytes());
                for f in fixed {
                    b.extend_from_slice(&self.fingerprint_in(f, by_ref)?.to_le_bytes());
                }
            }
            Node::Closure { fun, arity, fixed } if self.contents => {
                b.push(LeanClosure);
                b.extend_from_slice(&fun.to_le_bytes());
                b.extend_from_slice(&arity.to_le_bytes());
                for f in fixed {
                    b.extend_from_slice(&self.fingerprint_in(f, by_ref)?.to_le_bytes());
                }
            }
            Node::Thunk(Some(v)) if self.contents || self.force_thunks => {
                b.push(LeanThunk);
                b.extend_from_slice(&self.fingerprint_in(v, by_ref)?.to_le_bytes());
            }
            Node::Ref(v) if self.contents => {
                b.push(LeanRef);
                b.extend_from_slice(&self.fingerprint_in(v, by_ref)?.to_le_bytes());
            }
            Node::Closure { .. } | Node::Thunk(_) | Node::Ref(_) | Node::Opaque(_) => {
                return None;
            }
        }
        let f = digest(&b);
        if by_ref {
            self.ref_memo.insert(o.addr(), f);
        } else {
            self.memo.insert(o.addr(), f);
        }
        Some(f)
    }

    /// A digest of how `after` differs from `before` (an extension's state after and before a
    /// command's writes), walking both in parallel: where they are the same object the walk
    /// stops; where they differ with the same shape it records the new node's tag and scalars
    /// and recurses into corresponding fields; elsewhere it digests the new subtree whole. A node
    /// of `before` met around the differing paths (three constructor levels down) is digested as
    /// the reference to its path wherever it appears in `after`, so a rebalanced tree or a pushed
    /// list costs about the nodes the change built. Equal before-states with equal diffs give
    /// equal after-states. `Some(None)`: no difference at all; `None`: past the budget, or an
    /// object with an identity only.
    pub fn diff(&mut self, after: &Obj, before: &Obj) -> Option<Option<u128>> {
        self.before_paths.clear();
        self.ref_memo.clear();
        self.index_diff(after, before)?;
        self.diff_at(after, before, &mut Vec::new())
    }

    /// The diff's first pass: the nodes of `before` around the paths where the two differ,
    /// level by level (a rebalancing moves a subtree from deeper on one path to another path, so
    /// the second pass, depth first, must find it already recorded). `None` past the budget.
    fn index_diff(&mut self, after: &Obj, before: &Obj) -> Option<()> {
        let mut level = vec![(after.clone(), before.clone(), Vec::new())];
        while !level.is_empty() {
            // The whole level's `before` nodes first: a node moved to one path is found there even
            // when its old place is on a path later in the level.
            for (a, b, path) in level.iter_mut() {
                if !a.ptr_eq(b) {
                    self.index_before(b, path, 3);
                }
            }
            let mut next = Vec::new();
            for (a, b, path) in level {
                if a.ptr_eq(&b) || a.is_scalar() || b.is_scalar() {
                    continue;
                }
                if self.before_paths.contains_key(&a.addr()) {
                    continue;
                }
                if self.budget == 0 {
                    return None;
                }
                self.budget -= 1;
                let force = self.force_thunks;
                let pairs: Vec<(Obj, Obj)> = match (node_in(&a, force), node_in(&b, force)) {
                    (Node::Thunk(Some(va)), Node::Thunk(Some(vb))) if force => {
                        vec![(va.clone(), vb.clone())]
                    }
                    (
                        Node::Ctor {
                            tag: ta,
                            fields: fa,
                            ..
                        },
                        Node::Ctor {
                            tag: tb,
                            fields: fb,
                            ..
                        },
                    ) if ta == tb && fa.len() == fb.len() => {
                        fa.iter().cloned().zip(fb.iter().cloned()).collect()
                    }
                    (Node::Array(fa), Node::Array(fb)) if fa.len() == fb.len() => {
                        fa.iter().cloned().zip(fb.iter().cloned()).collect()
                    }
                    _ => continue,
                };
                for (i, (fa, fb)) in pairs.into_iter().enumerate() {
                    let mut p = path.clone();
                    p.push(i as u32);
                    next.push((fa, fb, p));
                }
            }
            level = next;
        }
        Some(())
    }

    /// Records `o` (at `path` from the diff's `before`) and the nodes below it as nodes the new
    /// subtrees may reference: through constructors `depth` levels down (a tree's double rotation
    /// moves great-grandchildren), an array's elements only (arrays do not rebalance).
    fn index_before(&mut self, o: &Obj, path: &mut Vec<u32>, depth: u8) {
        if o.is_scalar() {
            return;
        }
        self.before_paths
            .entry(o.addr())
            .or_insert_with(|| path.clone());
        if depth == 0 {
            return;
        }
        let (fields, depth): (&[Obj], u8) = match node_in(o, self.force_thunks) {
            Node::Ctor { fields, .. } => (fields, depth - 1),
            Node::Thunk(Some(v)) if self.force_thunks => (std::slice::from_ref(v), depth - 1),
            Node::Array(fields) => (fields, 0),
            _ => return,
        };
        for (i, c) in fields.iter().enumerate() {
            path.push(i as u32);
            self.index_before(c, path, depth);
            path.pop();
        }
    }

    fn diff_at(&mut self, after: &Obj, before: &Obj, path: &mut Vec<u32>) -> Option<Option<u128>> {
        if after.ptr_eq(before) {
            return Some(None);
        }
        // A node of `before` met elsewhere along the diff (a pushed list's old spine, a subtree a
        // rebalancing moved) is that node: the reference to its path.
        if let Some(p) = self.before_paths.get(&after.addr()) {
            let mut b = vec![5u8];
            for i in p {
                b.extend_from_slice(&i.to_le_bytes());
            }
            return Some(Some(digest(&b)));
        }
        self.index_before(before, path, 3);
        let whole = |w: &mut Walk| {
            // A leaf rebuilt with the same content (a string, a closure) is no change.
            let leaf = |o: &Obj| {
                matches!(
                    node(o),
                    Node::String(_) | Node::ScalarArray { .. } | Node::Closure { .. }
                )
            };
            if leaf(after) && leaf(before) {
                let fa = w.fingerprint(after);
                if fa.is_some() && fa == w.fingerprint(before) {
                    return Some(None);
                }
            }
            // The new subtree, its nodes from `before` (met along the diff's paths) as references
            // to their paths: a rebalancing costs the nodes it builds, not the subtrees it moves.
            let f = w.fingerprint_in(after, true)?;
            let mut v = Vec::with_capacity(48);
            for x in [2u128, f, 0] {
                v.extend_from_slice(&x.to_le_bytes());
            }
            Some(Some(digest(&v)))
        };
        if after.is_scalar() || before.is_scalar() {
            return whole(self);
        }
        if self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        let force = self.force_thunks;
        let (fields_a, fields_b, tag, scalars) =
            match (node_in(after, force), node_in(before, force)) {
                (Node::Thunk(Some(va)), Node::Thunk(Some(vb))) if force => (
                    std::slice::from_ref(va),
                    std::slice::from_ref(vb),
                    LeanThunk,
                    None,
                ),
                (
                    Node::Ctor {
                        tag: ta,
                        fields: fa,
                        scalars: sa,
                    },
                    Node::Ctor {
                        tag: tb,
                        fields: fb,
                        scalars: sb,
                    },
                ) if ta == tb && fa.len() == fb.len() && sa.len() == sb.len() => {
                    (fa, fb, ta, Some((sa, sb)))
                }
                (Node::Array(fa), Node::Array(fb)) if fa.len() == fb.len() => {
                    (fa, fb, LeanArray, None)
                }
                _ => return whole(self),
            };
        let mut buf: Vec<u8> = vec![3, tag];
        let mut changed = false;
        for (i, (fa, fb)) in fields_a.iter().zip(fields_b).enumerate() {
            path.push(i as u32);
            let d = self.diff_at(fa, fb, path);
            path.pop();
            match d? {
                None => buf.push(0),
                Some(f) => {
                    changed = true;
                    buf.push(1);
                    buf.extend_from_slice(&f.to_le_bytes());
                }
            }
        }
        if let Some((sa, sb)) = scalars {
            changed |= sa != sb;
            buf.extend_from_slice(sa);
        }
        Some(changed.then(|| digest(&buf)))
    }
}

/// Whether `a` and `b` are structurally equal (as [`Walk::fingerprint`] sees them), within
/// `budget` distinct pairs; objects with an identity only are equal only to themselves. Pairs
/// already found equal are not compared again.
pub fn eq(a: &Obj, b: &Obj, budget: &mut usize) -> bool {
    fn go(a: &Obj, b: &Obj, budget: &mut usize, seen: &mut HashSet<(usize, usize)>) -> bool {
        if a.ptr_eq(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return false;
        }
        if seen.contains(&(a.addr(), b.addr())) {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let all = |fa: &[Obj], fb: &[Obj], budget: &mut usize, seen: &mut HashSet<_>| {
            fa.len() == fb.len() && fa.iter().zip(fb).all(|(x, y)| go(x, y, budget, seen))
        };
        let equal = match (node(a), node(b)) {
            (
                Node::Ctor {
                    tag: ta,
                    fields: fa,
                    scalars: sa,
                },
                Node::Ctor {
                    tag: tb,
                    fields: fb,
                    scalars: sb,
                },
            ) => ta == tb && sa == sb && all(fa, fb, budget, seen),
            (Node::Array(fa), Node::Array(fb)) => all(fa, fb, budget, seen),
            (
                Node::ScalarArray { elem: ea, data: da },
                Node::ScalarArray { elem: eb, data: db },
            ) => ea == eb && da == db,
            (Node::String(sa), Node::String(sb)) => sa == sb,
            _ => false,
        };
        if equal {
            seen.insert((a.addr(), b.addr()));
        }
        equal
    }
    go(a, b, budget, &mut HashSet::new())
}

/// Where `a` and `b` first differ, for debugging [`eq`]: the path of field indices from the
/// roots and what is found there; `None` when they are equal.
pub fn diff_path(a: &Obj, b: &Obj, depth: usize) -> Option<String> {
    let mut budget = 100_000;
    if eq(a, b, &mut budget) {
        return None;
    }
    let desc = |o: &Obj| match node(o) {
        Node::Scalar(raw) => format!("scalar {}", raw >> 1),
        Node::Ctor {
            tag,
            fields,
            scalars,
        } => format!("tag {tag} objs {} scalars {}", fields.len(), scalars.len()),
        Node::Array(f) => format!("array of {}", f.len()),
        Node::ScalarArray { elem, data } => format!("scalar array {elem} x {}", data.len()),
        Node::String(s) => format!("string of {} bytes", s.len()),
        Node::Closure { arity, .. } => format!("closure of arity {arity}"),
        Node::Thunk(_) => "thunk".into(),
        Node::Ref(_) => "reference".into(),
        Node::Opaque(t) => format!("object of kind {t}"),
    };
    let (fa, fb, tag) = match (node(a), node(b)) {
        (
            Node::Ctor {
                tag: ta,
                fields: fa,
                ..
            },
            Node::Ctor {
                tag: tb,
                fields: fb,
                ..
            },
        ) if ta == tb && depth > 0 => (fa, fb, ta),
        _ => return Some(format!("[{}] vs [{}]", desc(a), desc(b))),
    };
    for (i, (x, y)) in fa.iter().zip(fb).enumerate() {
        if let Some(p) = diff_path(x, y, depth - 1) {
            return Some(format!("{tag}.{i} {p}"));
        }
    }
    Some(format!("scalars of [{}] vs [{}]", desc(a), desc(b)))
}

/// A fixed point of this binary's code, from which [`Walk::closures`] measures closures'
/// functions (absolute addresses move between runs of a position-independent binary).
fn code_anchor() -> usize {
    code_anchor as fn() -> usize as usize
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obj::Value;
    use crate::{LArray, LString};

    fn s(t: &str) -> Obj {
        LString::new(t).into_obj()
    }

    fn pair(a: Obj, b: Obj) -> Obj {
        Obj::new_ctor(1, [a, b], 0).finish()
    }

    /// spec 030 FR4: digests are structural: equal structures digest equally wherever they
    /// live, and any difference in a tag, a field or a scalar shows.
    #[test]
    fn digests_are_structural() {
        let w = |o: &Obj| Walk::new(1000).fingerprint(o).unwrap();
        let a = pair(s("x"), Obj::boxed(3));
        let b = pair(s("x"), Obj::boxed(3));
        assert!(!a.ptr_eq(&b));
        assert_eq!(w(&a), w(&b));
        assert_ne!(w(&a), w(&pair(s("y"), Obj::boxed(3))));
        assert_ne!(w(&a), w(&pair(s("x"), Obj::boxed(4))));
        assert_ne!(
            w(&a),
            w(&Obj::new_ctor(2, [s("x"), Obj::boxed(3)], 0).finish())
        );
        let with_scalar = |v: u64| Obj::new_ctor(0, [s("x")], 8).u64(0, v).finish();
        assert_eq!(w(&with_scalar(7)), w(&with_scalar(7)));
        assert_ne!(w(&with_scalar(7)), w(&with_scalar(8)));
        let arr = |n: usize| LArray::from_vec(vec![s("a"), Obj::boxed(n)]).into_obj();
        assert_eq!(w(&arr(1)), w(&arr(1)));
        assert_ne!(w(&arr(1)), w(&arr(2)));
        assert!(eq(&a, &b, &mut 100));
        assert!(!eq(&a, &pair(s("y"), Obj::boxed(3)), &mut 100));
        assert_eq!(diff_path(&a, &b, 4), None);
        assert_eq!(
            diff_path(&a, &pair(s("x"), Obj::boxed(4)), 4).as_deref(),
            Some("1.1 [scalar 3] vs [scalar 4]")
        );
    }

    /// Shared subobjects are walked once: a DAG of 60 levels, each referencing the one below
    /// twice, has 2^60 paths and 61 objects.
    #[test]
    fn shared_subgraphs_are_walked_once() {
        let mut o = s("leaf");
        for _ in 0..60 {
            o = pair(o.clone(), o);
        }
        let mut walk = Walk::new(100);
        assert!(walk.fingerprint(&o).is_some());
        let mut copy = s("leaf");
        for _ in 0..60 {
            copy = pair(copy.clone(), copy);
        }
        assert!(eq(&o, &copy, &mut 1000));
        assert_eq!(
            Walk::new(100).fingerprint(&o),
            Walk::new(100).fingerprint(&copy)
        );
    }

    /// The budget bounds the distinct objects a walk visits.
    #[test]
    fn walks_stop_at_their_budget() {
        let mut o = Obj::boxed(0);
        for i in 0..10 {
            o = pair(o, Obj::boxed(i));
        }
        assert!(Walk::new(5).fingerprint(&o).is_none());
        assert!(Walk::new(10).fingerprint(&o).is_some());
    }

    /// Objects with an identity only have no digest, and equal only themselves: a closure Rust
    /// made captures its function as an external object, which even [`Walk::contents`] cannot
    /// digest.
    #[test]
    fn identities_have_no_digest() {
        let f = crate::closure::Closure::from_fn(1, |mut a| a.remove(0)).into_obj();
        assert!(Walk::new(10).fingerprint(&f).is_none());
        assert!(Walk::new(10).contents().fingerprint(&f).is_none());
        assert!(
            Walk::new(10)
                .fingerprint(&pair(f.clone(), s("x")))
                .is_none()
        );
        assert!(eq(&f, &f, &mut 10));
        let g = crate::closure::Closure::from_fn(1, |mut a| a.remove(0)).into_obj();
        assert!(!eq(&f, &g, &mut 10));
    }

    /// spec 030 FR4: a state's diff is empty when nothing changed and digests what changed
    /// otherwise, the same for equal changes on different objects.
    #[test]
    fn diffs_digest_what_changed() {
        let before = pair(s("a"), pair(s("b"), Obj::boxed(1)));
        assert_eq!(Walk::new(100).diff(&before, &before), Some(None));
        let after1 = pair(s("a"), pair(s("b"), Obj::boxed(2)));
        let after2 = pair(s("a"), pair(s("b"), Obj::boxed(2)));
        let d1 = Walk::new(100).diff(&after1, &before).unwrap().unwrap();
        let d2 = Walk::new(100).diff(&after2, &before).unwrap().unwrap();
        assert_eq!(d1, d2);
        let other = pair(s("a"), pair(s("b"), Obj::boxed(3)));
        assert_ne!(d1, Walk::new(100).diff(&other, &before).unwrap().unwrap());
    }
}
