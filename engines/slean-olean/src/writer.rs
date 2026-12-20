//! Writing compacted regions: a port of Lean's `object_compactor` (lean4
//! `src/runtime/compact.cpp`) and of `lean_compacted_region_save` (`src/library/module.cpp`),
//! v4.37.0, producing byte-identical `.olean` files.
//!
//! The compactor walks an object graph depth-first, children before parents and fields in
//! order, and appends each object to one buffer shared by all parts of a chain. Two rules
//! decide the layout:
//! - an object already compacted (by identity) is not visited again;
//! - after writing an object, if identical bytes were already written (strings, arrays,
//!   scalar arrays, constructors, thunks, tasks, promises; not bignums or refs), the new
//!   copy is dropped and the old one reused ("max sharing").
//!
//! The graph is anything implementing [`ObjGraph`]; [`ImageGraph`] re-reads an existing
//! [`Image`], which gives a byte-for-byte round trip test of this module.

use crate::error::{Result, corrupt};
use crate::header::{HEADER_SIZE, Header};
use crate::image::{
    Image, Ptr, TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF,
    TAG_SCALAR_ARRAY, TAG_STRING, TAG_TASK, TAG_THUNK,
};
use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap};
use std::hash::{BuildHasher, Hash};

/// `mmap` alignment of parts within a chain (`ALIGN` in `lean_compacted_region_save`).
pub const PART_ALIGN: usize = 1 << 16;

/// One object of a graph to compact. Child references are graph ids (or boxed scalars).
pub enum Node<'a, Id> {
    /// A constructor: tag, object fields, and the scalar area (its exact bytes, including the
    /// zero padding up to the object's 8-byte aligned size).
    Ctor {
        tag: u8,
        fields: Vec<Child<Id>>,
        scalars: &'a [u8],
    },
    Array(Vec<Child<Id>>),
    /// Element size and data.
    ScalarArray(u8, &'a [u8]),
    /// UTF-8 bytes (without the NUL terminator) and the number of characters.
    String(&'a [u8], u64),
    /// Sign and little-endian 64-bit limbs (GMP layout).
    Mpz(bool, Vec<u64>),
    Thunk(Child<Id>),
    /// An unevaluated thunk (heap images only; Lean's compactor forces thunks): its closure,
    /// written as `m_closure` with `m_value` null and never deduplicated, since evaluating it
    /// is observable.
    LazyThunk(Child<Id>),
    Task(Child<Id>),
    Ref(Child<Id>),
    Promise(Child<Id>),
    /// A closure (format v3 only): code pointer, arity and captured arguments. The code
    /// pointer is stored as is; [`Compactor::closure_offsets`] records where.
    Closure {
        fun: u64,
        arity: u16,
        fixed: Vec<Child<Id>>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Child<Id> {
    /// A boxed scalar, stored as is (`n << 1 | 1`).
    Scalar(u64),
    Obj(Id),
}

pub trait ObjGraph {
    type Id: Copy + Eq + Hash;
    fn node(&self, id: Self::Id) -> Result<Node<'_, Self::Id>>;
    /// The address of an object that lives in an already-written region (a `depRegion`): it is
    /// referenced by that address and not compacted again.
    fn external(&self, _id: Self::Id) -> Option<u64> {
        None
    }
}

/// The compactor state for one chain: the buffer of all parts written so far, plus the
/// identity and sharing tables that persist from part to part.
pub struct Compactor<Id> {
    buf: Vec<u8>,
    base: u64,
    obj_table: FxHashMap<Id, u64>,
    /// Offsets and sizes of max-shareable objects in `buf`, hashed by their bytes.
    sharing: HashTable<(usize, usize)>,
    hasher: FxBuildHasher,
    /// File offsets of the parts written so far.
    parts: Vec<usize>,
    stack: Vec<(Id, bool)>,
    /// Also max-share bignums by value (Lean does not: each heap bignum is written once per
    /// identity, and its bytes hold a pointer to itself, so equal values never share).
    pub share_mpz: bool,
    mpz_values: FxHashMap<(bool, Vec<u64>), usize>,
    /// Whether closures may be compacted (format v3).
    pub allow_closures: bool,
    /// The graph is maximally shared already: two distinct objects never have the same bytes (a
    /// value store's, its objects deduplicated whole, spec 017 FR40), so that an object is laid
    /// out without looking for an equal earlier copy (none in a full fill of the Lean core or of
    /// Mathlib, Dec 14).
    pub max_shared: bool,
    /// Buffer offsets of the code pointers of the closures compacted since the last
    /// [`Compactor::take_closure_offsets`].
    closure_offsets: Vec<usize>,
}

impl<Id: Copy + Eq + Hash> Compactor<Id> {
    /// A compactor laying out its buffer at `base` (64 KiB aligned; see [`base_address`]).
    pub fn new(base: u64) -> Self {
        Compactor {
            buf: Vec::with_capacity(1 << 20),
            base,
            obj_table: FxHashMap::default(),
            sharing: HashTable::new(),
            hasher: FxBuildHasher,
            parts: Vec::new(),
            stack: Vec::new(),
            share_mpz: false,
            mpz_values: FxHashMap::default(),
            allow_closures: false,
            max_shared: false,
            closure_offsets: Vec::new(),
        }
    }

    /// Room for `objects` more objects and `bytes` more bytes of output: a caller that knows the
    /// size of what it compacts spares the tables' growth.
    pub fn reserve(&mut self, objects: usize, bytes: usize) {
        self.obj_table.reserve(objects);
        self.buf.reserve(bytes);
    }

    /// The buffer of every part written so far (offset 0 is at address [`Compactor::base`]).
    pub fn data(&self) -> &[u8] {
        &self.buf
    }

    /// The address of offset 0 of the buffer.
    pub fn base(&self) -> u64 {
        self.base
    }

    /// The offsets of the code pointers of the closures compacted since the last call.
    pub fn take_closure_offsets(&mut self) -> Vec<usize> {
        std::mem::take(&mut self.closure_offsets)
    }

    /// Append `sz` zero bytes (rounded up to 8) and return their offset
    /// (`object_compactor::alloc`).
    pub fn alloc(&mut self, sz: usize) -> usize {
        let off = self.buf.len();
        self.buf.resize(off + sz.next_multiple_of(8), 0);
        off
    }

    fn addr(&self, off: usize) -> u64 {
        self.base + off as u64
    }

    fn bytes_hash(&self, off: usize, size: usize) -> u64 {
        self.hasher.hash_one(&self.buf[off..off + size])
    }

    /// `save_max_sharing`: reuse identical earlier bytes, dropping the copy at `off`.
    fn save_max_sharing(&mut self, id: Id, off: usize, size: usize) -> u64 {
        if self.max_shared {
            return self.save(id, off);
        }
        let h = self.bytes_hash(off, size);
        let buf = &self.buf;
        let found = self
            .sharing
            .find(h, |&(o, s)| {
                s == size && buf[o..o + s] == buf[off..off + size]
            })
            .copied();
        let off = match found {
            Some((o, _)) => {
                self.buf.truncate(off);
                o
            }
            None => {
                let hasher = self.hasher;
                let buf = &self.buf;
                self.sharing
                    .insert_unique(h, (off, size), |&(o, s)| hasher.hash_one(&buf[o..o + s]));
                off
            }
        };
        self.save(id, off)
    }

    fn save(&mut self, id: Id, off: usize) -> u64 {
        let a = self.addr(off);
        self.obj_table.insert(id, a);
        a
    }

    fn child_word(&self, c: Child<Id>) -> u64 {
        match c {
            Child::Scalar(w) => w,
            Child::Obj(id) => self.obj_table[&id],
        }
    }

    /// Compact the graph reachable from `root` (`object_compactor::operator()`): a root slot,
    /// then the objects.
    pub fn compact_root<G: ObjGraph<Id = Id>>(&mut self, g: &G, root: Child<Id>) -> Result<()> {
        let slot = self.alloc(8);
        if let Child::Obj(id) = root {
            self.visit(g, id)?;
        }
        let w = self.child_word(root);
        self.buf[slot..slot + 8].copy_from_slice(&w.to_le_bytes());
        Ok(())
    }

    fn visit<G: ObjGraph<Id = Id>>(&mut self, g: &G, root: Id) -> Result<()> {
        let base = self.stack.len();
        self.stack.push((root, false));
        // The node of each stack entry of this visit once expanded, emitted from there (each node
        // built once).
        let mut nodes: Vec<Option<Node<'_, Id>>> = vec![None];
        while self.stack.len() > base {
            let (id, expanded) = *self.stack.last().unwrap();
            if self.obj_table.contains_key(&id) {
                self.stack.pop();
                nodes.pop();
                continue;
            }
            if !expanded && let Some(a) = g.external(id) {
                self.obj_table.insert(id, a);
                self.stack.pop();
                nodes.pop();
                continue;
            }
            if !expanded {
                let node = g.node(id)?;
                self.stack.last_mut().unwrap().1 = true;
                let push = |c: &Child<Id>, st: &mut Vec<(Id, bool)>| {
                    if let Child::Obj(cid) = c {
                        st.push((*cid, false));
                    }
                };
                // Children in reverse so that field 0 is compacted first.
                match &node {
                    Node::Ctor { fields: cs, .. }
                    | Node::Array(cs)
                    | Node::Closure { fixed: cs, .. } => {
                        for c in cs.iter().rev() {
                            push(c, &mut self.stack);
                        }
                    }
                    Node::Thunk(c)
                    | Node::LazyThunk(c)
                    | Node::Task(c)
                    | Node::Ref(c)
                    | Node::Promise(c) => push(c, &mut self.stack),
                    _ => {}
                }
                *nodes.last_mut().expect("an entry's slot") = Some(node);
                nodes.resize_with(self.stack.len() - base, || None);
                continue;
            }
            self.stack.pop();
            let node = match nodes.pop().flatten() {
                Some(n) => n,
                None => g.node(id)?,
            };
            self.emit(id, node)?;
        }
        Ok(())
    }

    fn emit(&mut self, id: Id, node: Node<'_, Id>) -> Result<()> {
        match node {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                if tag > TAG_MAX_CTOR || fields.len() > 255 {
                    return Err(corrupt(format!("constructor tag {tag}")));
                }
                let size = 8 + 8 * fields.len() + scalars.len();
                if size % 8 != 0 || size >= 1 << 16 {
                    return Err(corrupt(format!("constructor size {size}")));
                }
                let off = self.alloc(size);
                self.header(off, size as u16, fields.len() as u8, tag);
                for (i, c) in fields.iter().enumerate() {
                    let w = self.child_word(*c);
                    self.put(off + 8 + 8 * i, w);
                }
                let s = off + 8 + 8 * fields.len();
                self.buf[s..s + scalars.len()].copy_from_slice(scalars);
                self.save_max_sharing(id, off, size);
            }
            Node::Array(elems) => {
                let size = 24 + 8 * elems.len();
                let off = self.alloc(size);
                self.header(off, 1, 0, TAG_ARRAY);
                self.put(off + 8, elems.len() as u64);
                self.put(off + 16, elems.len() as u64);
                for (i, c) in elems.iter().enumerate() {
                    let w = self.child_word(*c);
                    self.put(off + 24 + 8 * i, w);
                }
                self.save_max_sharing(id, off, size);
            }
            Node::ScalarArray(elem, data) => {
                let n = data.len() / (elem.max(1) as usize);
                let size = 24 + data.len();
                let off = self.alloc(size);
                self.header(off, 1, elem, TAG_SCALAR_ARRAY);
                self.put(off + 8, n as u64);
                self.put(off + 16, n as u64);
                self.buf[off + 24..off + 24 + data.len()].copy_from_slice(data);
                self.save_max_sharing(id, off, size);
            }
            Node::String(bytes, chars) => {
                let sz = bytes.len() + 1;
                let size = 32 + sz;
                let off = self.alloc(size);
                self.header(off, 1, 0, TAG_STRING);
                self.put(off + 8, sz as u64);
                self.put(off + 16, sz as u64);
                self.put(off + 24, chars);
                self.buf[off + 32..off + 32 + bytes.len()].copy_from_slice(bytes);
                self.save_max_sharing(id, off, size);
            }
            Node::Mpz(neg, limbs) => {
                if self.share_mpz
                    && let Some(&o) = self.mpz_values.get(&(neg, limbs.clone()))
                {
                    self.save(id, o);
                    return Ok(());
                }
                // GMP: { int _mp_alloc; int _mp_size; mp_limb_t * _mp_d } then the limbs.
                let size = 24 + 8 * limbs.len();
                let off = self.alloc(size);
                self.header(off, size as u16, 0, TAG_MPZ);
                let n = limbs.len() as i32;
                self.buf[off + 8..off + 12].copy_from_slice(&n.to_le_bytes());
                let signed = if neg { -n } else { n };
                self.buf[off + 12..off + 16].copy_from_slice(&signed.to_le_bytes());
                let d = self.addr(off + 24);
                self.put(off + 16, d);
                for (i, l) in limbs.iter().enumerate() {
                    self.put(off + 24 + 8 * i, *l);
                }
                if self.share_mpz {
                    self.mpz_values.insert((neg, limbs), off);
                }
                self.save(id, off);
            }
            Node::Closure { fun, arity, fixed } => {
                if !self.allow_closures {
                    return Err(corrupt(
                        "Closures cannot be compacted (unless explicitly calling \
                         `CompactedRegion.save (allowClosures := true)`). One possible cause of \
                         this error is trying to store a function in a persistent environment \
                         extension.",
                    ));
                }
                let words: Vec<u64> = fixed.iter().map(|c| self.child_word(*c)).collect();
                let size = 24 + 8 * words.len();
                if size >= 1 << 16 {
                    return Err(corrupt(format!("closure size {size}")));
                }
                let off = self.alloc(size);
                self.header(off, size as u16, 0, TAG_CLOSURE);
                self.put(off + 8, fun);
                self.buf[off + 16..off + 18].copy_from_slice(&arity.to_le_bytes());
                self.buf[off + 18..off + 20].copy_from_slice(&(words.len() as u16).to_le_bytes());
                for (i, w) in words.iter().enumerate() {
                    self.put(off + 24 + 8 * i, *w);
                }
                self.closure_offsets.push(off + 8);
                self.save(id, off);
            }
            Node::LazyThunk(c) => {
                let w = self.child_word(c);
                let off = self.alloc(24);
                self.header(off, 24, 0, TAG_THUNK);
                self.put(off + 16, w);
                self.save(id, off);
            }
            Node::Thunk(c) | Node::Task(c) | Node::Promise(c) | Node::Ref(c) => {
                let (tag, size) = match node {
                    Node::Thunk(_) => (TAG_THUNK, 24),
                    Node::Task(_) => (TAG_TASK, 24),
                    Node::Promise(_) => (TAG_PROMISE, 16),
                    _ => (TAG_REF, 16),
                };
                let w = self.child_word(c);
                let off = self.alloc(size);
                self.header(off, size as u16, 0, tag);
                self.put(off + 8, w);
                if tag == TAG_REF {
                    self.save(id, off);
                } else {
                    self.save_max_sharing(id, off, size);
                }
            }
        }
        Ok(())
    }

    fn header(&mut self, off: usize, cs_sz: u16, other: u8, tag: u8) {
        self.buf[off..off + 4].copy_from_slice(&0i32.to_le_bytes());
        self.buf[off + 4..off + 6].copy_from_slice(&cs_sz.to_le_bytes());
        self.buf[off + 6] = other;
        self.buf[off + 7] = tag;
    }

    fn put(&mut self, off: usize, w: u64) {
        self.buf[off..off + 8].copy_from_slice(&w.to_le_bytes());
    }

    /// Write the next part of the chain as `saveModuleDataParts` does: align the buffer to
    /// 64 KiB, reserve the header, compact `root`. Format `version` 2 (up to v4.36) puts the
    /// data right after the header; version 4 (v4.37's `OLEAN_VERSION`) reserves the `data_size`
    /// slot before it and, after it, the closure and library tables (both empty here) as one
    /// 8-byte reservation, as v4.37's `lean_compacted_region_save` does. Returns the file's bytes.
    #[allow(clippy::too_many_arguments)]
    pub fn write_part<G: ObjGraph<Id = Id>>(
        &mut self,
        g: &G,
        root: Child<Id>,
        lean_version: &str,
        githash: &str,
        flags: u8,
        version: u8,
    ) -> Result<Vec<u8>> {
        if version != 2 && version != 4 && version != 5 {
            return Err(corrupt(format!(
                "format version {version} parts cannot be written"
            )));
        }
        let p = self.begin_part(version);
        self.compact_root(g, root)?;
        let header = Header {
            version,
            flags,
            lean_version: lean_version.to_owned(),
            githash: githash.to_owned(),
            base_addr: self.part_base(&p),
        };
        // Format 4/5's closure and library tables, both empty: `num_closure_offsets`, `num_libs`.
        let empty: &[&[u8]] = if version >= 4 {
            &[&[0; 4], &[0; 4]]
        } else {
            &[]
        };
        Ok(self.end_part(p, &header, empty))
    }

    /// Starts the chain's next part in format `version` (2 up to v4.36, 3 with closures, 4 from
    /// v4.37) as `lean_compacted_region_save` lays it out: aligned to 64 KiB, with room for its
    /// header and, from format 3 on, for its data size. Its objects are compacted next, then
    /// [`Compactor::end_part`] gives its file.
    pub fn begin_part(&mut self, version: u8) -> PartStart {
        let rem = self.buf.len() % PART_ALIGN;
        if rem != 0 {
            self.alloc(PART_ALIGN - rem);
        }
        let file_offset = self.buf.len();
        self.alloc(HEADER_SIZE);
        if version >= 3 {
            self.alloc(8);
        }
        PartStart {
            file_offset,
            version,
        }
    }

    /// The address a part's header names (`base_addr`): where its file starts in the chain.
    pub fn part_base(&self, p: &PartStart) -> u64 {
        self.addr(p.file_offset)
    }

    /// Where a part's data starts in the buffer: its trailer's closure offsets count from there.
    pub fn part_data(&self, p: &PartStart) -> usize {
        p.file_offset + HEADER_SIZE + if p.version >= 3 { 8 } else { 0 }
    }

    /// Ends the part `p`: its file's bytes, `header` then (format 3 or 4) its data size, its data
    /// and its trailer's `sections` (the closure offsets' count and offsets, the libraries'
    /// table), which take room in the buffer too so that the chain's next part starts where
    /// Lean's does: in format 4 as one reservation, in format 3 each on its own.
    pub fn end_part(&mut self, p: PartStart, header: &Header, sections: &[&[u8]]) -> Vec<u8> {
        self.parts.push(p.file_offset);
        let data = self.part_data(&p);
        let mut out = Vec::with_capacity(self.buf.len() - p.file_offset + 16);
        out.extend_from_slice(&header.to_bytes());
        if p.version < 3 {
            out.extend_from_slice(&self.buf[data..]);
            return out;
        }
        out.extend_from_slice(&((self.buf.len() - data) as u64).to_le_bytes());
        out.extend_from_slice(&self.buf[data..]);
        if p.version >= 4 {
            self.alloc(sections.iter().map(|s| s.len()).sum());
        } else {
            for s in sections {
                self.alloc(s.len());
            }
        }
        for s in sections {
            out.extend_from_slice(s);
        }
        out
    }
}

/// A part of a chain being written ([`Compactor::begin_part`]): where its file starts in the
/// buffer, and its format.
#[derive(Clone, Copy, Debug)]
pub struct PartStart {
    file_offset: usize,
    version: u8,
}

/// The base address Lean derives for a module's chain from the hash of its name
/// (`lean_compacted_region_save`): `hash % 0x7f0000000000`, rounded down to 64 KiB.
pub fn base_address(name_hash: u64) -> u64 {
    (name_hash % 0x7f00_0000_0000) & !(PART_ALIGN as u64 - 1)
}

/// An existing image as a graph, for round trips.
pub struct ImageGraph<'a> {
    pub img: &'a Image,
}

fn child(p: Ptr) -> Child<Ptr> {
    if p.is_scalar() {
        Child::Scalar(p.0)
    } else {
        Child::Obj(p)
    }
}

impl ObjGraph for ImageGraph<'_> {
    type Id = Ptr;
    fn node(&self, p: Ptr) -> Result<Node<'_, Ptr>> {
        let o = self.img.obj(p)?;
        Ok(match o.tag() {
            0..=TAG_MAX_CTOR => Node::Ctor {
                tag: o.tag(),
                fields: o.fields().map(child).collect(),
                scalars: o.scalars(),
            },
            TAG_ARRAY => {
                let n = o.array_len()?;
                Node::Array(
                    (0..n)
                        .map(|i| o.array_get(i).map(child))
                        .collect::<Result<_>>()?,
                )
            }
            TAG_SCALAR_ARRAY => {
                let (elem, data) = o.sarray()?;
                Node::ScalarArray(elem as u8, data)
            }
            TAG_STRING => Node::String(o.str()?.as_bytes(), o.str_char_len()?),
            TAG_MPZ => {
                let (neg, limbs) = o.mpz_limbs()?;
                Node::Mpz(neg, limbs)
            }
            TAG_THUNK => match o.thunk_closure()? {
                Some(c) => Node::LazyThunk(child(c)),
                None => Node::Thunk(child(o.value()?)),
            },
            TAG_TASK => Node::Task(child(o.value()?)),
            TAG_REF => Node::Ref(child(o.value()?)),
            TAG_PROMISE => Node::Promise(child(o.value()?)),
            TAG_CLOSURE => {
                let (fun, arity, args) = o.closure()?;
                Node::Closure {
                    fun,
                    arity,
                    fixed: args.into_iter().map(child).collect(),
                }
            }
            t => return Err(corrupt(format!("cannot compact an object with tag {t}"))),
        })
    }
}

/// Re-compact every part of `img` from its roots and return the files' bytes.
pub fn recompact(img: &Image) -> Result<Vec<Vec<u8>>> {
    recompact_with(img, false)
}

/// [`recompact`], optionally max-sharing bignums too (to compare with a typed round trip, whose
/// hash-consed terms cannot know which bignums were distinct heap objects).
pub fn recompact_with(img: &Image, share_mpz: bool) -> Result<Vec<Vec<u8>>> {
    let first = img.parts().first().ok_or_else(|| corrupt("empty chain"))?;
    let h = first.header();
    let mut c = Compactor::new(h.base_addr);
    c.share_mpz = share_mpz;
    let g = ImageGraph { img };
    let mut out = Vec::new();
    for part in img.parts() {
        // Format 2 parts (up to v4.36) and v4.37's format 4 ones; a format 3 part holds closures.
        let version = part.header().version;
        if version != 2 && version != 4 && version != 5 {
            return Err(corrupt("only format 2, 4 and 5 parts can be recompacted"));
        }
        let root = child(part.root());
        out.push(c.write_part(&g, root, &h.lean_version, &h.githash, h.flags, version)?);
    }
    Ok(out)
}
