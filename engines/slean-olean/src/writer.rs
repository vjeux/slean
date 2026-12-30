//! Writing compacted regions: a port of Lean's `object_compactor` (lean4
//! `src/runtime/compact.cpp`) and of `lean_compacted_region_save` (`src/library/module.cpp`),
//! v4.36.0, producing byte-identical `.olean` files.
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

use crate::error::{Error, Result, corrupt};
use crate::header::{HEADER_SIZE, Header};
use crate::image::{
    Image, Ptr, TAG_ARRAY, TAG_CLOSURE, TAG_MAX_CTOR, TAG_MPZ, TAG_PROMISE, TAG_REF,
    TAG_SCALAR_ARRAY, TAG_STRING, TAG_TASK, TAG_THUNK, check_child,
};
use slean_base::hash::table::FxHashSet;
use std::hash::Hash;

mod pieces;
mod put;
mod table;
use put::{hash_of, is_same, put};
use table::{Entry as _, Kept, Table, Written};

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

/// What an object says besides what it holds.
#[derive(Clone, Copy)]
pub enum Says<'a> {
    Ctor { tag: u8, scalars: &'a [u8] },
    Array,
    Numbers(u8, &'a [u8]),
    Text(&'a [u8], u64),
    Big(bool, &'a [u64]),
    Thunk,
    Task,
    Ref,
    Promise,
    Closure { fun: u64, arity: u16 },
}

impl<'a, Id> Node<'a, Id> {
    /// What it says besides what it holds.
    #[inline]
    fn says(&self) -> Says<'_> {
        match *self {
            Node::Ctor { tag, scalars, .. } => Says::Ctor { tag, scalars },
            Node::Array(_) => Says::Array,
            Node::ScalarArray(elem, data) => Says::Numbers(elem, data),
            Node::String(bytes, chars) => Says::Text(bytes, chars),
            Node::Mpz(neg, ref limbs) => Says::Big(neg, limbs),
            Node::Thunk(_) => Says::Thunk,
            Node::Task(_) => Says::Task,
            Node::Ref(_) => Says::Ref,
            Node::Promise(_) => Says::Promise,
            Node::Closure { fun, arity, .. } => Says::Closure { fun, arity },
        }
    }

    /// The same object, what it holds named by `f`.
    pub fn named<Other>(self, mut f: impl FnMut(Id) -> Other) -> Node<'a, Other> {
        let mut child = |c| match c {
            Child::Scalar(word) => Child::Scalar(word),
            Child::Obj(id) => Child::Obj(f(id)),
        };
        match self {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => Node::Ctor {
                tag,
                fields: fields.into_iter().map(child).collect(),
                scalars,
            },
            Node::Array(all) => Node::Array(all.into_iter().map(child).collect()),
            Node::ScalarArray(elem, data) => Node::ScalarArray(elem, data),
            Node::String(bytes, chars) => Node::String(bytes, chars),
            Node::Mpz(neg, limbs) => Node::Mpz(neg, limbs),
            Node::Thunk(c) => Node::Thunk(child(c)),
            Node::Task(c) => Node::Task(child(c)),
            Node::Ref(c) => Node::Ref(child(c)),
            Node::Promise(c) => Node::Promise(child(c)),
            Node::Closure { fun, arity, fixed } => Node::Closure {
                fun,
                arity,
                fixed: fixed.into_iter().map(child).collect(),
            },
        }
    }

    /// What it holds, in the order in which it's written.
    pub fn children(&self) -> &[Child<Id>] {
        match self {
            Node::Ctor { fields: cs, .. } | Node::Array(cs) | Node::Closure { fixed: cs, .. } => cs,
            Node::Thunk(c) | Node::Task(c) | Node::Ref(c) | Node::Promise(c) => {
                std::slice::from_ref(c)
            }
            Node::ScalarArray(..) | Node::String(..) | Node::Mpz(..) => &[],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Child<Id> {
    /// A boxed scalar, stored as is (`n << 1 | 1`).
    Scalar(u64),
    Obj(Id),
}

pub trait ObjGraph {
    type Id: Copy + Eq + Hash + Send + Sync;
    fn node(&self, id: Self::Id) -> Result<Node<'_, Self::Id>>;
    /// Whether nothing holds the object but what led to it: nothing comes to it again then, and it needn't be remembered.
    fn held_once(&self, _id: Self::Id) -> bool {
        false
    }
    /// The graph for several threads at once, where it can be read so.
    fn shared(&self) -> Option<&dyn Shared<Id = Self::Id>> {
        None
    }
    /// The address of an object that lives in an already-written region (a `depRegion`): it is
    /// referenced by that address and not compacted again.
    fn external(&self, _id: Self::Id) -> Option<u64> {
        None
    }
}

/// An [`ObjGraph`] that several threads read at once.
pub trait Shared: Sync {
    type Id;
    /// How many bytes the file has of an object, about: asked before it's read.
    fn size(&self, id: Self::Id) -> usize;
    /// [`ObjGraph::node`]. `None` where only the thread that has the objects can say it, and for a cell or a closure, which Lean writes as
    /// often as it's in memory.
    fn plain(&self, id: Self::Id) -> Result<Option<Node<'_, Self::Id>>>;
    /// [`ObjGraph::held_once`].
    fn held_once(&self, id: Self::Id) -> bool;
}

/// When the rest of an array is written in pieces, on several threads, and in how many. The bytes are the same whatever it says
/// (`proofs/FileInPieces.lean`).
#[derive(Clone, Copy)]
pub enum Cut {
    /// Once enough of the array was gone through to tell that the rest is worth it, in as many as the process's threads can share.
    ByWork,
    /// From each array's second element on, in so many, which may hold so many bytes together: for tests.
    Always(usize, usize),
    Never,
}

/// The compactor state for one chain: the buffer of all parts written so far, plus the
/// identity and sharing tables that persist from part to part.
pub struct Compactor<Id> {
    buf: Vec<u8>,
    base: u64,
    /// The objects that are remembered.
    kept: Table<Kept<Id>>,
    /// The objects in `buf` that no equal one is written beside.
    known: Table<Written>,
    /// What was gone through, in bytes ([`cost`]).
    work: usize,
    /// How many rounds in a row were in vain, and from which `work` on there's one again.
    stops: u32,
    again: usize,
    /// The most bytes that pieces have held at a time.
    pub held_by_pieces: usize,
    pub cut: Cut,
    /// File offsets of the parts written so far.
    parts: Vec<usize>,
    /// Also max-share bignums by value (Lean does not: each heap bignum is written once per
    /// identity, and its bytes hold a pointer to itself, so equal values never share).
    pub share_mpz: bool,
    /// Whether closures may be compacted (format v3).
    pub allow_closures: bool,
    /// Buffer offsets of the code pointers of the closures compacted since the last
    /// [`Compactor::take_closure_offsets`].
    closure_offsets: Vec<usize>,
}

impl<Id: Copy + Eq + Hash + Send + Sync> Compactor<Id> {
    /// A compactor laying out its buffer at `base` (64 KiB aligned; see [`base_address`]).
    pub fn new(base: u64) -> Self {
        Compactor {
            buf: Vec::with_capacity(1 << 20),
            base,
            kept: Table::new(),
            known: Table::new(),
            work: 0,
            stops: 0,
            again: 0,
            held_by_pieces: 0,
            cut: Cut::ByWork,
            parts: Vec::new(),
            share_mpz: false,
            allow_closures: false,
            closure_offsets: Vec::new(),
        }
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

    /// Where an object equal to `object`, whose hash is `hash`, begins.
    fn place(&self, hash: u64, object: &[u8]) -> Option<u64> {
        let is = |w: &Written| w.hash == hash && is_same(&self.buf[w.at as usize..], object);
        self.known.find(hash, is).map(|w| w.at)
    }

    /// Puts an object behind the others, `words` being those of what it holds, all of which is there: its word. (`save_max_sharing`: where one with the same bytes is there, it's that one's.)
    pub fn add(&mut self, says: Says<'_>, words: &[u64]) -> Result<u64> {
        let at = put(&mut self.buf, says, words, self.base, self.allow_closures)?;
        self.work += cost(self.buf.len() - at);
        if let Says::Closure { .. } = says {
            self.closure_offsets.push(at + 8);
        }
        if !self.shares(says) {
            return Ok(self.addr(at));
        }
        let hash = hash_of(&self.buf[at..]);
        let there = self.place(hash, &self.buf[at..]);
        match there {
            Some(_) => self.buf.truncate(at),
            None => self.known.insert(Written {
                hash,
                at: at as u64,
            }),
        }
        Ok(self.base + there.unwrap_or(at as u64))
    }

    /// Compact the graph reachable from `root` (`object_compactor::operator()`): its word.
    pub fn compact<G: ObjGraph<Id = Id>>(&mut self, g: &G, root: Child<Id>) -> Result<u64> {
        let look = |_: &mut Self, id| {
            Ok(Some(match g.external(id) {
                Some(address) => Step::There(address),
                None => Step::Node(g.node(id)?, g.held_once(id)),
            }))
        };
        let rest = |to: &mut Self, gone: usize, done: usize, left: &[Child<Id>]| {
            // (asked first: how many pieces there can be goes by the memory that's free, and that's a question to the system)
            let Some(graph) = g.shared() else {
                return Vec::new();
            };
            let round = to.round(gone, done, left.len());
            round.map_or_else(Vec::new, |round| to.in_pieces(graph, left, round))
        };
        Ok(match root {
            Child::Scalar(w) => w,
            Child::Obj(id) => walk(self, id, look, rest)?.expect("this thread can read all of it"),
        })
    }

    /// Write the next part of the chain as `saveModuleDataParts` does ([`Compactor::open_part`]), with all that `root` leads to. Returns the file's bytes.
    pub fn write_part<G: ObjGraph<Id = Id>>(
        &mut self,
        g: &G,
        root: Child<Id>,
        lean_version: &str,
        githash: &str,
        flags: u8,
        version: u8,
    ) -> Result<Vec<u8>> {
        let p = self.open_part(version)?;
        let root = self.compact(g, root)?;
        Ok(self.close_part(p, root, lean_version, githash, flags))
    }

    /// Starts the next part of the chain as `saveModuleDataParts` does: aligns the buffer to
    /// 64 KiB and reserves the header. Format `version` 2 (up to v4.36) puts the
    /// data right after the header; version 4 (v4.37's `OLEAN_VERSION`) reserves the `data_size`
    /// slot before it and, after it, the closure and library tables (both empty here) as one
    /// 8-byte reservation, as v4.37's `lean_compacted_region_save` does.
    pub fn open_part(&mut self, version: u8) -> Result<PartStart> {
        if version != 2 && version != 4 {
            return Err(corrupt(format!(
                "format version {version} parts cannot be written"
            )));
        }
        Ok(self.begin_part(version))
    }

    /// Ends such a part, whose root has the word `root`: its file's bytes.
    pub fn close_part(
        &mut self,
        p: PartStart,
        root: u64,
        lean_version: &str,
        githash: &str,
        flags: u8,
    ) -> Vec<u8> {
        let version = p.version;
        let header = Header {
            version,
            flags,
            lean_version: lean_version.to_owned(),
            githash: githash.to_owned(),
            base_addr: self.part_base(&p),
        };
        // Format 4's closure and library tables, both empty: `num_closure_offsets`, `num_libs`.
        let empty: &[&[u8]] = if version == 4 {
            &[&[0; 4], &[0; 4]]
        } else {
            &[]
        };
        self.end_part(p, root, &header, empty)
    }

    /// Starts the chain's next part in format `version` (2 up to v4.36, 3 with closures, 4 from
    /// v4.37) as `lean_compacted_region_save` lays it out: aligned to 64 KiB, with room for its
    /// header, from format 3 on for its data size, and for its root's word. Its objects are compacted
    /// next, then [`Compactor::end_part`] gives its file.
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
        self.alloc(8);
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

    /// Ends the part `p`, whose root has the word `root`: its file's bytes, `header` then (format 3 or 4) its data size, its data
    /// and its trailer's `sections` (the closure offsets' count and offsets, the libraries'
    /// table), which take room in the buffer too so that the chain's next part starts where
    /// Lean's does: in format 4 as one reservation, in format 3 each on its own.
    pub fn end_part(
        &mut self,
        p: PartStart,
        root: u64,
        header: &Header,
        sections: &[&[u8]],
    ) -> Vec<u8> {
        self.parts.push(p.file_offset);
        let data = self.part_data(&p);
        self.buf[data..data + 8].copy_from_slice(&root.to_le_bytes());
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

/// Whether a walk goes round for ever: a task can hold itself, by way of a cell that it got its value from. Such a walk goes ever deeper. So it's asked each time that it's twice as deep as it
/// ever was: that finds it, whatever the number is that this begins with, and all these questions together take no more than the walk.
pub struct Round(usize);

impl Default for Round {
    fn default() -> Round {
        Round(64)
    }
}

impl Round {
    /// `open`: the objects that the walk is in by now, each held by the one before.
    #[inline]
    pub fn is_one<Id: Eq + Hash>(&mut self, open: impl ExactSizeIterator<Item = Id>) -> bool {
        open.len() >= self.0 && {
            self.0 = 2 * open.len();
            let mut seen = FxHashSet::default();
            !open.into_iter().all(|id| seen.insert(id))
        }
    }
}

/// Where a walk writes ([`walk`]).
trait Writes<Id> {
    /// The word of the object `id`, where the walk has been there and remembers it.
    fn known(&self, id: Id) -> Option<u64>;
    fn keep(&mut self, id: Id, word: u64);
    /// Writes an object, `words` being those of what it holds, unless an equal one is there. Its word.
    fn write(&mut self, says: Says<'_>, words: &[u64]) -> Result<u64>;
    /// Whether an equal object is never written beside this one.
    fn shares(&self, says: Says<'_>) -> bool;
    /// What it has gone through, in bytes ([`cost`]).
    fn work(&self) -> usize;
}

/// What an object of `size` bytes takes until the file is done: itself, and what the tables have of it.
fn cost(size: usize) -> usize {
    size + 64
}

impl<Id: Copy + Eq + Hash + Send + Sync> Writes<Id> for Compactor<Id> {
    fn known(&self, id: Id) -> Option<u64> {
        let hash = Kept { id, word: 0 }.hash();
        self.kept.find(hash, |k| k.id == id).map(|k| k.word)
    }

    fn keep(&mut self, id: Id, word: u64) {
        self.kept.insert(Kept { id, word });
    }

    fn write(&mut self, says: Says<'_>, words: &[u64]) -> Result<u64> {
        self.add(says, words)
    }

    fn shares(&self, says: Says<'_>) -> bool {
        match says {
            Says::Ref | Says::Closure { .. } => false,
            Says::Big(..) => self.share_mpz,
            _ => true,
        }
    }

    fn work(&self) -> usize {
        self.work
    }
}

/// What a walk finds where it hasn't been.
enum Step<'g, Id> {
    /// An object, and whether nothing else holds it.
    Node(Node<'g, Id>, bool),
    /// One of a region that's written already: its address.
    There(u64),
}

/// Goes through the object `root` and what it holds, each after all that it holds itself, whose first field comes first: its word. `look` says
/// what an object is. `None`: it couldn't. After each element of an array `rest` is asked whether it writes some of those that are left, the
/// next ones, and gives their words; it's told how much was gone through for how many elements. An object that holds itself is an error.
fn walk<'g, Id: Copy + Eq + Hash + 'g, W: Writes<Id>>(
    to: &mut W,
    root: Id,
    look: impl Fn(&mut W, Id) -> Result<Option<Step<'g, Id>>>,
    rest: impl Fn(&mut W, usize, usize, &[Child<Id>]) -> Vec<u64>,
) -> Result<Option<u64>> {
    /// An object whose children are gone through: from `first` on in `words`, those of the ones that are.
    struct Open<'g, Id> {
        id: Id,
        node: Node<'g, Id>,
        once: bool,
        first: usize,
        /// The `work` that its children are counted from, and how many there were then.
        since: (usize, usize),
    }
    let mut open: Vec<Open<'g, Id>> = Vec::new();
    let mut round = Round::default();
    let mut words: Vec<u64> = Vec::new();
    let mut next = Some(root);
    loop {
        if let Some(id) = next.take() {
            match to.known(id) {
                Some(word) => words.push(word),
                None => match look(to, id)? {
                    None => return Ok(None),
                    Some(Step::There(address)) => {
                        to.keep(id, address);
                        words.push(address);
                    }
                    Some(Step::Node(node, once)) => {
                        open.push(Open {
                            id,
                            node,
                            once,
                            first: words.len(),
                            since: (to.work(), 0),
                        });
                        if round.is_one(open.iter().map(|at| at.id)) {
                            return Err(Error::Unwritable(
                                "an object that holds itself cannot be compacted. One possible \
                                 cause of this error is an entry of a persistent environment \
                                 extension with a task or an `IO.Ref` that leads back to itself."
                                    .into(),
                            ));
                        }
                    }
                },
            }
        }
        let Some(at) = open.last_mut() else {
            return Ok(words.pop());
        };
        let children = at.node.children();
        while let Some(child) = children.get(words.len() - at.first) {
            let done = words.len() - at.first;
            if done > 0 && matches!(at.node, Node::Array(_)) {
                let (work, (from, before)) = (to.work(), at.since);
                let more = rest(to, work - from, done - before, &children[done..]);
                if !more.is_empty() {
                    assert!(more.len() <= children.len() - done);
                    // (what comes next is judged by these)
                    at.since = (work, done);
                    words.extend(more);
                    continue;
                }
            }
            match *child {
                Child::Scalar(word) => words.push(word),
                Child::Obj(id) => {
                    next = Some(id);
                    break;
                }
            }
        }
        if next.is_none() {
            let done = open.pop().expect("the last one");
            let word = to.write(done.node.says(), &words[done.first..])?;
            if !(done.once && to.shares(done.node.says())) {
                to.keep(done.id, word);
            }
            words.truncate(done.first);
            words.push(word);
        }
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

pub(crate) fn child(p: Ptr) -> Child<Ptr> {
    if p.is_scalar() {
        Child::Scalar(p.0)
    } else {
        Child::Obj(p)
    }
}

impl Shared for ImageGraph<'_> {
    type Id = Ptr;
    fn plain(&self, p: Ptr) -> Result<Option<Node<'_, Ptr>>> {
        let node = self.node(p)?;
        Ok(Some(node).filter(|n| !matches!(n, Node::Ref(_) | Node::Closure { .. })))
    }
    fn held_once(&self, _: Ptr) -> bool {
        false
    }
    fn size(&self, p: Ptr) -> usize {
        self.img.obj(p).map_or(0, |o| o.aligned_size())
    }
}

impl ObjGraph for ImageGraph<'_> {
    type Id = Ptr;
    fn shared(&self) -> Option<&dyn Shared<Id = Ptr>> {
        Some(self)
    }
    /// (What an object holds lies before it, which is asked here: so whoever goes from one to the next comes to an end in any file.)
    fn node(&self, p: Ptr) -> Result<Node<'_, Ptr>> {
        let o = self.img.obj(p)?;
        let child = |c: Ptr| check_child(p, c).map(|()| child(c));
        Ok(match o.tag() {
            0..=TAG_MAX_CTOR => Node::Ctor {
                tag: o.tag(),
                fields: o.fields().map(child).collect::<Result<_>>()?,
                scalars: o.scalars(),
            },
            TAG_ARRAY => {
                let n = o.array_len()?;
                let elements = (0..n).map(|i| child(o.array_get(i)?));
                Node::Array(elements.collect::<Result<_>>()?)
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
            TAG_THUNK => Node::Thunk(child(o.value()?)?),
            TAG_TASK => Node::Task(child(o.value()?)?),
            TAG_REF => Node::Ref(child(o.value()?)?),
            TAG_PROMISE => Node::Promise(child(o.value()?)?),
            TAG_CLOSURE => {
                let (fun, arity, args) = o.closure()?;
                Node::Closure {
                    fun,
                    arity,
                    fixed: args.into_iter().map(child).collect::<Result<_>>()?,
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
    recompact_cut(img, share_mpz, Cut::ByWork)
}

/// [`recompact_with`], its arrays written in pieces as `cut` says: any gives the same bytes.
pub fn recompact_cut(img: &Image, share_mpz: bool, cut: Cut) -> Result<Vec<Vec<u8>>> {
    let first = img.parts().first().ok_or_else(|| corrupt("empty chain"))?;
    let h = first.header();
    let mut c = Compactor::new(h.base_addr);
    c.share_mpz = share_mpz;
    c.cut = cut;
    let g = ImageGraph { img };
    let mut out = Vec::new();
    for part in img.parts() {
        // Format 2 parts (up to v4.36) and v4.37's format 4 ones; a format 3 part holds closures.
        let version = part.header().version;
        if version != 2 && version != 4 {
            return Err(corrupt("only format 2 and 4 parts can be recompacted"));
        }
        let root = child(part.root());
        out.push(c.write_part(&g, root, &h.lean_version, &h.githash, h.flags, version)?);
    }
    Ok(out)
}
