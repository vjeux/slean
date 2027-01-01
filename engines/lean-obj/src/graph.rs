//! Structural digests and comparisons of Lean object graphs, for slean-record's content versions:
//! what an object is made of, not where it lives. A
//! constructor is its tag, object fields and scalar bytes; arrays, scalar arrays and strings
//! their contents; a scalar its value. Shared subobjects are walked once per call (memoized by
//! address), so a DAG costs its size, not its paths. Closures, thunks and references have an
//! identity only, unless [`Walk::contents`] digests them by function pointer and captured
//! arguments, and by the value they hold; tasks, promises and external objects
//! always do. Big numbers are by their value, here and where two objects are compared ([`Walk::same`]).
//!
//! The walk reads objects of every kind, so its reader ([`node`]) is tier 1 (SAFETY.md); the
//! walks themselves are safe code over its [`Node`]s.

use crate::obj::{Obj, Value as _};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_rt::lean::{
    LeanArray, LeanClosure, LeanMPZ, LeanMaxCtorTag, LeanRef, LeanScalarArray, LeanString,
    LeanThunk, lean_array_object, lean_closure_object, lean_ctor_obj_cptr, lean_ctor_scalar_cptr,
    lean_object, lean_ref_object, lean_sarray_elem_size, lean_sarray_object, lean_string_object,
    lean_thunk_get, lean_thunk_object,
};
use std::sync::atomic::{AtomicUsize, Ordering};

/// What an object is made of, borrowed from it ([`node`]): the safe reader of every object kind
/// that structural comparisons walk.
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
    /// Tasks, promises, external objects: an identity only. And big numbers, by whoever wants their value ([`crate::Nat::parts`]).
    Opaque(u8),
}

/// What the closure `c` runs: its code and how many arguments that takes, and of what it holds which declaration the interpreter runs, if it's one of its own, and what the function
/// is given.
fn what_runs(c: &Obj) -> ((usize, u16), &[Obj]) {
    let Node::Closure { fun, arity, fixed } = node(c) else {
        unreachable!("a closure")
    };
    let its_own = fixed.len() - crate::states::received(fun, fixed).len();
    // (the declaration is the last of what's the interpreter's own)
    ((fun, arity), &fixed[its_own.saturating_sub(1)..])
}

/// The closure that the thunk `o` runs when somebody asks for it, a reference of its own, also beside threads that may ask: whoever asks meanwhile
/// waits a moment. None once it has its value, where a thread is running it just then ([`node`]), and for an object of another kind.
pub fn thunk_closure_shared(o: &Obj) -> Option<Obj> {
    if o.tag() != Some(LeanThunk) {
        return None;
    }
    // SAFETY: `o` is a live thunk (its tag), borrowed for the call, which returns null or a reference of its own.
    unsafe {
        let c = slean_rt::object::thunk_closure(o.as_raw());
        (!c.is_null()).then(|| Obj::from_raw(c))
    }
}

/// spec 044 FR2: whether `o` is a global cell (a reference cell made during the pristine phase,
/// which every session reads and writes through its own copy), not a cell a session made.
pub fn is_global_cell(o: &Obj) -> bool {
    o.tag() == Some(LeanRef) && ref_parts(o).1 & slean_rt::session::GLOBAL_CELL != 0
}

/// A reference cell's value and its header's `m_other` byte (spec 044's global-cell mark).
fn ref_parts(o: &Obj) -> (&Obj, u8) {
    let p: *mut lean_object = o.as_raw();
    // SAFETY: `o` is a live reference cell (its callers check the tag): its header is readable,
    // and it holds a valid object in `m_value`, which it owns; the walk reads it within one call,
    // as Lean code holding the reference would.
    unsafe {
        let r = p as *const lean_ref_object;
        (
            &*(std::ptr::addr_of!((*r).m_value) as *const Obj),
            (*p).m_other,
        )
    }
}

/// Reads `o`'s layout by its tag (lean.h, v4.36.0, whose names the tag constants keep). A thunk
/// not computed yet reads as `Thunk(None)` (nothing is forced).
pub fn node(o: &Obj) -> Node<'_> {
    node_in(o, false)
}

/// [`node`]; with `force`, a thunk not computed yet is computed first ([`Walk::thunks`]).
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
            // by the array. (Another thread may give one that an import left empty its elements
            // meanwhile, once, the size last: `LArray::fill`. Either none are there or all.)
            let fields = unsafe {
                let a = p as *mut lean_array_object;
                let size = AtomicUsize::from_ptr(std::ptr::addr_of_mut!((*a).m_size));
                let elements = (*a).m_data.as_ptr() as *const Obj;
                std::slice::from_raw_parts(elements, size.load(Ordering::Acquire))
            };
            Node::Array(fields)
        }
        LeanScalarArray => {
            // SAFETY: a scalar array holds `m_size` elements of `lean_sarray_elem_size` bytes
            // each in `m_data` (its header's byte without the bit `markLinear` sets).
            unsafe {
                let a = p as *const lean_sarray_object;
                let elem = lean_sarray_elem_size(p);
                Node::ScalarArray {
                    // fits: under 128, where the mark is
                    elem: elem as u8,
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
                // (a session's own thunk, for one that was there before the sessions: spec 044 FR60)
                let p = slean_rt::session::thunk_of(p);
                let t = p as *const lean_thunk_object;
                if force {
                    lean_thunk_get(p);
                }
                let v = (*t).m_value.load(Ordering::Acquire);
                (!v.is_null()).then(|| &*(std::ptr::addr_of!((*t).m_value) as *const Obj))
            };
            Node::Thunk(value)
        }
        LeanRef => Node::Ref(ref_parts(o).0),
        t => Node::Opaque(t),
    }
}

/// [`node`] for a walk: an array has its elements, also where an import left them until somebody reads them (spec 017 FR72), and so has a
/// map ([`crate::later`]). Else any two of those would be the same, and one would be another once it has been read.
fn node_walked(o: &Obj) -> Node<'_> {
    if crate::later::of(o).is_some() {
        // (what it's made of is no part of it)
        let (tag, fields) = (0, o.ctor().expect("a map").own_fields());
        return Node::Ctor {
            tag,
            fields,
            scalars: &[],
        };
    }
    if o.is_array() {
        // SAFETY: a live array.
        unsafe { slean_rt::object::with_entries(o.as_raw()) };
    }
    node(o)
}

/// BLAKE3 of `bytes`, truncated to 128 bits.
fn digest(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(slean_base::hash::digest(bytes)[..16].try_into().unwrap())
}

/// XXH3-128 of `bytes`: [`Walk::in_memory`]'s digest, for comparisons inside one process. Not
/// BLAKE3 even with its SIMD backends: a node's bytes are tens of bytes, below the 1 KiB chunk
/// BLAKE3 needs before SIMD helps, and an in-memory walk of a 262,143-node object graph took
/// 17-22 ms with XXH3 against 51-54 ms with BLAKE3 (415 more instructions:u per node; Dec 14,
/// same machine). Nothing it computes outlives the process.
fn fast_digest(bytes: &[u8]) -> u128 {
    xxhash_rust::xxh3::xxh3_128(bytes)
}

/// A scalar's digest, from its raw word.
fn scalar_digest(raw: usize, hash: fn(&[u8]) -> u128) -> u128 {
    let mut v = [0u8; 48];
    for (i, x) in [1u128, raw as u128, 0].into_iter().enumerate() {
        v[16 * i..16 * (i + 1)].copy_from_slice(&x.to_le_bytes());
    }
    hash(&v)
}

/// One walk: its memo (digests by address) and its remaining budget of distinct objects, shared
/// by every digest it computes.
pub struct Walk {
    memo: FxHashMap<usize, u128>,
    /// Scalars' digests by raw word (each is a BLAKE3 call).
    scalars: FxHashMap<usize, u128>,
    /// The bytes of the nodes being digested, each after its parent's (a node's are popped before
    /// its parent appends its digest), so that a node costs no allocation.
    scratch: Vec<u8>,
    budget: usize,
    contents: bool,
    closures: bool,
    runs: bool,
    thunks: bool,
    /// The closures that the walk was given for a thunk or for another closure, kept so that their addresses stay theirs.
    read: Vec<Obj>,
    /// The node digest: BLAKE3 ([`digest`]), or XXH3 for [`Walk::in_memory`].
    hash: fn(&[u8]) -> u128,
    /// The nodes of a diff's `before` met along the diffed paths (each node walked and its
    /// fields), by address: their path of field indices from `before`'s root, as a range of
    /// [`Walk::paths`].
    before_paths: FxHashMap<usize, (u32, u32)>,
    /// The paths of [`Walk::before_paths`], one after the other.
    paths: Vec<u32>,
    /// Digests of new subtrees in which those nodes are references (see [`Walk::diff`]).
    ref_memo: FxHashMap<usize, u128>,
}

impl Walk {
    /// A walk of at most `budget` distinct objects.
    pub fn new(budget: usize) -> Walk {
        Walk {
            memo: FxHashMap::default(),
            scalars: FxHashMap::default(),
            scratch: Vec::new(),
            budget,
            contents: false,
            closures: false,
            runs: false,
            thunks: false,
            read: Vec::new(),
            hash: digest,
            before_paths: FxHashMap::default(),
            paths: Vec::new(),
            ref_memo: FxHashMap::default(),
        }
    }

    /// Digests closures by function pointer, arity and captured arguments, and thunks and
    /// references by the value they hold, instead of giving up on them.
    pub fn contents(mut self) -> Walk {
        self.contents = true;
        self
    }

    /// Digests closures by function and captured arguments, the function as its offset from a
    /// fixed point of this binary (so the digest is the same in every run of the binary; a Rust
    /// closure without data, whose function is a trampoline, by its entry's offset too), while
    /// thunks and references keep their identity: an extension state that holds closures (an
    /// attribute's table of handlers) can then be compared with the state before a command.
    pub fn closures(mut self) -> Walk {
        self.closures = true;
        self
    }

    /// [`Walk::same`] compares closures by the function that they run and by what it's given: not by the environment that the interpreter looks it up in, nor by whether it was
    /// compiled just in time in between ([`crate::states::received`], [`crate::states::stands_for`]). For two that were made in different environments. And with [`Walk::thunks`] it waits
    /// for one that another thread is running: other imports can have one of the two states, too, and their threads look into it meanwhile.
    pub fn runs(mut self) -> Walk {
        self.runs = true;
        self
    }

    /// Readies the walk for another object, with `budget` (spec 031 FR90): its digests by address go,
    /// since another object may now live at an address it knew; its scalars' digests, functions of
    /// the raw word, stay; its tables keep their room, unless a big object left them big (clearing
    /// costs a table's room). A walk reused this way digests exactly as a new one with its options.
    pub fn reset(&mut self, budget: usize) {
        const ROOM: usize = 1 << 12;
        for m in [&mut self.memo, &mut self.ref_memo] {
            if m.capacity() > ROOM {
                *m = FxHashMap::default();
            } else {
                m.clear();
            }
        }
        if self.before_paths.capacity() > ROOM {
            self.before_paths = FxHashMap::default();
        } else {
            self.before_paths.clear();
        }
        self.paths.clear();
        if self.scalars.len() > 1 << 16 {
            self.scalars = FxHashMap::default();
        }
        self.scratch.clear();
        self.read.clear();
        self.budget = budget;
    }

    /// Digests with XXH3-128 instead of BLAKE3: for digests compared only inside this process
    /// (slean-record's versions of extension entries and states), never for one that is stored
    /// (proof-cache keys keep [`digest`]'s layout, spec 031 FR90).
    pub fn in_memory(mut self) -> Walk {
        self.hash = fast_digest;
        self
    }

    /// Digests a thunk by its value, or where nobody has asked for that by the closure that it would run: the walk
    /// doesn't run it, since it may take long or never end, nor does it wait for a thread that is running it: such a
    /// thunk has no digest. An extension state built lazily (a `Thunk (NameMap α)` changed by `Thunk.map`) versions by
    /// content that way. In a diff, where one of two thunks has been asked and the other hasn't, that one is asked
    /// too: its counterpart's run has ended. (Not while the thread holds up every free, `slean_base::regions::is_read`: the
    /// program's code may wait for one. The two count as different there.)
    pub fn thunks(mut self) -> Walk {
        self.thunks = true;
        self
    }

    /// Two objects at one place of a diff ([`Walk::thunks`]).
    fn pair<'a>(&self, a: &'a Obj, b: &'a Obj) -> (Node<'a>, Node<'a>) {
        let ask = |o| node_in(o, self.runs || thunk_closure_shared(o).is_some());
        let may_ask = !slean_base::regions::is_read();
        match (node_walked(a), node_walked(b)) {
            (Node::Thunk(x), Node::Thunk(y))
                if self.thunks && may_ask && x.is_some() != y.is_some() =>
            {
                (ask(a), ask(b))
            }
            pair => pair,
        }
    }

    /// Lets go of what the walk kept, which may lie in a region that the program frees next.
    pub fn is_over(&mut self) {
        self.read.clear();
    }

    /// The closure of the thunk `o`, which nobody has asked, kept until the walk is over.
    fn closure_of(&mut self, o: &Obj) -> Option<Obj> {
        let c = thunk_closure_shared(o)?;
        self.read.push(c.clone());
        Some(c)
    }

    /// `o`'s structural digest; `None` past the budget, or for an object with an identity only.
    pub fn fingerprint(&mut self, o: &Obj) -> Option<u128> {
        self.fingerprint_in(o, false)
    }

    /// [`Walk::fingerprint`], or with `by_ref` a digest in which every node of the current diff's
    /// `before` met so far ([`Walk::before_paths`]) is the reference to its path.
    fn fingerprint_in(&mut self, o: &Obj, by_ref: bool) -> Option<u128> {
        if o.is_scalar() {
            let (raw, hash) = (o.addr(), self.hash);
            return Some(
                *self
                    .scalars
                    .entry(raw)
                    .or_insert_with(|| scalar_digest(raw, hash)),
            );
        }
        if by_ref {
            if let Some(&p) = self.before_paths.get(&o.addr()) {
                return Some(self.path_ref(p));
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
        let start = self.scratch.len();
        let f = self
            .node_bytes(o, node_walked(o), by_ref)
            .map(|()| (self.hash)(&self.scratch[start..]));
        self.scratch.truncate(start);
        let f = f?;
        if by_ref {
            self.ref_memo.insert(o.addr(), f);
        } else {
            self.memo.insert(o.addr(), f);
        }
        Some(f)
    }

    /// Pushes a node's bytes on the scratch stack: its tag and scalars and its fields' digests
    /// (each field digested first, its own bytes popped by then); `None` for a node digested by
    /// identity only, or past the budget.
    fn node_bytes(&mut self, o: &Obj, n: Node<'_>, by_ref: bool) -> Option<()> {
        match n {
            Node::Scalar(_) => unreachable!("scalars are digested by their word"),
            Node::Ctor {
                tag,
                fields,
                scalars,
            } => {
                self.scratch.push(tag);
                // fits: a constructor's field count, a byte of its header
                self.scratch.push(fields.len() as u8);
                self.field_digests(fields, by_ref)?;
                self.scratch.extend_from_slice(scalars);
            }
            Node::Array(fields) => {
                self.scratch.push(LeanArray);
                self.scratch.extend_from_slice(&fields.len().to_le_bytes());
                self.field_digests(fields, by_ref)?;
            }
            Node::ScalarArray { elem, data } => {
                self.scratch.push(LeanScalarArray);
                self.scratch.push(elem);
                self.scratch.extend_from_slice(data);
            }
            Node::String(bytes) => {
                self.scratch.push(LeanString);
                self.scratch.extend_from_slice(bytes);
            }
            Node::Closure { fun, arity, fixed } if self.closures => {
                self.scratch.push(LeanClosure);
                self.scratch
                    .extend_from_slice(&fun.wrapping_sub(code_anchor()).to_le_bytes());
                self.scratch.extend_from_slice(&arity.to_le_bytes());
                // A Rust closure without data keeps its entry's address as its first fixed
                // argument (a boxed scalar): an offset from the same point too.
                match unboxed_entry_offset(fun, fixed) {
                    Some(entry) => {
                        self.scratch.extend_from_slice(&entry.to_le_bytes());
                        self.field_digests(&fixed[1..], by_ref)?;
                    }
                    None => self.field_digests(fixed, by_ref)?,
                }
            }
            Node::Closure { fun, arity, fixed } if self.contents => {
                self.scratch.push(LeanClosure);
                self.scratch.extend_from_slice(&fun.to_le_bytes());
                self.scratch.extend_from_slice(&arity.to_le_bytes());
                self.field_digests(fixed, by_ref)?;
            }
            Node::Thunk(Some(v)) if self.contents || self.thunks => {
                self.scratch.push(LeanThunk);
                self.field_digests(std::slice::from_ref(v), by_ref)?;
            }
            Node::Thunk(None) if self.thunks => {
                let Some(c) = self.closure_of(o) else {
                    return match node(o) {
                        // (asked for in between)
                        now @ Node::Thunk(Some(_)) => self.node_bytes(o, now, by_ref),
                        _ => None,
                    };
                };
                // (told from one whose value is that function)
                self.scratch.extend_from_slice(&[LeanThunk, 1]);
                self.field_digests(&[c], by_ref)?;
            }
            Node::Ref(v) if self.contents => {
                self.scratch.push(LeanRef);
                self.field_digests(std::slice::from_ref(v), by_ref)?;
            }
            // (a number that's no scalar, by its value: spec 002 FR35)
            Node::Opaque(tag) if tag == LeanMPZ => {
                let (is_below_zero, limbs) = crate::Nat::cast_ref(o).parts()?;
                self.scratch
                    .extend_from_slice(&[LeanMPZ, u8::from(is_below_zero)]);
                for limb in limbs {
                    self.scratch.extend_from_slice(&limb.to_le_bytes());
                }
            }
            Node::Closure { .. } | Node::Thunk(_) | Node::Ref(_) | Node::Opaque(_) => {
                return None;
            }
        }
        Some(())
    }

    /// Pushes each field's digest on the scratch stack.
    fn field_digests(&mut self, fields: &[Obj], by_ref: bool) -> Option<()> {
        for f in fields {
            let d = self.fingerprint_in(f, by_ref)?;
            self.scratch.extend_from_slice(&d.to_le_bytes());
        }
        Some(())
    }

    /// Whether `a` and `b` have the same content, within the budget: compared pair by pair, up to the first that differs.
    /// Which parts of either are one object at several places is no part of that, though [`Walk::diff`] can take it for a
    /// change.
    pub fn same(&mut self, a: &Obj, b: &Obj) -> bool {
        self.differ(a, b).is_none()
    }

    /// Of what kind the first two are, one in `a` and one in `b` at the same place, that differ; none where the two are the same ([`Walk::same`]).
    pub fn differ(&mut self, a: &Obj, b: &Obj) -> Option<&'static str> {
        let mut seen = FxHashSet::default();
        // (what closures hold that the walk was given, one after the other: they can be nested deep)
        let mut later = Vec::new();
        let mut what = self.differ_but(a, b, &mut seen, &mut later);
        while what.is_none()
            && let Some((a, b)) = later.pop()
        {
            what = self.differ_but(&a, &b, &mut seen, &mut later);
        }
        what
    }

    /// [`Walk::differ`], but for what it puts on the list `later`; `seen`: the pairs compared so far.
    fn differ_but(
        &mut self,
        a: &Obj,
        b: &Obj,
        seen: &mut FxHashSet<(usize, usize)>,
        later: &mut Vec<(Obj, Obj)>,
    ) -> Option<&'static str> {
        let mut pairs = vec![(a, b)];
        while let Some((a, b)) = pairs.pop() {
            if a.ptr_eq(b) || !seen.insert((a.addr(), b.addr())) {
                continue;
            }
            if a.is_scalar() || b.is_scalar() {
                return Some("scalars");
            }
            if self.budget == 0 {
                return Some("more objects than are compared");
            }
            self.budget -= 1;
            let (x, y): (&[Obj], &[Obj]) = match self.pair(a, b) {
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
                ) if ta == tb && sa == sb => (fa, fb),
                (Node::Array(fa), Node::Array(fb)) => (fa, fb),
                (Node::Closure { .. }, Node::Closure { .. }) if self.runs => {
                    let its = [a, b].map(|o| self.interpreted(o));
                    let [(fa, ga), (fb, gb)] = its.each_ref().map(what_runs);
                    if fa != fb || ga.len() != gb.len() {
                        return Some("closures");
                    }
                    later.extend(ga.iter().cloned().zip(gb.iter().cloned()));
                    continue;
                }
                (
                    Node::Closure {
                        fun: ga,
                        arity: na,
                        fixed: fa,
                    },
                    Node::Closure {
                        fun: gb,
                        arity: nb,
                        fixed: fb,
                    },
                ) if self.closures && ga == gb && na == nb => (fa, fb),
                (Node::Thunk(Some(va)), Node::Thunk(Some(vb))) if self.thunks => {
                    (std::slice::from_ref(va), std::slice::from_ref(vb))
                }
                (Node::Thunk(None), Node::Thunk(None)) if self.thunks => {
                    if let (Some(ca), Some(cb)) = (self.closure_of(a), self.closure_of(b)) {
                        later.push((ca, cb));
                        continue;
                    }
                    if self.runs && !slean_base::regions::is_read() {
                        // (one of them is running)
                        let _ = (node_in(a, true), node_in(b, true));
                    }
                    if matches!((node(a), node(b)), (Node::Thunk(None), Node::Thunk(None))) {
                        return Some("thunks");
                    }
                    // (asked for in between)
                    seen.remove(&(a.addr(), b.addr()));
                    pairs.push((a, b));
                    continue;
                }
                (
                    Node::ScalarArray { elem: ea, data: da },
                    Node::ScalarArray { elem: eb, data: db },
                ) if ea == eb && da == db => continue,
                (Node::String(sa), Node::String(sb)) if sa == sb => continue,
                (Node::Opaque(x), Node::Opaque(y))
                    if x == LeanMPZ
                        && y == LeanMPZ
                        && crate::Int::cast_ref(a) == crate::Int::cast_ref(b) =>
                {
                    continue;
                }
                (Node::Opaque(_), Node::Opaque(_)) if crate::external::only_remember(a, b) => {
                    continue;
                }
                (Node::Ctor { .. }, Node::Ctor { .. }) => return Some("constructors"),
                (Node::String(_), Node::String(_)) => return Some("strings"),
                (Node::ScalarArray { .. }, Node::ScalarArray { .. }) => {
                    return Some("arrays of scalars");
                }
                (Node::Closure { .. }, Node::Closure { .. }) => return Some("closures"),
                _ => return Some("objects of two kinds, or known by where they lie"),
            };
            if x.len() != y.len() {
                return Some("lengths");
            }
            pairs.extend(x.iter().zip(y));
        }
        None
    }

    /// The closure `o`, or where its function was compiled just in time the interpreter's own that it stands for, kept until the walk is over.
    fn interpreted(&mut self, o: &Obj) -> Obj {
        match crate::states::stands_for(o.addr()) {
            Some(its) => {
                self.read.push(its.clone());
                its
            }
            None => o.clone(),
        }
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
        self.paths.clear();
        self.ref_memo.clear();
        self.index_diff(after, before)?;
        let start = self.scratch.len();
        let d = self.diff_at(after, before);
        self.scratch.truncate(start);
        d
    }

    /// The digest of the reference to the path `p` of [`Walk::paths`]: a node of the diff's
    /// `before`.
    fn path_ref(&mut self, (start, len): (u32, u32)) -> u128 {
        let at = self.scratch.len();
        self.scratch.push(5);
        for i in &self.paths[start as usize..start as usize + len as usize] {
            self.scratch.extend_from_slice(&i.to_le_bytes());
        }
        let d = (self.hash)(&self.scratch[at..]);
        self.scratch.truncate(at);
        d
    }

    /// The diff's first pass: the nodes of `before` around the paths where the two differ,
    /// level by level (a rebalancing moves a subtree from deeper on one path to another path, so
    /// the second pass, depth first, must find it already recorded). Every pair the second pass
    /// walks is a pair of this pass at the same path, so this pass records all it needs. `None`
    /// past the budget, or past 2^32 path entries (an offset cut to 32 bits would name another
    /// node's path).
    fn index_diff(&mut self, after: &Obj, before: &Obj) -> Option<()> {
        // Each pair of a level with its path, a range of `level_paths`.
        let mut level: Vec<(&Obj, &Obj, u32, u32)> = vec![(after, before, 0, 0)];
        let mut level_paths: Vec<u32> = Vec::new();
        let mut path: Vec<u32> = Vec::new();
        while !level.is_empty() {
            // The whole level's `before` nodes first: a node moved to one path is found there even
            // when its old place is on a path later in the level.
            for &(a, b, start, len) in &level {
                if !a.ptr_eq(b) {
                    path.clear();
                    path.extend_from_slice(
                        &level_paths[start as usize..start as usize + len as usize],
                    );
                    self.index_before(b, &mut path, 3)?;
                }
            }
            let mut next = Vec::new();
            let mut next_paths = Vec::new();
            for &(a, b, start, len) in &level {
                if a.ptr_eq(b) || a.is_scalar() || b.is_scalar() {
                    continue;
                }
                if self.before_paths.contains_key(&a.addr()) {
                    continue;
                }
                if self.budget == 0 {
                    return None;
                }
                self.budget -= 1;
                let (fa, fb): (&[Obj], &[Obj]) = match self.pair(a, b) {
                    (Node::Thunk(Some(va)), Node::Thunk(Some(vb))) if self.thunks => {
                        (std::slice::from_ref(va), std::slice::from_ref(vb))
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
                    ) if ta == tb && fa.len() == fb.len() => (fa, fb),
                    (Node::Array(fa), Node::Array(fb)) if fa.len() == fb.len() => (fa, fb),
                    _ => continue,
                };
                for (i, (x, y)) in fa.iter().zip(fb).enumerate() {
                    let at = u32::try_from(next_paths.len()).ok()?;
                    next_paths.extend_from_slice(
                        &level_paths[start as usize..start as usize + len as usize],
                    );
                    next_paths.push(u32::try_from(i).ok()?);
                    next.push((x, y, at, len + 1));
                }
            }
            level = next;
            level_paths = next_paths;
        }
        Some(())
    }

    /// Records `o` (at `path` from the diff's `before`) and the nodes below it as nodes the new
    /// subtrees may reference: through constructors `depth` levels down (a tree's double rotation
    /// moves great-grandchildren), an array's elements only (arrays do not rebalance). `None` past
    /// 2^32 path entries.
    fn index_before(&mut self, o: &Obj, path: &mut Vec<u32>, depth: u8) -> Option<()> {
        if o.is_scalar() {
            return Some(());
        }
        if let std::collections::hash_map::Entry::Vacant(v) = self.before_paths.entry(o.addr()) {
            let start = u32::try_from(self.paths.len()).ok()?;
            self.paths.extend_from_slice(path);
            v.insert((start, u32::try_from(path.len()).ok()?));
        }
        if depth == 0 {
            return Some(());
        }
        let (fields, depth): (&[Obj], u8) = match node_walked(o) {
            Node::Ctor { fields, .. } => (fields, depth - 1),
            Node::Thunk(Some(v)) if self.thunks => (std::slice::from_ref(v), depth - 1),
            Node::Array(fields) => (fields, 0),
            _ => return Some(()),
        };
        for (i, c) in fields.iter().enumerate() {
            path.push(u32::try_from(i).ok()?);
            self.index_before(c, path, depth)?;
            path.pop();
        }
        Some(())
    }

    /// The diff's second pass, depth first: [`Walk::diff`] of `after` against `before`, their
    /// nodes of `before` indexed by the first pass.
    fn diff_at(&mut self, after: &Obj, before: &Obj) -> Option<Option<u128>> {
        if after.ptr_eq(before) {
            return Some(None);
        }
        // A node of `before` met elsewhere along the diff (a pushed list's old spine, a subtree a
        // rebalancing moved) is that node: the reference to its path.
        if let Some(&p) = self.before_paths.get(&after.addr()) {
            return Some(Some(self.path_ref(p)));
        }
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
            let mut v = [0u8; 48];
            for (i, x) in [2u128, f, 0].into_iter().enumerate() {
                v[16 * i..16 * (i + 1)].copy_from_slice(&x.to_le_bytes());
            }
            Some(Some((w.hash)(&v)))
        };
        if after.is_scalar() || before.is_scalar() {
            return whole(self);
        }
        if self.budget == 0 {
            return None;
        }
        self.budget -= 1;
        let (fields_a, fields_b, tag, scalars) = match self.pair(after, before) {
            (Node::Thunk(Some(va)), Node::Thunk(Some(vb))) if self.thunks => (
                std::slice::from_ref(va),
                std::slice::from_ref(vb),
                LeanThunk,
                None,
            ),
            (Node::Thunk(None), Node::Thunk(None)) if self.thunks => {
                return match (self.closure_of(after), self.closure_of(before)) {
                    (Some(ca), Some(cb)) => self.diff_at(&ca, &cb),
                    _ => match (node(after), node(before)) {
                        (Node::Thunk(None), Node::Thunk(None)) => None,
                        // (asked for in between)
                        _ => self.diff_at(after, before),
                    },
                };
            }
            (
                Node::Closure {
                    fun: ga,
                    arity: na,
                    fixed: fa,
                },
                Node::Closure {
                    fun: gb,
                    arity: nb,
                    fixed: fb,
                },
            ) if self.closures && ga == gb && na == nb && fa.len() == fb.len() => {
                (fa, fb, LeanClosure, None)
            }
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
            (Node::Array(fa), Node::Array(fb)) if fa.len() == fb.len() => (fa, fb, LeanArray, None),
            _ => return whole(self),
        };
        // The node's bytes on the scratch stack, after its parent's: 3, its tag, then each field's
        // mark (0 unchanged, 1 and its diff), then its scalars.
        let start = self.scratch.len();
        self.scratch.push(3);
        self.scratch.push(tag);
        let mut changed = false;
        for (fa, fb) in fields_a.iter().zip(fields_b) {
            let d = self.diff_at(fa, fb);
            let Some(d) = d else {
                self.scratch.truncate(start);
                return None;
            };
            match d {
                None => self.scratch.push(0),
                Some(f) => {
                    changed = true;
                    self.scratch.push(1);
                    self.scratch.extend_from_slice(&f.to_le_bytes());
                }
            }
        }
        if let Some((sa, sb)) = scalars {
            changed |= sa != sb;
            self.scratch.extend_from_slice(sa);
        }
        let d = changed.then(|| (self.hash)(&self.scratch[start..]));
        self.scratch.truncate(start);
        Some(d)
    }
}

/// A fixed point of this binary's code, from which [`Walk::closures`] measures closures'
/// functions (absolute addresses move between runs of a position-independent binary).
fn code_anchor() -> usize {
    code_anchor as fn() -> usize as usize
}

/// spec 031 FR90: the entry of a Rust closure without data whose function is `fun` and whose fixed
/// arguments are `fixed` (its trampoline's first fixed argument is the entry's address, a boxed
/// scalar: [`crate::closure`]), as its offset from a fixed point of this binary's code, the same in
/// every run of the binary while the address moves; `None` for any other closure.
pub fn unboxed_entry_offset(fun: usize, fixed: &[Obj]) -> Option<usize> {
    let entry = fixed.first()?.unbox()?;
    crate::closure::is_unboxed_trampoline(fun).then(|| entry.wrapping_sub(code_anchor()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obj::Value;
    use crate::{LArray, LScalarArray, LString};

    fn s(t: &str) -> Obj {
        LString::new(t).into_obj()
    }

    fn pair(a: Obj, b: Obj) -> Obj {
        Obj::new_ctor(1, [a, b], 0).finish()
    }

    fn same(a: &Obj, b: &Obj) -> bool {
        Walk::new(1000).closures().thunks().same(a, b)
    }

    /// spec 031 FR90: digests are structural: equal structures digest equally wherever they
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
        assert!(same(&a, &b));
        assert!(!same(&a, &pair(s("y"), Obj::boxed(3))));
        assert!(!same(&a, &pair(s("x"), Obj::boxed(4))));
        assert!(!same(&with_scalar(7), &with_scalar(8)));
        assert!(!same(&arr(1), &arr(2)));
    }

    /// spec 031 FR90: a digest is BLAKE3 over the node's tag, field count, fields' digests and
    /// scalars (a boxed scalar's over its word), whatever the walk caches or reuses on the way:
    /// digests that outlive a process (proof-cache keys) keep their values.
    #[test]
    fn digests_keep_their_layout() {
        let b3 = |bytes: &[u8]| {
            u128::from_le_bytes(slean_base::hash::digest(bytes)[..16].try_into().unwrap())
        };
        let scalar = |raw: usize| {
            let mut v = Vec::new();
            for x in [1u128, raw as u128, 0] {
                v.extend_from_slice(&x.to_le_bytes());
            }
            b3(&v)
        };
        let mut w = Walk::new(1000);
        // `(3, 3)`: the scalar's digest twice, the second from the walk's cache.
        let o = Obj::new_ctor(1, [Obj::boxed(3), Obj::boxed(3)], 8)
            .u64(0, 9)
            .finish();
        let mut want = vec![1u8, 2];
        want.extend_from_slice(&scalar(7).to_le_bytes());
        want.extend_from_slice(&scalar(7).to_le_bytes());
        want.extend_from_slice(&9u64.to_le_bytes());
        assert_eq!(w.fingerprint(&o), Some(b3(&want)));
        // A node holding it: its fields' bytes popped before its own digest.
        let outer = Obj::new_ctor(0, [o.clone(), s("x")], 0).finish();
        let mut x = vec![LeanString];
        x.extend_from_slice(b"x\0");
        let mut want_outer = vec![0u8, 2];
        want_outer.extend_from_slice(&b3(&want).to_le_bytes());
        want_outer.extend_from_slice(&b3(&x).to_le_bytes());
        assert_eq!(w.fingerprint(&outer), Some(b3(&want_outer)));
        assert_eq!(Walk::new(1000).fingerprint(&outer), Some(b3(&want_outer)));
    }

    /// spec 031 FR90: an in-memory walk digests the same bytes with XXH3-128: structural like the
    /// default walk, apart from its stored digests.
    #[test]
    fn in_memory_digests_are_structural_and_apart() {
        let pair = |a: Obj, b: Obj| Obj::new_ctor(0, [a, b], 0).finish();
        let a = pair(s("x"), Obj::boxed(3));
        let b = pair(s("x"), Obj::boxed(3));
        let c = pair(s("x"), Obj::boxed(4));
        let m = |o: &Obj| Walk::new(1000).in_memory().fingerprint(o);
        assert_eq!(m(&a), m(&b));
        assert_ne!(m(&a), m(&c));
        assert_ne!(m(&a), Walk::new(1000).fingerprint(&a));
        // The boxed scalar 3 is the raw word 7: XXH3 over the layout's bytes.
        let mut v = Vec::new();
        for y in [1u128, 7, 0] {
            v.extend_from_slice(&y.to_le_bytes());
        }
        assert_eq!(
            Walk::new(10).in_memory().fingerprint(&Obj::boxed(3)),
            Some(xxhash_rust::xxh3::xxh3_128(&v))
        );
    }

    /// spec 031 FR90: the mark `ByteArray.markLinear` sets is no part of an array's elements: a
    /// marked array is read to its own end and is the array it was (`markLinear_eq` is `rfl`).
    #[test]
    fn a_marked_array_is_the_array_it_was() {
        fn check<E: crate::sarray::ScalarElem>(elems: &[E]) {
            let marked = || {
                let a = LScalarArray::from_slice(elems).into_obj();
                // SAFETY: a scalar array that this call alone holds.
                unsafe { slean_rt::lean::lean_sarray_mark_linear_core(a.as_raw()) };
                a
            };
            let (plain, m) = (LScalarArray::from_slice(elems).into_obj(), marked());
            let Node::ScalarArray { elem, data } = node(&m) else {
                panic!("a scalar array")
            };
            assert_eq!(elem as usize, size_of::<E>());
            assert_eq!(data.len(), std::mem::size_of_val(elems));
            let digest = |o: &Obj| Walk::new(10).fingerprint(o).unwrap();
            assert_eq!(digest(&m), digest(&plain));
            assert!(same(&m, &plain));
            assert_eq!(
                digest(&pair(marked(), m)),
                digest(&pair(plain.clone(), plain))
            );
        }
        check(&[1u8, 2, 3]);
        check(&[1.5f64, 2.5]);
        check(&[1.5f32]);
    }

    /// spec 017 FR72: an array whose elements an import left until somebody reads them is walked with them: it's what it is once it was
    /// read, and no other one that waits, too.
    #[test]
    fn an_array_that_waits_is_walked_with_its_elements() {
        use crate::{LArray, Persistent};
        static ASKED: AtomicUsize = AtomicUsize::new(0);
        // (each gets how many it has room for, and one more: the room says here which array it is)
        slean_rt::object::set_entries_of(|addr| {
            ASKED.fetch_add(1, Ordering::SeqCst);
            let array = addr as *mut lean_object;
            // SAFETY: an array of `waits`, which is never freed.
            let (array, room): (&LArray<Obj>, usize) = unsafe {
                (
                    crate::ffi::borrow(&array),
                    slean_rt::lean::lean_array_capacity(array),
                )
            };
            let element = |n| Persistent::of(&Obj::boxed(room + n)).unwrap();
            let elements: Vec<_> = (0..room).map(element).collect();
            array.fill(&elements);
        });
        let waits = |room| pair(LArray::<Obj>::to_fill(room).into_obj(), Obj::boxed(0));
        let is = |room: usize| {
            let elements = (0..room).map(|n| Obj::boxed(room + n)).collect();
            pair(LArray::from_vec(elements).into_obj(), Obj::boxed(0))
        };
        let digest = |o: &Obj| Walk::new(100).fingerprint(o).unwrap();
        assert!(!same(&waits(1), &waits(2)));
        assert!(same(&waits(2), &is(2)) && same(&is(3), &waits(3)));
        let once = waits(2);
        assert_eq!([digest(&once), digest(&once)], [digest(&is(2)); 2]);
        assert_ne!(digest(&waits(1)), digest(&waits(2)));
        assert_eq!(Walk::new(100).diff(&waits(2), &is(2)), Some(None));
        assert_ne!(Walk::new(100).diff(&waits(1), &waits(2)), Some(None));
        assert_eq!(ASKED.load(Ordering::SeqCst), 10);
        // An empty one that waits for nothing is what it is, and nobody is asked.
        let empty = || pair(LArray::<Obj>::new().into_obj(), Obj::boxed(0));
        assert!(same(&empty(), &empty()) && !same(&empty(), &waits(1)));
        assert_eq!(ASKED.load(Ordering::SeqCst), 11);
    }

    /// spec 044 FR18: two closures that the interpreter runs are the same by [`Walk::runs`] where they run one declaration on the same arguments, whichever environment each has, and
    /// also where one of them is over the code that was made of it just in time; big numbers are by their value, however deep closures lie in one another.
    #[test]
    fn closures_are_the_same_that_run_the_same() {
        use slean_rt::lean::{lean_alloc_closure, lean_closure_set};
        // (each another code, so that no linker makes one of two)
        extern "C" fn stub() -> usize {
            1
        }
        extern "C" fn compiled() -> usize {
            2
        }
        extern "C" fn another() -> usize {
            3
        }
        let at = |f: extern "C" fn() -> usize| f as *const () as usize;
        let closure = |f: extern "C" fn() -> usize, holds: Vec<Obj>| {
            // SAFETY: a new closure that takes over these; nobody calls it.
            unsafe {
                let c = lean_alloc_closure(at(f) as *mut _, 9, holds.len() as u32);
                for (i, o) in (0..).zip(holds) {
                    lean_closure_set(c, i, o.into_raw());
                }
                Obj::from_raw(c)
            }
        };
        // (the interpreter's own: an environment, options and a declaration)
        let runs = move |env: usize, decl: usize, args: Vec<Obj>| {
            let own = [env, 0, decl].map(Obj::boxed);
            closure(stub, own.into_iter().chain(args).collect())
        };
        crate::states::set_stub_test(|f| {
            if f == stub as *const () as usize {
                3
            } else {
                0
            }
        });
        crate::states::set_stands_for(|c| {
            let c = c as *mut lean_object;
            // SAFETY: a live closure of this test's.
            let c: &Obj = unsafe { crate::ffi::borrow(&c) };
            let Node::Closure { fun, fixed, .. } = node(c) else {
                panic!("a closure")
            };
            // (it stands for one of the environment 1 over the declaration 7)
            let own = [1, 0, 7].map(Obj::boxed).into_iter();
            (fun == compiled as *const () as usize).then(|| {
                let holds: Vec<Obj> = own.chain(fixed.iter().cloned()).collect();
                // SAFETY: as above.
                unsafe {
                    let c = lean_alloc_closure(stub as *const () as *mut _, 9, holds.len() as u32);
                    for (i, o) in (0..).zip(holds) {
                        lean_closure_set(c, i, o.into_raw());
                    }
                    Obj::from_raw(c)
                }
            })
        });
        let same_run = |a: &Obj, b: &Obj| Walk::new(1 << 20).runs().thunks().same(a, b);
        let (one, two) = (runs(1, 7, vec![s("x")]), runs(2, 7, vec![s("x")]));
        assert!(same_run(&one, &two) && !same(&one, &two));
        assert!(!same_run(&one, &runs(1, 8, vec![s("x")])));
        assert!(!same_run(&one, &runs(1, 7, vec![s("y")])));
        assert!(!same_run(&one, &runs(1, 7, vec![s("x"), s("y")])));
        let made = closure(compiled, vec![s("x")]);
        assert!(same_run(&made, &two) && same_run(&two, &made) && !same(&made, &two));
        assert!(!same_run(&closure(compiled, vec![s("y")]), &two));
        assert!(!same_run(&closure(another, vec![s("x")]), &two));
        assert!(same_run(
            &closure(another, vec![one]),
            &closure(another, vec![made])
        ));
        let deep = |last: &str, env| {
            (0..100_000).fold(s(last), |inner, _| {
                pair(runs(env, 7, vec![inner]), Obj::boxed(0))
            })
        };
        assert!(same_run(&deep("x", 1), &deep("x", 2)));
        assert!(!same_run(&deep("x", 1), &deep("y", 1)));
        let number = |below_zero, digits: &[u64]| crate::Int::from_parts(below_zero, digits);
        let number = |below_zero, digits: &[u64]| number(below_zero, digits).as_obj().clone();
        assert!(same(&number(false, &[1, 1]), &number(false, &[1, 1])));
        assert!(!same(&number(false, &[1, 1]), &number(true, &[1, 1])));
        assert!(!same(&number(false, &[1, 1]), &number(false, &[2, 1])));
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
        assert!(Walk::new(61).same(&o, &copy));
        assert_eq!(
            Walk::new(100).fingerprint(&o),
            Walk::new(100).fingerprint(&copy)
        );
    }

    /// spec 043 FR1: which equal parts are one object is no part of what an object is. In the first of these the last two
    /// parts are one, in the second the first two, and they have both objects in common: to a diff that's a change,
    /// whichever comes first.
    #[test]
    fn what_is_one_object_does_not_count() {
        let (n, m) = (s("n"), s("n"));
        let a = pair(n.clone(), pair(m.clone(), m.clone()));
        let b = pair(n.clone(), pair(n, m));
        let changed = |a: &Obj, b: &Obj| Walk::new(100).diff(a, b) != Some(None);
        assert!(changed(&a, &b) && changed(&b, &a));
        assert!(same(&a, &b));
        assert_eq!(
            Walk::new(100).fingerprint(&a),
            Walk::new(100).fingerprint(&b)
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

    /// spec 002 FR35: a number from 2^64 on is known by its value, wherever it lies; another one, or the same below zero, isn't it.
    #[test]
    fn a_big_number_is_known_by_its_value() {
        let of = |o: &Obj| Walk::new(10).fingerprint(o).expect("a number is data");
        let big = |limbs: &[u64]| crate::Nat::from_limbs(limbs).into_obj();
        let (one, again, other) = (big(&[7, 1]), big(&[7, 1]), big(&[8, 1]));
        assert!(!one.is_scalar() && !one.ptr_eq(&again));
        assert_eq!(of(&one), of(&again));
        assert_ne!(of(&one), of(&other));
        assert_ne!(of(&one), of(&big(&[7, 1, 1])));
        let below = crate::Int::from_obj(big(&[7, 1])).neg().into_obj();
        assert_ne!(of(&one), of(&below));
        assert_eq!(of(&pair(one, s("x"))), of(&pair(again, s("x"))));
    }

    /// Objects with an identity only have no digest, and equal only themselves: a closure Rust
    /// made over data of its own captures its function as an external object, which even
    /// [`Walk::contents`] cannot digest.
    #[test]
    fn identities_have_no_digest() {
        let k = 0usize;
        let f = crate::closure::Closure::from_fn(1, move |mut a| a.remove(k)).into_obj();
        assert!(Walk::new(10).fingerprint(&f).is_none());
        assert!(Walk::new(10).contents().fingerprint(&f).is_none());
        assert!(
            Walk::new(10)
                .fingerprint(&pair(f.clone(), s("x")))
                .is_none()
        );
        assert!(same(&f, &f));
        let g = crate::closure::Closure::from_fn(1, move |mut a| a.remove(k)).into_obj();
        assert!(!same(&f, &g));
    }

    /// spec 044 FR19: two objects are the same whatever a value within them remembers of what it was asked. Any other external object is another one than each but itself: who compares what
    /// two sessions have finds it.
    #[test]
    fn what_only_remembers_is_no_difference() {
        use crate::external::{ExternalClass, ExternalValue};
        struct Asked(#[allow(dead_code)] u64);
        impl ExternalValue for Asked {
            const ONLY_REMEMBERS: bool = true;
        }
        struct Lock(#[allow(dead_code)] u64);
        impl ExternalValue for Lock {}
        let asked = |n| ExternalClass::<Asked>::of().wrap(Asked(n));
        let lock = |n| ExternalClass::<Lock>::of().wrap(Lock(n));
        assert!(same(&pair(asked(1), s("x")), &pair(asked(2), s("x"))));
        assert!(!same(&pair(asked(1), s("x")), &pair(asked(1), s("y"))));
        let its = lock(1);
        assert!(same(&pair(its.clone(), s("x")), &pair(its, s("x"))));
        assert!(!same(&lock(1), &lock(1)));
        assert!(!same(&asked(1), &lock(1)) && !same(&lock(1), &asked(1)));
        assert!(!same(&asked(1), &s("x")) && !same(&Obj::boxed(1), &asked(1)));
    }

    /// spec 031 FR90: a Rust closure without data digests, under `closures()`, by its entry (an
    /// offset in the binary, as a compiled function's) and its captures: equal for two closures
    /// of one function over equal captures, different for another function or other captures.
    #[test]
    fn closures_without_data_digest_by_their_entry() {
        use crate::closure::Closure;
        fn first(x: Obj) -> Obj {
            Closure::from_fn_with(vec![x], 1, |caps, _| caps[0].clone()).into_obj()
        }
        fn arg(x: Obj) -> Obj {
            Closure::from_fn_with(vec![x], 1, |_, args| args[0].clone()).into_obj()
        }
        let fp = |o: &Obj| Walk::new(100).closures().fingerprint(o);
        let a = first(s("x"));
        assert!(fp(&a).is_some());
        assert_eq!(fp(&a), fp(&first(s("x"))));
        assert_ne!(fp(&a), fp(&arg(s("x"))));
        assert_ne!(fp(&a), fp(&first(s("y"))));
        assert!(same(&a, &first(s("x"))));
        assert!(!same(&a, &arg(s("x"))) && !same(&a, &first(s("y"))));
    }

    /// spec 031 FR90: a state's diff is empty when nothing changed and digests what changed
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

    /// The diffs of a few shapes of change, each as the hex of its digest (default and in-memory
    /// walks), for [`diffs_keep_their_digests`].
    fn diff_samples() -> Vec<String> {
        let node = |tag: u8, a: Obj, b: Obj| Obj::new_ctor(tag, [a, b], 8).u64(0, 7).finish();
        let (x, y, z) = (s("x"), s("y"), s("z"));
        let arr = |v: Vec<Obj>| crate::LArray::from_vec(v).into_obj();
        let leaf_a = pair(s("p"), Obj::boxed(1));
        let leaf_b = pair(s("q"), Obj::boxed(2));
        let leaf_c = pair(s("r"), Obj::boxed(3));
        let cases: Vec<(Obj, Obj)> = vec![
            // A changed scalar field two levels down.
            (
                pair(x.clone(), pair(y.clone(), Obj::boxed(4))),
                pair(x.clone(), pair(y.clone(), Obj::boxed(3))),
            ),
            // A list pushed onto: the old list is the new tail.
            (
                pair(z.clone(), pair(x.clone(), pair(y.clone(), Obj::boxed(0)))),
                pair(x.clone(), pair(y.clone(), Obj::boxed(0))),
            ),
            // A rotation: the same three subtrees, rebalanced.
            (
                node(0, leaf_a.clone(), node(0, leaf_b.clone(), leaf_c.clone())),
                node(0, node(0, leaf_a.clone(), leaf_b.clone()), leaf_c.clone()),
            ),
            // An array with one element changed and one appended (different lengths).
            (
                arr(vec![x.clone(), s("w"), z.clone()]),
                arr(vec![x.clone(), y.clone(), z.clone()]),
            ),
            (
                arr(vec![x.clone(), y.clone(), z.clone(), s("v")]),
                arr(vec![x.clone(), y.clone(), z.clone()]),
            ),
            // A leaf rebuilt with the same content, and a different tag.
            (pair(s("x"), Obj::boxed(1)), pair(x.clone(), Obj::boxed(1))),
            (node(2, x.clone(), y.clone()), node(0, x.clone(), y.clone())),
        ];
        let mut out = Vec::new();
        for (after, before) in &cases {
            for w in [Walk::new(1000), Walk::new(1000).in_memory()] {
                let mut w = w;
                out.push(match w.diff(after, before) {
                    None => "none".to_string(),
                    Some(None) => "same".to_string(),
                    Some(Some(d)) => format!("{d:032x}"),
                });
            }
        }
        out
    }

    /// spec 031 FR90: a diff's digest depends only on the two states (the walk's caches, reuse and
    /// traversal order never show).
    #[test]
    fn diffs_keep_their_digests() {
        let got = diff_samples();
        let want = [
            "a38fa70da049b1616d3f788eccfc4101",
            "6708834359923772db96a5aec2f590e0",
            "5b4712ef823f92df360953f1a1d6f51b",
            "765ae1f9f11e6b299f34f29c9d079a9e",
            "769aeb5d5d44dca410dcd3185cbf2963",
            "9b5a149f1e9cc55ecafd7d01a1f84411",
            "3105cf2353d0d46744b64afd47068b56",
            "0cd1e0dfdca6711d278430f1cf09afe7",
            "b2c0261f6dcc8b34377107e5083803ff",
            "5c36cce2686a467eeb17b05c9761a4c5",
            "same",
            "same",
            "0a899e1a9f137c2ec2a02a5e9a8a2a88",
            "12ab6aa958abb3c3c4bed5a1b7abeed8",
        ];
        assert_eq!(got, want);
        // A reused walk diffs as a new one.
        let mut w = Walk::new(1000).in_memory();
        for _ in 0..2 {
            w.reset(1000);
            let (a, b) = (pair(s("x"), Obj::boxed(4)), pair(s("x"), Obj::boxed(3)));
            assert_eq!(w.diff(&a, &b), Walk::new(1000).in_memory().diff(&a, &b));
        }
    }

    /// spec 043 FR28: a thunk that nobody has asked is told by the function that it would run, and stays unasked; one is
    /// asked where its counterpart has been, and only that.
    #[test]
    fn a_thunk_is_not_asked() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static ASKED: AtomicUsize = AtomicUsize::new(0);
        let thunk = |what: &str| {
            let run = crate::closure::Closure::from_fn_with(vec![s(what)], 1, |held, _| {
                ASKED.fetch_add(1, Ordering::Relaxed);
                held[0].clone()
            });
            // SAFETY: the closure takes the unit that a thunk's is given.
            unsafe { Obj::from_raw(slean_rt::lean::lean_mk_thunk(run.into_obj().into_raw())) }
        };
        let walk = || Walk::new(1000).in_memory().closures().thunks();
        let (a, b, other) = (thunk("a"), thunk("a"), thunk("other"));
        assert_eq!(walk().fingerprint(&a), walk().fingerprint(&b));
        assert_ne!(walk().fingerprint(&a), walk().fingerprint(&other));
        assert_eq!(walk().diff(&a, &b), Some(None));
        assert!(matches!(walk().diff(&a, &other), Some(Some(_))));
        assert!(same(&a, &b) && !same(&a, &other));
        assert_eq!(ASKED.load(Ordering::Relaxed), 0);
        let get = |t: &Obj| {
            crate::LThunk::<LString>::cast_ref(t)
                .get()
                .as_str()
                .to_string()
        };
        assert_eq!(get(&a), "a");
        // (nor there while every free of a region waits for this thread: spec 003 FR17)
        let held_up = slean_base::regions::reading(|| walk().diff(&a, &b));
        assert!(!matches!(held_up, Some(None)));
        assert_eq!(ASKED.load(Ordering::Relaxed), 1);
        assert_eq!(walk().diff(&a, &b), Some(None));
        assert_eq!(ASKED.load(Ordering::Relaxed), 2);
        assert_eq!(walk().fingerprint(&a), walk().fingerprint(&b));
        assert!(matches!(walk().diff(&a, &other), Some(Some(_))));
        assert_eq!(ASKED.load(Ordering::Relaxed), 3);
        assert!(thunk_closure_shared(&a).is_none() && thunk_closure_shared(&thunk("c")).is_some());
        // one whose value is a function, and one that would run that function
        let run = thunk_closure_shared(&b).is_none().then(|| thunk("f"));
        let f = thunk_closure_shared(run.as_ref().expect("b was asked")).expect("its closure");
        // SAFETY: the thunk owns the reference it's given: its value, or the closure that it would run.
        let (of, would_run) = unsafe {
            let own = || f.clone().into_raw();
            (
                Obj::from_raw(slean_rt::lean::lean_thunk_pure(own())),
                Obj::from_raw(slean_rt::lean::lean_mk_thunk(own())),
            )
        };
        assert_ne!(walk().fingerprint(&of), walk().fingerprint(&would_run));
    }

    /// spec 043 FR28: nor does a walk wait for a thunk that another thread is running: it has no digest until that ends. (But for one that compares two imports' states with
    /// `SLEAN_DEBUG=recheck`: spec 044 FR18.)
    #[test]
    fn a_thunk_that_runs_is_not_waited_for() {
        use std::sync::{Arc, Barrier};
        let (starts, ends) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
        let (s1, e1) = (starts.clone(), ends.clone());
        let run = crate::closure::Closure::from_fn(1, move |_| {
            s1.wait();
            e1.wait();
            s("its value")
        });
        // SAFETY: the closure takes the unit that a thunk's is given.
        let thunk =
            |run: Obj| unsafe { Obj::from_raw(slean_rt::lean::lean_mk_thunk(run.into_raw())) };
        let runs = crate::Shared::new(thunk(run.into_obj()));
        let other = thunk(crate::closure::Closure::from_fn(1, |_| s("its value")).into_obj());
        let third = thunk(crate::closure::Closure::from_fn(1, |_| s("its value")).into_obj());
        let third = crate::Shared::new(third);
        let walk = || Walk::new(1000).in_memory().closures().thunks();
        let get = |t: &Obj| {
            crate::LThunk::<LString>::cast_ref(t)
                .get()
                .as_str()
                .to_string()
        };
        let (closure, digest, unasked, asked, from) = slean_base::sync::scope(|scope| {
            scope.spawn(|| get(runs.get()));
            starts.wait();
            let closure = thunk_closure_shared(runs.get());
            let digest = walk().fingerprint(runs.get());
            let unasked = walk().diff(runs.get(), &other);
            let value = get(&other);
            assert_eq!(value, "its value");
            let (asked, from) = (
                walk().diff(runs.get(), &other),
                walk().diff(&other, runs.get()),
            );
            assert!(!same(runs.get(), &other) && !same(&other, runs.get()));
            let waits = |a: &crate::Shared<Obj>, b: &crate::Shared<Obj>| {
                Walk::new(1000).runs().thunks().differ(a.get(), b.get())
            };
            let [one, two] =
                [[&runs, &third], [&third, &runs]].map(|[a, b]| scope.spawn(move || waits(a, b)));
            std::thread::sleep(std::time::Duration::from_millis(20));
            ends.wait();
            assert_eq!([one, two].map(|it| it.join().unwrap()), [None, None]);
            (closure.is_none(), digest, unasked, asked, from)
        });
        assert_eq!((closure, digest, unasked, asked), (true, None, None, None));
        assert!(same(runs.get(), &other), "it has ended by now");
        assert!(
            matches!(from, Some(Some(_))),
            "it isn't known to be the same"
        );
        assert_eq!(walk().fingerprint(runs.get()), walk().fingerprint(&other));
        assert_eq!(walk().diff(runs.get(), &other), Some(None));
    }
}
