//! [`Shared`] and [`Persistent`]: the only ways a Lean value crosses threads (SAFETY.md §3,
//! spec 003 FR8). An [`Obj`] is not `Send`: its reference count may be a plain integer that
//! only its own thread may touch.

use crate::obj::{Obj, Value};
use slean_rt::lean::{lean_mark_mt, lean_object};
use std::marker::PhantomData;

/// A Lean value marked multi-threaded, so it can be sent to other threads and shared between
/// them. [`Shared::new`] marks every object it reaches multi-threaded, as Lean does for a task's
/// closure: from then on their reference counts are atomic. [`Shared::get`] borrows the value,
/// and [`Shared::into_inner`] gives the thread holding it an ordinary owned value.
///
/// Lean values are immutable except through `make_mut`, which updates an object in place only
/// when its handle holds the object's only reference; an object reachable from a value another
/// thread holds or borrows has more than one (the path from that value holds one), so no thread
/// can see another one's update.
///
/// An [`Obj`] or a typed handle can't be sent to another thread without it:
///
/// ```compile_fail
/// let o = lean_obj::Obj::boxed(1);
/// std::thread::spawn(move || drop(o));
/// ```
///
/// ```ignore
/// let s = lean_obj::Shared::new(lean_obj::LString::new("shared"));
/// let t = s.clone();
/// let n = std::thread::spawn(move || t.get().as_str().len()).join().unwrap();
/// assert_eq!(n, 6);
/// ```
#[repr(transparent)]
pub struct Shared<T: Value> {
    v: T,
}

// SAFETY: after `Shared::new`, every object reachable from `v` is multi-threaded (atomic counts)
// or persistent (counts never touched), so `Clone`, `Drop` and `into_inner` are sound on any
// thread; borrowed reads only see immutable data, since an in-place update of a multi-threaded
// object needs its only reference (`make_mut`), and every object reachable from `v` has one more
// while `v` lives (the path from `v` holds it).
unsafe impl<T: Value> Send for Shared<T> {}
// SAFETY: as for `Send`: `&Shared<T>` only allows reads and atomic retains.
unsafe impl<T: Value> Sync for Shared<T> {}

impl<T: Value> Shared<T> {
    /// Marks the value's object graph multi-threaded (`lean_mark_mt`; nothing for a scalar, and
    /// objects already multi-threaded or persistent are left as they are).
    pub fn new(v: T) -> Shared<T> {
        let o = v.as_obj();
        if !o.is_scalar() {
            // SAFETY: `o` is a valid object that `v` owns a reference to; marking its graph
            // multi-threaded only changes how the counts are represented and updated, and every
            // other handle on this thread keeps working through the atomic path.
            unsafe { lean_mark_mt(o.as_raw()) }
        }
        Shared { v }
    }

    /// The value, borrowed.
    pub fn get(&self) -> &T {
        &self.v
    }

    /// The value, owned by the thread that holds this handle.
    pub fn into_inner(self) -> T {
        self.v
    }
}

impl<T: Value> Clone for Shared<T> {
    /// An atomic retain.
    fn clone(&self) -> Self {
        Shared { v: self.v.clone() }
    }
}

/// A Lean value with reference count 0: an object from an .olean region or an image, a value
/// marked persistent (such as a [`crate::LeanStatic`]), or a scalar. Such an object is never
/// counted and never freed, so a `Persistent` is `Copy`, `Send` and `Sync` and costs nothing to
/// share, for read-only parallel work such as kernel checking.
///
/// ```ignore
/// let fresh = lean_obj::LString::new("fresh");
/// assert!(lean_obj::Persistent::of(&fresh).is_none());
/// let scalar = lean_obj::Obj::boxed(7);
/// let p = lean_obj::Persistent::of(&scalar).unwrap();
/// assert_eq!(std::thread::spawn(move || p.get().unbox()).join().unwrap(), Some(7));
/// ```
#[repr(transparent)]
pub struct Persistent<T: Value> {
    ptr: *mut lean_object,
    _t: PhantomData<fn() -> T>,
}

// SAFETY: the object (or scalar) is immutable and lives until the process exits: its count is 0, or
// the sticky one, which retains and releases never bring back to one that frees it, and `make_mut`
// on it copies.
unsafe impl<T: Value> Send for Persistent<T> {}
// SAFETY: as for `Send`: only reads.
unsafe impl<T: Value> Sync for Persistent<T> {}

impl<T: Value> Clone for Persistent<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: Value> Copy for Persistent<T> {}

impl<T: Value> Persistent<T> {
    /// `Some` when `v` is a scalar or an object never freed: a persistent one (count 0), or one other
    /// threads held when it was marked (the sticky count, spec 010 FR26). Ask it of the object this
    /// thread marked: of a part of it, another thread's marking may be on its way there.
    pub fn of(v: &T) -> Option<Persistent<T>> {
        let o = v.as_obj();
        // (what isn't there until somebody reads it is never freed from then on: nobody reads it for that)
        // SAFETY: `o` is a valid object (checked not scalar), whose header is readable.
        let persistent = o.is_scalar()
            || slean_os::late::is_late(o.addr())
            || unsafe { slean_rt::object::is_kept(o.as_raw()) };
        persistent.then(|| Persistent {
            ptr: o.as_raw(),
            _t: PhantomData,
        })
    }

    /// The value at `ptr`, which is made when somebody first reads there (spec 017 FR83): nobody does so here.
    ///
    /// # Safety
    /// From the first read on there's an object at `ptr` that is a `T`, with a count of 0, for as long as the process lives.
    pub unsafe fn late(ptr: *mut lean_object) -> Persistent<T> {
        Persistent {
            ptr,
            _t: PhantomData,
        }
    }

    /// The same object as a `U`.
    pub fn cast<U: Value>(&self) -> Persistent<U> {
        Persistent {
            ptr: self.ptr,
            _t: PhantomData,
        }
    }

    /// The value, borrowed.
    pub fn get(&self) -> &T {
        // SAFETY: `T` is `repr(transparent)` over `Obj`, which is `repr(transparent)` over the
        // pointer; borrowing it as an `Obj` takes no reference, and the object is never freed.
        T::cast_ref(unsafe { &*(&self.ptr as *const *mut lean_object as *const Obj) })
    }

    /// An owned copy of the value: retaining a persistent object is free. (One that isn't there until somebody reads it isn't read for that.)
    pub fn to_owned(&self) -> T {
        T::from_obj(self.get().as_obj().clone_unread())
    }
}

/// A slot a persistent value is stored into once, by whichever thread comes first, and read by
/// any thread: one atomic pointer (spec 017 FR58: the memo tables the threads building an import's
/// closure ahead share).
/// A store is one compare-and-swap and a read one load, where a `OnceLock<Persistent<T>>` takes
/// twice the space and runs its `Once` (three atomics) at every store: a Mathlib import's build
/// threads spent a fifth of their time there.
pub struct PersistentCell<T: Value> {
    ptr: std::sync::atomic::AtomicPtr<lean_object>,
    _t: PhantomData<fn() -> T>,
}

impl<T: Value> Default for PersistentCell<T> {
    fn default() -> Self {
        PersistentCell {
            ptr: std::sync::atomic::AtomicPtr::new(std::ptr::null_mut()),
            _t: PhantomData,
        }
    }
}

impl<T: Value> PersistentCell<T> {
    /// The value stored, if any.
    pub fn get(&self) -> Option<Persistent<T>> {
        // A scalar or an object pointer is never null: null is the empty slot.
        let ptr = self.ptr.load(std::sync::atomic::Ordering::Acquire);
        (!ptr.is_null()).then_some(Persistent {
            ptr,
            _t: PhantomData,
        })
    }

    /// The value stored, if any, where it's stored: it stays there. (For a cell into which nobody stores any more. A store into one that has a value changes nothing, but ThreadSanitizer takes
    /// it for a write beside whoever reads the value there. Who can't rule one out asks [`PersistentCell::get`].)
    pub fn stored(&self) -> Option<&Persistent<T>> {
        self.get()?;
        // SAFETY: a `Persistent` is its pointer, as an `AtomicPtr` is, and nobody writes to a cell that holds one.
        Some(unsafe { &*(&raw const self.ptr).cast::<Persistent<T>>() })
    }

    /// Stores `v` unless a value is stored already, and returns the value stored now (another
    /// thread's when it stored first).
    pub fn set(&self, v: Persistent<T>) -> Persistent<T> {
        use std::sync::atomic::Ordering;
        match self.ptr.compare_exchange(
            std::ptr::null_mut(),
            v.ptr,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => v,
            Err(ptr) => Persistent {
                ptr,
                _t: PhantomData,
            },
        }
    }
}

/// A table of [`PersistentCell`]s that threads share (spec 017 FR58). Its cells are made when somebody first stores into one of those that lie together (spec 010 FR23): a process has nine
/// tables of each module's own file that it reads, ten of a library's, one file with a hundred million rows or ten thousand with a few hundred each, and hardly ever stores into all of one.
pub struct PersistentTable<T: Value> {
    /// Null, or the first of so many cells ([`PersistentTable::bits`]), which stay as long as the table.
    chunks: Box<[std::sync::atomic::AtomicPtr<PersistentCell<T>>]>,
    len: usize,
    /// `1 << bits` cells lie together: about as many as there are chunks, but 64 at least and no more than fill 4 KiB, since those beside a cell are seldom stored into.
    bits: u32,
    /// Whether it stays as long as the process: then so do its chunks, whoever makes one ([`slean_base::mem::for_the_process`]).
    stays: bool,
}

impl<T: Value> PersistentTable<T> {
    /// `len` empty cells.
    pub fn new(len: usize) -> PersistentTable<T> {
        let bits = (len.max(1).ilog2() / 2).clamp(6, 9);
        let none = || std::sync::atomic::AtomicPtr::new(std::ptr::null_mut());
        PersistentTable {
            // (each is written here: a page that's read before it's written is another one from then on, and all processors that run a thread of this process hear of it)
            chunks: std::iter::repeat_with(none)
                .take(len.div_ceil(1 << bits))
                .collect(),
            len,
            bits,
            stays: slean_base::mem::is_for_the_process(),
        }
    }

    /// How many cells it has.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it has none.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// How many chunks its cells are in.
    pub fn chunks(&self) -> usize {
        self.chunks.len()
    }

    /// The cells of the chunk `at`, if it was made.
    #[inline(always)]
    fn chunk(&self, at: usize) -> Option<&[PersistentCell<T>]> {
        let first = self
            .chunks
            .get(at)?
            .load(std::sync::atomic::Ordering::Acquire);
        // SAFETY: a chunk that was whole before its pointer was stored, and that goes with the table.
        (!first.is_null()).then(|| unsafe { std::slice::from_raw_parts(first, 1 << self.bits) })
    }

    /// Which chunk the cell `i` is in, and its place there.
    #[inline(always)]
    fn place(&self, i: usize) -> (usize, usize) {
        (i >> self.bits, i & ((1 << self.bits) - 1))
    }

    /// The value cell `i` holds, if one was stored.
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<Persistent<T>> {
        let (chunk, at) = self.place(i);
        self.chunk(chunk)?[at].get()
    }

    /// The value cell `i` holds, where it's stored.
    pub fn stored(&self, i: usize) -> Option<&Persistent<T>> {
        let (chunk, at) = self.place(i);
        self.chunk(chunk)?[at].stored()
    }

    /// Stores `v` into cell `i` unless it holds a value, and returns the value it holds now
    /// (another thread's when it stored first); `None` for a cell past the table.
    pub fn set(&self, i: usize, v: Persistent<T>) -> Option<Persistent<T>> {
        if i >= self.len {
            return None;
        }
        let (chunk, at) = self.place(i);
        let chunk = self.chunk(chunk).unwrap_or_else(|| self.make(chunk));
        Some(chunk[at].set(v))
    }

    /// The chunk `at`, made now, or by another thread meanwhile.
    #[cold]
    fn make(&self, at: usize) -> &[PersistentCell<T>] {
        use std::sync::atomic::Ordering::{AcqRel, Acquire};
        let new = || -> Box<[PersistentCell<T>]> {
            let empty = std::iter::repeat_with(PersistentCell::default);
            empty.take(1 << self.bits).collect()
        };
        let new = Box::into_raw(match self.stays {
            true => slean_base::mem::for_the_process(new),
            false => new(),
        });
        let made =
            self.chunks[at].compare_exchange(std::ptr::null_mut(), new.cast(), AcqRel, Acquire);
        if made.is_err() {
            // SAFETY: the box made above, which nobody else has seen.
            drop(unsafe { Box::from_raw(new) });
        }
        self.chunk(at).expect("it was made")
    }

    /// `f(i, value)` for each value the cells of the chunks `chunks` hold.
    #[inline]
    pub fn for_each_stored(
        &self,
        chunks: std::ops::Range<usize>,
        mut f: impl FnMut(usize, Persistent<T>),
    ) {
        for at in chunks {
            for (i, cell) in self.chunk(at).into_iter().flatten().enumerate() {
                if let Some(v) = cell.get() {
                    f((at << self.bits) + i, v);
                }
            }
        }
    }
}

impl<T: Value> Drop for PersistentTable<T> {
    fn drop(&mut self) {
        for chunk in &mut self.chunks {
            let first = *chunk.get_mut();
            if !first.is_null() {
                let all = std::ptr::slice_from_raw_parts_mut(first, 1 << self.bits);
                // SAFETY: a box of `make`, which nobody has any more: whoever had something of it had borrowed the table.
                drop(unsafe { Box::from_raw(all) });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LString;

    // Lean's `Init` is not linked into unit tests, and the runtime's panic path needs this symbol.
    #[unsafe(no_mangle)]
    extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
        slean_rt::lean::lean_box(0)
    }

    /// spec 003 FR20: of the values eight threads store into one cell at once, the first stays:
    /// every thread gets it back, and the cell gives it from then on (an empty cell gives none).
    #[test]
    fn a_persistent_cell_keeps_the_first_value_stored() {
        let cell = std::sync::Arc::new(PersistentCell::<LString>::default());
        assert!(cell.get().is_none(), "an empty cell holds nothing");
        let threads: Vec<_> = (0..8)
            .map(|i| {
                let cell = cell.clone();
                slean_base::thread::spawn(move || {
                    let v = LString::new(&format!("value {i}"));
                    v.as_obj().mark_persistent();
                    let p = Persistent::of(&v).expect("a persistent value");
                    cell.set(p).get().as_str().to_string()
                })
            })
            .collect();
        let got: Vec<String> = threads.into_iter().map(|t| t.join().unwrap()).collect();
        let kept = cell
            .get()
            .expect("a value stored")
            .get()
            .as_str()
            .to_string();
        assert!(got.iter().all(|g| *g == kept), "{got:?} all {kept}");
    }

    /// spec 017 FR58, spec 010 FR23: a table's cell gives the first value stored into it, by
    /// whichever of eight threads storing at once; a cell no value was stored into gives none, and
    /// cells are there only beside one that was stored into; each value stored is listed by
    /// its chunk once.
    #[test]
    fn a_persistent_table_makes_only_chunks_stored_into() {
        const CHUNK: usize = 64;
        let n = 3 * CHUNK + 5;
        let table = std::sync::Arc::new(PersistentTable::<LString>::new(n));
        assert_eq!((table.len(), table.chunks()), (n, 4));
        let rows = [0, 1, 2 * CHUNK + 7, n - 1];
        let threads: Vec<_> = (0..8)
            .map(|t| {
                let table = table.clone();
                slean_base::thread::spawn(move || {
                    rows.map(|i| {
                        let v = LString::new(&format!("{i} from {t}"));
                        v.as_obj().mark_persistent();
                        let p = Persistent::of(&v).expect("a persistent value");
                        table
                            .set(i, p)
                            .expect("a cell of the table")
                            .get()
                            .as_str()
                            .to_string()
                    })
                })
            })
            .collect();
        let got: Vec<[String; 4]> = threads.into_iter().map(|t| t.join().unwrap()).collect();
        for (k, &i) in rows.iter().enumerate() {
            let kept = table
                .get(i)
                .expect("a value stored")
                .get()
                .as_str()
                .to_string();
            assert!(got.iter().all(|g| g[k] == kept), "row {i}: {kept}");
        }
        assert!(table.get(2).is_none() && table.get(CHUNK).is_none());
        let there = [0, 1, 2, 3, 4].map(|at| table.chunk(at).is_some());
        assert_eq!(there, [true, false, true, true, false]);
        let past = LString::new("past");
        past.as_obj().mark_persistent();
        for i in [n, 4 * CHUNK, usize::MAX] {
            let past = Persistent::of(&past).expect("persistent");
            assert!(table.set(i, past).is_none() && table.get(i).is_none());
        }
        let mut listed = Vec::new();
        table.for_each_stored(0..table.chunks(), |i, _| listed.push(i));
        assert_eq!(listed, rows);
        listed.clear();
        table.for_each_stored(1..3, |i, _| listed.push(i));
        assert_eq!(listed, rows[2..3]);
        // (a large one's chunks have more cells, and none has more than fill 4 KiB)
        for (len, chunks) in [
            (0, 0),
            (1, 1),
            (1 << 14, 128),
            (1 << 18, 512),
            (100_000_000, 195_313),
        ] {
            assert_eq!(PersistentTable::<LString>::new(len).chunks(), chunks);
        }
    }

    /// spec 003 FR8: a shared value crosses threads with balanced counts: a thousand clones
    /// dropped on eight threads leave one owner, which can still read and update it.
    #[test]
    fn shared_values_cross_threads_with_balanced_counts() {
        let s = Shared::new(LString::new("crossing"));
        let threads: Vec<_> = (0..8)
            .map(|_| {
                let clones: Vec<Shared<LString>> = (0..125).map(|_| s.clone()).collect();
                slean_base::thread::spawn(move || {
                    for c in clones {
                        assert_eq!(c.get().as_str(), "crossing");
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        let o = s.into_inner().into_obj();
        // the only reference left is ours: a multi-threaded object is never exclusive, but it
        // is not shared either
        assert!(!o.is_exclusive());
        assert_eq!(o.rc(), -1);
    }

    /// spec 003 FR13: a closure's captured Lean values are its own fixed arguments, so marking the
    /// closure multi-threaded marks them too (a `Closure::from_fn` capture inside the boxed Rust
    /// function is out of `lean_mark_mt`'s reach).
    #[test]
    fn closure_captures_are_marked_with_the_closure() {
        use crate::closure::Closure;
        let cap = LString::new("captured").into_obj();
        let probe = cap.clone();
        let c = Closure::from_fn_with(vec![cap], 1, |caps, _args| caps[0].clone());
        assert!(rc(&probe) > 0, "a fresh capture is single-threaded");
        let s = Shared::new(c);
        assert!(
            rc(&probe) < 0,
            "the capture is marked multi-threaded with the closure"
        );
        drop(s);
    }

    /// Whether `c` is a zero-sized closure's Lean closure: its first fixed argument is the boxed
    /// address of its entry, not the external object owning a boxed function.
    fn is_unboxed(c: &crate::closure::Closure) -> bool {
        match crate::graph::node(c.as_obj()) {
            crate::graph::Node::Closure { fixed, .. } => fixed[0].is_scalar(),
            _ => false,
        }
    }

    /// spec 003 FR13: a function with no data of its own (a closure capturing nothing, or only a
    /// function item) makes one Lean closure object, over its captures; applied to its captures
    /// and then its arguments, partially applied or not, from 1 to 14 of them together, it leaves
    /// the captures' counts balanced. A function with data is boxed, and applies the same way.
    #[test]
    fn functions_without_data_make_one_closure_object() {
        use crate::closure::Closure;
        fn list(caps: &[Obj], args: &[Obj]) -> Obj {
            let mut s = String::new();
            for o in caps.iter().chain(args) {
                match o.unbox() {
                    Some(n) => s.push_str(&n.to_string()),
                    None => s.push_str(LString::cast_ref(o).as_str()),
                }
                s.push(',');
            }
            LString::new(&s).into_obj()
        }
        let cap = LString::new("c").into_obj();
        let probe = cap.clone();
        let c = Closure::from_fn_with(vec![cap, Obj::boxed(7)], 2, |caps, args| list(caps, &args));
        assert!(is_unboxed(&c), "a closure capturing nothing is not boxed");
        let r = c.apply2(Obj::boxed(1), LString::new("a").into_obj());
        assert_eq!(LString::from_obj(r).as_str(), "c,7,1,a,");
        let p = Closure::from_obj(c.apply1(Obj::boxed(2)));
        assert_eq!(
            LString::from_obj(p.apply1(Obj::boxed(3))).as_str(),
            "c,7,2,3,"
        );
        drop((c, p));
        assert_eq!(rc(&probe), 1, "the capture's references are balanced");
        // a function item captured: still no data
        let item = list;
        let c = Closure::from_fn_with(vec![], 1, move |caps, args| item(caps, &args));
        assert!(is_unboxed(&c));
        assert_eq!(LString::from_obj(c.apply1(Obj::boxed(4))).as_str(), "4,");
        // `from_fn`: 1 and 14 arguments
        let one = Closure::from_fn(1, |args| Obj::boxed(args.len()));
        assert!(is_unboxed(&one));
        assert_eq!(one.apply1(Obj::boxed(0)).unbox(), Some(1));
        let most = Closure::from_fn_with(vec![Obj::boxed(0), Obj::boxed(0)], 12, |caps, args| {
            Obj::boxed(100 * caps.len() + args.len())
        });
        assert!(is_unboxed(&most));
        assert_eq!(
            most.apply((0..12).map(Obj::boxed).collect()).unbox(),
            Some(212)
        );
        // 15 captures and arguments, or data of its own: boxed, the same results
        let boxed = Closure::from_fn_with(vec![Obj::boxed(0)], 14, |caps, args| {
            Obj::boxed(100 * caps.len() + args.len())
        });
        assert!(!is_unboxed(&boxed));
        assert_eq!(
            boxed.apply((0..14).map(Obj::boxed).collect()).unbox(),
            Some(114)
        );
        let k = 1000usize;
        let data = Closure::from_fn_with(vec![Obj::boxed(5)], 1, move |caps, args| {
            Obj::boxed(k + caps[0].unbox().unwrap() + args[0].unbox().unwrap())
        });
        assert!(!is_unboxed(&data), "a closure with data is boxed");
        assert_eq!(data.apply1(Obj::boxed(6)).unbox(), Some(1011));
    }

    /// spec 003 FR13: a zero-sized closure's captures are marked with its Lean closure, and eight
    /// threads applying it 100,000 times each leave them with balanced counts.
    #[test]
    fn unboxed_closure_captures_cross_threads_with_balanced_counts() {
        use crate::closure::Closure;
        let cap = LString::new("captured").into_obj();
        let probe = cap.clone();
        let c = Closure::from_fn_with(vec![cap], 1, |caps, _args| caps[0].clone());
        assert!(is_unboxed(&c));
        let c = Shared::new(c);
        assert!(
            rc(&probe) < 0,
            "the capture is marked multi-threaded with the closure"
        );
        let threads: Vec<_> = (0..8)
            .map(|_| {
                let c = c.clone();
                slean_base::thread::spawn(move || {
                    for i in 0..100_000usize {
                        let r = c.get().apply1(Obj::boxed(i));
                        assert_eq!(LString::from_obj(r).as_str(), "captured");
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        drop(c);
        assert_eq!(rc(&probe), -1);
    }

    /// spec 003 FR13: a closure over a captured value, shared by eight threads that each apply it
    /// and drop the result 100,000 times, leaves the capture with balanced counts.
    #[test]
    fn closure_captures_cross_threads_with_balanced_counts() {
        use crate::closure::Closure;
        let cap = LString::new("captured").into_obj();
        let probe = cap.clone();
        let c = Shared::new(Closure::from_fn_with(vec![cap], 1, |caps, args| {
            drop(args);
            caps[0].clone()
        }));
        let threads: Vec<_> = (0..8)
            .map(|_| {
                let c = c.clone();
                slean_base::thread::spawn(move || {
                    for i in 0..100_000usize {
                        let r = c.get().apply1(Obj::boxed(i));
                        assert_eq!(LString::from_obj(r).as_str(), "captured");
                    }
                })
            })
            .collect();
        for t in threads {
            t.join().unwrap();
        }
        drop(c);
        // the closure is gone: only `probe` still holds the (multi-threaded) capture
        assert_eq!(rc(&probe), -1);
    }

    /// spec 002 FR34, spec 003 FR13: a closure's function may take its captures however the closure
    /// is applied (by a trampoline or as a boxed function; partially or over-applied; up to the 15
    /// captures and arguments a Rust closure may have). The last application of a closure hands the closure's own
    /// references on, so a value nothing else holds is updated in place; an application of a
    /// closure held elsewhere, multi-threaded or persistent, gets references of its own, and what
    /// the closure holds is unchanged; every reference is given back once.
    #[test]
    fn a_closure_hands_its_captures_on_once() {
        use crate::LArray;
        use crate::closure::Closure;
        use crate::statics::LeanStatic;
        /// Pushes a number onto every capture, an array; the arrays.
        fn push_all(caps: &mut [Obj], args: Vec<Obj>) -> Obj {
            let push = |c: &mut Obj| LArray::<Obj>::from_obj(c.take()).push(Obj::boxed(args.len()));
            LArray::from_vec(caps.iter_mut().map(|c| push(c).into_obj()).collect()).into_obj()
        }
        fn addrs(arrays: &[Obj]) -> Vec<usize> {
            arrays.iter().map(|a| a.addr() as usize).collect()
        }
        fn lens(arrays: &[Obj]) -> Vec<usize> {
            let len = |a: &Obj| LArray::<Obj>::cast_ref(a).len();
            arrays.iter().map(len).collect()
        }
        for (captured, arity) in [(1, 1), (3, 2), (12, 2), (13, 2), (14, 1), (2, 13)] {
            let what = format!("{captured} captures, {arity} arguments");
            let arrays = || -> Vec<Obj> {
                let one = |i| LArray::<Obj>::with_capacity(4).push(Obj::boxed(i));
                (0..captured).map(|i| one(i).into_obj()).collect()
            };
            let args = || -> Vec<Obj> { (0..arity).map(Obj::boxed).collect() };
            let data = captured;
            let closures: [Box<dyn Fn(Vec<Obj>) -> Closure>; 2] = [
                Box::new(|caps| Closure::from_fn_with(caps, arity, push_all)),
                Box::new(|caps| {
                    Closure::from_fn_with(caps, arity, move |caps, args| {
                        assert_eq!(caps.len(), data);
                        push_all(caps, args)
                    })
                }),
            ];
            for new in &closures {
                // held by nothing else: updated in place, a partial application between or not
                for partial in [0, arity - 1] {
                    let caps = arrays();
                    let at = addrs(&caps);
                    let (first, last) = (args()[..partial].to_vec(), args()[partial..].to_vec());
                    let f = match first.is_empty() {
                        true => new(caps),
                        false => Closure::from_obj(new(caps).into_apply(first)),
                    };
                    let r = LArray::<Obj>::from_obj(f.into_apply(last));
                    assert_eq!(addrs(r.as_slice()), at, "{what}: a capture was copied");
                    assert_eq!(lens(r.as_slice()), vec![2; captured], "{what}");
                }
                // applied twice while it is held
                let held = arrays();
                let f = new(held.clone());
                for _ in 0..2 {
                    let r = LArray::<Obj>::from_obj(f.clone().into_apply(args()));
                    assert_eq!(lens(r.as_slice()), vec![2; captured], "{what}");
                }
                assert_eq!(lens(&held), vec![1; captured], "{what}: a held capture");
                drop(f);
                assert!(held.iter().all(|h| h.rc() == 1), "{what}: counts");
                // multi-threaded, applied by four threads at once
                let f = Shared::new(new(held.clone()));
                slean_base::sync::scope(|s| {
                    for _ in 0..4 {
                        let f = f.clone();
                        let what = &what;
                        s.spawn(move || {
                            for _ in 0..1000 {
                                let args = (0..arity).map(Obj::boxed).collect();
                                let r = LArray::<Obj>::from_obj(f.get().apply(args));
                                assert_eq!(lens(r.as_slice()), vec![2; captured], "{what}");
                            }
                        });
                    }
                });
                assert_eq!(lens(&held), vec![1; captured], "{what}: a shared capture");
                drop(f);
                assert!(held.iter().all(|h| h.rc() == -1), "{what}: shared counts");
                // persistent
                let held = arrays();
                let f = LeanStatic::<Closure>::new();
                f.set(new(held.clone()));
                for _ in 0..2 {
                    let r = LArray::<Obj>::from_obj(f.get().apply(args()));
                    assert_eq!(lens(r.as_slice()), vec![2; captured], "{what}");
                }
                assert_eq!(
                    lens(&held),
                    vec![1; captured],
                    "{what}: a persistent capture"
                );
            }
        }
        // over-applied: the closure it returns gets the capture, still held once
        let cap = LArray::<Obj>::with_capacity(4)
            .push(Obj::boxed(0))
            .into_obj();
        let at = cap.addr();
        let f = Closure::from_fn_with(vec![cap], 1, |caps, _| {
            Closure::from_fn_with(vec![caps[0].take()], 1, push_all).into_obj()
        });
        let r = LArray::<Obj>::from_obj(f.into_apply2(Obj::boxed(1), Obj::boxed(2)));
        assert_eq!(r.as_slice()[0].addr(), at, "over-applied: copied");
    }

    /// spec 003 FR13: what a closure is over ([`crate::closure::Closure::over`]) is its own fixed argument: applied by eight threads at once each
    /// gets it whole, it's counted atomically then, and it goes with the closure. Values in a tuple of a closure that nobody else
    /// holds are updated in place.
    #[test]
    fn what_a_closure_is_over_goes_where_it_goes() {
        use crate::LArray;
        use crate::closure::Closure;
        type Held = (LString, (LArray<Obj>, Obj), LString);
        let held = || -> Held {
            let array = LArray::<Obj>::with_capacity(4).push(Obj::boxed(7));
            (LString::new("a"), (array, Obj::boxed(3)), LString::new("b"))
        };
        let run = |(a, (array, n), b): Held, args: Vec<Obj>| {
            assert_eq!((a.as_str(), n.unbox(), b.as_str()), ("a", Some(3), "b"));
            array.push(args[0].clone()).into_obj()
        };
        let of = |o: Obj| -> Vec<_> {
            let all = LArray::<Obj>::from_obj(o);
            all.iter().map(|o| o.unbox()).collect()
        };
        let probe = held();
        let c = Shared::new(Closure::over(probe.clone(), 1, run));
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                let c = c.clone();
                s.spawn(move || {
                    for i in 0..20_000usize {
                        assert_eq!(of(c.get().apply1(Obj::boxed(i))), [Some(7), Some(i)]);
                    }
                });
            }
        });
        drop(c);
        // the closure is gone: only `probe` still holds what it was over, multi-threaded values
        assert_eq!((rc(probe.0.as_obj()), rc(probe.1.0.as_obj())), (-1, -1));
        // held by nothing else: the array that comes back is the one that went in
        let mine = held();
        let at = mine.1.0.as_obj().addr();
        let r = Closure::over(mine, 1, run).into_apply(vec![Obj::boxed(1)]);
        assert_eq!((r.addr(), of(r)), (at, vec![Some(7), Some(1)]));
        assert_eq!(
            of(Closure::over((), 1, |(), args| args[0].clone())
                .apply1(LArray::<Obj>::new().into_obj())),
            []
        );
    }

    /// The reference count of a live object (negative once multi-threaded).
    fn rc(o: &Obj) -> i32 {
        o.rc()
    }

    /// spec 003 FR8: updating a shared value copies it, so other threads never see the update.
    #[test]
    fn make_mut_on_a_shared_value_copies() {
        let pair = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(2)], 0).finish();
        let s = Shared::new(pair);
        let mut mine = s.clone().into_inner();
        let before = mine.addr();
        mine.make_mut().unwrap().set(0, Obj::boxed(3));
        assert_ne!(
            mine.addr(),
            before,
            "a shared multi-threaded object is copied, never updated"
        );
        assert_eq!(s.get().ctor().unwrap().field(0).unbox(), Some(1));
    }

    /// spec 003 FR8: the only reference to a multi-threaded object updates it in place
    /// (`make_mut`), the object becoming single-threaded as a copy would, and a value set in it
    /// staying single-threaded; a shared one is copied, and its other holders see nothing change.
    #[test]
    fn the_only_reference_to_a_multi_threaded_object_updates_it_in_place() {
        let pair = Obj::new_ctor(0, [Obj::boxed(1), Obj::boxed(2)], 0).finish();
        let mut mine = Shared::new(pair).into_inner();
        assert_eq!(mine.rc(), -1);
        let before = mine.addr();
        let fresh = LString::new("fresh").into_obj();
        let probe = fresh.clone();
        assert!(probe.rc() > 0, "a fresh value is single-threaded");
        mine.make_mut().unwrap().set(0, fresh);
        assert_eq!(mine.addr(), before, "the only reference updates in place");
        assert_eq!(mine.rc(), 1, "the object becomes single-threaded");
        assert!(probe.rc() > 0, "a value set in it stays single-threaded");
        let s = Shared::new(mine);
        assert!(
            probe.rc() < 0,
            "sharing the object marks it again, its values with it"
        );
        let mut other = s.clone().into_inner();
        assert_eq!(other.rc(), -2);
        let at = other.addr();
        other.make_mut().unwrap().set(1, Obj::boxed(9));
        assert_ne!(other.addr(), at, "a shared object is copied");
        assert_eq!(s.get().ctor().unwrap().field(1).unbox(), Some(2));
    }

    /// spec 003 FR8: an object whose other references were dropped on other threads is updated in
    /// place only once they are all gone (count -1), and after their reads: every reader reads
    /// the fields as they were (the acquire fence orders the readers' reads before the update).
    #[test]
    fn a_released_multi_threaded_object_updates_in_place_after_its_readers() {
        use crate::Value as _;
        for round in 0..200usize {
            let pair =
                Obj::new_ctor(0, [Obj::boxed(round), LString::new("old").into_obj()], 0).finish();
            let mut mine = Shared::new(pair).into_inner();
            let readers: Vec<_> = (0..4)
                .map(|_| {
                    let s = Shared::new(mine.clone());
                    slean_base::thread::spawn(move || {
                        let o = s.into_inner();
                        let c = o.ctor().unwrap();
                        (
                            c.field(0).unbox(),
                            LString::cast_ref(c.field(1)).as_str().to_string(),
                        )
                    })
                })
                .collect();
            while mine.rc() != -1 {
                std::thread::yield_now();
            }
            let at = mine.addr();
            mine.make_mut()
                .unwrap()
                .set(1, LString::new("new").into_obj());
            assert_eq!(mine.addr(), at, "updated in place");
            for r in readers {
                assert_eq!(r.join().unwrap(), (Some(round), "old".to_string()));
            }
            let c = mine.ctor().unwrap();
            assert_eq!(LString::cast_ref(c.field(1)).as_str(), "new");
        }
    }

    /// spec 003 FR8: only persistent objects and scalars are `Persistent`.
    #[test]
    fn persistent_holds_only_count_zero_objects() {
        let fresh = LString::new("fresh");
        assert!(Persistent::of(&fresh).is_none());
        let o = fresh.clone().into_obj();
        // SAFETY: marking a valid object persistent (it is then never freed).
        unsafe { slean_rt::lean::lean_mark_persistent(o.as_raw()) };
        let p = Persistent::of(&fresh).expect("a persistent object");
        let read = slean_base::thread::spawn(move || p.to_owned().as_str().to_string())
            .join()
            .unwrap();
        assert_eq!(read, "fresh");
        assert!(Persistent::of(&Obj::boxed(3)).is_some());
    }
}
