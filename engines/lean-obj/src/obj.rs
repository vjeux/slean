//! [`Obj`], typed handles ([`Lean<K>`]) and checked access to constructor objects.

use slean_rt::lean::{
    LeanArray, LeanMaxCtorTag, LeanString, lean_alloc_ctor, lean_box, lean_ctor_num_objs,
    lean_ctor_obj_cptr, lean_ctor_scalar_cptr, lean_ctor_set_tag, lean_dec, lean_inc,
    lean_internal_get_rc, lean_internal_set_rc, lean_is_scalar, lean_object, lean_ptr_tag,
    lean_unbox,
};
use std::marker::PhantomData;

/// An owned reference to a Lean object or a boxed scalar. `Clone` retains, `Drop` releases.
/// Not `Send`: a Rust-originated send goes through a shared (multi-threaded) handle.
#[repr(transparent)]
pub struct Obj {
    ptr: *mut lean_object,
    _not_send: PhantomData<*mut ()>,
}

impl Obj {
    /// Takes ownership of one reference.
    ///
    /// # Safety
    /// `ptr` is a valid Lean object or boxed scalar whose reference the caller gives up.
    #[inline]
    pub(crate) unsafe fn from_raw(ptr: *mut lean_object) -> Obj {
        Obj {
            ptr,
            _not_send: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn as_raw(&self) -> *mut lean_object {
        self.ptr
    }

    #[inline]
    pub(crate) fn into_raw(self) -> *mut lean_object {
        let p = self.ptr;
        std::mem::forget(self);
        p
    }

    /// `lean_box n`: a scalar (`n < 2^63`), e.g. a constructor without fields.
    #[inline]
    pub fn boxed(n: usize) -> Obj {
        assert!(n < (1 << 63), "boxed scalar out of range");
        // SAFETY: a boxed scalar is a valid value and owns nothing.
        unsafe { Obj::from_raw(lean_box(n)) }
    }

    /// This value, leaving `box(0)` in its place.
    #[inline]
    pub fn take(&mut self) -> Obj {
        std::mem::replace(self, Obj::boxed(0))
    }

    /// The scalar a boxed value holds, `None` for an object.
    #[inline]
    pub fn unbox(&self) -> Option<usize> {
        lean_is_scalar(self.ptr).then(|| lean_unbox(self.ptr))
    }

    #[inline(always)]
    pub fn is_scalar(&self) -> bool {
        lean_is_scalar(self.ptr)
    }

    /// The object's tag (constructor index, or the kind of a runtime object), `None` for a
    /// scalar.
    #[inline(always)]
    pub fn tag(&self) -> Option<u8> {
        // SAFETY: `ptr` is a valid object (checked not scalar), whose header is readable.
        (!self.is_scalar()).then(|| unsafe { lean_ptr_tag(self.ptr) })
    }

    /// The constructor object's checked view, `None` for a scalar or a runtime object (array,
    /// string, closure, thunk, ...). Always inlined: the view then lives in registers, and a
    /// traversal's per-node read is the header loads and the bounds tests alone.
    #[inline(always)]
    pub fn ctor(&self) -> Option<Ctor<'_>> {
        let tag = self.tag()?;
        if tag > LeanMaxCtorTag {
            return None;
        }
        // SAFETY: a constructor object's header holds its field count and its byte size
        // (`m_cs_sz`, set by the allocator and the compactor; the size is rounded up to 8, so the
        // scalar area may include padding, which is still inside the object).
        let (num_objs, size) = unsafe {
            (
                lean_ctor_num_objs(self.ptr) as usize,
                (*self.ptr).m_cs_sz as usize,
            )
        };
        let scalar_size = size.saturating_sub(8 + 8 * num_objs);
        Some(Ctor {
            obj: self,
            tag,
            num_objs,
            scalar_size,
        })
    }

    /// The constructor number `tag` of its type, which has `num_objs` object fields and `scalar_size` bytes of scalars: `None`
    /// for anything else. The two numbers stand side by side in the header, and one comparison asks for both (spec 016 FR17).
    ///
    /// The object may have more fields than its type (spec 016 FR18, [`Ctor::has_shape`]); the view has as many as asked for.
    #[inline(always)]
    pub fn ctor_of(&self, tag: u8, num_objs: u8, scalar_size: usize) -> Option<Ctor<'_>> {
        let c = Ctor {
            obj: self,
            tag,
            num_objs: num_objs as usize,
            scalar_size: self.behind(num_objs)?,
        };
        let is = match self.is_made_as(tag, num_objs) {
            true => scalar_size == 0 || c.scalar_size >= scalar_size,
            false => scalar_size == 0 && self.is_longer(tag, num_objs),
        };
        is.then_some(c)
    }

    /// The constructor of a structure with `num_objs` object fields and `scalar_size` bytes of scalars, whatever number it
    /// says and however many fields more it has (spec 016 FR18): what a structure's getter reads through. `None` for an
    /// object that hasn't what the structure has.
    #[inline(always)]
    pub fn structure(&self, num_objs: u8, scalar_size: usize) -> Option<Ctor<'_>> {
        let c = Ctor {
            obj: self,
            tag: 0,
            num_objs: num_objs as usize,
            scalar_size: self.behind(num_objs)?,
        };
        let is = match self.is_made_as(0, num_objs) {
            true => scalar_size == 0 || c.scalar_size >= scalar_size,
            false => self.is_like(num_objs, scalar_size),
        };
        is.then_some(c)
    }

    /// Whether the object is made as Lean makes the constructor number `tag` with `num_objs` object fields and `scalar_size` bytes of
    /// scalars (or more, since sizes are rounded up): the question about an object whose type nobody knows ([`Obj::downcast`]).
    /// [`Obj::ctor_of`] and [`Obj::structure`] read one whose type is known, and which may have more than its type (spec 016 FR18).
    /// Asked of any object they say yes to too many: a name has the two fields of every pair.
    #[inline]
    pub fn is_exactly(&self, tag: u8, num_objs: u8, scalar_size: usize) -> bool {
        self.behind(num_objs)
            .is_some_and(|has| has >= scalar_size && self.is_made_as(tag, num_objs))
    }

    /// Whether the object is the constructor number `tag` with exactly `num_objs` object fields, by one comparison.
    #[inline(always)]
    fn is_made_as(&self, tag: u8, num_objs: u8) -> bool {
        const KIND: usize = std::mem::offset_of!(lean_object, m_other);
        const { assert!(std::mem::offset_of!(lean_object, m_tag) == KIND + 1) };
        // SAFETY: the header of an object that isn't a scalar (as those who ask know): `m_other`, which is a constructor's
        // number of object fields, and `m_tag` right behind it.
        let kind = unsafe { self.ptr.cast::<u8>().add(KIND).cast::<[u8; 2]>().read() };
        tag <= LeanMaxCtorTag && u16::from_ne_bytes(kind) == u16::from_ne_bytes([num_objs, tag])
    }

    /// How many bytes the object has behind `num_objs` object fields; none is a scalar's answer.
    #[inline(always)]
    fn behind(&self, num_objs: u8) -> Option<usize> {
        if self.is_scalar() {
            return None;
        }
        // SAFETY: the header of an object that isn't a scalar: its size, as for `ctor`.
        let size = unsafe { (*self.ptr).m_cs_sz } as usize;
        Some(size.saturating_sub(8 + 8 * num_objs as usize))
    }

    /// Whether the object, whose header isn't what a constructor `tag` with `num_objs` object fields has, is one with more.
    #[cold]
    #[inline(never)]
    fn is_longer(&self, tag: u8, num_objs: u8) -> bool {
        self.ctor()
            .is_some_and(|c| c.tag == tag && c.has_shape(num_objs as usize, 0))
    }

    /// Whether the object, whose header isn't what a structure's constructor has, has all that the structure has. (A map that waits for somebody to read
    /// it has all of it after this: [`crate::later`].)
    #[cold]
    #[inline(never)]
    fn is_like(&self, num_objs: u8, scalar_size: usize) -> bool {
        crate::later::made(self);
        self.ctor()
            .is_some_and(|c| c.has_shape(num_objs as usize, scalar_size))
    }

    /// Whether `self` and `other` are the same object (or equal scalars).
    #[inline]
    pub fn ptr_eq(&self, other: &Obj) -> bool {
        self.ptr == other.ptr
    }

    /// The same object, for one more who has it. One that isn't there until somebody reads it (spec 017 FR83) isn't read for that: its count is 0, and nobody counts who has it.
    #[inline]
    pub fn clone_unread(&self) -> Obj {
        match slean_os::late::is_late(self.addr()) {
            // SAFETY: an object that's never freed from the first read on: whoever gets it owns nothing.
            true => unsafe { Obj::from_raw(self.ptr) },
            false => self.clone(),
        }
    }

    /// The object's address (for pointer-identity caches, which must keep the object alive to
    /// keep the address meaningful).
    #[inline]
    pub fn addr(&self) -> usize {
        self.ptr as usize
    }

    /// The reference count of an object: positive while single-threaded, negative once
    /// multi-threaded, 0 when persistent; 0 for a scalar.
    #[inline]
    pub fn rc(&self) -> i32 {
        if self.is_scalar() {
            return 0;
        }
        // SAFETY: `ptr` is a valid object (checked not scalar).
        unsafe { lean_internal_get_rc(self.ptr) }
    }

    /// Whether this is the only reference (an update may then happen in place).
    #[inline]
    pub fn is_exclusive(&self) -> bool {
        // `lean_is_exclusive`: a single-threaded count of one
        self.rc() == 1
    }

    /// Lean's `is_likely_unshared` (src/kernel/expr.h): the only reference, single- or
    /// multi-threaded. Identity-keyed caches of term walks skip such a node: it has one parent in
    /// the term at hand, so the walk never reaches it twice.
    #[inline]
    pub fn is_likely_unshared(&self) -> bool {
        matches!(self.rc(), 1 | -1)
    }

    /// A new constructor object with owned fields and `scalar_size` bytes of scalars (zeroed),
    /// whose scalars are set through the returned [`CtorInit`].
    pub fn new_ctor<const N: usize>(tag: u8, fields: [Obj; N], scalar_size: usize) -> CtorInit {
        assert!(tag <= LeanMaxCtorTag && N < 256 && scalar_size < 4096);
        // SAFETY: the allocation has room for N fields and the scalars; each field takes over
        // one owned reference; the scalar area is zeroed before anyone reads it.
        unsafe {
            // fits: fewer than 256 fields and 4,096 scalar bytes (checked above)
            let o = lean_alloc_ctor(tag as u32, N as u32, scalar_size as u32);
            let fs = lean_ctor_obj_cptr(o);
            for (i, f) in fields.into_iter().enumerate() {
                *fs.add(i) = f.into_raw();
            }
            std::ptr::write_bytes(lean_ctor_scalar_cptr(o), 0, scalar_size);
            CtorInit {
                obj: Obj::from_raw(o),
                scalar_size,
            }
        }
    }

    /// The object that `made` is: its fields, the word behind them, and behind that the byte with seven zeros.
    #[inline(always)]
    pub fn of_ctor<const N: usize>(made: slean_base::term_objects::Ctor<Obj, N>) -> Obj {
        const { assert!(N < 256) };
        assert!(made.tag <= LeanMaxCtorTag);
        let words = usize::from(made.word.is_some());
        let scalars = 8 * words + usize::from(made.byte.is_some());
        // (moved into the object, not dropped)
        let owned = std::mem::ManuallyDrop::new(made.fields);
        // SAFETY: the allocation has room for the fields and the scalars, rounded up to whole words; an `Obj` is its pointer, and each
        // field takes over the reference of one that nothing drops; each word that's behind them is written.
        unsafe {
            // fits: fewer than 256 fields and at most 9 scalar bytes
            let o = lean_alloc_ctor(made.tag.into(), N as u32, scalars as u32);
            let fields = lean_ctor_obj_cptr(o);
            std::ptr::copy_nonoverlapping(owned.as_ptr().cast(), fields, N);
            let behind = fields.add(N).cast::<u64>();
            if let Some(word) = made.word {
                behind.write(word);
            }
            if let Some(byte) = made.byte {
                behind.add(words).write(u64::from(byte).to_le());
            }
            Obj::from_raw(o)
        }
    }

    /// spec 017 FR83: marks the new object `self` persistent and all that it reaches, as [`Obj::mark_persistent`] does, but for the terms
    /// that are no objects until somebody reads them: this doesn't. They may stand in constructor objects that only their maker has,
    /// `self` or below it. Whoever marks what holds `self` doesn't read them either: such a walk ends at what's persistent.
    ///
    /// For a constant: a list goes on in its last field, which takes no stack, and nothing else in one is deep.
    pub fn mark_persistent_over_late(&self) {
        let mut o = self;
        while !o.is_scalar() && !slean_os::late::is_late(o.addr()) {
            let Some(made) = o.ctor().filter(|_| o.is_exclusive()) else {
                return o.mark_persistent();
            };
            // SAFETY: a live object with a count of one, which is this thread's to write. All that it holds is never freed: it's marked
            // before this returns, and a term that isn't made yet has a count of 0 from the moment on when it can be read.
            unsafe { lean_internal_set_rc(o.ptr, 0) }
            let Some((last, others)) = made.fields().split_last() else {
                return;
            };
            others.iter().for_each(Obj::mark_persistent_over_late);
            o = last;
        }
    }

    /// The object, whole, as other threads get it, and all that it reaches: persistent, and where nobody can write, or will be able to once whoever makes many has closed them (spec 003 FR33,
    /// [`slean_rt::alloc::persistent`]). What's made elsewhere, by itself, goes to such a place now ([`slean_rt::for_good`]): it's another object then, and a term that's none until somebody reads
    /// it stays so.
    #[inline(always)]
    pub fn kept(self) -> Obj {
        if slean_rt::alloc::is_persistent_here() {
            self.mark_persistent();
            return self;
        }
        // SAFETY: a live object, which this gives up. (One whose contents change ends the process there.)
        unsafe { Obj::from_raw(slean_rt::for_good::put(self.into_raw())) }
    }

    /// Marks the object and everything it reaches persistent (`lean_mark_persistent`, spec 010 FR26):
    /// its count is never updated again and it is never freed, so any thread may share it as is
    /// (spec 017 DEC-9: a pack's objects, built once a process and kept). Other threads may hold it,
    /// or part of it, already: those objects get the sticky count, not 0. Objects already persistent
    /// end the walk, so marking an object whose children are persistent visits it alone.
    #[inline]
    pub fn mark_persistent(&self) {
        // SAFETY: a live object `self` holds a reference to (or a scalar); a persistent object is
        // only never counted nor freed, which every holder of a reference to it tolerates, and
        // `lean_mark_persistent` is safe while other threads count theirs. A node over persistent
        // fields is marked inline (spec 010 FR63), any other walked.
        unsafe {
            if !self.is_scalar() && !slean_rt::lean::lean_mark_persistent_node(self.ptr) {
                slean_rt::lean::lean_mark_persistent(self.ptr)
            }
        }
    }

    /// spec 010 FR26: [`Obj::mark_persistent`] of a value while others still make what will hold it. Its cells, tasks, promises, thunks, references and external
    /// objects, stay as they are, and are given back, each once: so this waits for no task, and looks at nothing that may change until all is made. Whoever has all
    /// of it then marks them, too.
    #[must_use = "what's in these cells isn't marked yet"]
    pub fn mark_persistent_but_cells(&self) -> Vec<crate::Shared<Obj>> {
        let mut cells = Vec::new();
        if !self.is_scalar() {
            // SAFETY: a live object that `self` holds; as `mark_persistent`.
            unsafe { slean_rt::object::mark_persistent_but_cells(self.ptr, |c| cells.push(c)) };
        }
        // order: whoever marks them marks all
        cells.sort_unstable();
        cells.dedup();
        // SAFETY: live objects: what holds them is never freed. The reference is this one's own.
        let cell = |c| crate::Shared::new(unsafe { crate::ffi::kept::<Obj>(&c) });
        cells.into_iter().map(cell).collect()
    }

    /// spec 044 FR5: waits for the tasks in the object's graph, as [`Obj::mark_persistent`] does, and leaves
    /// every object as it is.
    pub fn wait_for_tasks(&self) {
        // SAFETY: a live object `self` holds a reference to, or a scalar.
        unsafe { slean_rt::object::wait_for_tasks_in(self.ptr) }
    }

    /// A new constructor object of `tag` with the owned `fields` and the scalar area `scalars`
    /// (its exact bytes, padding included): an object read back from storage whole, its shape
    /// known only when it is read (spec 017 DEC-9: a pack's value rows).
    pub fn new_ctor_from<I>(tag: u8, fields: I, scalars: &[u8]) -> Obj
    where
        I: IntoIterator<Item = Obj>,
        I::IntoIter: ExactSizeIterator,
    {
        let mut fields = fields.into_iter();
        let n = fields.len();
        assert!(tag <= LeanMaxCtorTag && n < 256 && scalars.len() < 4096);
        // SAFETY: the allocation has room for `n` fields and the scalars; each field slot takes
        // over one owned reference (a slot an iterator shorter than it said left gets a scalar);
        // the scalar area is written whole.
        unsafe {
            // fits: fewer than 256 fields and 4,096 scalar bytes (checked above)
            let o = lean_alloc_ctor(tag as u32, n as u32, scalars.len() as u32);
            let fs = lean_ctor_obj_cptr(o);
            for i in 0..n {
                *fs.add(i) = fields.next().unwrap_or_else(|| Obj::boxed(0)).into_raw();
            }
            std::ptr::copy_nonoverlapping(
                scalars.as_ptr(),
                lean_ctor_scalar_cptr(o),
                scalars.len(),
            );
            Obj::from_raw(o)
        }
    }

    /// The constructor object for in-place update: `self` itself when this handle holds its only
    /// reference, single- or multi-threaded (a count of 1 or -1, Lean's `is_likely_unshared`),
    /// else a copy (fields retained, scalars copied) that replaces `self`. `None` for a
    /// non-constructor. Inlined (every `{ s with … }` of the ports goes through it): the
    /// single-threaded case is the header reads alone, the copy out of line.
    ///
    /// A multi-threaded object held once is updated in place too, where Lean's
    /// `lean_is_exclusive` (and compiled code's reuse) copies it: an `IO.Ref`'s `Std.DTreeMap`,
    /// taken out of the reference by the thread updating it, has a multi-threaded count of one,
    /// and copying its path on every insertion was 65% of a Lake no-op's copies (perf-elab-kernel,
    /// Dec 16). A persistent, sticky or shared object is copied.
    ///
    /// Sound because objects cross threads only through counted references (task closures and
    /// results, references, promises, [`crate::Shared`]), and a borrowed reference never leaves
    /// the thread of the owned one it borrows from: a count of -1 that this handle holds means no
    /// other thread holds or borrows the object, nor any multi-threaded object refers to it. The
    /// count is read atomically, and the acquire fence after it pairs with the release decrement
    /// that dropped the last other reference, so that thread's reads of the object happen before
    /// this update. The object then becomes single-threaded (count 1), as a copy would be: what
    /// it is given stays single-threaded and what it holds stays as it is (a single-threaded
    /// object may hold multi-threaded ones), and publishing it to another thread marks it again,
    /// as any single-threaded object (marking each value given to it instead made startup's
    /// updates of imported environments mark whole graphs: +27% instructions, oracle cycle 242).
    #[inline]
    pub fn make_mut(&mut self) -> Option<CtorMut<'_>> {
        let (num_objs, scalar_size) = {
            let c = self.ctor()?;
            (c.num_objs, c.scalar_size)
        };
        match self.rc() {
            1 => {}
            -1 => {
                // The release decrements of the other threads' references happen before this
                // update (they read the count -1 this load read, or a value before it), so their
                // reads of the object do too: the count is read again with Acquire (a load rather
                // than a fence, which ThreadSanitizer does not model, spec 044 FR31).
                // SAFETY: a live heap object (a constructor with a count of -1) whose only
                // reference this handle holds, and whose other threads' accesses happen before
                // (the acquire load): no one else reads or writes its count meanwhile.
                unsafe {
                    slean_rt::lean::lean_rc_atomic(self.ptr)
                        .load(std::sync::atomic::Ordering::Acquire);
                    lean_internal_set_rc(self.ptr, 1);
                }
            }
            _ => self.unshare(),
        }
        Some(CtorMut {
            obj: self,
            num_objs,
            scalar_size,
        })
    }

    /// [`Obj::make_mut`]'s copy of a shared constructor object, out of line.
    #[inline(never)]
    fn unshare(&mut self) {
        if let Some(c) = self.copy_ctor() {
            *self = c;
        }
    }

    /// An exclusive copy of this constructor object (fields retained, scalars copied), made
    /// without taking a reference to `self`: `{ c with … }` on a borrowed `c` is
    /// `c.copy_ctor()` then an in-place `make_mut`, where `c.clone().make_mut()` would also
    /// retain and release `c` (two atomic updates on a shared object). `None` for a
    /// non-constructor.
    #[inline]
    pub fn copy_ctor(&self) -> Option<Obj> {
        self.copy_ctor_map(|_, f| f.clone())
    }

    /// A copy of this constructor object (same tag, field count and scalar bytes) whose field
    /// `i` is `f(i, field i)`, computed in order (C++'s `lean_alloc_ctor` then `lean_ctor_set`
    /// of each new field): the copy holds no reference to the old fields while `f` runs, so
    /// their reference counts stay as they were. `None` for a non-constructor.
    #[inline]
    pub fn copy_ctor_map(&self, mut f: impl FnMut(usize, &Obj) -> Obj) -> Option<Obj> {
        let c = self.ctor()?;
        let (tag, num_objs, scalar_size) = match crate::later::of(self) {
            // (a map that's made later: its copy is an ordinary one)
            Some(_) => (0, c.own_fields().len(), 0),
            None => (c.tag, c.num_objs, c.scalar_size),
        };
        // SAFETY: a fresh object of the same shape, or with fewer fields and no scalars, whose field `i` is set once, to the owned
        // result of `f` (should `f` unwind, the half-filled object is leaked, never read); the
        // scalar bytes are inside both objects.
        Some(unsafe {
            // fits: the sizes of an object there is
            let o = lean_alloc_ctor(tag as u32, num_objs as u32, scalar_size as u32);
            std::ptr::copy_nonoverlapping(
                lean_ctor_scalar_cptr(self.ptr),
                lean_ctor_scalar_cptr(o),
                scalar_size,
            );
            for i in 0..num_objs {
                *lean_ctor_obj_cptr(o).add(i) = f(i, c.field(i)).into_raw();
            }
            Obj::from_raw(o)
        })
    }

    /// `self` as a typed borrow, unchecked: a wrong kind reads as wrong data at its next checked
    /// destructure, never as memory corruption.
    pub fn cast<K: Kind>(&self) -> &Lean<K> {
        // SAFETY: `Lean<K>` is `repr(transparent)` over `Obj`.
        unsafe { &*(self as *const Obj as *const Lean<K>) }
    }

    /// `self` as a typed borrow when it's made as a `K` is ([`Kind::matches`]): for an object of which nobody knows what it is. An object of
    /// another type can be made alike, so ask for what's in it, too; and a `K` in the memory of an object with more fields isn't known
    /// by it (spec 016 FR18), so who must not miss one asks otherwise. Where the type is known, [`Obj::cast`].
    pub fn downcast<K: Kind>(&self) -> Option<&Lean<K>> {
        K::matches(self).then(|| self.cast())
    }

    /// The panic of a view given an object of none of its type's shapes (spec 016): out
    /// of line, so the hot views' bodies stay small enough to inline into every caller.
    #[cold]
    #[inline(never)]
    pub fn bad_shape(kind: &'static str, o: &Obj) -> ! {
        panic!("{kind}: not a {kind} object: {o:?}")
    }

    /// Whether this is a runtime array object.
    #[inline]
    pub fn is_array(&self) -> bool {
        self.tag() == Some(LeanArray)
    }

    /// Whether this is a runtime string object.
    #[inline]
    pub fn is_string(&self) -> bool {
        self.tag() == Some(LeanString)
    }
}

impl Clone for Obj {
    #[inline]
    fn clone(&self) -> Obj {
        // SAFETY: `ptr` is valid; lean_inc ignores scalars and persistent objects.
        unsafe {
            lean_inc(self.ptr);
            Obj::from_raw(self.ptr)
        }
    }
}

impl Drop for Obj {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: this handle owns one reference.
        unsafe { lean_dec(self.ptr) }
    }
}

impl std::fmt::Debug for Obj {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.unbox() {
            Some(n) => write!(f, "Obj(box {n})"),
            None => write!(f, "Obj({:#x}, tag {:?})", self.addr(), self.tag()),
        }
    }
}

/// A `#[lean_struct]` getter's panic on an object that is not its structure, out of line so the
/// getter itself (a header check and a field read) inlines into its callers.
#[doc(hidden)]
#[cold]
#[inline(never)]
pub fn not_a(name: &'static str, o: &Obj) -> ! {
    panic!("{name}: not a {name}: {o:?}")
}

/// [`Ctor::field`]'s panic, out of line so the read itself inlines into hot loops.
#[cold]
#[inline(never)]
fn field_out_of_range(i: usize, num_objs: usize) -> ! {
    panic!("field {i} of a constructor with {num_objs} fields")
}

/// The scalar reads' panic, out of line like [`field_out_of_range`].
#[cold]
#[inline(never)]
fn scalar_out_of_range(off: usize, size: usize, scalar_size: usize) -> ! {
    panic!("scalar bytes {off}..{} of {scalar_size}", off + size)
}

/// A checked view of a constructor object: its fields and scalar area, bounds-checked.
#[derive(Clone, Copy)]
pub struct Ctor<'a> {
    obj: &'a Obj,
    tag: u8,
    num_objs: usize,
    scalar_size: usize,
}

impl<'a> Ctor<'a> {
    #[inline]
    pub fn tag(&self) -> u8 {
        self.tag
    }
    #[inline]
    pub fn num_objs(&self) -> usize {
        self.num_objs
    }
    #[inline]
    pub fn scalar_size(&self) -> usize {
        self.scalar_size
    }

    /// Whether the object has what a constructor with `num_objs` object fields and `scalar_size` bytes of scalars has: asked of one whose
    /// type is known. ([`Obj::is_exactly`] is the question where it isn't.)
    ///
    /// It may have more object fields (spec 016 FR18): the runtime keeps some of its own there (a `Child`'s process since Lean
    /// 4.37, slean's store of a `grind` goal in its map), and Lean's code, which goes by the type alone, writes the next value
    /// of as many fields into the memory of one that nobody has any more. A type with scalars has them right behind its
    /// objects, so that such an object has as many objects as it.
    #[inline]
    pub fn has_shape(&self, num_objs: usize, scalar_size: usize) -> bool {
        match scalar_size {
            0 => self.num_objs >= num_objs,
            _ => self.num_objs == num_objs && self.scalar_size >= scalar_size,
        }
    }

    /// [`Ctor::fields`] without what slean keeps behind those of the object's type (spec 016 FR18): the fields as Lean's own runtime
    /// has them.
    pub fn own_fields(&self) -> &'a [Obj] {
        // SAFETY: `obj` is a live constructor, held for `'a`.
        let own = unsafe { slean_rt::object::own_fields(self.obj.ptr) };
        &self.fields()[..own as usize]
    }

    /// The object fields (borrowed), bounds-checked once: a slice pattern (`let [f, a] =
    /// c.fields() else { .. }`) reads a constructor's fields with one length test.
    #[inline(always)]
    pub fn fields(&self) -> &'a [Obj] {
        // SAFETY: the constructor's `num_objs` field slots hold valid objects owned by it, which
        // `'a` keeps alive; `Obj` is `repr(transparent)` over the pointer.
        unsafe {
            core::slice::from_raw_parts(
                lean_ctor_obj_cptr(self.obj.ptr) as *const Obj,
                self.num_objs,
            )
        }
    }

    /// Object field `i` (borrowed). Panics when out of range.
    #[inline(always)]
    pub fn field(&self, i: usize) -> &'a Obj {
        match self.fields().get(i) {
            Some(f) => f,
            None => field_out_of_range(i, self.num_objs),
        }
    }

    #[inline(always)]
    fn scalar_ptr(&self, off: usize, size: usize) -> *const u8 {
        if off + size > self.scalar_size {
            scalar_out_of_range(off, size, self.scalar_size);
        }
        // SAFETY: the range is inside the object, behind the object fields that this view has.
        unsafe {
            let area = lean_ctor_obj_cptr(self.obj.ptr).add(self.num_objs);
            area.cast::<u8>().add(off)
        }
    }

    /// The scalar at byte `off` of the scalar area (after the `usize` fields, which start it).
    #[inline]
    pub fn u8(&self, off: usize) -> u8 {
        // SAFETY: checked in range; unaligned reads are allowed for any bytes.
        unsafe { self.scalar_ptr(off, 1).read() }
    }
    #[inline]
    pub fn u16(&self, off: usize) -> u16 {
        // SAFETY: checked in range.
        unsafe { (self.scalar_ptr(off, 2) as *const u16).read_unaligned() }
    }
    #[inline]
    pub fn u32(&self, off: usize) -> u32 {
        // SAFETY: checked in range.
        unsafe { (self.scalar_ptr(off, 4) as *const u32).read_unaligned() }
    }
    #[inline(always)]
    pub fn u64(&self, off: usize) -> u64 {
        // SAFETY: checked in range.
        unsafe { (self.scalar_ptr(off, 8) as *const u64).read_unaligned() }
    }
    #[inline]
    pub fn f64(&self, off: usize) -> f64 {
        f64::from_bits(self.u64(off))
    }
    #[inline]
    pub fn f32(&self, off: usize) -> f32 {
        f32::from_bits(self.u32(off))
    }
    /// `usize` field `i` (they come first in the scalar area).
    #[inline]
    pub fn usize(&self, i: usize) -> usize {
        self.u64(8 * i) as usize
    }
}

/// A new constructor object whose scalars are being set.
pub struct CtorInit {
    obj: Obj,
    scalar_size: usize,
}

impl CtorInit {
    #[inline]
    fn put(&mut self, off: usize, bytes: &[u8]) {
        if off + bytes.len() > self.scalar_size {
            scalar_out_of_range(off, bytes.len(), self.scalar_size);
        }
        // SAFETY: checked in range of the new object's scalar area, which only this builder
        // references.
        unsafe {
            std::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                lean_ctor_scalar_cptr(self.obj.ptr).add(off),
                bytes.len(),
            )
        }
    }
    #[inline]
    pub fn u8(mut self, off: usize, v: u8) -> Self {
        self.put(off, &[v]);
        self
    }
    #[inline]
    pub fn u16(mut self, off: usize, v: u16) -> Self {
        self.put(off, &v.to_ne_bytes());
        self
    }
    #[inline]
    pub fn u32(mut self, off: usize, v: u32) -> Self {
        self.put(off, &v.to_ne_bytes());
        self
    }
    #[inline]
    pub fn u64(mut self, off: usize, v: u64) -> Self {
        self.put(off, &v.to_ne_bytes());
        self
    }
    #[inline]
    pub fn f64(self, off: usize, v: f64) -> Self {
        self.u64(off, v.to_bits())
    }
    #[inline]
    pub fn f32(self, off: usize, v: f32) -> Self {
        self.u32(off, v.to_bits())
    }
    #[inline]
    pub fn usize(self, i: usize, v: usize) -> Self {
        self.u64(8 * i, v as u64)
    }
    #[inline]
    pub fn finish(self) -> Obj {
        self.obj
    }
}

/// A constructor object being updated in place ([`Obj::make_mut`]): held by its only reference, so
/// no other thread or handle reads it meanwhile.
pub struct CtorMut<'a> {
    obj: &'a mut Obj,
    num_objs: usize,
    scalar_size: usize,
}

impl<'a> CtorMut<'a> {
    /// Object field `i`, to be updated in place in turn: how a loop goes down a list's cells.
    #[inline]
    pub fn field_mut(self, i: usize) -> &'a mut Obj {
        if i >= self.num_objs {
            field_out_of_range(i, self.num_objs);
        }
        // SAFETY: in range; the object is held by its only reference (make_mut), which `self`
        // borrowed for `'a`, so its slot is read and written through this borrow alone; the slot
        // holds one owned reference, which is what an `Obj` (`repr(transparent)`) is.
        unsafe { &mut *lean_ctor_obj_cptr(self.obj.ptr).add(i).cast::<Obj>() }
    }

    /// Replaces object field `i` (the old value is released).
    #[inline]
    pub fn set(&mut self, i: usize, v: Obj) {
        if i >= self.num_objs {
            field_out_of_range(i, self.num_objs);
        }
        // SAFETY: in range; the object is held by its only reference (make_mut), so no one else
        // reads the slot; the new field's reference is taken over, then the old one released, so
        // the slot never holds a released reference, even when the release unwinds.
        unsafe {
            let slot = lean_ctor_obj_cptr(self.obj.ptr).add(i);
            let old = *slot;
            *slot = v.into_raw();
            drop(Obj::from_raw(old));
        }
    }

    /// Replaces the constructor's tag (`lean_ctor_set_tag`): compiled code's reuse of an exclusive
    /// cell for the constructor `tag` of `num_objs` object fields and `scalar_size` scalar bytes,
    /// which must be the cell's own layout (Lean's reset/reuse reuses a cell only for a
    /// constructor of the same shape; one with more is as good, spec 016 FR18).
    #[inline]
    pub fn set_tag(&mut self, tag: u8, num_objs: usize, scalar_size: usize) {
        assert!(tag <= LeanMaxCtorTag);
        assert!(
            num_objs <= self.num_objs && scalar_size <= self.scalar_size,
            "reuse of a cell of {} fields and {} scalar bytes for a constructor of {num_objs} and {scalar_size}",
            self.num_objs,
            self.scalar_size
        );
        // SAFETY: the object is a constructor no one else reads (make_mut), so no one else reads
        // its header; the new constructor has the cell's layout (checked above), so its fields and
        // scalars stay where they are.
        unsafe { lean_ctor_set_tag(self.obj.ptr, tag) }
    }

    /// Takes object field `i` out, leaving `box(0)` (for updating it in place in turn).
    #[inline]
    pub fn take(&mut self, i: usize) -> Obj {
        if i >= self.num_objs {
            field_out_of_range(i, self.num_objs);
        }
        // SAFETY: in range and read by no one else, as for `set`; box(0) owns nothing.
        unsafe {
            let slot = lean_ctor_obj_cptr(self.obj.ptr).add(i);
            let v = Obj::from_raw(*slot);
            *slot = lean_box(0);
            v
        }
    }

    #[inline]
    pub fn set_u8(&mut self, off: usize, v: u8) {
        self.put(off, &[v]);
    }
    #[inline]
    pub fn set_u16(&mut self, off: usize, v: u16) {
        self.put(off, &v.to_ne_bytes());
    }
    #[inline]
    pub fn set_u32(&mut self, off: usize, v: u32) {
        self.put(off, &v.to_ne_bytes());
    }
    #[inline]
    pub fn set_u64(&mut self, off: usize, v: u64) {
        self.put(off, &v.to_ne_bytes());
    }
    #[inline]
    pub fn set_f64(&mut self, off: usize, v: f64) {
        self.set_u64(off, v.to_bits());
    }
    #[inline]
    pub fn set_f32(&mut self, off: usize, v: f32) {
        self.set_u32(off, v.to_bits());
    }
    /// `usize` field `i` (they come first in the scalar area).
    #[inline]
    pub fn set_usize(&mut self, i: usize, v: usize) {
        self.set_u64(8 * i, v as u64);
    }

    #[inline]
    fn put(&mut self, off: usize, bytes: &[u8]) {
        if off + bytes.len() > self.scalar_size {
            scalar_out_of_range(off, bytes.len(), self.scalar_size);
        }
        // SAFETY: in range of the scalar area of an object no one else reads (make_mut).
        unsafe {
            std::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                lean_ctor_scalar_cptr(self.obj.ptr).add(off),
                bytes.len(),
            )
        }
    }
}

/// A Lean type, as a marker for [`Lean<K>`] (generated per type): how to destructure a value
/// (checking its shape) and which shapes are its.
pub trait Kind: 'static {
    /// The borrowed destructuring of a value (an enum of constructors, or a struct of fields).
    type View<'a>;
    /// Destructures `o`, checking its shape; panics on a shape that is none of the type's.
    fn view(o: &Obj) -> Self::View<'_>;
    /// Whether `o` is made exactly as one of the type's constructors ([`Obj::is_exactly`]).
    fn matches(o: &Obj) -> bool;
    /// How many object fields the constructor of a structure has, and how many bytes its other fields
    /// take; none for any other type.
    const STRUCTURE: (u8, usize) = (0, 0);
    /// Which kind of state slean keeps in a form of its own the type is ([`Value::STATE`]).
    const STATE: u8 = 0;
    /// Whether a value of the type can hold such a state ([`Value::CARRIES`]).
    const CARRIES: bool = false;
    /// `o`, a value of a type that can, with each such state in its fields filled for Lean's code.
    fn for_lean(o: Obj) -> Obj {
        o
    }
}

/// An owned value of Lean type `K` (`&Lean<K>` is borrowed).
#[repr(transparent)]
pub struct Lean<K> {
    obj: Obj,
    _kind: PhantomData<fn() -> K>,
}

/// A type of Lean's whose values have a text, the one that [`std::fmt::Display`] gives.
pub trait Shown: Kind {
    fn show(o: &Obj, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result;
}

impl<K: Shown> std::fmt::Display for Lean<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        K::show(&self.obj, f)
    }
}

impl<K: Kind> Lean<K> {
    /// `o` as a `K` (unchecked: the shape is checked at each destructure).
    pub fn from_obj(o: Obj) -> Self {
        Lean {
            obj: o,
            _kind: PhantomData,
        }
    }
    pub fn obj(&self) -> &Obj {
        &self.obj
    }
    pub fn into_obj(self) -> Obj {
        self.obj
    }
    /// The checked destructuring of the value. Always inlined (spec 016): a caller's
    /// `match x.view()` fuses with the view's own match only when both inline.
    #[inline(always)]
    pub fn view(&self) -> K::View<'_> {
        K::view(&self.obj)
    }
    pub fn ptr_eq(&self, other: &Self) -> bool {
        self.obj.ptr_eq(&other.obj)
    }
}

impl<K: Kind> Clone for Lean<K> {
    fn clone(&self) -> Self {
        Lean {
            obj: self.obj.clone(),
            _kind: PhantomData,
        }
    }
}

impl<K: Kind> std::fmt::Debug for Lean<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}::{:?}", std::any::type_name::<K>(), self.obj)
    }
}

/// The values a field, container element or call argument can hold: every handle type of this
/// crate (sealed: all are `repr(transparent)` over [`Obj`], which makes the borrowed casts sound).
pub trait Value: Sized + Clone + 'static + sealed::Sealed {
    /// spec 003 FR27: the kind (`slean_rt::states`) of a monad's state whose Lean fields slean fills
    /// only when Lean's code reads the state's cell; 0 for every other type.
    const STATE: u8 = 0;
    /// Whether a value of the type can hold such a state (a list of goals): slean's functions then fill
    /// it in what they give Lean's code ([`crate::states`]).
    const CARRIES: bool = Self::STATE != 0;
    /// The value with each such state in it filled for Lean's code.
    fn for_lean(self) -> Self {
        self
    }
    fn from_obj(o: Obj) -> Self;
    fn as_obj(&self) -> &Obj;
    fn into_obj(self) -> Obj;
    /// A borrowed object as `&Self` (unchecked, as [`Obj::cast`]).
    fn cast_ref(o: &Obj) -> &Self {
        // SAFETY: every implementor is `repr(transparent)` over `Obj` (sealed trait).
        unsafe { &*(o as *const Obj as *const Self) }
    }
}

/// The same object as another view (`Obj` as `Lean<Expr>`, …; spec 016: where a port's
/// parameter or result is another view than its caller has).
pub fn retype<A: Value, B: Value>(a: A) -> B {
    B::from_obj(a.into_obj())
}

/// A borrowed object as another view (see [`retype`]).
pub fn retype_ref<A: Value, B: Value>(a: &A) -> &B {
    B::cast_ref(a.as_obj())
}

/// The same objects as other views on both sides of a `Result` (spec 016: where a port's
/// result views differ from its caller's).
pub fn retype_result<A: Value, B: Value, E: Value, F: Value>(r: Result<A, E>) -> Result<B, F> {
    match r {
        Ok(a) => Ok(B::from_obj(a.into_obj())),
        Err(e) => Err(F::from_obj(e.into_obj())),
    }
}

pub(crate) mod sealed {
    pub trait Sealed {}
}

impl sealed::Sealed for Obj {}
impl Value for Obj {
    #[inline]
    fn from_obj(o: Obj) -> Self {
        o
    }
    #[inline]
    fn as_obj(&self) -> &Obj {
        self
    }
    #[inline]
    fn into_obj(self) -> Obj {
        self
    }
}

impl<K: Kind> sealed::Sealed for Lean<K> {}
impl<K: Kind> Value for Lean<K> {
    const STATE: u8 = K::STATE;
    const CARRIES: bool = K::STATE != 0 || K::CARRIES;
    fn for_lean(self) -> Self {
        if K::STATE != 0 {
            crate::states::fill_state(self)
        } else if K::CARRIES {
            Lean::from_obj(K::for_lean(self.obj))
        } else {
            self
        }
    }
    fn from_obj(o: Obj) -> Self {
        Lean::from_obj(o)
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

/// Lean's `Hashable` and `BEq` instances of a type, for `Hash`/`Eq` on its handles (generated
/// from Lean's own instances, never chosen by hand: a Lean hash map shared with compiled code
/// must place keys where Lean does).
pub trait HashEq: Kind {
    /// `hash o` by the type's `Hashable` instance.
    fn lean_hash(o: &Obj) -> u64;
    /// `a == b` by the type's `BEq` instance.
    fn lean_beq(a: &Obj, b: &Obj) -> bool;
}

impl<K: HashEq> std::hash::Hash for Lean<K> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(K::lean_hash(&self.obj));
    }
}

impl<K: HashEq> PartialEq for Lean<K> {
    fn eq(&self, other: &Self) -> bool {
        K::lean_beq(&self.obj, &other.obj)
    }
}

impl<K: HashEq> Eq for Lean<K> {}

#[cfg(test)]
mod retype_tests {
    use crate::{Nat, Obj, retype, retype_ref, retype_result};

    /// spec 016: the view conversions of a call keep the object.
    #[test]
    fn retypes_keep_the_object() {
        let n: Nat = retype(Obj::boxed(5));
        assert_eq!(n.to_u64(), Some(5));
        let o: &Obj = retype_ref(&n);
        let back: Nat = retype(o.clone());
        assert_eq!(back.to_u64(), Some(5));
        let r: Result<Nat, Obj> = retype_result(Ok::<Obj, Obj>(Obj::boxed(7)));
        assert_eq!(r.ok().and_then(|n| n.to_u64()), Some(7));
    }
}
