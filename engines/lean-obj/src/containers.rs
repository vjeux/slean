//! Typed runtime values: [`LArray`], [`LString`], [`Nat`].

use crate::Persistent;
use crate::obj::{Obj, Value, sealed};
use slean_rt::lean::{
    ANY_MAY_BE_A_FILES, STRING_IS_A_FILES, lean_alloc_array, lean_alloc_string,
    lean_array_capacity, lean_array_cptr, lean_array_push, lean_array_size, lean_box, lean_dec,
    lean_ensure_exclusive_array, lean_inc, lean_is_exclusive, lean_is_marked_linear_core,
    lean_mark_linear_core, lean_object, lean_string_byte_size, lean_string_capacity,
    lean_string_cstr, lean_string_is_marked_linear, lean_string_len, lean_string_mark_linear_core,
    lean_string_size, lean_string_wcstr, lean_to_array, lean_to_string, string_is_marked_a_files,
    string_is_text, string_mark_a_files, string_mark_no_text, string_may_be_no_text,
};
use std::marker::PhantomData;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Whether `o` carries Lean's linear mark (`lean_is_marked_linear_core`: its header's linear bit),
/// for [`LString`] and [`LArray`] alike.
fn marked_linear(o: &Obj) -> bool {
    // SAFETY: a live object's header bit.
    unsafe { lean_is_marked_linear_core(o.as_raw()) }
}

/// Sets Lean's linear mark on `o`, which must be exclusive (`lean_mark_linear_core`'s precondition,
/// checked), for [`LString`] and [`LArray`] alike.
fn mark_linear_exclusive(o: &Obj) {
    assert!(o.is_exclusive(), "marking a shared object linear");
    // SAFETY: the only reference; the linear bit is header state no reader depends on for memory
    // safety.
    unsafe { lean_mark_linear_core(o.as_raw()) }
}

/// A Lean `Array T` (a runtime array object of `T`s).
#[repr(transparent)]
pub struct LArray<T> {
    obj: Obj,
    _t: PhantomData<fn() -> T>,
}

impl<T: Value> sealed::Sealed for LArray<T> {}
impl<T: Value> Value for LArray<T> {
    const CARRIES: bool = T::CARRIES;
    fn for_lean(mut self) -> Self {
        if T::CARRIES && !self.is_empty() {
            let mut m = self.make_mut();
            for i in 0..m.len() {
                let v = m.take(i);
                m.set(i, v.for_lean());
            }
        }
        self
    }
    fn from_obj(o: Obj) -> Self {
        LArray {
            obj: o,
            _t: PhantomData,
        }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl<T: Value> Clone for LArray<T> {
    fn clone(&self) -> Self {
        LArray {
            obj: self.obj.clone(),
            _t: PhantomData,
        }
    }
}

impl<T: Value> LArray<T> {
    pub fn new() -> Self {
        // `lean_mk_empty_array` is `lean_alloc_array(0, 0)`.
        Self::with_capacity(0)
    }

    /// Whether the array carries Lean's linear mark (`lean_array_is_marked_linear`).
    pub fn is_marked_linear(&self) -> bool {
        self.check();
        marked_linear(&self.obj)
    }

    /// `lean_array_mark_linear`: the array with the linear mark set, in place when exclusive, else
    /// on a copy (lean.h's `lean_ensure_exclusive_array`, as [`LArray::make_mut`] copies).
    pub fn mark_linear(mut self) -> Self {
        self.check();
        let _ = self.make_mut();
        mark_linear_exclusive(&self.obj);
        self
    }

    #[inline]
    fn check(&self) {
        assert!(self.obj.is_array(), "not an array");
    }

    /// The elements, borrowed (one shape check for the whole array). One that gets them when somebody first reads it has them after this
    /// ([`LArray::to_fill`]).
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        let there = self.there();
        match there.is_empty() && self.has_room() {
            true => self.late(),
            false => there,
        }
    }

    /// The elements that are there by now: none of an array that waits for them. For whoever only looks what the array is, and mustn't have it filled for that.
    #[inline]
    pub fn there(&self) -> &[T] {
        self.check();
        // SAFETY: an array object (those who ask have looked), whose first `size` slots hold valid elements owned by the
        // array, which `&self` keeps alive; `T` and `Obj` are `repr(transparent)` over the slot's
        // pointer. (Another thread may give one that's empty its elements meanwhile, once: `LArray::fill`, which writes the size last.)
        unsafe {
            let o = self.obj.as_raw();
            let size = size_word(o).load(Ordering::Acquire);
            std::slice::from_raw_parts(lean_array_cptr(o) as *const T, size)
        }
    }

    #[inline]
    fn has_room(&self) -> bool {
        // SAFETY: an array object (those who ask have looked).
        unsafe { lean_array_capacity(self.obj.as_raw()) != 0 }
    }

    /// The elements of an array that has room and none by now.
    #[cold]
    #[inline(never)]
    fn late(&self) -> &[T] {
        // SAFETY: an array object (those who ask have looked).
        unsafe { slean_rt::object::with_entries(self.obj.as_raw()) };
        self.there()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Element `i` (borrowed), `None` out of bounds.
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        // (who gets one goes by nothing else)
        self.there().get(i).or_else(|| self.as_slice().get(i))
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
        self.as_slice().iter()
    }

    /// `a.push v` (in place when exclusive; with room, inline).
    #[inline]
    pub fn push(self, v: T) -> Self {
        self.check();
        let a = self.obj.into_raw();
        let v = v.into_obj().into_raw();
        // SAFETY: an owned array object (checked) and an owned element: an exclusive array with
        // room takes the element in its first free slot, which `array_push_in_room` asks for; else
        // `lean_array_push` consumes both (copying a shared array).
        Self::from_obj(unsafe {
            Obj::from_raw(
                if lean_is_exclusive(a) && lean_array_capacity(a) > lean_array_size(a) {
                    slean_rt::object::array_push_in_room(a, v)
                } else {
                    lean_array_push(a, v)
                },
            )
        })
    }

    /// An empty array with room for `cap` elements (`Array.mkEmpty cap`): pushing up to `cap`
    /// elements then allocates nothing more.
    pub fn with_capacity(cap: usize) -> Self {
        // SAFETY: a fresh, empty array object of capacity `cap`, owned.
        Self::from_obj(unsafe { Obj::from_raw(lean_alloc_array(0, cap)) })
    }

    /// The array of `v`'s elements, allocated once at its exact size and each written to its slot
    /// (pushing onto `Array.empty` grew the array by copying `log2 n` times; pushing each onto the
    /// array of its size checked it and its room every time).
    pub fn from_vec(v: Vec<T>) -> Self {
        let n = v.len();
        // SAFETY: a fresh array object of size and capacity `n`, each of whose slots takes over
        // one owned reference of `v`'s, which yields exactly `n`.
        Self::from_obj(unsafe {
            let a = lean_alloc_array(n, n);
            let slots = lean_array_cptr(a);
            for (i, x) in v.into_iter().enumerate() {
                *slots.add(i) = x.into_obj().into_raw();
            }
            Obj::from_raw(a)
        })
    }

    /// The array of `s`'s elements, each retained, allocated once at its exact size (`Array.extract`'s).
    pub fn from_slice(s: &[T]) -> Self {
        let n = s.len();
        // SAFETY: a fresh array object of size and capacity `n`, each of whose slots takes one reference of its own to
        // `s`'s element there.
        Self::from_obj(unsafe {
            let a = lean_alloc_array(n, n);
            let slots = lean_array_cptr(a);
            for (i, x) in s.iter().enumerate() {
                *slots.add(i) = x.clone().into_obj().into_raw();
            }
            Obj::from_raw(a)
        })
    }

    /// `mkArray n v` (`Array.replicate`): `n` references to `v`.
    pub fn replicate(n: usize, v: T) -> Self {
        let p = v.into_obj().into_raw();
        // SAFETY: a fresh array object of size and capacity `n`; each slot takes one reference to
        // `p` (retained `n` times; the reference given up by `v` is released when `n` is 0).
        Self::from_obj(unsafe {
            let a = lean_alloc_array(n, n);
            let slots = lean_array_cptr(a);
            for i in 0..n {
                lean_inc(p);
                *slots.add(i) = p;
            }
            lean_dec(p);
            Obj::from_raw(a)
        })
    }

    /// The array for in-place update: `self` itself when exclusive, else a copy (elements
    /// retained) that replaces `self`, as Lean's `Array.set!` does
    /// (`lean_ensure_exclusive_array`: the copy keeps the linear mark, whose array may not be copied
    /// under `LEAN_ABORT_ON_NONLINEAR`).
    pub fn make_mut(&mut self) -> ArrayMut<'_, T> {
        self.check();
        if !self.obj.is_exclusive() {
            let a = std::mem::replace(&mut self.obj, Obj::boxed(0)).into_raw();
            // SAFETY: an owned array object (checked), which the call takes; its result is owned.
            self.obj = unsafe { Obj::from_raw(lean_ensure_exclusive_array(a)) };
        }
        ArrayMut { arr: self }
    }

    /// `a.set! i v`: in place when exclusive, a copy otherwise. Panics out of bounds.
    pub fn set(mut self, i: usize, v: T) -> Self {
        self.make_mut().set(i, v);
        self
    }

    /// The same array with its elements read as untyped objects.
    pub fn as_objs(&self) -> &LArray<Obj> {
        LArray::<Obj>::cast_ref(&self.obj)
    }
}

impl LArray<Obj> {
    /// The same array with its elements read as `U`s: sound memory-wise, since every typed read
    /// checks the element's shape (spec 016 FR2).
    pub fn assume_elems<U: Value>(self) -> LArray<U> {
        LArray::from_obj(self.obj)
    }

    /// spec 017 FR59: a persistent array of `n` elements that are given later, in place, by
    /// [`LArray::fill`]: until then it is empty.
    pub fn to_fill(n: usize) -> Self {
        Self::all_to_fill(&[n]).pop().expect("the one")
    }

    /// Such arrays for so many elements each. Nobody writes into them but [`LArray::fill`] (spec 003 FR33), once whoever made them is done (`slean_rt::alloc::close`).
    pub fn all_to_fill(room: &[usize]) -> Vec<Self> {
        let made = slean_rt::given::arrays(room).into_iter();
        // SAFETY: new array objects without an element, which are never freed.
        made.map(|a| Self::from_obj(unsafe { Obj::from_raw(a) }))
            .collect()
    }

    /// Gives an array of [`LArray::to_fill`] its elements, as many as it was made for, once (an array
    /// with elements is left as it is): whoever holds the array has them from then on. Who reads it here
    /// has it filled ([`LArray::as_slice`]); Lean's code reads it as it is, and is given none that waits.
    pub fn fill(&self, elems: &[Persistent<Obj>]) {
        self.check();
        // (whether it's one that was made to be filled is asked where that's known: `slean_rt::given`)
        let elements = elems.iter().map(|x| x.get().as_raw());
        // SAFETY: elements that are never freed.
        unsafe { slean_rt::given::fill(self.obj.as_raw(), elements) };
    }

    /// Whether the array may be one of [`LArray::to_fill`] whose elements aren't there yet. Hardly any other empty array has room, so
    /// nobody has to look for those in a table.
    pub fn may_wait(&self) -> bool {
        self.check();
        // SAFETY: an array object (checked).
        unsafe { slean_rt::object::may_wait(self.obj.as_raw()) }
    }

    /// Whether the array has no elements and won't get any: it isn't one of [`LArray::to_fill`] that waits. (Asked without a look at who made it, so it may say no of an
    /// empty array that has room.)
    pub fn stays_empty(&self) -> bool {
        // (one of a file's that nobody has read has some: pack_read.rs' `entries`)
        if slean_os::late::is_late(self.obj.addr()) {
            return false;
        }
        // (in this order: one that's given its elements between the two has them at the second)
        !self.may_wait() && !self.filled()
    }

    /// Whether the array has elements, on a thread that may see [`LArray::fill`] at work on another:
    /// if it has, all of them are there.
    pub fn filled(&self) -> bool {
        self.check();
        // SAFETY: an array object (checked), whose size word is readable.
        unsafe { size_word(self.obj.as_raw()).load(Ordering::Acquire) != 0 }
    }
}

/// The word that holds the size of the array `o`.
///
/// # Safety
/// `o` is a live array object, and the word is read and written atomically alone while another thread
/// may write it.
unsafe fn size_word<'a>(o: *mut lean_object) -> &'a AtomicUsize {
    // SAFETY: the caller's contract; an aligned `usize` of the object.
    unsafe { AtomicUsize::from_ptr(std::ptr::addr_of_mut!((*lean_to_array(o)).m_size)) }
}

/// An exclusive array being updated in place ([`LArray::make_mut`]).
pub struct ArrayMut<'a, T: Value> {
    arr: &'a mut LArray<T>,
}

impl<T: Value> ArrayMut<'_, T> {
    pub fn len(&self) -> usize {
        self.arr.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn slot(&self, i: usize) -> *mut *mut slean_rt::lean::lean_object {
        let n = self.len();
        assert!(i < n, "index {i} of an array of {n} elements");
        // SAFETY: in bounds of the array object.
        unsafe { lean_array_cptr(self.arr.obj.as_raw()).add(i) }
    }

    /// Takes element `i` out, leaving `box(0)` (for updating it in place in turn).
    pub fn take(&mut self, i: usize) -> T {
        let s = self.slot(i);
        // SAFETY: the array is exclusive (make_mut), so no one else reads the slot; the element's
        // reference moves out and box(0) owns nothing.
        T::from_obj(unsafe {
            let v = *s;
            *s = lean_box(0);
            Obj::from_raw(v)
        })
    }

    /// Replaces element `i` (the old one is released).
    pub fn set(&mut self, i: usize, v: T) {
        let s = self.slot(i);
        // SAFETY: exclusive, as for `take`; the new element's reference is taken over, then the old
        // one released: the slot never holds a released reference, even when the release unwinds
        // (a finalizer that panics), after which the array still owns what its slot holds.
        unsafe {
            let old = *s;
            *s = v.into_obj().into_raw();
            drop(Obj::from_raw(old));
        }
    }

    /// The elements, mutably: the array is exclusive ([`LArray::make_mut`]), so nothing else reads
    /// its slots while the slice lives. Writing an element releases the one it replaces, as in a
    /// `Vec`.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        let n = self.len();
        // SAFETY: an exclusive array object whose first `n` slots hold valid elements owned by the
        // array; `&mut self` borrows it uniquely for the slice's lifetime; `T` and `Obj` are
        // `repr(transparent)` over the slot's pointer, so the slice's owned values are the slots'
        // references (a write drops the old one, a swap or rotation moves them).
        unsafe {
            std::slice::from_raw_parts_mut(lean_array_cptr(self.arr.obj.as_raw()) as *mut T, n)
        }
    }

    /// `a.insertIdx i v`: `v` appended, then rotated down to slot `i`, the elements from `i` on
    /// shifted up by one slot in one `memmove` (Lean's `Array.insertIdx` swaps it down one slot
    /// at a time). Panics when `i > len`.
    pub fn insert(&mut self, i: usize, v: T) {
        let n = self.len();
        assert!(i <= n, "insert at {i} into an array of {n} elements");
        self.push(v);
        self.as_mut_slice()[i..].rotate_right(1);
    }

    /// Appends `v` (growing the array as Lean's `Array.push` does).
    pub fn push(&mut self, v: T) {
        // in place: the array is exclusive
        *self.arr = std::mem::take(&mut *self.arr).push(v);
    }

    /// Removes and returns the last element, `None` when empty (`lean_array_pop` of an array that is held once).
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        let last = self.len().checked_sub(1)?;
        let a = self.arr.obj.as_raw();
        // SAFETY: an array object with an element `last` (`len` checks both), exclusive (make_mut): the element's
        // reference moves out of its slot, which the size says is none from here on, before anyone reads either.
        Some(T::from_obj(unsafe {
            let v = *lean_array_cptr(a).add(last);
            (*lean_to_array(a)).m_size = last;
            Obj::from_raw(v)
        }))
    }
}

impl<T: Value> Default for LArray<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// `Array.map`-style construction: the elements pushed in order.
impl<T: Value> FromIterator<T> for LArray<T> {
    fn from_iter<I: IntoIterator<Item = T>>(it: I) -> Self {
        it.into_iter().fold(Self::new(), |a, x| a.push(x))
    }
}

/// A Lean `String`.
#[repr(transparent)]
#[derive(Clone)]
pub struct LString {
    obj: Obj,
}

impl sealed::Sealed for LString {}
impl Value for LString {
    fn from_obj(o: Obj) -> Self {
        LString { obj: o }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

/// The number of characters of `s`: its length when it is ASCII (a word at a time), as most names and
/// messages are (`chars().count()` of short strings goes byte by byte: about 65k start-up calls).
#[inline]
fn char_len(s: &str) -> usize {
    if s.is_ascii() {
        s.len()
    } else {
        s.chars().count()
    }
}

/// spec 010 FR84: the text that slean's own code reads where a string's bytes `b` may be none ([`slean_base::utf8::read`]).
/// Kept for as long as the process runs, once for each such string: nobody but a false proof, `unsafe` code or C code makes
/// one.
#[cold]
#[inline(never)]
fn text_of(b: &[u8]) -> &str {
    use std::collections::HashMap;
    static TEXTS: slean_base::sync::Mutex<Option<HashMap<Box<[u8]>, &'static str>>> =
        slean_base::sync::Mutex::new(None);
    let mut texts = TEXTS.lock().unwrap_or_else(|e| e.into_inner());
    let texts = texts.get_or_insert_default();
    if let Some(text) = texts.get(b) {
        return text;
    }
    let text: &'static str = Box::leak(slean_base::utf8::read(b).into());
    texts.insert(b.into(), text);
    text
}

impl LString {
    pub fn new(s: &str) -> LString {
        // (its bytes are UTF-8)
        Self::with_len(s.as_bytes(), char_len(s), true)
    }

    /// The string of the bytes `s`, whatever they are (`lean_mk_string_from_bytes_unchecked`): bytes
    /// that a proof says are UTF-8, which may be a false one, or cut out of a string. As in Lean's
    /// runtime it holds them as they are, and has the characters that one counts there.
    pub fn from_bytes(s: &[u8]) -> LString {
        match std::str::from_utf8(s) {
            Ok(text) => Self::new(text),
            Err(_) => Self::with_len(s, slean_rt::string::utf8_strlen(s), false),
        }
    }

    /// The string of the bytes `s`, which has `chars` characters, `text` if they are UTF-8 (spec 010 FR84).
    #[inline]
    fn with_len(s: &[u8], chars: usize, text: bool) -> LString {
        let n = s.len();
        // SAFETY: a fresh string object (lean_alloc_string, the layout primitive) with room for
        // the bytes and the NUL; size (bytes + NUL), capacity and length (characters) are set to
        // match, and the string is marked where the bytes are no UTF-8.
        unsafe {
            let o = lean_alloc_string(n + 1, n + 1, chars);
            let d = lean_string_wcstr(o);
            std::ptr::copy_nonoverlapping(s.as_ptr(), d, n);
            *d.add(n) = 0;
            if !text {
                string_mark_no_text(o);
            }
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    /// The part of the string from byte `b` to byte `e`. Where every character is a byte, as the
    /// string's own length says, those of the part need no counting.
    pub fn part(&self, b: usize, e: usize) -> LString {
        let whole = self.as_bytes();
        match self.text_part(b, e) {
            Some(t) if self.utf8_len() == whole.len() => {
                Self::with_len(t.as_bytes(), t.len(), true)
            }
            Some(t) => Self::new(t),
            None => Self::from_bytes(&whole[b..e]),
        }
    }

    /// The text of the part of the string from byte `b` to byte `e` (as [`LString::as_str`]).
    pub fn text_between(&self, b: usize, e: usize) -> &str {
        self.text_part(b, e).unwrap_or_else(|| {
            let part = &self.as_bytes()[b..e];
            std::str::from_utf8(part).unwrap_or_else(|_| text_of(part))
        })
    }

    /// That part, where the string is a text and characters start at both ends.
    #[inline]
    fn text_part(&self, b: usize, e: usize) -> Option<&str> {
        self.is_text().then(|| self.as_str().get(b..e))?
    }

    /// The string of the ASCII bytes `bytes`, as Lean's runtime makes one
    /// (`mk_ascii_string_unchecked`): its length is its size, with none of the UTF-8 checking and
    /// counting a `&str` takes. Panics when a byte is not ASCII.
    pub fn from_ascii(bytes: &[u8]) -> LString {
        assert!(bytes.is_ascii(), "not ASCII");
        let n = bytes.len();
        // SAFETY: a fresh string object (lean_alloc_string, the layout primitive) with room for
        // the bytes and the NUL; ASCII bytes are valid UTF-8 of one character each, and size
        // (bytes + NUL), capacity and length are set to match.
        unsafe {
            let o = lean_alloc_string(n + 1, n + 1, n);
            let d = lean_string_wcstr(o);
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), d, n);
            *d.add(n) = 0;
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    /// An empty string with room for `bytes` bytes.
    pub fn with_capacity(bytes: usize) -> LString {
        // SAFETY: a fresh string object of size 1 (the NUL) and the given capacity plus the NUL.
        unsafe {
            let o = lean_alloc_string(1, bytes + 1, 0);
            *lean_string_wcstr(o) = 0;
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    #[inline]
    fn check(&self) {
        assert!(self.obj.is_string(), "not a string");
    }

    /// The string as a text. (Whoever needs the string's own bytes, where they are none, asks for those: what goes
    /// into a file, what is compared or hashed, a name or a literal that the kernel gets, which refuses them.)
    #[inline]
    pub fn as_str(&self) -> &str {
        let b = self.as_bytes();
        if self.may_be_no_text() && !self.is_text() {
            return text_of(b);
        }
        debug_assert!(
            std::str::from_utf8(b).is_ok(),
            "spec 010 FR84: a string that is no text isn't marked: {b:x?}"
        );
        // SAFETY: spec 010 FR84: a string that isn't marked holds UTF-8: whoever made it had a text, or looked.
        unsafe { std::str::from_utf8_unchecked(b) }
    }

    /// spec 010 FR84: whether the string is marked as one whose bytes may be no UTF-8.
    #[inline]
    fn may_be_no_text(&self) -> bool {
        self.check();
        // SAFETY: a string object's header.
        unsafe { string_may_be_no_text(self.obj.as_raw()) }
    }

    /// Whether the string's bytes are a text: every string that was made without a false proof, `unsafe` code or C.
    /// (One that C code wrote is looked at the first time that somebody asks.)
    #[inline]
    pub fn is_text(&self) -> bool {
        let text = !self.may_be_no_text() || std::str::from_utf8(self.as_bytes()).is_ok();
        if text && self.may_be_no_text() {
            // SAFETY: a live string that has the mark, and holds UTF-8.
            unsafe { string_is_text(self.obj.as_raw()) }
        }
        text
    }

    /// spec 043 FR20: this very string is the text of a file whose commands' reads are noted, and says so from now on. Whether it can: a persistent one can't
    /// ([`LString::any_may_be_a_files`]).
    pub fn is_a_files(&self) -> bool {
        self.check();
        // SAFETY: a live string.
        unsafe { string_mark_a_files(self.obj.as_raw()) }
    }

    /// Whether it says so.
    pub fn is_marked_as_a_files(&self) -> bool {
        self.check();
        // SAFETY: a live string.
        unsafe { string_is_marked_a_files(self.obj.as_raw()) }
    }

    /// There's such a text that doesn't say so: from now on whoever is told of one for its mark (`slean_rt::lean::Held::a_files`) is told of every string.
    pub fn any_may_be_a_files() {
        ANY_MAY_BE_A_FILES.store(STRING_IS_A_FILES, Ordering::Relaxed);
    }

    /// The UTF-8 bytes (without the NUL). Inline, as the array accessors are: `String` equality
    /// and hashing call it for every name component they read.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.check();
        // SAFETY: a string object holds `size - 1` bytes then a NUL; they live as long as the
        // object, which `&self` keeps alive.
        unsafe {
            let p = self.obj.as_raw();
            std::slice::from_raw_parts(lean_string_cstr(p), lean_string_size(p) - 1)
        }
    }

    /// The length in characters (`String.length`).
    #[inline]
    pub fn utf8_len(&self) -> usize {
        self.check();
        // SAFETY: a string object's header field.
        unsafe { lean_string_len(self.obj.as_raw()) }
    }

    /// The size in bytes (NUL included) and the capacity of the string object.
    fn size_cap(&self) -> (usize, usize) {
        let p = self.obj.as_raw();
        // SAFETY: a string object's header fields.
        unsafe { (lean_string_size(p), lean_string_capacity(p)) }
    }

    /// `String.markLinear`: sets the linear bit (in place when exclusive, else on a copy, as
    /// Lean's `lean_string_mark_linear` does through `lean_string_ensure_exclusive`).
    pub fn mark_linear(self) -> LString {
        self.check();
        let s = if self.obj.is_exclusive() {
            self
        } else {
            let (_, cap) = self.size_cap();
            self.copy_nonlinear(cap)
        };
        mark_linear_exclusive(&s.obj);
        s
    }

    /// Whether `String.markLinear` marked the string (its header's linear bit).
    #[inline]
    pub fn is_marked_linear(&self) -> bool {
        self.check();
        marked_linear(&self.obj)
    }

    /// A copy with capacity `cap` (bytes, NUL included) that keeps the linear mark; a marked
    /// string copied this way is a non-linear use, which panics under `LEAN_ABORT_ON_NONLINEAR`
    /// (Lean's `lean_copy_string_nonlinear`).
    fn copy_nonlinear(&self, cap: usize) -> LString {
        self.check_nonlinear_copy();
        self.copy_nonlinear_unchecked(cap)
    }

    /// Ends the process when a string marked linear is about to be copied and
    /// `LEAN_ABORT_ON_NONLINEAR` asks for that.
    fn check_nonlinear_copy(&self) {
        if self.is_marked_linear() && slean_base::env::LEAN_ABORT_ON_NONLINEAR.is_set() {
            // Lean's `lean_internal_panic` after a backtrace: "INTERNAL PANIC: ..." and exit code 1.
            slean_rt::object::nonlinear_panic(
                b"string marked by `String.markLinear` was used non-linearly",
            );
        }
    }

    /// Room for `extra` more bytes, by Lean's growth rules: a shared string is copied with
    /// capacity `(size + extra) * 2`; an exclusive one without room is reallocated to
    /// `capacity + size + extra` (`string_ensure_capacity`), keeping the linear mark.
    pub fn reserve(self, extra: usize) -> LString {
        self.check();
        let (size, cap) = self.size_cap();
        if !self.obj.is_exclusive() {
            return self.copy_nonlinear((size + extra) * 2);
        }
        if size + extra <= cap {
            return self;
        }
        let cap = cap + size + extra;
        // SAFETY: the only reference to the string (checked), which goes on as the one that comes back.
        unsafe {
            let p = self.obj.as_raw();
            let had = lean_string_byte_size(p);
            if slean_rt::alloc::may_grow(had)
                && let Some(o) = slean_rt::alloc::grown(p, had, 32 + cap)
            {
                std::mem::forget(self);
                (*lean_to_string(o)).m_capacity = cap;
                return LString {
                    obj: Obj::from_raw(o),
                };
            }
        }
        // The old block is released when `self` drops (it is exclusive, so it is freed).
        self.copy_nonlinear_unchecked(cap)
    }

    /// `copy_nonlinear` without the linearity check (an exclusive string's reallocation).
    fn copy_nonlinear_unchecked(&self, cap: usize) -> LString {
        let p = self.obj.as_raw();
        // SAFETY: a fresh string object with the source's size (bytes and NUL), length and marks and a
        // capacity of at least that size.
        unsafe {
            let size = lean_string_size(p);
            let o = lean_alloc_string(size, cap.max(size), lean_string_len(p));
            if lean_string_is_marked_linear(p) {
                lean_string_mark_linear_core(o);
            }
            if string_may_be_no_text(p) {
                string_mark_no_text(o);
            }
            std::ptr::copy_nonoverlapping(lean_string_cstr(p), lean_string_wcstr(o), size);
            LString {
                obj: Obj::from_raw(o),
            }
        }
    }

    /// The bytes `t` of `chars` characters after the string's own, `text` if they are UTF-8: in the string itself where nobody
    /// else holds it and it has room for `room` bytes more, else in what [`LString::reserve`] makes with room for `grow`.
    #[inline(always)]
    fn with(self, t: &[u8], chars: usize, text: bool, room: usize, grow: usize) -> LString {
        self.check();
        let (size, cap) = self.size_cap();
        let s = match self.obj.is_exclusive() && size + room <= cap {
            true => self,
            false => self.reserve(grow),
        };
        s.append_in_place(t, chars, text)
    }

    /// Appends bytes known to have room in an exclusive string (after `reserve`), `text` if they are UTF-8.
    #[inline(always)]
    fn append_in_place(self, t: &[u8], chars: usize, text: bool) -> LString {
        let p = self.obj.as_raw();
        // SAFETY: the only reference (checked), with room for the new bytes and the NUL after
        // the old bytes (`size - 1` of them); size and length are updated to match, and the string
        // is marked where the bytes are no UTF-8.
        unsafe {
            let size = lean_string_size(p);
            assert!(self.obj.is_exclusive() && size + t.len() <= lean_string_capacity(p));
            let d = lean_string_wcstr(p);
            std::ptr::copy_nonoverlapping(t.as_ptr(), d.add(size - 1), t.len());
            *d.add(size - 1 + t.len()) = 0;
            let s = lean_to_string(p);
            (*s).m_size = size + t.len();
            (*s).m_length += chars;
            if !text {
                string_mark_no_text(p);
            }
        }
        self
    }

    /// `s.push c` (`lean_string_push`): in place when exclusive with room for any character,
    /// else `reserve(5)` first.
    #[inline]
    pub fn push(self, c: char) -> LString {
        self.push_bytes(c.encode_utf8(&mut [0; 4]).as_bytes(), true)
    }

    /// The string with one more character of the bytes `t`, `text` if they are UTF-8: a number that is no character
    /// gives Lean's runtime bytes that are none (spec 010 FR84).
    #[inline]
    pub fn push_bytes(self, t: &[u8], text: bool) -> LString {
        self.with(t, 1, text, 4, 5)
    }

    /// `s ++ t`: `reserve` for the new bytes, then in place.
    #[inline]
    pub fn append(self, t: &str) -> LString {
        self.with(t.as_bytes(), char_len(t), true, t.len(), t.len())
    }

    /// `s ++ t` (`lean_string_append`), whose characters `t` has counted.
    #[inline]
    pub fn append_string(self, t: &LString) -> LString {
        let bytes = t.as_bytes();
        let (chars, text) = (t.utf8_len(), !t.may_be_no_text());
        self.with(bytes, chars, text, bytes.len(), bytes.len())
    }

    /// `String.set` of a character of the bytes `new`, `text` if they are UTF-8, over the one that starts at byte `i` (as
    /// many bytes as its first says, or all there are: `lean_string_utf8_set`): in place when the string is
    /// exclusive and both take as many bytes, else in a new string, which keeps the linear mark (and
    /// refuses to be one of a shared marked string as [`LString::reserve`] does). Panics past the end.
    pub fn set_char(self, i: usize, new: &[u8], text: bool) -> LString {
        let (before, rest) = self.as_bytes().split_at(i);
        let first = *rest.first().expect("a character");
        let old = slean_base::utf8::width(first).min(rest.len());
        let p = self.obj.as_raw();
        let text = text && !self.may_be_no_text();
        if self.obj.is_exclusive() && new.len() == old {
            // SAFETY: the only reference; a character replaces one of as many bytes, so size and length are
            // unchanged, and the string is marked where the bytes are no UTF-8.
            unsafe {
                std::ptr::copy_nonoverlapping(new.as_ptr(), lean_string_wcstr(p).add(i), old);
                if !text {
                    string_mark_no_text(p);
                }
            }
            return self;
        }
        if !self.obj.is_exclusive() {
            self.check_nonlinear_copy();
        }
        let after = &rest[old..];
        let n = before.len() + new.len() + after.len();
        // the same number of characters
        let r = Self::with_capacity(n);
        let r = r.append_in_place(before, 0, text);
        let r = r.append_in_place(new, 0, text);
        let r = r.append_in_place(after, self.utf8_len(), text);
        if self.is_marked_linear() {
            mark_linear_exclusive(&r.obj);
        }
        r
    }

    /// `String.set` of an ASCII character over an ASCII one at byte `i`: in place when
    /// exclusive, else on a copy of the same capacity. Panics unless both are ASCII and `i` is
    /// in bounds.
    #[inline]
    pub fn set_ascii_byte(self, i: usize, b: u8) -> LString {
        let bytes = self.as_bytes();
        assert!(
            i < bytes.len() && bytes[i] < 128 && b < 128,
            "set_ascii_byte: not an ASCII byte at {i}"
        );
        let s = if self.obj.is_exclusive() {
            self
        } else {
            let (_, cap) = self.size_cap();
            self.copy_nonlinear(cap)
        };
        // SAFETY: the only reference; an ASCII byte replaces an ASCII byte, so the bytes stay
        // UTF-8 and size and length are unchanged.
        unsafe {
            *lean_string_wcstr(s.obj.as_raw()).add(i) = b;
        }
        s
    }
}

/// A Lean `Nat`: a boxed small number or a big number object.
#[repr(transparent)]
#[derive(Clone)]
pub struct Nat {
    obj: Obj,
}

impl sealed::Sealed for Nat {}
impl Value for Nat {
    fn from_obj(o: Obj) -> Self {
        Nat { obj: o }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl Nat {
    #[inline]
    pub fn small(n: usize) -> Nat {
        // (a boxed scalar has 63 bits)
        if n >> 63 == 0 {
            Nat { obj: Obj::boxed(n) }
        } else {
            Nat::from_u64(n as u64)
        }
    }

    /// The value when it fits a boxed scalar.
    #[inline]
    pub fn to_small(&self) -> Option<usize> {
        self.obj.unbox()
    }
}

impl std::fmt::Debug for LString {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

/// A Lean `Task T`: a value computed by another thread, or already there (`Task.pure`).
#[repr(transparent)]
pub struct LTask<T> {
    obj: Obj,
    _t: PhantomData<fn() -> T>,
}

/// A Lean `Thunk T`: a value computed on first access by its closure, then kept.
#[repr(transparent)]
pub struct LThunk<T> {
    obj: Obj,
    _t: PhantomData<fn() -> T>,
}

impl<T: Value> sealed::Sealed for LThunk<T> {}
impl<T: Value> Value for LThunk<T> {
    fn from_obj(o: Obj) -> Self {
        LThunk {
            obj: o,
            _t: PhantomData,
        }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl<T: Value> Clone for LThunk<T> {
    fn clone(&self) -> Self {
        LThunk {
            obj: self.obj.clone(),
            _t: PhantomData,
        }
    }
}

impl<T: Value> LThunk<T> {
    /// `Thunk.mk f` (lean.h `lean_mk_thunk`): a thunk whose value `f ()` computes on first access
    /// ([`LThunk::get`]).
    pub fn mk(f: crate::closure::Closure) -> Self {
        // SAFETY: lean_mk_thunk consumes the closure and returns an owned thunk object.
        Self::from_obj(unsafe {
            Obj::from_raw(slean_rt::lean::lean_mk_thunk(f.into_obj().into_raw()))
        })
    }

    /// `Thunk.pure v`: a thunk already holding its value.
    pub fn pure(v: T) -> Self {
        // SAFETY: lean_thunk_pure consumes the value and returns an owned thunk object.
        Self::from_obj(unsafe {
            Obj::from_raw(slean_rt::lean::lean_thunk_pure(v.into_obj().into_raw()))
        })
    }

    /// `t.get` (lean.h `lean_thunk_get`): the thunk's value, borrowed from the thunk; the first
    /// access runs its closure (another thread's concurrent first access waits for it).
    pub fn get(&self) -> &T {
        let p = self.obj.as_raw();
        assert!(
            !self.obj.is_scalar() && self.obj.tag() == Some(slean_rt::lean::LeanThunk as u8),
            "not a thunk: {:?}",
            self.obj
        );
        // SAFETY: a thunk object (checked); `lean_thunk_get` returns once its value is set, and a
        // forced thunk's `m_value` slot is never written again while the thunk lives, which
        // `&self` ensures. `AtomicPtr<lean_object>` has the layout of the pointer, which `T` is
        // `repr(transparent)` over. (Where the value is a session's own, spec 044 FR60, so is the thunk that has it, and lives as long as the session.)
        unsafe {
            let p = slean_rt::session::thunk_of(p);
            slean_rt::lean::lean_thunk_get(p);
            let slot = std::ptr::addr_of!((*slean_rt::lean::lean_to_thunk(p)).m_value);
            T::cast_ref(&*(slot as *const Obj))
        }
    }
}

impl<T: Value> sealed::Sealed for LTask<T> {}
impl<T: Value> Value for LTask<T> {
    fn from_obj(o: Obj) -> Self {
        LTask {
            obj: o,
            _t: PhantomData,
        }
    }
    fn as_obj(&self) -> &Obj {
        &self.obj
    }
    fn into_obj(self) -> Obj {
        self.obj
    }
}

impl<T: Value> Clone for LTask<T> {
    fn clone(&self) -> Self {
        LTask {
            obj: self.obj.clone(),
            _t: PhantomData,
        }
    }
}

/// spec 031 FR88, spec 043 FR5: has `f` told every value compiled Lean code takes out of a task
/// (slean-rt-core's `task_reads`): once per process, the first `f` given.
pub fn on_compiled_task_read(f: fn(&Obj)) {
    static READ: slean_base::sync::OnceLock<fn(&Obj)> = slean_base::sync::OnceLock::new();
    fn told(v: *mut slean_rt::lean::lean_object) {
        if let Some(f) = READ.get() {
            // SAFETY: the runtime tells of a live value (or scalar), borrowed for the call.
            f(unsafe { crate::ffi::borrow::<Obj>(&v) });
        }
    }
    let _ = READ.set(f);
    slean_rt::task_reads::set_hook(told);
}

impl<T: Value> LTask<T> {
    /// `Task.pure v`: a finished task.
    pub fn pure(v: T) -> Self {
        // SAFETY: lean_task_pure consumes the value and returns an owned task object.
        Self::from_obj(unsafe {
            Obj::from_raw(slean_rt::lean::lean_task_pure(v.into_obj().into_raw()))
        })
    }

    /// `t.get`: the task's value, borrowed from the task; blocks until the task has finished.
    pub fn get(&self) -> &T {
        self.value(true).expect("a task waited for has its value")
    }

    /// [`LTask::get`], by a thread that reports what a `lean` has to say: none when that one's end comes before (spec 010 FR101).
    pub fn get_to_report(&self, reporting: &slean_rt::reporting::Reporting) -> Option<&T> {
        // SAFETY: a task object, which lives as long as `self`.
        let has_one = unsafe { reporting.has_more(self.task()) };
        has_one.then(|| self.get())
    }

    /// [`LTask::get_to_report`], which returns `None` where the task has no value and nobody goes on who could give it one, and `Some(None)` where the end comes.
    pub fn get_to_report_while_somebody_goes_on(
        &self,
        reporting: &slean_rt::reporting::Reporting,
    ) -> Option<Option<&T>> {
        // SAFETY: as above.
        let has_one = unsafe { reporting.has_more_while_somebody_goes_on(self.task()) }?;
        Some(has_one.then(|| self.get()))
    }

    /// The same where it was told `None` and could do nothing about that: what was so then doesn't count any more ([`slean_rt::reporting::Reporting::has_more_at_the_next_rest`]).
    pub fn get_to_report_at_the_next_rest(
        &self,
        reporting: &slean_rt::reporting::Reporting,
    ) -> Option<Option<&T>> {
        // SAFETY: as above.
        let has_one = unsafe { reporting.has_more_at_the_next_rest(self.task()) }?;
        Some(has_one.then(|| self.get()))
    }

    /// The same once the end comes, of a task that stands before something that was there by then: none when nobody works on it.
    pub fn get_before_the_end(&self, reporting: &slean_rt::reporting::Reporting) -> Option<&T> {
        // SAFETY: as above.
        let has_one = unsafe { reporting.has_this_yet(self.task()) };
        has_one.then(|| self.get())
    }

    /// The task's value if it has finished (`IO.hasFinished`), without waiting for it.
    pub fn try_get(&self) -> Option<&T> {
        self.value(false)
    }

    /// Waits until the task has its value, for as long as anything of the session's works that may give it one: whether it has one ([`slean_rt::task::ends_if_nobody_goes_on`]).
    pub fn ends_if_nobody_goes_on(&self) -> bool {
        // SAFETY: a task object (checked), borrowed for the call.
        unsafe { slean_rt::task::ends_if_nobody_goes_on(self.task()) }
    }

    /// The task object: whoever made this said that it's one.
    fn task(&self) -> *mut slean_rt::lean::lean_object {
        assert!(
            !self.obj.is_scalar() && self.obj.tag() == Some(slean_rt::lean::LeanTask as u8),
            "not a task: {:?}",
            self.obj
        );
        self.obj.as_raw()
    }

    /// The task's value, waited for (`wait`) or only if it is there.
    fn value(&self, wait: bool) -> Option<&T> {
        let p = self.task();
        // SAFETY: a task object (checked); `task_value` returns once its value is set, and
        // `lean_io_get_task_state_core` reads its state (2: finished, its value set); a finished task's
        // `m_value` slot is never written again while the task lives, which `&self` ensures.
        // `AtomicPtr<lean_object>` has the layout of the pointer, which `T` is `repr(transparent)`
        // over.
        unsafe {
            if wait {
                slean_rt::task::task_value(p);
            } else if slean_rt::lean::lean_io_get_task_state_core(p) != 2 {
                return None;
            }
            let slot = std::ptr::addr_of!((*slean_rt::lean::lean_to_task(p)).m_value);
            Some(T::cast_ref(&*(slot as *const Obj)))
        }
    }
}

fn is_a_promise(promise: &Obj) -> &Obj {
    assert!(
        promise.tag() == Some(slean_rt::lean::LeanPromise as u8),
        "not a promise: {promise:?}"
    );
    promise
}

/// The promise is that of a cancellation token of slean's own ([`slean_rt::task::is_for_a_token_of_sleans`]).
pub fn is_for_a_token_of_sleans(promise: &Obj) {
    // SAFETY: a promise (checked), which lives as long as the borrow.
    unsafe { slean_rt::task::is_for_a_token_of_sleans(is_a_promise(promise).as_raw()) }
}

/// Compiled code is about to ask whether a cancellation token of slean's own is set, whose flag the reference cell `flag` is ([`slean_rt::cell_reads`]).
pub fn asks_a_token(flag: &Obj) {
    assert!(
        flag.tag() == Some(slean_rt::lean::LeanRef as u8),
        "not a reference: {flag:?}"
    );
    // SAFETY: a cell (checked), which lives as long as the borrow.
    slean_rt::cell_reads::asks_a_token(unsafe { slean_rt::frame::FromC::from_c(flag.as_raw()) })
}

/// Whether that was said of it.
pub fn is_of_a_token_of_sleans(promise: &Obj) -> bool {
    // SAFETY: as above.
    unsafe { slean_rt::task::is_of_a_token_of_sleans(is_a_promise(promise).as_raw()) }
}

/// Resolves the promise with `value`, unless it's resolved; nobody is told of it ([`slean_rt::cell_reads`]).
pub fn resolve_promise(promise: &Obj, value: Obj) {
    assert!(
        promise.tag() == Some(slean_rt::lean::LeanPromise as u8),
        "not a promise: {promise:?}"
    );
    // SAFETY: a promise (checked), borrowed for the call, which takes the value.
    unsafe { slean_rt::task::resolve_promise(value.into_raw(), promise.as_raw()) }
}
