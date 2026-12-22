//! Maximal sharing (hash-consing) of object graphs: `ShareCommon.shareCommon'`
//! (`lean_sharecommon_quick`, local hash tables) and `ShareCommon.State.shareCommon`
//! (`lean_state_sharecommon`, a state kept in Lean maps), plus the structural `lean_sharecommon_eq`
//! / `lean_sharecommon_hash`. Ported from `src/runtime/sharecommon.cpp` (Lean 4, Apache 2.0).
//! Arrays, scalar arrays, strings, big numbers and constructor objects are shared; closures,
//! thunks, tasks, promises, references and external objects are kept as they are.

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::hash::{hash, hash_str};
use crate::lean::*;
use crate::nat::{mpz_is_neg, mpz_limbs};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

const HEADER: usize = core::mem::size_of::<lean_object>();

/// # Safety
/// `o` is a live object whose bytes `from..to` lie inside it and stay unmodified for `'a`.
unsafe fn bytes<'a>(o: *mut lean_object, from: usize, to: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts((o as *const u8).add(from), to - from) }
}

/// GMP's `mpz_get_si`, truncated to `unsigned` as `mpz::hash` does.
///
/// # Safety
/// `o` is a live big-number object.
unsafe fn mpz_hash(o: *mut lean_object) -> u32 {
    unsafe {
        let lo = mpz_limbs(o).first().copied().unwrap_or(0);
        let si = if mpz_is_neg(o) {
            -1 - ((lo.wrapping_sub(1)) & i64::MAX as u64) as i64
        } else {
            (lo & i64::MAX as u64) as i64
        };
        si as u32
    }
}

/// Bytes of `o` after the header and its object fields (constructor scalars), and its byte size.
///
/// # Safety
/// `o` is a live constructor object.
unsafe fn ctor_scalars(o: *mut lean_object) -> (usize, usize) {
    unsafe {
        let sz = crate::object::lean_object_byte_size(o);
        let off = HEADER + lean_ctor_num_objs(o) as usize * 8;
        (off, sz - off)
    }
}

/// # Safety
/// `a` is a live constructor object; the copy's object fields are left for the caller to set.
unsafe fn copy_ctor_shell(a: *mut lean_object) -> *mut lean_object {
    unsafe {
        let (off, scalar_sz) = ctor_scalars(a);
        let r = lean_alloc_ctor(
            lean_ptr_tag(a) as u32,
            lean_ctor_num_objs(a),
            // fits: the size of a constructor there is
            scalar_sz as u32,
        );
        if scalar_sz > 0 {
            core::ptr::copy_nonoverlapping(
                (a as *const u8).add(off),
                (r as *mut u8).add(off),
                scalar_sz,
            );
        }
        r
    }
}

/// # Safety
/// `a` is a live scalar array object.
unsafe fn copy_sarray(a: *mut lean_object) -> *mut lean_object {
    unsafe {
        let sz = lean_sarray_size(a);
        let elem = lean_sarray_elem_size(a) as usize;
        let r = lean_alloc_sarray(elem as u32, sz, sz);
        core::ptr::copy_nonoverlapping(lean_sarray_cptr(a), lean_sarray_cptr(r), elem * sz);
        r
    }
}

/// # Safety
/// `a` is a live string object.
unsafe fn copy_string(a: *mut lean_object) -> *mut lean_object {
    unsafe {
        let sz = lean_string_size(a);
        let r = lean_alloc_string(sz, sz, lean_string_len(a));
        core::ptr::copy_nonoverlapping(lean_string_cstr(a), lean_string_cstr(r) as *mut u8, sz);
        r
    }
}

/// # Safety
/// `a` is a live big-number object.
unsafe fn copy_mpz(a: *mut lean_object) -> *mut lean_object {
    unsafe { crate::nat::alloc_mpz(&crate::nat::mpz_value(a)) }
}

// ---------------------------------------------------------------------------------------------
// `lean_state_sharecommon`: the state lives in Lean maps, manipulated through closures.

struct State {
    map_find: *mut lean_object,
    map_insert: *mut lean_object,
    set_find: *mut lean_object,
    set_insert: *mut lean_object,
    map: *mut lean_object,
    set: *mut lean_object,
}

impl State {
    /// # Safety
    /// `tc` is a live `ShareCommon.StateFactory` (borrowed; its fields 1 to 4 are the map and set
    /// operations) and `s` an owned `ShareCommon.State` of it (the map and the set), released here.
    unsafe fn new(tc: b_lean_obj_arg, s: lean_obj_arg) -> State {
        unsafe {
            let st = State {
                map_find: lean_ctor_get(tc, 1),
                map_insert: lean_ctor_get(tc, 2),
                set_find: lean_ctor_get(tc, 3),
                set_insert: lean_ctor_get(tc, 4),
                map: lean_ctor_get(s, 0),
                set: lean_ctor_get(s, 1),
            };
            lean_inc(st.map);
            lean_inc(st.set);
            lean_dec(s);
            st
        }
    }

    /// # Safety
    /// `a` is owned; the state's map and set move into the result.
    unsafe fn pack(&mut self, a: lean_obj_arg) -> lean_obj_res {
        unsafe {
            let inner = mk_pair(self.map, self.set);
            self.map = lean_box(0);
            self.set = lean_box(0);
            mk_pair(a, inner)
        }
    }

    /// # Safety
    /// `k` is a live object (borrowed), and the state's closures and map are live.
    unsafe fn map_find(&self, k: b_lean_obj_arg) -> lean_obj_res {
        unsafe {
            lean_inc(self.map_find);
            lean_inc(self.map);
            lean_inc(k);
            lean_apply_2(self.map_find, self.map, k)
        }
    }

    /// # Safety
    /// `k` and `v` are owned, and the state's closures and map are live.
    unsafe fn map_insert(&mut self, k: lean_obj_arg, v: lean_obj_arg) {
        unsafe {
            lean_inc(self.map_insert);
            self.map = lean_apply_3(self.map_insert, self.map, k, v);
        }
    }

    /// # Safety
    /// `o` is a live object (borrowed), and the state's closures and set are live.
    unsafe fn set_find(&self, o: b_lean_obj_arg) -> lean_obj_res {
        unsafe {
            lean_inc(self.set_find);
            lean_inc(self.set);
            lean_inc(o);
            lean_apply_2(self.set_find, self.set, o)
        }
    }

    /// # Safety
    /// `o` is owned, and the state's closures and set are live.
    unsafe fn set_insert(&mut self, o: lean_obj_arg) {
        unsafe {
            lean_inc(self.set_insert);
            self.set = lean_apply_2(self.set_insert, self.set, o);
        }
    }
}

impl Drop for State {
    fn drop(&mut self) {
        // SAFETY: the state owns its map and set (scalars once packed).
        unsafe {
            lean_dec(self.map);
            lean_dec(self.set);
        }
    }
}

/// # Safety
/// The runtime's allocator is set up; `a` and `b` are owned and move into the pair.
unsafe fn mk_pair(a: lean_obj_arg, b: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, a);
        lean_ctor_set(r, 1, b);
        r
    }
}

struct ShareCommonFn {
    state: State,
    children: Vec<*mut lean_object>,
    todo: Vec<*mut lean_object>,
}

impl ShareCommonFn {
    /// Pushes the shared version of `a` on `children` when known; otherwise schedules `a`.
    ///
    /// # Safety
    /// `a` is a scalar or a live object (borrowed) reached from the argument being shared.
    unsafe fn push_child(&mut self, a: b_lean_obj_arg) -> bool {
        unsafe {
            if lean_is_scalar(a) {
                self.children.push(a);
                return true;
            }
            match lean_ptr_tag(a) {
                LeanThunk | LeanTask | LeanRef | LeanExternal | LeanClosure | LeanPromise => {
                    self.children.push(a);
                    return true;
                }
                LeanReserved => lean_internal_panic_unreachable(),
                _ => {}
            }
            let o = self.state.map_find(a);
            if o != lean_box(0) {
                let r = lean_ctor_get(o, 0);
                lean_dec(o);
                // The map still has a reference to `r`.
                self.children.push(r);
                return true;
            }
            self.todo.push(a);
            false
        }
    }

    /// # Safety
    /// `a` is a live object reached from the argument being shared (borrowed) and `new_a` an owned
    /// copy of it over shared children.
    unsafe fn save(&mut self, a: b_lean_obj_arg, mut new_a: lean_obj_arg) {
        unsafe {
            self.todo.pop();
            let found = self.state.set_find(new_a);
            if found != lean_box(0) {
                // We already have a maximally shared term equivalent to `new_a`.
                lean_dec(new_a);
                new_a = lean_ctor_get(found, 0);
                lean_inc(new_a);
                lean_dec(found);
                lean_inc(a);
                self.state.map_insert(a, new_a);
            } else {
                lean_inc(a);
                lean_inc_n(new_a, 3);
                self.state.set_insert(new_a);
                self.state.map_insert(a, new_a);
                self.state.map_insert(new_a, new_a);
            }
        }
    }

    /// # Safety
    /// `a` is a live array object reached from the argument being shared (borrowed).
    unsafe fn visit_array(&mut self, a: b_lean_obj_arg) {
        unsafe {
            self.children.clear();
            let sz = lean_array_size(a);
            let mut missing = false;
            for i in 0..sz {
                if !self.push_child(lean_array_get_core(a, i)) {
                    missing = true;
                }
            }
            if missing {
                return;
            }
            let new_a = lean_alloc_array(sz, sz);
            for i in 0..sz {
                lean_inc(self.children[i]);
                lean_array_set_core(new_a, i, self.children[i]);
            }
            self.save(a, new_a);
        }
    }

    /// # Safety
    /// `a` is a live constructor object reached from the argument being shared (borrowed).
    unsafe fn visit_ctor(&mut self, a: b_lean_obj_arg) {
        unsafe {
            self.children.clear();
            let n = lean_ctor_num_objs(a) as usize;
            let mut missing = false;
            for i in 0..n {
                // fits: a constructor's fields
                if !self.push_child(lean_ctor_get(a, i as u32)) {
                    missing = true;
                }
            }
            if missing {
                return;
            }
            let new_a = copy_ctor_shell(a);
            for i in 0..n {
                lean_inc(self.children[i]);
                // fits: a constructor's fields
                lean_ctor_set(new_a, i as u32, self.children[i]);
            }
            self.save(a, new_a);
        }
    }

    /// # Safety
    /// `a` is an owned scalar or object, released here; the result pairs its shared version with
    /// the state.
    unsafe fn run(&mut self, a: lean_obj_arg) -> lean_obj_res {
        unsafe {
            if self.push_child(a) {
                let r = *self.children.last().unwrap();
                lean_inc(r);
                lean_dec(a);
                return self.state.pack(r);
            }
            while let Some(&curr) = self.todo.last() {
                match lean_ptr_tag(curr) {
                    LeanArray => self.visit_array(curr),
                    LeanScalarArray => self.save(curr, copy_sarray(curr)),
                    LeanString => self.save(curr, copy_string(curr)),
                    LeanMPZ => self.save(curr, copy_mpz(curr)),
                    LeanClosure | LeanThunk | LeanTask | LeanPromise | LeanRef | LeanExternal
                    | LeanReserved => lean_internal_panic_unreachable(),
                    _ => self.visit_ctor(curr),
                }
            }
            let o = self.state.map_find(a);
            let r = lean_ctor_get(o, 0);
            lean_inc(r);
            lean_dec(o);
            lean_dec(a);
            self.state.pack(r)
        }
    }
}

/// `def State.shareCommon {α} {σ : @& StateFactory} (s : State σ) (a : α) : α × State σ`
///
/// # Safety
/// Lean's `ShareCommon.State.shareCommon` ABI: `tc` is a live `StateFactory` (borrowed), `s` an
/// owned `State` of it and `a` an owned object.
#[inline(always)]
unsafe fn state_sharecommon_raw(
    tc: b_lean_obj_arg,
    s: lean_obj_arg,
    a: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let mut f = ShareCommonFn {
            state: State::new(tc, s),
            children: Vec::new(),
            todo: Vec::new(),
        };
        f.run(a)
    }
}

// ---------------------------------------------------------------------------------------------
// `lean_sharecommon_quick`: local hash tables.
//
// Objects in the cache and the set are not reference counted by the tables: the cache's keys are
// sub-objects of the argument (alive throughout), its values and the set's elements are new
// objects that end up inside the result.

#[derive(Default)]
struct PassHasher(u64);

impl Hasher for PassHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 << 8 | b as u64).wrapping_mul(0x100000001b3);
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = n;
    }
    fn write_usize(&mut self, n: usize) {
        // pointers: drop the alignment bits and mix
        self.0 = ((n >> 3) as u64).wrapping_mul(0x9e3779b97f4a7c15);
    }
}

type Pass = BuildHasherDefault<PassHasher>;

/// This table's hash of a constructor object of header `(tag, other)` whose data past the header
/// is `len` bytes read as `words` (the last one zero past `len`): FxHash's word step, then a final
/// mix for the table's top bits. A constructor is only ever compared with constructors, so it
/// need not agree with `lean_sharecommon_hash`.
#[inline]
fn ctor_hash(tag: u8, other: u32, words: &[u64], len: usize) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut h = ((tag as u64) | (other as u64) << 8 | (len as u64) << 40).wrapping_mul(K);
    for &w in &words[..len.div_ceil(8)] {
        h = (h.rotate_left(5) ^ w).wrapping_mul(K);
    }
    h ^ (h >> 29)
}

/// An array or constructor object whose copy waits for its children's shared versions: the walk's own
/// stack, not the thread's (spec 010 FR74), so that a list of any length can be shared.
struct Waiting {
    /// The object.
    a: *mut lean_object,
    /// Where its copy's data starts in [`ShareCommonQuick::words`]: the data as it will lie past the
    /// copy's header for a constructor (spec 010 FR40: a member of the set equal to the copy is found
    /// without allocating it, which most visited nodes of a term with repeated subterms would free
    /// again right away), the elements alone for an array.
    base: usize,
    /// Its children, how many it has and how many of their shared versions are there.
    children: *const *mut lean_object,
    count: usize,
    done: usize,
    array: bool,
}

/// Takes a reference to a single-threaded object of the cache or the set; overflowing the count
/// panics instead of wrapping into the sticky range.
///
/// # Safety
/// `o` is a live single-threaded object of the cache or the set.
#[inline(always)]
unsafe fn inc_st(o: *mut lean_object) {
    unsafe {
        let (rc, overflow) = lean_internal_get_rc(o).overflowing_add(1);
        lean_internal_set_rc(o, rc);
        if overflow {
            crate::object::lean_internal_panic_rc_overflow();
        }
    }
}

#[derive(Default)]
pub struct ShareCommonQuick {
    cache: HashMap<usize, *mut lean_object, Pass>,
    /// The hash-consed objects with their structural hashes (`lean_sharecommon_hash`), each
    /// computed once: neither a lookup followed by an insertion nor the table's growth hashes an
    /// object again.
    set: hashbrown::HashTable<(u64, *mut lean_object)>,
    /// Also look `a` up in the set (when the input may contain already hash-consed terms).
    pub check_set: bool,
    /// The objects being copied, outermost first, and their copies' data.
    waiting: Vec<Waiting>,
    words: Vec<u64>,
}

impl ShareCommonQuick {
    /// The member of the set structurally equal to `a` (`lean_sharecommon_eq`), whose hash is `h`.
    ///
    /// # Safety
    /// `a` is a live heap object (borrowed).
    unsafe fn find(&self, h: u64, a: *mut lean_object) -> Option<*mut lean_object> {
        // SAFETY: `a` is live (the caller's contract) and so are the set's members (see `visit`).
        unsafe {
            self.set
                .find(h, |&(h2, b)| h2 == h && lean_sharecommon_eq(b, a) != 0)
                .map(|&(_, b)| b)
        }
    }

    /// Adds `a` (not in the set), of hash `h`, to the set.
    fn insert(&mut self, h: u64, a: *mut lean_object) {
        self.set.insert_unique(h, (h, a), |&(h2, _)| h2);
    }

    /// # Safety
    /// `a` is a live heap object reached from the argument being shared (borrowed).
    unsafe fn check_cache(&mut self, a: *mut lean_object) -> Option<*mut lean_object> {
        unsafe {
            if lean_is_exclusive(a) {
                return None;
            }
            if let Some(&r) = self.cache.get(&(a as usize)) {
                inc_st(r);
                return Some(r);
            }
            if self.check_set {
                // The hash `a` has in the table: `ctor_hash` of its data for a constructor.
                let tag = lean_ptr_tag(a);
                let h = if tag > LeanMaxCtorTag {
                    lean_sharecommon_hash(a)
                } else {
                    let len = crate::object::lean_object_data_byte_size(a) - HEADER;
                    let mut data = vec![0u64; len.div_ceil(8)];
                    core::ptr::copy_nonoverlapping(
                        (a as *const u8).add(HEADER),
                        data.as_mut_ptr() as *mut u8,
                        len,
                    );
                    ctor_hash(tag, lean_ptr_other(a), &data, len)
                };
                if let Some(r) = self.find(h, a) {
                    inc_st(r);
                    return Some(r);
                }
            }
            None
        }
    }

    /// # Safety
    /// `a` is a live object reached from the argument being shared (borrowed) and `new_a` an owned
    /// copy of it over shared children.
    unsafe fn save(&mut self, a: *mut lean_object, new_a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let h = lean_sharecommon_hash(new_a);
            let result = match self.find(h, new_a) {
                None => {
                    self.insert(h, new_a);
                    new_a
                }
                Some(r) => {
                    lean_dec_ref(new_a);
                    inc_st(r);
                    r
                }
            };
            if !lean_is_exclusive(a) {
                self.cache.insert(a as usize, result);
            }
            result
        }
    }

    /// Scalar arrays, strings and big numbers: shared as they are.
    ///
    /// # Safety
    /// `a` is a live scalar array, string or big number reached from the argument being shared
    /// (borrowed); returns a new reference.
    unsafe fn visit_terminal(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let h = lean_sharecommon_hash(a);
            let a = match self.find(h, a) {
                Some(r) => r,
                None => {
                    self.insert(h, a);
                    a
                }
            };
            lean_inc_ref(a);
            a
        }
    }

    /// The copy of the array `w.a` over its shared elements, now all there.
    ///
    /// # Safety
    /// `w` is the innermost waiting object, an array, taken off the stack.
    unsafe fn finish_array(&mut self, w: Waiting) -> *mut lean_object {
        // SAFETY: `w.a` is live and unmodified ([`Self::visit`]'s contract); the elements' shared
        // versions, owned, move into the copy.
        unsafe {
            let new_a = lean_alloc_array(w.count, w.count);
            for (i, c) in self.words.drain(w.base..).enumerate() {
                lean_array_set_core(new_a, i, c as usize as *mut lean_object);
            }
            self.save(w.a, new_a)
        }
    }

    /// The copy of the constructor object `w.a` over its shared children, now all there, built only
    /// when the set has no equal object: its data is hashed, then compared byte for byte with the
    /// set's members of that hash, as `lean_sharecommon_eq` compares them with the copy (same tag,
    /// field count and size: a constructor object holds no big number).
    ///
    /// # Safety
    /// `w` is the innermost waiting object, a constructor, taken off the stack.
    unsafe fn finish_ctor(&mut self, w: Waiting) -> *mut lean_object {
        // SAFETY: `w.a` is live and unmodified ([`Self::visit`]'s contract), and so are the set's
        // members; the children's shared versions, owned, move into the copy or are released.
        unsafe {
            let (a, n) = (w.a, w.count);
            let sz = crate::object::lean_object_data_byte_size(a);
            let (tag, other) = (lean_ptr_tag(a), lean_ptr_other(a));
            let len = sz - HEADER;
            let words = &self.words[w.base..];
            let h = ctor_hash(tag, other, words, len);
            let found = self
                .set
                .find(h, |&(h2, b)| {
                    // Same header and size, then the data a word at a time, the tail byte by byte
                    // (the object may end before its last word does): `lean_sharecommon_eq`'s
                    // relation for constructors.
                    if h2 != h
                        || lean_ptr_tag(b) != tag
                        || lean_ptr_other(b) != other
                        || crate::object::lean_object_data_byte_size(b) != sz
                    {
                        return false;
                    }
                    let p = (b as *const u8).add(HEADER);
                    let (full, rem) = (len / 8, len % 8);
                    (0..full).all(|i| (p.add(8 * i) as *const u64).read_unaligned() == words[i])
                        && (rem == 0
                            || core::slice::from_raw_parts(p.add(8 * full), rem)
                                == &words[full].to_le_bytes()[..rem])
                })
                .map(|&(_, b)| b);
            let children = words[..n].iter().map(|&c| c as usize as *mut lean_object);
            let result = match found {
                Some(r) => {
                    // The copy would have held these references and been freed at once.
                    for c in children {
                        lean_dec(c);
                    }
                    inc_st(r);
                    r
                }
                None => {
                    let new_a = copy_ctor_shell(a);
                    for (i, c) in children.enumerate() {
                        // fits: a constructor's fields
                        lean_ctor_set(new_a, i as u32, c);
                    }
                    self.insert(h, new_a);
                    new_a
                }
            };
            self.words.truncate(w.base);
            if !lean_is_exclusive(a) {
                self.cache.insert(a as usize, result);
            }
            result
        }
    }

    /// The shared version of `a` when it is known without its children's, else `a` waits for them.
    ///
    /// # Safety
    /// As [`Self::visit`]'s.
    #[inline(always)]
    unsafe fn enter(&mut self, a: *mut lean_object) -> Option<*mut lean_object> {
        // SAFETY: the caller's.
        unsafe {
            if lean_is_scalar(a) {
                return Some(a);
            }
            let tag = lean_ptr_tag(a);
            match tag {
                LeanClosure | LeanThunk | LeanTask | LeanPromise | LeanRef | LeanExternal
                | LeanReserved => {
                    lean_inc_ref(a);
                    return Some(a);
                }
                LeanMPZ | LeanScalarArray | LeanString => return Some(self.visit_terminal(a)),
                _ => {}
            }
            if let Some(r) = self.check_cache(a) {
                return Some(r);
            }
            let base = self.words.len();
            let array = tag == LeanArray;
            let (children, count) = if array {
                let n = lean_array_size(a);
                self.words.resize(base + n, 0);
                (lean_array_cptr(a), n)
            } else {
                let n = lean_ctor_num_objs(a) as usize;
                let len = crate::object::lean_object_data_byte_size(a) - HEADER;
                // room for the fields, then the scalars as they are, a word at a time
                self.words.resize(base + n, 0);
                let scalars = (a as *const u8).add(HEADER + 8 * n);
                let bytes = len - 8 * n;
                for at in (0..bytes).step_by(8) {
                    let mut word = [0; 8];
                    let k = (bytes - at).min(8);
                    core::ptr::copy_nonoverlapping(scalars.add(at), word.as_mut_ptr(), k);
                    self.words.push(u64::from_ne_bytes(word));
                }
                (lean_ctor_obj_cptr(a), n)
            };
            self.waiting.push(Waiting {
                a,
                base,
                children,
                count,
                done: 0,
                array,
            });
            None
        }
    }

    /// The maximally shared version of `a` (borrowed); the result is owned.
    ///
    /// # Safety
    /// `a` is a scalar or a live object (borrowed) that stays alive and unmodified while `self` is
    /// used (the cache keys its sub-objects by address).
    pub unsafe fn visit(&mut self, a: *mut lean_object) -> *mut lean_object {
        // SAFETY: `a` and all it reaches are live and unmodified (the caller's); a waiting object's
        // `done` child is one of its children.
        unsafe {
            let outer = self.waiting.len();
            if let Some(r) = self.enter(a) {
                return r;
            }
            'object: loop {
                let at = self.waiting.len() - 1;
                let w = &self.waiting[at];
                let (base, children, count) = (w.base, w.children, w.count);
                for i in w.done..count {
                    let Some(r) = self.enter(*children.add(i)) else {
                        self.waiting[at].done = i;
                        continue 'object;
                    };
                    self.words[base + i] = r as usize as u64;
                }
                let w = self.waiting.pop().expect("the object");
                let r = if w.array {
                    self.finish_array(w)
                } else {
                    self.finish_ctor(w)
                };
                if at == outer {
                    return r;
                }
                let parent = self.waiting.last_mut().expect("what it is a child of");
                self.words[parent.base + parent.done] = r as usize as u64;
                parent.done += 1;
            }
        }
    }
}

impl Borrowed<'_> {
    /// [`lean_sharecommon_eq`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn sharecommon_eq(self, o2: Borrowed<'_>) -> u8 {
        let o1 = self.obj();
        let o2 = o2.obj();
        // SAFETY: the objects as `lean_sharecommon_eq`'s Lean signature declares them (the frame's
        // contract); owned ones passed on, the result owned.
        unsafe {
            'raw: {
                let sz1 = crate::object::lean_object_data_byte_size(o1);
                let sz2 = crate::object::lean_object_data_byte_size(o2);
                if sz1 != sz2 {
                    break 'raw 0;
                }
                // compare relevant parts of the header
                let tag = lean_ptr_tag(o1);
                if tag != lean_ptr_tag(o2) || lean_ptr_other(o1) != lean_ptr_other(o2) {
                    break 'raw 0;
                }
                if tag == LeanMPZ {
                    break 'raw (mpz_is_neg(o1) == mpz_is_neg(o2) && mpz_limbs(o1) == mpz_limbs(o2))
                        as u8;
                }
                (bytes(o1, HEADER, sz1) == bytes(o2, HEADER, sz2)) as u8
            }
        }
    }

    /// [`lean_sharecommon_hash`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn sharecommon_hash(self) -> u64 {
        let o = self.obj();
        // SAFETY: the objects as `lean_sharecommon_hash`'s Lean signature declares them (the
        // frame's contract); owned ones passed on, the result owned.
        unsafe {
            'raw: {
                let tag = lean_ptr_tag(o);
                if tag == LeanMPZ {
                    break 'raw hash(tag as u64, mpz_hash(o) as u64);
                }
                let sz = crate::object::lean_object_data_byte_size(o);
                // hash relevant parts of the header (as a C++ `unsigned`)
                let init = hash(tag as u64, lean_ptr_other(o) as u64) as u32;
                hash_str(bytes(o, HEADER, sz), init as u64)
            }
        }
    }

    /// [`lean_state_sharecommon`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn state_sharecommon(self, s: Owned, a: Owned) -> Owned {
        // SAFETY: the objects as `lean_state_sharecommon`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(state_sharecommon_raw(
                self.obj(),
                s.into_raw(),
                a.into_raw(),
            ))
        }
    }

    /// [`lean_sharecommon_quick`] (spec 003 FR19).
    ///
    /// `def ShareCommon.shareCommon' (a : @& α) : α := a`
    #[inline(always)]
    pub(crate) fn sharecommon_quick(self) -> Owned {
        let a = self.obj();
        // SAFETY: the objects as `lean_sharecommon_quick`'s Lean signature declares them (the
        // frame's contract); owned ones passed on, the result owned.
        unsafe { Owned::from_raw(ShareCommonQuick::default().visit(a)) }
    }
}

#[abi(frame)]
pub fn lean_sharecommon_eq(o1: Borrowed<'_>, o2: Borrowed<'_>) -> u8 {
    o1.sharecommon_eq(o2)
}

#[abi(frame)]
pub fn lean_sharecommon_hash(o: Borrowed<'_>) -> u64 {
    o.sharecommon_hash()
}

/// `def State.shareCommon {α} {σ : @& StateFactory} (s : State σ) (a : α) : α × State σ`
#[abi(frame)]
pub fn lean_state_sharecommon(tc: Borrowed<'_>, s: Owned, a: Owned) -> Owned {
    tc.state_sharecommon(s, a)
}

/// `def ShareCommon.shareCommon' (a : @& α) : α := a`
#[abi(frame)]
pub fn lean_sharecommon_quick(a: Borrowed<'_>) -> Owned {
    a.sharecommon_quick()
}
