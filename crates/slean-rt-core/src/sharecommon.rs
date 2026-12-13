//! Maximal sharing (hash-consing) of object graphs: `ShareCommon.shareCommon'`
//! (`lean_sharecommon_quick`, local hash tables) and `ShareCommon.State.shareCommon`
//! (`lean_state_sharecommon`, a state kept in Lean maps), plus the structural `lean_sharecommon_eq`
//! / `lean_sharecommon_hash`. Ported from `src/runtime/sharecommon.cpp` (Lean 4, Apache 2.0).
//! Arrays, scalar arrays, strings, big numbers and constructor objects are shared; closures,
//! thunks, tasks, promises, references and external objects are kept as they are.

use crate::abi;
use crate::hash::{hash, hash_str};
use crate::lean::*;
use crate::nat::{mpz_is_neg, mpz_limbs};
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

const HEADER: usize = core::mem::size_of::<lean_object>();

/// # Safety
/// `o` is a live object whose bytes `from..to` lie inside it and stay unmodified for `'a`.
unsafe fn bytes<'a>(o: *mut lean_object, from: usize, to: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts((o as *const u8).add(from), to - from) }
}

/// # Safety
/// `o1` and `o2` are live heap objects (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_sharecommon_eq(o1: b_lean_obj_arg, o2: b_lean_obj_arg) -> u8 {
    unsafe {
        let sz1 = crate::object::lean_object_data_byte_size(o1);
        let sz2 = crate::object::lean_object_data_byte_size(o2);
        if sz1 != sz2 {
            return 0;
        }
        // compare relevant parts of the header
        let tag = lean_ptr_tag(o1);
        if tag != lean_ptr_tag(o2) || lean_ptr_other(o1) != lean_ptr_other(o2) {
            return 0;
        }
        if tag == LeanMPZ {
            return (mpz_is_neg(o1) == mpz_is_neg(o2) && mpz_limbs(o1) == mpz_limbs(o2)) as u8;
        }
        (bytes(o1, HEADER, sz1) == bytes(o2, HEADER, sz2)) as u8
    }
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

/// # Safety
/// `o` is a live heap object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_sharecommon_hash(o: b_lean_obj_arg) -> u64 {
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag == LeanMPZ {
            return hash(tag as u64, mpz_hash(o) as u64);
        }
        let sz = crate::object::lean_object_data_byte_size(o);
        // hash relevant parts of the header (as a C++ `unsigned`)
        let init = hash(tag as u64, lean_ptr_other(o) as u64) as u32;
        hash_str(bytes(o, HEADER, sz), init as u64)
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
            lean_ctor_num_objs(a) as u32,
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
#[abi]
pub unsafe extern "C-unwind" fn lean_state_sharecommon(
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

/// An object in the hash-consing set: structural hash and equality.
#[derive(Clone, Copy)]
struct Shared(*mut lean_object);

impl std::hash::Hash for Shared {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // SAFETY: the set's elements are live objects (see `ShareCommonQuick`).
        state.write_u64(unsafe { lean_sharecommon_hash(self.0) });
    }
}

impl PartialEq for Shared {
    fn eq(&self, other: &Self) -> bool {
        // SAFETY: as for `hash`.
        unsafe { lean_sharecommon_eq(self.0, other.0) != 0 }
    }
}

impl Eq for Shared {}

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
    set: HashSet<Shared, Pass>,
    /// Also look `a` up in the set (when the input may contain already hash-consed terms).
    pub check_set: bool,
}

impl ShareCommonQuick {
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
                if let Some(r) = self.set.get(&Shared(a)) {
                    let r = r.0;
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
            let result = match self.set.get(&Shared(new_a)) {
                None => {
                    self.set.insert(Shared(new_a));
                    new_a
                }
                Some(r) => {
                    let r = r.0;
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
            let a = match self.set.get(&Shared(a)) {
                Some(r) => r.0,
                None => {
                    self.set.insert(Shared(a));
                    a
                }
            };
            lean_inc_ref(a);
            a
        }
    }

    /// # Safety
    /// `a` is a live array object reached from the argument being shared (borrowed).
    unsafe fn visit_array(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            if let Some(r) = self.check_cache(a) {
                return r;
            }
            let sz = lean_array_size(a);
            let new_a = lean_alloc_array(sz, sz);
            for i in 0..sz {
                let c = self.visit(lean_array_get_core(a, i));
                lean_array_set_core(new_a, i, c);
            }
            self.save(a, new_a)
        }
    }

    /// # Safety
    /// `a` is a live constructor object reached from the argument being shared (borrowed).
    unsafe fn visit_ctor(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            if let Some(r) = self.check_cache(a) {
                return r;
            }
            let new_a = copy_ctor_shell(a);
            for i in 0..lean_ctor_num_objs(a) as u32 {
                let c = self.visit(lean_ctor_get(a, i));
                lean_ctor_set(new_a, i, c);
            }
            self.save(a, new_a)
        }
    }

    /// The maximally shared version of `a` (borrowed); the result is owned.
    ///
    /// # Safety
    /// `a` is a scalar or a live object (borrowed) that stays alive and unmodified while `self` is
    /// used (the cache keys its sub-objects by address).
    pub unsafe fn visit(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            if lean_is_scalar(a) {
                return a;
            }
            match lean_ptr_tag(a) {
                LeanClosure | LeanThunk | LeanTask | LeanPromise | LeanRef | LeanExternal
                | LeanReserved => {
                    lean_inc_ref(a);
                    a
                }
                LeanMPZ | LeanScalarArray | LeanString => self.visit_terminal(a),
                LeanArray => self.visit_array(a),
                _ => self.visit_ctor(a),
            }
        }
    }
}

/// `def ShareCommon.shareCommon' (a : @& α) : α := a`
///
/// # Safety
/// Lean's `ShareCommon.shareCommon'` ABI: `a` is a scalar or a live object (borrowed).
#[abi]
pub unsafe extern "C-unwind" fn lean_sharecommon_quick(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { ShareCommonQuick::default().visit(a) }
}
