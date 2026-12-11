//! `sharecommon_persistent_fn` (`runtime/sharecommon.cpp` of Lean v4.36.0): a maximally shared
//! copy of an object graph, as `environment::add_theorem` makes of a theorem's type and value
//! before checking them.

use rustc_hash::FxHashMap;
use slean_rt::lean::*;
use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};

unsafe extern "C-unwind" {
    fn lean_sharecommon_eq(o1: *mut lean_object, o2: *mut lean_object) -> u8;
    fn lean_sharecommon_hash(o: *mut lean_object) -> u64;
}

#[derive(Default, Clone, Copy)]
struct PassHasher(u64);
impl Hasher for PassHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, v: u64) {
        self.0 = v;
    }
}
#[derive(Default, Clone, Copy)]
struct PassBuild;
impl BuildHasher for PassBuild {
    type Hasher = PassHasher;
    fn build_hasher(&self) -> PassHasher {
        PassHasher(0)
    }
}

/// The hash-consing set (`m_set`): structural equality by `lean_sharecommon_eq` within a
/// `lean_sharecommon_hash` bucket.
fn set_find(
    set: &HashMap<u64, Vec<*mut lean_object>, PassBuild>,
    o: *mut lean_object,
) -> Option<*mut lean_object> {
    let h = unsafe { lean_sharecommon_hash(o) };
    set.get(&h)?
        .iter()
        .copied()
        .find(|&c| unsafe { lean_sharecommon_eq(c, o) != 0 })
}

fn set_insert(set: &mut HashMap<u64, Vec<*mut lean_object>, PassBuild>, o: *mut lean_object) {
    let h = unsafe { lean_sharecommon_hash(o) };
    set.entry(h).or_default().push(o);
}

/// `inc_st`.
unsafe fn inc_st(o: *mut lean_object) {
    unsafe {
        let rc = lean_internal_get_rc(o);
        assert!(rc != i32::MAX, "reference count overflow");
        lean_internal_set_rc(o, rc + 1);
    }
}

/// `sharecommon_quick_fn` with the persistent wrapper's saved references.
pub struct ShareCommonPersistent {
    cache: FxHashMap<*mut lean_object, *mut lean_object>,
    set: HashMap<u64, Vec<*mut lean_object>, PassBuild>,
    saved: Vec<crate::obj::Obj>,
}

impl Default for ShareCommonPersistent {
    fn default() -> Self {
        Self::new()
    }
}

impl ShareCommonPersistent {
    pub fn new() -> Self {
        ShareCommonPersistent {
            cache: FxHashMap::default(),
            set: HashMap::with_hasher(PassBuild),
            saved: Vec::new(),
        }
    }

    unsafe fn check_cache(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            if !lean_is_exclusive(a)
                && let Some(&r) = self.cache.get(&a)
            {
                inc_st(r);
                return r;
            }
        }
        std::ptr::null_mut()
    }

    unsafe fn save(&mut self, a: *mut lean_object, new_a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let result = match set_find(&self.set, new_a) {
                None => {
                    set_insert(&mut self.set, new_a);
                    new_a
                }
                Some(r) => {
                    lean_dec_ref(new_a);
                    inc_st(r);
                    r
                }
            };
            if !lean_is_exclusive(a) {
                self.cache.insert(a, result);
            }
            result
        }
    }

    unsafe fn visit_terminal(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let a = match set_find(&self.set, a) {
                None => {
                    set_insert(&mut self.set, a);
                    a
                }
                Some(r) => r,
            };
            lean_inc_ref(a);
            a
        }
    }

    unsafe fn visit_array(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let r = self.check_cache(a);
            if !r.is_null() {
                return r;
            }
            let sz = lean_array_size(a);
            let new_a = lean_alloc_array(sz, sz);
            for i in 0..sz {
                let v = self.visit(lean_array_get_core(a, i));
                lean_array_set_core(new_a, i, v);
            }
            self.save(a, new_a)
        }
    }

    unsafe fn visit_ctor(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            let r = self.check_cache(a);
            if !r.is_null() {
                return r;
            }
            let num_objs = lean_ctor_num_objs(a);
            let tag = lean_ptr_tag(a) as u32;
            let sz = lean_object_byte_size(a) as u32;
            let scalar_offset = std::mem::size_of::<lean_object>() as u32 + num_objs * 8;
            let scalar_sz = sz - scalar_offset;
            let new_a = lean_alloc_ctor(tag, num_objs, scalar_sz);
            for i in 0..num_objs {
                let v = self.visit(lean_ctor_get(a, i));
                lean_ctor_set(new_a, i, v);
            }
            if scalar_sz > 0 {
                std::ptr::copy_nonoverlapping(
                    (a as *const u8).add(scalar_offset as usize),
                    (new_a as *mut u8).add(scalar_offset as usize),
                    scalar_sz as usize,
                );
            }
            self.save(a, new_a)
        }
    }

    unsafe fn visit(&mut self, a: *mut lean_object) -> *mut lean_object {
        unsafe {
            if lean_is_scalar(a) {
                return a;
            }
            let tag = lean_ptr_tag(a);
            if [
                LeanClosure,
                LeanThunk,
                LeanTask,
                LeanPromise,
                LeanRef,
                LeanExternal,
                LeanReserved,
            ]
            .contains(&tag)
            {
                lean_inc_ref(a);
                a
            } else if [LeanMPZ, LeanScalarArray, LeanString].contains(&tag) {
                self.visit_terminal(a)
            } else if tag == LeanArray {
                self.visit_array(a)
            } else {
                self.visit_ctor(a)
            }
        }
    }

    /// `operator()`: an owned, maximally shared copy of `e` (borrowed).
    pub fn share(&mut self, e: &crate::obj::Obj) -> crate::obj::Obj {
        unsafe {
            let r = self.check_cache(e.raw());
            if !r.is_null() {
                return crate::obj::Obj::from_owned(r);
            }
            self.saved.push(e.clone());
            let r = self.visit(e.raw());
            self.saved.push(crate::obj::Obj::from_borrowed(r));
            crate::obj::Obj::from_owned(r)
        }
    }
}
