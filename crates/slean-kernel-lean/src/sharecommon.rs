//! `sharecommon_persistent_fn` (`runtime/sharecommon.cpp` of Lean v4.36.0): a maximally shared
//! copy of an object graph, as `environment::add_theorem` makes of a theorem's type and value
//! before checking them.
//!
//! The C++ cache and set hold raw pointers; here they hold references (lean-obj's safe API,
//! spec 003 DEC-4), which [`ShareCommonPersistent::release_tables`] gives back once the sharing
//! is done, so the reference counts the type checker then sees (its caches test sharing) are the
//! C++'s.

use crate::obj::{Obj, ObjExt as _};
use lean_obj::{LArray, Value};
use rustc_hash::FxHashMap;
use slean_rt::lean::{
    LeanArray, LeanClosure, LeanExternal, LeanMPZ, LeanPromise, LeanRef, LeanReserved,
    LeanScalarArray, LeanString, LeanTask, LeanThunk,
};
use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};

lean_obj::import! {
    fn lean_sharecommon_eq(o1: &Obj, o2: &Obj) -> u8 = "lean_sharecommon_eq";
    fn lean_sharecommon_hash(o: &Obj) -> u64 = "lean_sharecommon_hash";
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

type Set = HashMap<u64, Vec<Obj>, PassBuild>;

/// The hash-consing set (`m_set`): structural equality by `lean_sharecommon_eq` within a
/// `lean_sharecommon_hash` bucket.
fn set_find<'a>(set: &'a Set, o: &Obj) -> Option<&'a Obj> {
    let h = lean_sharecommon_hash(o);
    set.get(&h)?.iter().find(|c| lean_sharecommon_eq(c, o) != 0)
}

fn set_insert(set: &mut Set, o: &Obj) {
    let h = lean_sharecommon_hash(o);
    set.entry(h).or_default().push(o.clone());
}

/// `sharecommon_quick_fn` with the persistent wrapper's saved references.
pub struct ShareCommonPersistent {
    /// Input object (by address, kept alive by `saved`) ↦ its shared copy.
    cache: FxHashMap<usize, Obj>,
    set: Set,
    saved: Vec<Obj>,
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

    fn check_cache(&self, a: &Obj) -> Option<Obj> {
        if a.is_exclusive() {
            return None;
        }
        self.cache.get(&a.addr()).cloned()
    }

    fn save(&mut self, a: &Obj, new_a: Obj) -> Obj {
        let result = match set_find(&self.set, &new_a) {
            None => {
                set_insert(&mut self.set, &new_a);
                new_a
            }
            Some(r) => {
                let r = r.clone();
                drop(new_a);
                r
            }
        };
        if !a.is_exclusive() {
            self.cache.entry(a.addr()).or_insert_with(|| result.clone());
        }
        result
    }

    fn visit_terminal(&mut self, a: &Obj) -> Obj {
        match set_find(&self.set, a) {
            None => {
                set_insert(&mut self.set, a);
                a.clone()
            }
            Some(r) => r.clone(),
        }
    }

    fn visit_array(&mut self, a: &Obj) -> Obj {
        if let Some(r) = self.check_cache(a) {
            return r;
        }
        let elems = LArray::<Obj>::cast_ref(a).as_slice();
        let mut new_a = LArray::<Obj>::with_capacity(elems.len());
        for v in elems {
            new_a = new_a.push(self.visit(v));
        }
        self.save(a, new_a.into_obj())
    }

    fn visit_ctor(&mut self, a: &Obj) -> Obj {
        if let Some(r) = self.check_cache(a) {
            return r;
        }
        // The same tag, field count and scalar bytes (`lean_alloc_ctor` + the scalar copy); the
        // copy's retained fields are given back before any is visited, so every child keeps its
        // reference count (which decides what is cached) while it is visited.
        let n = a.num_objs();
        let mut new_a = a.copy_ctor().expect("a constructor object");
        {
            let mut c = new_a.make_mut().expect("a fresh constructor object");
            for i in 0..n {
                drop(c.take(i));
            }
            for i in 0..n {
                let v = self.visit(a.field(i));
                c.set(i, v);
            }
        }
        self.save(a, new_a)
    }

    fn visit(&mut self, a: &Obj) -> Obj {
        let Some(tag) = a.tag() else {
            return a.clone();
        };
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
            a.clone()
        } else if [LeanMPZ, LeanScalarArray, LeanString].contains(&tag) {
            self.visit_terminal(a)
        } else if tag == LeanArray {
            self.visit_array(a)
        } else {
            self.visit_ctor(a)
        }
    }

    /// `operator()`: an owned, maximally shared copy of `e` (borrowed).
    pub fn share(&mut self, e: &Obj) -> Obj {
        if let Some(r) = self.check_cache(e) {
            return r;
        }
        self.saved.push(e.clone());
        let r = self.visit(e);
        self.saved.push(r.clone());
        r
    }

    /// Gives back the references the cache and the set hold (the C++ ones hold none), once no
    /// more sharing is asked of this value.
    pub fn release_tables(&mut self) {
        self.cache = FxHashMap::default();
        self.set = HashMap::with_hasher(PassBuild);
    }
}
