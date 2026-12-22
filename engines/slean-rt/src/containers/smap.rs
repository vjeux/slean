//! `Lean.SMap` (Lean/Data/SMap.lean): a `Std.HashMap` for the imported entries (stage 1) and a
//! `PersistentHashMap` for the local ones (stage 2). Constructor 0 with the object fields `map₁`,
//! `map₂` and the byte `stage₁`. The environment's constant map is an `SMap Name ConstantInfo`.

use crate::containers::hash_map::{self, raw_ops};
use crate::containers::key::Key;
use crate::containers::phash_map;
use lean_obj::{Obj, Value};
use lean_types::lean::data::s_map::SMap;

/// The fields of an `SMap`, borrowed.
fn fields(m: &Obj) -> (&Obj, &Obj, bool) {
    let c = m
        .ctor()
        .filter(|c| c.tag() == 0 && c.has_shape(2, 1))
        .unwrap_or_else(|| panic!("SMap: not a staged map: {m:?}"));
    (c.field(0), c.field(1), c.u8(0) != 0)
}

fn mk(m1: Obj, m2: Obj, stage1: bool) -> Obj {
    Obj::new_ctor(0, [m1, m2], 1).u8(0, stage1 as u8).finish()
}

/// `SMap` operations.
pub trait SMapExt<K: Key, V: Value>: Sized {
    /// `{}`: stage 1, both maps empty.
    fn empty() -> Self;
    /// `m.stage₁`.
    fn stage1(&self) -> bool;
    /// `m.insert k v` (and `insert'`): into `map₁` in stage 1, `map₂` in stage 2.
    fn insert(self, k: K, v: V) -> Self;
    /// `m.find? k`: `map₂` first in stage 2, then `map₁`.
    fn find(&self, k: &K) -> Option<&V>;
    /// `m.find?' k`: `map₁` first.
    fn find_prime(&self, k: &K) -> Option<&V>;
    /// `m.contains k`.
    fn contains(&self, k: &K) -> bool;
    /// `m.switch`: stage 2.
    fn switch(self) -> Self;
    /// `{ m with map₂ := before.map₂, stage₁ := before.stage₁ }`.
    fn back_to(self, before: &Self) -> Self;
    /// Whether `m` has no entry.
    fn is_empty(&self) -> bool;
    /// `m.fold f init`: `map₁` in `Std.HashMap.fold` order, then `map₂` in
    /// `PersistentHashMap.foldl` order.
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
}

impl<K: Key, V: Value> SMapExt<K, V> for SMap<K, V> {
    fn empty() -> Self {
        // `{}` is a closed term in compiled Lean: one shared object, which an insert copies (as
        // it copies Lean's); built once here instead of three allocations at every call
        static EMPTY: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
            mk(
                hash_map::empty_obj(hash_map::DEFAULT_CAPACITY),
                phash_map::empty_entries(),
                true,
            )
        });
        Self::from_obj(EMPTY.get().clone())
    }
    fn stage1(&self) -> bool {
        fields(self.obj()).2
    }
    fn insert(self, k: K, v: V) -> Self {
        let mut m = self.into_obj();
        let stage1 = fields(&m).2;
        {
            let mut c = m.make_mut().expect("an SMap");
            if stage1 {
                let m1 = c.take(0);
                c.set(0, raw_ops::insert_obj(m1, k, v.into_obj(), true));
            } else {
                let m2 = c.take(1);
                c.set(1, phash_map::insert_obj(m2, k, v.into_obj()));
            }
        }
        Self::from_obj(m)
    }
    fn find(&self, k: &K) -> Option<&V> {
        let (m1, m2, stage1) = fields(self.obj());
        if !stage1 && let Some((_, v)) = phash_map::find_entry_obj(m2, k) {
            return Some(V::cast_ref(v));
        }
        raw_ops::find_entry_obj(m1, k).map(|(_, v)| V::cast_ref(v))
    }
    fn find_prime(&self, k: &K) -> Option<&V> {
        let (m1, m2, stage1) = fields(self.obj());
        if let Some((_, v)) = raw_ops::find_entry_obj(m1, k) {
            return Some(V::cast_ref(v));
        }
        if stage1 {
            return None;
        }
        phash_map::find_entry_obj(m2, k).map(|(_, v)| V::cast_ref(v))
    }
    fn contains(&self, k: &K) -> bool {
        let (m1, m2, stage1) = fields(self.obj());
        raw_ops::find_entry_obj(m1, k).is_some()
            || (!stage1 && phash_map::find_entry_obj(m2, k).is_some())
    }
    fn fold<A>(&self, init: A, mut f: impl FnMut(A, &K, &V) -> A) -> A {
        let (m1, m2, _) = fields(self.obj());
        let acc = raw_ops::fold_obj(m1, init, &mut f);
        phash_map::foldl_obj(m2, acc, f)
    }
    fn switch(self) -> Self {
        if !self.stage1() {
            return self;
        }
        let mut m = self.into_obj();
        m.make_mut().expect("an SMap").set_u8(0, 0);
        Self::from_obj(m)
    }
    fn back_to(self, before: &Self) -> Self {
        let (_, m2, stage1) = fields(before.obj());
        let mut m = self.into_obj();
        {
            let mut c = m.make_mut().expect("an SMap");
            c.set(1, m2.clone());
            c.set_u8(0, stage1 as u8);
        }
        Self::from_obj(m)
    }
    fn is_empty(&self) -> bool {
        let (m1, m2, _) = fields(self.obj());
        hash_map::raw::size(m1) == 0 && phash_map::is_empty_obj(m2)
    }
}
