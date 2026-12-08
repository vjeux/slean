//! Exported entry points that let Lean test files run the Rust twins next to Lean's compiled
//! code (crates/slean-core/tests/lean, `cargo xtask core-selftest`). Each is the compiled symbol
//! of an `@[extern]` declaration in `namespace SleanCore` of those files, which the interpreter
//! finds by that name.

use crate::Obj;
use crate::std_data::tree_map;
use slean_rt::lean::*;

/// `fun (t : NameMap α) (k : Name) (v : α) => t.insert k v` in Rust (all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapInsert(_alpha: Obj, t: Obj, k: Obj, v: Obj) -> Obj {
    unsafe { tree_map::insert(crate::name::quick_cmp, k, v, t) }
}

/// `fun (t : NameMap α) (k : Name) => t.find? k` in Rust (`t`, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapFind(_alpha: Obj, t: Obj, k: Obj) -> Obj {
    unsafe {
        match tree_map::get(crate::name::quick_cmp, t, k) {
            Some(v) => {
                lean_inc(v);
                let s = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(s, 0, v);
                s
            }
            None => lean_box(0),
        }
    }
}

/// The entry points, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_SleanCore_nameMapInsert as *const (),
        l_SleanCore_nameMapFind as *const (),
        l_SleanCore_nameMapErase as *const (),
        l_SleanCore_nameHashMapInsert as *const (),
        l_SleanCore_nameHashMapGet as *const (),
        l_SleanCore_namePHashMapInsert as *const (),
        l_SleanCore_namePHashMapErase as *const (),
        l_SleanCore_namePHashMapFind as *const (),
        l_SleanCore_nameSMapInsert as *const (),
        l_SleanCore_nameSMapSwitch as *const (),
        l_SleanCore_nameSMapFind as *const (),
        l_SleanCore_nameSMapFindPrime as *const (),
        l_SleanCore_nameSMapContains as *const (),
        l_SleanCore_nameSMapContains___boxed as *const (),
        l_SleanCore_pArrayPush as *const (),
        l_SleanCore_pArraySet as *const (),
        l_SleanCore_pArrayPop as *const (),
        l_SleanCore_pArrayGet as *const (),
        l_SleanCore_nameRBMapInsert as *const (),
        l_SleanCore_nameRBMapErase as *const (),
        l_SleanCore_nameRBMapFind as *const (),
    ]
}

/// `fun (t : NameMap α) (k : Name) => t.erase k` in Rust (`t` owned, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapErase(_alpha: Obj, t: Obj, k: Obj) -> Obj {
    unsafe { tree_map::erase(crate::name::quick_cmp, k, t) }
}

/// `fun (m : Std.HashMap Name α) (k : Name) (v : α) => m.insert k v` in Rust (all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameHashMapInsert(_alpha: Obj, m: Obj, k: Obj, v: Obj) -> Obj {
    unsafe { crate::std_data::hash_map::insert(&crate::std_data::hash_map::NAME, m, k, v) }
}

/// `fun (m : Std.HashMap Name α) (k : Name) => m.get? k` in Rust (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameHashMapGet(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    unsafe { crate::std_data::hash_map::get_opt(&crate::std_data::hash_map::NAME, m, k) }
}

/// The `mkEmptyEntries` closed term these test entry points insert with.
static PHASH_EMPTY: slean_leanobj::statics::ObjOnce = slean_leanobj::statics::ObjOnce::new();

/// `fun (m : PersistentHashMap Name α) (k : Name) (v : α) => m.insert k v` in Rust (all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapInsert(
    _alpha: Obj,
    m: Obj,
    k: Obj,
    v: Obj,
) -> Obj {
    use crate::data::persistent_hash_map as p;
    unsafe { p::insert(&p::NAME, p::REUSE, &PHASH_EMPTY, m, k, v) }
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.erase k` in Rust (`m` owned, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapErase(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use crate::data::persistent_hash_map as p;
    unsafe { p::erase(&p::NAME, m, k) }
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.find? k` in Rust (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapFind(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use crate::data::persistent_hash_map as p;
    unsafe { p::find(&p::NAME, m, k) }
}

/// `SMap Name α` operations for the tests.
static SMAP_NAME: crate::data::smap::SMapOps = crate::data::smap::SMapOps {
    key: &crate::data::persistent_hash_map::NAME,
    shape: crate::data::persistent_hash_map::REUSE,
    empty: &PHASH_EMPTY,
};

/// `Option` of an owned value.
unsafe fn option(v: Option<Obj>) -> Obj {
    unsafe {
        match v {
            Some(v) => {
                let s = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(s, 0, v);
                s
            }
            None => lean_box(0),
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapInsert(_alpha: Obj, m: Obj, k: Obj, v: Obj) -> Obj {
    unsafe { crate::data::smap::insert(&SMAP_NAME, m, k, v) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapSwitch(_alpha: Obj, m: Obj) -> Obj {
    unsafe { crate::data::smap::switch(m) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapFind(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    unsafe { option(crate::data::smap::find(&SMAP_NAME, m, k)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapFindPrime(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    unsafe { option(crate::data::smap::find_prime(&SMAP_NAME, m, k)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapContains(_alpha: Obj, m: Obj, k: Obj) -> u8 {
    unsafe { crate::data::smap::contains(&SMAP_NAME, m, k) as u8 }
}

/// The boxed form the interpreter calls (it passes every argument owned and expects an object).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapContains___boxed(alpha: Obj, m: Obj, k: Obj) -> Obj {
    unsafe {
        let r = l_SleanCore_nameSMapContains(alpha, m, k);
        lean_dec(m);
        lean_dec(k);
        lean_box(r as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayPush(_alpha: Obj, t: Obj, a: Obj) -> Obj {
    unsafe { crate::data::persistent_array::push(t, a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArraySet(_alpha: Obj, t: Obj, i: Obj, a: Obj) -> Obj {
    unsafe { crate::data::persistent_array::set(t, lean_unbox(i), a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayPop(_alpha: Obj, t: Obj) -> Obj {
    unsafe { crate::data::persistent_array::pop(t) }
}

/// `t[i]?` (`t`, `i` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayGet(_alpha: Obj, t: Obj, i: Obj) -> Obj {
    unsafe {
        option(
            crate::data::persistent_array::get(t, lean_unbox(i)).map(|v| {
                lean_inc(v);
                v
            }),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapInsert(t: Obj, k: Obj, v: Obj) -> Obj {
    unsafe { crate::data::rbmap::insert(crate::name::quick_cmp, t, k, v) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapErase(t: Obj, k: Obj) -> Obj {
    unsafe { crate::data::rbmap::erase(crate::name::quick_cmp, k, t) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapFind(t: Obj, k: Obj) -> Obj {
    unsafe {
        option(
            crate::data::rbmap::find(crate::name::quick_cmp, t, k).map(|v| {
                lean_inc(v);
                v
            }),
        )
    }
}
