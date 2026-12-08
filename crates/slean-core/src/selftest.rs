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
