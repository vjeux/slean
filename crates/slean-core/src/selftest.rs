//! Exported entry points that let Lean test files run the Rust twins next to Lean's compiled
//! code (crates/slean-core/tests/lean, `cargo xtask core-selftest`). Each is the compiled symbol
//! of an `@[extern]` declaration in `namespace SleanCore` of those files, which the interpreter
//! finds by that name.

use crate::Obj;
use slean_rt::lean::*;

type NameMapT = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>;

/// `fun (t : NameMap α) (k : Name) (v : α) => t.insert k v` through the safe twin
/// (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapInsert(_alpha: Obj, t: Obj, k: Obj, v: Obj) -> Obj {
    use lean_containers::{TreeMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe {
        ffi::into_raw(ffi::from_raw::<NameMapT>(t).insert(
            quick_cmp,
            ffi::from_raw(k),
            ffi::from_raw(v),
        ))
    }
}

/// `fun (t : NameMap α) (k : Name) => t.find? k` through the safe twin (`t`, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapFind(_alpha: Obj, t: Obj, k: Obj) -> Obj {
    use lean_containers::{TreeMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<NameMapT>(&t)
                .get(quick_cmp, ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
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
        l_SleanCore_namePHashMapAlter as *const (),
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
        l_SleanCore_defaultsMismatch as *const (),
    ]
}

/// `fun (t : NameMap α) (k : Name) => t.erase k` through the safe twin (`t` owned, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameMapErase(_alpha: Obj, t: Obj, k: Obj) -> Obj {
    use lean_containers::{TreeMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: `t` is an owned map, `k` a borrowed name alive for the call.
    unsafe { ffi::into_raw(ffi::from_raw::<NameMapT>(t).erase(quick_cmp, ffi::borrow(&k))) }
}

/// `fun (m : Std.HashMap Name α) (k : Name) (v : α) => m.insert k v` through the safe twin
/// (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameHashMapInsert(_alpha: Obj, m: Obj, k: Obj, v: Obj) -> Obj {
    use lean_containers::HashMapExt;
    use lean_obj::ffi;
    type M = lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj>;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe { ffi::into_raw(ffi::from_raw::<M>(m).insert(ffi::from_raw(k), ffi::from_raw(v))) }
}

/// `fun (m : Std.HashMap Name α) (k : Name) => m.get? k` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameHashMapGet(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use lean_containers::HashMapExt;
    use lean_obj::ffi;
    type M = lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj>;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<M>(&m)
                .get(ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

type Name = lean_types::init::prelude::Name;
type PMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, lean_obj::Obj>;

/// `fun (m : PersistentHashMap Name α) (k : Name) (v : α) => m.insert k v` through the safe twin
/// (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapInsert(
    _alpha: Obj,
    m: Obj,
    k: Obj,
    v: Obj,
) -> Obj {
    use lean_containers::PersistentHashMapExt;
    use lean_obj::ffi;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe { ffi::into_raw(ffi::from_raw::<PMap>(m).insert(ffi::from_raw(k), ffi::from_raw(v))) }
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.erase k` through the safe twin (`m` owned,
/// `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapErase(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use lean_containers::PersistentHashMapExt;
    use lean_obj::ffi;
    // SAFETY: `m` is an owned map, `k` a borrowed name alive for the call.
    unsafe { ffi::into_raw(ffi::from_raw::<PMap>(m).erase(ffi::borrow(&k))) }
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.find? k` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapFind(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use lean_containers::PersistentHashMapExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<PMap>(&m)
                .find(ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

/// `fun (m : PersistentHashMap Name α) (k : Name) (f : Option α → Option α) => m.alter k f`
/// through the safe twin (all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_namePHashMapAlter(_alpha: Obj, m: Obj, k: Obj, f: Obj) -> Obj {
    use lean_containers::PersistentHashMapExt;
    use lean_obj::{closure::Closure, ffi};
    use lean_types::OptionApi;
    type LOption = lean_types::Option<lean_obj::Obj>;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe {
        let f: Closure = ffi::from_raw(f);
        let m = ffi::from_raw::<PMap>(m).alter(ffi::from_raw(k), move |o| {
            let r = f.apply1(LOption::from_option(o).into_obj());
            LOption::from_obj(r).get().cloned()
        });
        ffi::into_raw(m)
    }
}

type SMapT = lean_types::lean::data::s_map::SMap<Name, lean_obj::Obj>;
type PArrayT = lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>;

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

/// `SMap.insert` through the safe twin (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapInsert(_alpha: Obj, m: Obj, k: Obj, v: Obj) -> Obj {
    use lean_containers::SMapExt;
    use lean_obj::ffi;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe { ffi::into_raw(ffi::from_raw::<SMapT>(m).insert(ffi::from_raw(k), ffi::from_raw(v))) }
}

/// `SMap.switch` through the safe twin (owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapSwitch(_alpha: Obj, m: Obj) -> Obj {
    use lean_containers::SMapExt;
    use lean_obj::ffi;
    // SAFETY: an owned map.
    unsafe { ffi::into_raw(ffi::from_raw::<SMapT>(m).switch()) }
}

/// `SMap.find?` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapFind(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use lean_containers::SMapExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<SMapT>(&m)
                .find(ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

/// `SMap.find?'` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapFindPrime(_alpha: Obj, m: Obj, k: Obj) -> Obj {
    use lean_containers::SMapExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<SMapT>(&m)
                .find_prime(ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

/// `SMap.contains` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameSMapContains(_alpha: Obj, m: Obj, k: Obj) -> u8 {
    use lean_containers::SMapExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe { ffi::borrow::<SMapT>(&m).contains(ffi::borrow(&k)) as u8 }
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

/// `PersistentArray.push` through the safe twin (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayPush(_alpha: Obj, t: Obj, a: Obj) -> Obj {
    use lean_containers::PersistentArrayExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are owned Lean values of the declared types.
    unsafe { ffi::into_raw(ffi::from_raw::<PArrayT>(t).push(ffi::from_raw(a))) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArraySet(_alpha: Obj, t: Obj, i: Obj, a: Obj) -> Obj {
    unsafe { crate::data::persistent_array::set(t, lean_unbox(i), a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayPop(_alpha: Obj, t: Obj) -> Obj {
    unsafe { crate::data::persistent_array::pop(t) }
}

/// `t[i]?` through the safe twin (`t`, `i` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_pArrayGet(_alpha: Obj, t: Obj, i: Obj) -> Obj {
    use lean_containers::PersistentArrayExt;
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        let i = ffi::borrow::<lean_obj::Nat>(&i)
            .to_small()
            .unwrap_or(usize::MAX);
        option(
            ffi::borrow::<PArrayT>(&t)
                .get(i)
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

type RBNodeT = lean_types::lean::data::rb_map::RBNode<Name, lean_obj::Obj>;

/// `RBMap.insert` (`Name.quickCmp`) through the safe twin (lean-containers; all owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapInsert(t: Obj, k: Obj, v: Obj) -> Obj {
    use lean_containers::{RBMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: the three arguments are owned Lean values of the declared types.
    unsafe {
        ffi::into_raw(ffi::from_raw::<RBNodeT>(t).insert(
            quick_cmp,
            ffi::from_raw(k),
            ffi::from_raw(v),
        ))
    }
}

/// `RBMap.erase` through the safe twin (`t` owned, `k` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapErase(t: Obj, k: Obj) -> Obj {
    use lean_containers::{RBMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: `t` is an owned map, `k` a borrowed name alive for the call.
    unsafe { ffi::into_raw(ffi::from_raw::<RBNodeT>(t).erase(quick_cmp, ffi::borrow(&k))) }
}

/// `RBMap.find?` through the safe twin (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_nameRBMapFind(t: Obj, k: Obj) -> Obj {
    use lean_containers::{RBMapExt, name::quick_cmp};
    use lean_obj::ffi;
    // SAFETY: both arguments are borrowed Lean values of the declared types, alive for the call.
    unsafe {
        option(
            ffi::borrow::<RBNodeT>(&t)
                .find(quick_cmp, ffi::borrow(&k))
                .map(|v| ffi::into_raw(v.clone())),
        )
    }
}

/// The first difference between two Lean values, compared structurally: the same scalar, or the
/// same kind of object with the same constructor tag, shape, scalar bytes and fields (recursively),
/// the same string, array elements or big number; closures compared by kind only (their code is
/// not comparable across the two builders). `None` when they agree.
fn first_difference(path: &str, a: &lean_obj::Obj, b: &lean_obj::Obj) -> Option<String> {
    use lean_obj::{LArray, LString, Nat, Value};
    match (a.tag(), b.tag()) {
        (None, None) => (a.unbox() != b.unbox())
            .then(|| format!("{path}: scalar {:?} vs {:?}", a.unbox(), b.unbox())),
        (Some(ta), Some(tb)) if ta != tb => Some(format!("{path}: tag {ta} vs {tb}")),
        (Some(t), Some(_)) if t == LeanClosure => None,
        (Some(t), Some(_)) if t == LeanString => {
            let (x, y) = (LString::cast_ref(a).as_str(), LString::cast_ref(b).as_str());
            (x != y).then(|| format!("{path}: string {x:?} vs {y:?}"))
        }
        (Some(t), Some(_)) if t == LeanMPZ => {
            let (x, y) = (Nat::cast_ref(a), Nat::cast_ref(b));
            (x != y).then(|| format!("{path}: big number differs"))
        }
        (Some(t), Some(_)) if t == LeanArray => {
            let (x, y) = (
                LArray::<lean_obj::Obj>::cast_ref(a),
                LArray::<lean_obj::Obj>::cast_ref(b),
            );
            if x.len() != y.len() {
                return Some(format!("{path}: array size {} vs {}", x.len(), y.len()));
            }
            (0..x.len())
                .find_map(|i| first_difference(&format!("{path}[{i}]"), x.get(i)?, y.get(i)?))
        }
        (Some(t), Some(_)) if t <= LeanMaxCtorTag => {
            let (x, y) = (
                a.ctor().expect("a constructor"),
                b.ctor().expect("a constructor"),
            );
            if x.num_objs() != y.num_objs() || x.scalar_size() != y.scalar_size() {
                return Some(format!(
                    "{path}: shape {}+{} vs {}+{}",
                    x.num_objs(),
                    x.scalar_size(),
                    y.num_objs(),
                    y.scalar_size()
                ));
            }
            if let Some(off) = (0..x.scalar_size()).find(|&o| x.u8(o) != y.u8(o)) {
                return Some(format!(
                    "{path}: scalar byte {off}: {} vs {}",
                    x.u8(off),
                    y.u8(off)
                ));
            }
            (0..x.num_objs())
                .find_map(|i| first_difference(&format!("{path}.{i}"), x.field(i), y.field(i)))
        }
        (Some(t), Some(_)) => {
            (!a.ptr_eq(b)).then(|| format!("{path}: object of kind {t} not comparable"))
        }
        _ => Some(format!("{path}: scalar vs object")),
    }
}

/// `SleanCore.defaultsMismatch mctx ms tctx ts` (spec 021 FR18): the first difference between the
/// `{}` contexts and states of `MetaM` and `TermElabM` that Lean's compiled code builds (the
/// arguments, borrowed) and `rt::defaults`'s, or `""`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_SleanCore_defaultsMismatch(mc: Obj, ms: Obj, tc: Obj, ts: Obj) -> Obj {
    use crate::rt::defaults;
    use lean_obj::{LString, ffi};
    // SAFETY: the four arguments are borrowed Lean values, alive for the call.
    let (mc, ms, tc, ts) = unsafe {
        (
            ffi::borrow::<lean_obj::Obj>(&mc),
            ffi::borrow::<lean_obj::Obj>(&ms),
            ffi::borrow::<lean_obj::Obj>(&tc),
            ffi::borrow::<lean_obj::Obj>(&ts),
        )
    };
    let rust = [
        ("Meta.Context", mc, defaults::meta_context().into_obj()),
        ("Meta.State", ms, defaults::meta_state().into_obj()),
        ("Term.Context", tc, defaults::term_context().into_obj()),
        ("Term.State", ts, defaults::term_state().into_obj()),
    ];
    let out = rust
        .iter()
        .find_map(|(label, lean, rust)| first_difference(label, lean, rust))
        .unwrap_or_default();
    ffi::into_raw(LString::new(&out))
}
