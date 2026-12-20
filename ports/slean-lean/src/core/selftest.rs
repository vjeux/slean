//! Exported entry points that let Lean test files run the Rust twins next to Lean's compiled
//! code (crates/slean-core/tests/lean, `cargo xtask core-selftest`). Each is the compiled symbol
//! of an `@[extern]` declaration in `namespace SleanCore` of those files, which the interpreter
//! finds by that name; `export!`'s `native` form makes the C entry of each safe function below
//! (an implicit `{α : Type}` arrives as the erased `alpha`).

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::OptionApi as _;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{
    HashMapExt, PersistentArrayExt, PersistentHashMapExt, RBMapExt, SMapExt, TreeMapExt,
};

type Name = lean_types::init::prelude::Name;
type LOption = lean_types::Option<Obj>;
type NameMapT = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
type HashMapT = lean_types::lean_std::data::hash_map::basic::HashMap<Name, Obj>;
type PMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>;
type SMapT = lean_types::lean::data::s_map::SMap<Name, Obj>;
type PArrayT = lean_types::lean::data::persistent_array::PersistentArray<Obj>;
type RBNodeT = lean_types::lean::data::rb_map::RBNode<Name, Obj>;

lean_obj::export! {
    native fn l_SleanCore_nameMapInsert(alpha: Obj, t: NameMapT, k: Name, v: Obj) -> NameMapT = crate::core::selftest::name_map_insert;
    native fn l_SleanCore_nameMapFind(alpha: Obj, t: &NameMapT, k: &Name) -> LOption = crate::core::selftest::name_map_find;
    native fn l_SleanCore_nameMapErase(alpha: Obj, t: NameMapT, k: &Name) -> NameMapT = crate::core::selftest::name_map_erase;
    native fn l_SleanCore_nameHashMapInsert(alpha: Obj, m: HashMapT, k: Name, v: Obj) -> HashMapT = crate::core::selftest::name_hash_map_insert;
    native fn l_SleanCore_nameHashMapGet(alpha: Obj, m: &HashMapT, k: &Name) -> LOption = crate::core::selftest::name_hash_map_get;
    native fn l_SleanCore_namePHashMapInsert(alpha: Obj, m: PMap, k: Name, v: Obj) -> PMap = crate::core::selftest::name_phash_map_insert;
    native fn l_SleanCore_namePHashMapErase(alpha: Obj, m: PMap, k: &Name) -> PMap = crate::core::selftest::name_phash_map_erase;
    native fn l_SleanCore_namePHashMapFind(alpha: Obj, m: &PMap, k: &Name) -> LOption = crate::core::selftest::name_phash_map_find;
    native fn l_SleanCore_namePHashMapAlter(alpha: Obj, m: PMap, k: Name, f: lean_obj::closure::Closure) -> PMap = crate::core::selftest::name_phash_map_alter;
    native fn l_SleanCore_nameSMapInsert(alpha: Obj, m: SMapT, k: Name, v: Obj) -> SMapT = crate::core::selftest::name_smap_insert;
    native fn l_SleanCore_nameSMapSwitch(alpha: Obj, m: SMapT) -> SMapT = crate::core::selftest::name_smap_switch;
    native fn l_SleanCore_nameSMapFind(alpha: Obj, m: &SMapT, k: &Name) -> LOption = crate::core::selftest::name_smap_find;
    native fn l_SleanCore_nameSMapFindPrime(alpha: Obj, m: &SMapT, k: &Name) -> LOption = crate::core::selftest::name_smap_find_prime;
    native fn l_SleanCore_nameSMapContains(alpha: Obj, m: &SMapT, k: &Name) -> bool = crate::core::selftest::name_smap_contains boxed l_SleanCore_nameSMapContains___boxed;
    native fn l_SleanCore_pArrayPush(alpha: Obj, t: PArrayT, a: Obj) -> PArrayT = crate::core::selftest::p_array_push;
    native fn l_SleanCore_pArraySet(alpha: Obj, t: PArrayT, i: Nat, a: Obj) -> PArrayT = crate::core::selftest::p_array_set;
    native fn l_SleanCore_pArrayPop(alpha: Obj, t: PArrayT) -> PArrayT = crate::core::selftest::p_array_pop;
    native fn l_SleanCore_pArrayGet(alpha: Obj, t: &PArrayT, i: &Nat) -> LOption = crate::core::selftest::p_array_get;
    native fn l_SleanCore_nameRBMapInsert(t: RBNodeT, k: Name, v: Obj) -> RBNodeT = crate::core::selftest::name_rb_map_insert;
    native fn l_SleanCore_nameRBMapErase(t: RBNodeT, k: &Name) -> RBNodeT = crate::core::selftest::name_rb_map_erase;
    native fn l_SleanCore_nameRBMapFind(t: &RBNodeT, k: &Name) -> LOption = crate::core::selftest::name_rb_map_find;
    native fn l_SleanCore_defaultsMismatch(mc: Obj, ms: Obj, tc: Obj, ts: Obj) -> LString = crate::core::selftest::defaults_mismatch;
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

fn some(v: Option<&Obj>) -> LOption {
    LOption::from_option(v.cloned())
}

/// `fun (t : NameMap α) (k : Name) (v : α) => t.insert k v` through the safe twin.
pub fn name_map_insert(_alpha: Obj, t: NameMapT, k: Name, v: Obj) -> NameMapT {
    t.insert(quick_cmp, k, v)
}

/// `fun (t : NameMap α) (k : Name) => t.find? k` through the safe twin.
pub fn name_map_find(_alpha: Obj, t: &NameMapT, k: &Name) -> LOption {
    some(t.get(quick_cmp, k))
}

/// `fun (t : NameMap α) (k : Name) => t.erase k` through the safe twin.
pub fn name_map_erase(_alpha: Obj, t: NameMapT, k: &Name) -> NameMapT {
    t.erase(quick_cmp, k)
}

/// `fun (m : Std.HashMap Name α) (k : Name) (v : α) => m.insert k v` through the safe twin.
pub fn name_hash_map_insert(_alpha: Obj, m: HashMapT, k: Name, v: Obj) -> HashMapT {
    m.insert(k, v)
}

/// `fun (m : Std.HashMap Name α) (k : Name) => m.get? k` through the safe twin.
pub fn name_hash_map_get(_alpha: Obj, m: &HashMapT, k: &Name) -> LOption {
    some(m.get(k))
}

/// `fun (m : PersistentHashMap Name α) (k : Name) (v : α) => m.insert k v` through the safe twin.
pub fn name_phash_map_insert(_alpha: Obj, m: PMap, k: Name, v: Obj) -> PMap {
    m.insert(k, v)
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.erase k` through the safe twin.
pub fn name_phash_map_erase(_alpha: Obj, m: PMap, k: &Name) -> PMap {
    m.erase(k)
}

/// `fun (m : PersistentHashMap Name α) (k : Name) => m.find? k` through the safe twin.
pub fn name_phash_map_find(_alpha: Obj, m: &PMap, k: &Name) -> LOption {
    some(m.find(k))
}

/// `fun (m : PersistentHashMap Name α) (k : Name) (f : Option α → Option α) => m.alter k f`
/// through the safe twin.
pub fn name_phash_map_alter(_alpha: Obj, m: PMap, k: Name, f: lean_obj::closure::Closure) -> PMap {
    m.alter(k, move |o| {
        let r = f.apply1(LOption::from_option(o).into_obj());
        LOption::from_obj(r).get().cloned()
    })
}

/// `SMap.insert` through the safe twin.
pub fn name_smap_insert(_alpha: Obj, m: SMapT, k: Name, v: Obj) -> SMapT {
    m.insert(k, v)
}

/// `SMap.switch` through the safe twin.
pub fn name_smap_switch(_alpha: Obj, m: SMapT) -> SMapT {
    m.switch()
}

/// `SMap.find?` through the safe twin.
pub fn name_smap_find(_alpha: Obj, m: &SMapT, k: &Name) -> LOption {
    some(m.find(k))
}

/// `SMap.find?'` through the safe twin.
pub fn name_smap_find_prime(_alpha: Obj, m: &SMapT, k: &Name) -> LOption {
    some(m.find_prime(k))
}

/// `SMap.contains` through the safe twin.
pub fn name_smap_contains(_alpha: Obj, m: &SMapT, k: &Name) -> bool {
    m.contains(k)
}

/// `PersistentArray.push` through the safe twin.
pub fn p_array_push(_alpha: Obj, t: PArrayT, a: Obj) -> PArrayT {
    t.push(a)
}

/// `PersistentArray.set` through the safe twin (an index past a scalar leaves `t` as it is, as an
/// index past its size does).
pub fn p_array_set(_alpha: Obj, t: PArrayT, i: Nat, a: Obj) -> PArrayT {
    match i.to_small() {
        Some(i) => t.set(i, a),
        None => t,
    }
}

/// `PersistentArray.pop` through the safe twin.
pub fn p_array_pop(_alpha: Obj, t: PArrayT) -> PArrayT {
    t.pop()
}

/// `t[i]?` through the safe twin.
pub fn p_array_get(_alpha: Obj, t: &PArrayT, i: &Nat) -> LOption {
    some(t.get(i.to_small().unwrap_or(usize::MAX)))
}

/// `RBMap.insert` (`Name.quickCmp`) through the safe twin.
pub fn name_rb_map_insert(t: RBNodeT, k: Name, v: Obj) -> RBNodeT {
    t.insert(quick_cmp, k, v)
}

/// `RBMap.erase` through the safe twin.
pub fn name_rb_map_erase(t: RBNodeT, k: &Name) -> RBNodeT {
    t.erase(quick_cmp, k)
}

/// `RBMap.find?` through the safe twin.
pub fn name_rb_map_find(t: &RBNodeT, k: &Name) -> LOption {
    some(t.find(quick_cmp, k))
}

/// The first difference between two Lean values, compared structurally: the same scalar, or the
/// same kind of object with the same constructor tag, shape, scalar bytes and fields (recursively),
/// the same string, array elements or big number; closures compared by kind only (their code is
/// not comparable across the two builders). `None` when they agree.
fn first_difference(path: &str, a: &Obj, b: &Obj) -> Option<String> {
    use lean_obj::{LArray, LByteArray};
    use slean_rt::lean::{LeanArray, LeanClosure, LeanMaxCtorTag, LeanScalarArray, LeanString};
    match (a.tag(), b.tag()) {
        (None, None) => (a.unbox() != b.unbox())
            .then(|| format!("{path}: scalar {:?} vs {:?}", a.unbox(), b.unbox())),
        (Some(ta), Some(tb)) if ta != tb => Some(format!("{path}: tag {ta} vs {tb}")),
        (Some(t), Some(_)) if t == LeanClosure => None,
        (Some(t), Some(_)) if t == LeanString => {
            let (x, y) = (LString::cast_ref(a).as_str(), LString::cast_ref(b).as_str());
            (x != y).then(|| format!("{path}: string {x:?} vs {y:?}"))
        }
        (Some(t), Some(_)) if t == LeanScalarArray => {
            let (x, y) = (
                LByteArray::cast_ref(a).as_slice(),
                LByteArray::cast_ref(b).as_slice(),
            );
            (x != y).then(|| format!("{path}: scalar array differs"))
        }
        (Some(t), Some(_)) if t == LeanArray => {
            let (x, y) = (LArray::<Obj>::cast_ref(a), LArray::<Obj>::cast_ref(b));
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

/// `SleanCore.defaultsMismatch mctx ms tctx ts` (spec 023 FR28): the first difference between the
/// `{}` contexts and states of `MetaM` and `TermElabM` that Lean's compiled code builds (the
/// arguments) and `rt::defaults`'s, or `""`.
pub fn defaults_mismatch(mc: Obj, ms: Obj, tc: Obj, ts: Obj) -> LString {
    use crate::core::rt::defaults;
    let rust = [
        ("Meta.Context", &mc, defaults::meta_context().into_obj()),
        ("Meta.State", &ms, defaults::meta_state().into_obj()),
        ("Term.Context", &tc, defaults::term_context().into_obj()),
        ("Term.State", &ts, defaults::term_state().into_obj()),
    ];
    let out = rust
        .iter()
        .find_map(|(label, lean, rust)| first_difference(label, lean, rust))
        .unwrap_or_default();
    LString::new(&out)
}
