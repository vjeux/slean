//! Lean/Data/NameMap/Basic.lean: `NameMap α := Std.TreeMap Name α Name.quickCmp`, `NameSet`,
//! `NameSSet`, `NameHashSet` (lean-containers' tree maps and hash sets). The declarations that
//! run Std's own algorithms (`filter`, `merge`, `ofList`) stay Lean's.

use super::super::name::{is_prefix_of, is_suffix_of};
use super::super::s_set;
use lean_containers::name::quick_cmp;
use lean_containers::{HashSetExt, TreeMapExt, TreeSetExt};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{MacroScopesView, MacroScopesViewApi, Name};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;
type NameMap = TreeMap<Name, Obj>;
type NameSet = TreeSet<Name>;

/// `mkNameMap α`.
pub fn mk_name_map() -> Obj {
    NameMap::empty().into_obj()
}
/// `NameMap.insert m n a`.
pub fn name_map_insert(m: Obj, n: Name, a: Obj) -> NameMap {
    NameMap::from_obj(m).insert(quick_cmp, n, a)
}
/// `NameMap.contains m n`.
pub fn name_map_contains(m: &Obj, n: &Name) -> bool {
    NameMap::cast_ref(m).contains(quick_cmp, n)
}
/// `NameMap.find? m n`.
pub fn name_map_find_q(m: &Obj, n: &Name) -> LOption<Obj> {
    LOption::from_option(NameMap::cast_ref(m).get(quick_cmp, n).cloned())
}
/// `NameSet.empty`.
pub fn name_set_empty() -> NameSet {
    NameSet::empty()
}
/// `NameSet.insert s n`.
pub fn name_set_insert(s: NameSet, n: Name) -> NameSet {
    s.insert(quick_cmp, n)
}
/// `NameSet.contains s n`.
pub fn name_set_contains(s: &NameSet, n: &Name) -> bool {
    s.contains(quick_cmp, n)
}
/// `NameSSet.empty` (`SSet.empty` with `Name`'s instances).
pub fn name_s_set_empty() -> Obj {
    s_set::empty(&name_beq(), &name_hashable())
}
/// `NameSSet.insert s n`.
pub fn name_s_set_insert(s: Obj, n: Name) -> Obj {
    s_set::insert(name_beq(), name_hashable(), s, n.into_obj())
}
/// `NameSSet.contains s n`.
pub fn name_s_set_contains(s: Obj, n: Name) -> bool {
    s_set::contains(name_beq(), name_hashable(), s, n.into_obj())
}
/// `NameHashSet.empty`.
pub fn name_hash_set_empty() -> HashSet<Name> {
    HashSet::empty()
}
/// `NameHashSet.insert s n`.
pub fn name_hash_set_insert(s: HashSet<Name>, n: Name) -> HashSet<Name> {
    s.insert(n)
}
/// `NameHashSet.contains s n`.
pub fn name_hash_set_contains(s: &HashSet<Name>, n: &Name) -> bool {
    s.contains(n)
}
fn same_scopes(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    use lean_containers::key::Key;
    let s1: Vec<&lean_obj::Nat> = v1.scopes().iter().collect();
    let s2: Vec<&lean_obj::Nat> = v2.scopes().iter().collect();
    s1 == s2 && v1.ctx().key_eq(v2.ctx()) && v1.imported().key_eq(v2.imported())
}
/// `MacroScopesView.isPrefixOf v₁ v₂`.
pub fn macro_scopes_view_is_prefix_of(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    is_prefix_of(v1.name(), v2.name()) && same_scopes(v1, v2)
}
/// `MacroScopesView.isSuffixOf v₁ v₂`.
pub fn macro_scopes_view_is_suffix_of(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    is_suffix_of(v1.name(), v2.name()) && same_scopes(v1, v2)
}

/// `Name`'s `BEq` and `Hashable` instances, as compiled closures (the instances `NameSSet`
/// passes to `SSet`): `Name.beq` and `Name.hash`.
fn name_beq() -> lean_types::init::prelude::BEq<Obj> {
    lean_types::init::prelude::BEq::from_obj(
        lean_obj::closure::Closure::from_fn(2, |mut args| {
            use lean_containers::key::Key;
            let b = args.pop().unwrap();
            let a = args.pop().unwrap();
            Obj::boxed(Name::cast_ref(&a).key_eq(Name::cast_ref(&b)) as usize)
        })
        .into_obj(),
    )
}
fn name_hashable() -> lean_types::init::prelude::Hashable<Obj> {
    lean_types::init::prelude::Hashable::from_obj(
        lean_obj::closure::Closure::from_fn(1, |mut args| {
            use lean_containers::key::Key;
            use lean_types::BoxedApi;
            let a = args.pop().unwrap();
            lean_types::Boxed::<u64>::new(Name::cast_ref(&a).key_hash()).into_obj()
        })
        .into_obj(),
    )
}

// ----- Building sets: arrays, unions, filters -----

/// `NameSet.ofArray l`: the names of `l` inserted in order.
pub fn name_set_of_array(l: &lean_obj::LArray<Name>) -> NameSet {
    l.iter()
        .fold(NameSet::empty(), |s, n| s.insert(quick_cmp, n.clone()))
}

/// `NameSet.append s t` (`s.merge t`): `t`'s names added to `s`, keeping `s`'s own.
pub fn name_set_append(s: NameSet, t: NameSet) -> NameSet {
    t.foldl(s, |acc, n| {
        if acc.contains(quick_cmp, n) {
            acc
        } else {
            acc.insert(quick_cmp, n.clone())
        }
    })
}

/// `NameSet.filter f s`: the names of `s` for which the closure `f` holds.
pub fn name_set_filter(f: Obj, s: NameSet) -> NameSet {
    let f = lean_obj::closure::Closure::cast_ref(&f);
    s.foldl(NameSet::empty(), |acc, n| {
        if f.apply1(n.clone().into_obj()).unbox() == Some(1) {
            acc.insert(quick_cmp, n.clone())
        } else {
            acc
        }
    })
}

/// `NameSet.ofList l`: the names of `l` inserted in order.
pub fn name_set_of_list(l: &lean_types::List<Name>) -> NameSet {
    l.iter()
        .fold(NameSet::empty(), |s, n| s.insert(quick_cmp, n.clone()))
}
