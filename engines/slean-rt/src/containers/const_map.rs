//! The kernel environment's constant map: Lean v4.37's `ConstMap` (lean4 src/Lean/ConstMap.lean)
//! holds the imported constants in merged prefix trees (`map₁ : ImportedConsts ConstantInfo`,
//! [`crate::containers::const_trie`]) and the current module's in `map₂ : PHashMap Name
//! ConstantInfo`. The ports ask it their questions through [`ConstMapExt`].

use crate::containers::phash_map::PersistentHashMapExt;
use lean_obj::Value;
use lean_types::init::prelude::Name;
use lean_types::lean::const_map::ConstMap;
use lean_types::lean::const_map::ConstMapApi as _;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::ConstantInfo;

/// The constant map's lookups and insertion.
pub trait ConstMapExt: Sized {
    /// An imported constant (`map₁`): `map₁.findConstCached? n` (which a lookup cache memoizes in
    /// Lean; the walk allocates nothing).
    fn imported_get(&self, n: &Name) -> Option<&ConstantInfo>;
    /// `map₁`'s object (its identity keys the ports' lookup memos).
    fn imported_obj(&self) -> &lean_obj::Obj;
    /// Whether `map₁` has none: none that a lookup or a fold could find, whatever it says of its size.
    fn imports_nothing(&self) -> bool;
    /// `map₂`: the constants declared in the current module.
    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo>;
    /// `find? n` (`ConstMap.find?`): the current module's constants, then the imported ones.
    fn find(&self, n: &Name) -> Option<&ConstantInfo> {
        self.local().find(n).or_else(|| self.imported_get(n))
    }
    /// `find?' n`: the imported constants first (never overwritten), then the current module's.
    fn find_prime(&self, n: &Name) -> Option<&ConstantInfo> {
        self.imported_get(n).or_else(|| self.local().find(n))
    }
    /// `contains n`.
    fn contains(&self, n: &Name) -> bool {
        self.local().contains(n) || self.imported_get(n).is_some()
    }
    /// `insert n c`: into the current module's map.
    fn insert(self, n: Name, c: ConstantInfo) -> Self;
    /// `erase n`: out of the current module's map (Lean has no such function).
    fn erase(self, n: &Name) -> Self;
    /// `fold f init` (`ConstMap.fold`): every constant, the imported ones first,
    /// `map₂.foldl f (map₁.foldl f init)`, `map₁` in its tries' order.
    fn fold<S>(&self, init: S, f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S;
}

impl ConstMapExt for ConstMap {
    fn imported_obj(&self) -> &lean_obj::Obj {
        self.map1().as_obj()
    }

    fn imports_nothing(&self) -> bool {
        crate::containers::const_trie::holds_nothing(self.imported_obj())
    }

    fn imported_get(&self, n: &Name) -> Option<&ConstantInfo> {
        super::asked::name(n);
        let found = crate::containers::const_trie::find_val(self.map1().as_obj(), n);
        found
            .inspect(|c| super::asked::constant_given(c))
            .map(ConstantInfo::cast_ref)
    }

    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo> {
        PersistentHashMap::cast_ref(self.map2())
    }

    #[inline]
    fn fold<S>(&self, init: S, mut f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S {
        let s = crate::containers::const_trie::fold(self.map1().as_obj(), init, |s, n, c| {
            f(s, n, ConstantInfo::cast_ref(c))
        });
        crate::containers::phash_map::raw::foldl(self.map2(), s, |s, n, c| {
            f(s, Name::cast_ref(n), ConstantInfo::cast_ref(c))
        })
    }

    fn insert(self, n: Name, c: ConstantInfo) -> Self {
        let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(self.map2())
            .clone()
            .insert(n, c);
        self.with_map2(map2.into_obj())
    }

    fn erase(self, n: &Name) -> Self {
        let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(self.map2())
            .clone()
            .erase(n);
        self.with_map2(map2.into_obj())
    }
}

/// `{}`: an empty constant map, `{ map₁ := .empty, map₂ := {} }`, where `ImportedConsts.empty` is
/// `{ cache? := none, tree := .merged .anonymous none #[] }`.
pub fn empty() -> ConstMap {
    ConstMap::mk(
        Value::from_obj(empty_imported_obj()),
        PersistentHashMap::<Name, ConstantInfo>::empty().into_obj(),
    )
}

/// The map that an import of modules with these constants gives: `{ cache? := none, tree := .mod 0 t }`, as if one module had them all.
pub fn imported(constants: impl IntoIterator<Item = (Name, ConstantInfo)>) -> ConstMap {
    use lean_obj::Obj;
    let all = constants.into_iter();
    let (names, infos): (Vec<Obj>, Vec<Obj>) =
        all.map(|(n, c)| (n.into_obj(), c.into_obj())).unzip();
    let tree = crate::containers::const_trie::of_arrays(&names, &infos);
    let tree = Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish();
    let map1 = Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish();
    empty().with_map1(Value::from_obj(map1))
}

/// `ImportedConsts.empty`'s object: `{ cache? := none, tree := .merged .anonymous none #[] }`.
pub fn empty_imported_obj() -> lean_obj::Obj {
    use lean_obj::Obj;
    let tree = Obj::new_ctor(
        1,
        [
            Obj::boxed(0),
            Obj::boxed(0),
            lean_obj::LArray::<Obj>::new().into_obj(),
        ],
        0,
    )
    .finish();
    Obj::new_ctor(0, [Obj::boxed(0), tree], 0).finish()
}

/// The kernel environment's empty module index of imported constants: `importedExtraConsts :=
/// .empty` (`ImportedConsts Unit`).
pub fn empty_const_mod_idx() -> lean_types::lean::const_trie::ImportedConsts<lean_obj::Obj> {
    Value::from_obj(empty_imported_obj())
}

/// Whether `n`'s final component looks like one the code generator makes (a boxed wrapper, a
/// reduced-arity form, a closed term, a lifted lambda, a compiler stage): such names are looked
/// up in `importedExtraConsts` before `constants.map₁` (`looksLikeCodegenName`).
pub fn looks_like_codegen_name(n: &Name) -> bool {
    let Some(c) = n.obj().ctor().filter(|c| c.tag() == 1) else {
        return false;
    };
    let s = lean_obj::LString::cast_ref(c.field(1)).as_str();
    s.starts_with('_')
        && (s == "_boxed"
            || s == "_redArg"
            || s.starts_with("_closed_")
            || s.starts_with("_lam_")
            || s.starts_with("_elambda")
            || s.starts_with("_cstage"))
}
