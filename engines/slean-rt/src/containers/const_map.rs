//! The kernel environment's constant map across Lean versions (spec 036 FR4): v4.37's
//! `ConstMap` (lean4 src/Lean/ConstMap.lean) holds the imported constants in merged prefix
//! trees (`map₁ : ImportedConsts ConstantInfo`, [`crate::containers::const_trie`]) and the current module's
//! in `map₂ : PHashMap Name ConstantInfo`; up to v4.36 it is `SMap Name ConstantInfo`, a
//! `Std.HashMap` then a `PersistentHashMap`. Both answer the same questions, which the ports ask
//! through [`ConstMapExt`].

use crate::containers::phash_map::PersistentHashMapExt;
use lean_obj::Value;
use lean_types::compat::KernelConstants;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::declaration::ConstantInfo;

/// The constant map's lookups and insertion, whatever its version's representation.
pub trait ConstMapExt: Sized {
    /// An imported constant (`map₁`): v4.37's `map₁.findConstCached? n` (which a lookup
    /// cache memoizes in Lean; the walk allocates nothing), v4.36's `map₁.get? n`.
    fn imported_get(&self, n: &Name) -> Option<&ConstantInfo>;
    /// Whether [`ConstMapExt::imported_get`] finds one: no constant is made for it (spec 012 FR45).
    fn imports(&self, n: &Name) -> bool;
    /// `map₁`'s object (its identity keys the ports' lookup memos).
    fn imported_obj(&self) -> &lean_obj::Obj;
    /// Whether `map₁` has none: none that a lookup or a fold could find, whatever it says of its size.
    fn imports_nothing(&self) -> bool;
    /// `map₂`: the constants declared in the current module.
    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo>;
    /// `find? n`: the current module's constants, then the imported ones (v4.37's `ConstMap.find?`, v4.36's `SMap.find?`).
    fn find(&self, n: &Name) -> Option<&ConstantInfo>;
    /// `find?' n`: the imported constants first (never overwritten), then the current module's.
    fn find_prime(&self, n: &Name) -> Option<&ConstantInfo>;
    /// `contains n`.
    fn contains(&self, n: &Name) -> bool;
    /// `insert n c`: into the current module's map.
    fn insert(self, n: Name, c: ConstantInfo) -> Self;
    /// `erase n`: out of the current module's map (v4.37 has no such function).
    fn erase(self, n: &Name) -> Self;
    /// `fold f init`: every constant, the imported ones first (v4.37's `ConstMap.fold`,
    /// `map₂.foldl f (map₁.foldl f init)`, `map₁` in its tries' order; v4.36's `SMap.fold`).
    fn fold<S>(&self, init: S, f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S;
}

impl ConstMapExt for KernelConstants {
    fn imported_obj(&self) -> &lean_obj::Obj {
        use lean_types::lean::data::s_map::SMapApi as _;
        self.map1().as_obj()
    }

    fn imports_nothing(&self) -> bool {
        crate::containers::hash_map::raw::holds_nothing(self.imported_obj())
    }

    fn imported_get(&self, n: &Name) -> Option<&ConstantInfo> {
        use crate::containers::hash_map::HashMapExt as _;
        use lean_types::lean::data::s_map::SMapApi as _;
        let imported =
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::cast_ref(
                self.map1().as_obj(),
            );
        super::asked::name(n);
        imported
            .get(n)
            .inspect(|c| super::asked::constant_given(c.as_obj()))
    }

    fn imports(&self, n: &Name) -> bool {
        use crate::containers::hash_map::HashMapExt as _;
        use lean_types::lean::data::s_map::SMapApi as _;
        super::asked::name(n);
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::cast_ref(
            self.map1().as_obj(),
        )
        .contains(n)
    }

    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo> {
        use lean_types::lean::data::s_map::SMapApi as _;
        PersistentHashMap::cast_ref(self.map2().as_obj())
    }

    fn find(&self, n: &Name) -> Option<&ConstantInfo> {
        let own = (!crate::containers::smap::SMapExt::stage1(self))
            .then(|| self.local().find(n))
            .flatten();
        own.or_else(|| self.imported_get(n))
    }

    fn find_prime(&self, n: &Name) -> Option<&ConstantInfo> {
        let own = || {
            (!crate::containers::smap::SMapExt::stage1(self))
                .then(|| self.local().find(n))
                .flatten()
        };
        self.imported_get(n).or_else(own)
    }

    fn contains(&self, n: &Name) -> bool {
        self.imports(n)
            || !crate::containers::smap::SMapExt::stage1(self) && self.local().contains(n)
    }

    #[inline]
    fn fold<S>(&self, init: S, mut f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S {
        crate::containers::smap::SMapExt::fold(self, init, |s, n, c| f(s, n, c))
    }

    fn insert(self, n: Name, c: ConstantInfo) -> Self {
        crate::containers::smap::SMapExt::insert(self, n, c)
    }

    fn erase(self, n: &Name) -> Self {
        use lean_types::lean::data::s_map::SMapApi as _;
        self.update_map2(|all| {
            PersistentHashMap::<Name, ConstantInfo>::from_obj(all)
                .erase(n)
                .into_obj()
        })
    }
}

/// `{}`: an empty constant map (`SMap.empty.switch`, in stage 2 as `finalizeImport` leaves it).
pub fn empty() -> KernelConstants {
    use crate::containers::hash_map::HashMapExt as _;
    use lean_types::lean::data::s_map::SMapApi as _;
    KernelConstants::mk(
        false,
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::empty(),
        PersistentHashMap::<Name, ConstantInfo>::empty().into_obj(),
    )
}

/// The map that an import of modules with these constants gives.
pub fn imported(constants: impl IntoIterator<Item = (Name, ConstantInfo)>) -> KernelConstants {
    use crate::containers::hash_map::HashMapExt as _;
    use lean_types::lean::data::s_map::SMapApi as _;
    let none = lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::empty();
    let all = constants.into_iter();
    let map1 = all.fold(none, |map, (n, c)| map.insert(n, c));
    empty().with_map1(map1)
}

/// The kernel environment's empty module index of imported constants (`const2ModIdx := {}`).
pub fn empty_const_mod_idx() -> lean_types::compat::KernelConstModIdx {
    use crate::containers::hash_map::HashMapExt as _;
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, lean_obj::Nat>::empty()
}

/// Whether `n`'s final component looks like one the code generator makes (a boxed wrapper, a
/// reduced-arity form, a closed term, a lifted lambda, a compiler stage): v4.37 looks such names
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
