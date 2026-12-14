//! The kernel environment's constant map across Lean versions (spec 036 FR4): v4.37's
//! `ConstMap` (lean4 src/Lean/ConstMap.lean) holds the imported constants in merged prefix
//! trees (`map₁ : ImportedConsts ConstantInfo`, [`crate::const_trie`]) and the current module's
//! in `map₂ : PHashMap Name ConstantInfo`; up to v4.36 it is `SMap Name ConstantInfo`, a
//! `Std.HashMap` then a `PersistentHashMap`. Both answer the same questions, which the ports ask
//! through [`ConstMapExt`].

use crate::phash_map::PersistentHashMapExt;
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
    /// `map₁`'s object (its identity keys the ports' lookup memos).
    fn imported_obj(&self) -> &lean_obj::Obj;
    /// `map₂`: the constants declared in the current module.
    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo>;
    /// `find? n`: the current module's constants, then the imported ones (v4.37's
    /// `ConstMap.find?`; an `SMap` in stage 2, the one environments elaborate in).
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
    /// `fold f init`: every constant, the imported ones first (v4.37's `ConstMap.fold`,
    /// `map₂.foldl f (map₁.foldl f init)`, `map₁` in its tries' order; v4.36's `SMap.fold`).
    fn fold<S>(&self, init: S, f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S;
}

impl ConstMapExt for KernelConstants {
    fn imported_obj(&self) -> &lean_obj::Obj {
        slean_version::if_else_ge_4_37!({
            {
                use lean_types::lean::const_map::ConstMapApi as _;
                self.map1().as_obj()
            }
        } else {
            {
                use lean_types::lean::data::s_map::SMapApi as _;
                self.map1().as_obj()
            }
        })
    }

    fn imported_get(&self, n: &Name) -> Option<&ConstantInfo> {
        slean_version::if_else_ge_4_37!({
            {
                use lean_types::lean::const_map::ConstMapApi as _;
                crate::const_trie::find_val(self.map1().as_obj(), n).map(ConstantInfo::cast_ref)
            }
        } else {
            {
                use crate::hash_map::HashMapExt as _;
                use lean_types::lean::data::s_map::SMapApi as _;
                lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::cast_ref(
                    self.map1().as_obj(),
                )
                .get(n)
            }
        })
    }

    fn local(&self) -> &PersistentHashMap<Name, ConstantInfo> {
        slean_version::if_else_ge_4_37!({
            {
                use lean_types::lean::const_map::ConstMapApi as _;
                PersistentHashMap::cast_ref(self.map2())
            }
        } else {
            {
                use lean_types::lean::data::s_map::SMapApi as _;
                PersistentHashMap::cast_ref(self.map2().as_obj())
            }
        })
    }

    fn fold<S>(&self, init: S, mut f: impl FnMut(S, &Name, &ConstantInfo) -> S) -> S {
        slean_version::if_else_ge_4_37!({
            {
                use lean_types::lean::const_map::ConstMapApi as _;
                let s = crate::const_trie::fold(self.map1().as_obj(), init, |s, n, c| {
                    f(s, n, ConstantInfo::cast_ref(c))
                });
                crate::phash_map::raw::foldl(self.map2(), s, |s, n, c| {
                    f(s, Name::cast_ref(n), ConstantInfo::cast_ref(c))
                })
            }
        } else {
            crate::smap::SMapExt::fold(self, init, |s, n, c| f(s, n, c))
        })
    }

    fn insert(self, n: Name, c: ConstantInfo) -> Self {
        slean_version::if_else_ge_4_37!({
            {
                use lean_types::lean::const_map::ConstMapApi as _;
                let map2 = PersistentHashMap::<Name, ConstantInfo>::cast_ref(self.map2())
                    .clone()
                    .insert(n, c);
                self.with_map2(map2.into_obj())
            }
        } else {
            crate::smap::SMapExt::insert(self, n, c)
        })
    }
}

/// `{}`: an empty constant map. v4.37's `{ map₁ := .empty, map₂ := {} }`, where
/// `ImportedConsts.empty` is `{ cache? := none, tree := .merged .anonymous none #[] }`; up to v4.36
/// `SMap.empty.switch`, in stage 2 as `finalizeImport` leaves it.
pub fn empty() -> KernelConstants {
    slean_version::if_else_ge_4_37!({
        {
            use lean_types::lean::const_map::ConstMapApi as _;
            KernelConstants::mk(
                Value::from_obj(empty_imported_obj()),
                PersistentHashMap::<Name, ConstantInfo>::empty().into_obj(),
            )
        }
    } else {
        {
            use crate::hash_map::HashMapExt as _;
            use lean_types::lean::data::s_map::SMapApi as _;
            KernelConstants::mk(
                false,
                lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::empty(),
                PersistentHashMap::<Name, ConstantInfo>::empty().into_obj(),
            )
        }
    })
}

/// `ImportedConsts.empty`'s object (v4.37): `{ cache? := none, tree := .merged .anonymous none
/// #[] }`.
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

/// The kernel environment's empty module index of imported constants: v4.37's
/// `importedExtraConsts := .empty` (`ImportedConsts Unit`), v4.36's `const2ModIdx := {}`.
pub fn empty_const_mod_idx() -> lean_types::compat::KernelConstModIdx {
    slean_version::if_else_ge_4_37!({
        Value::from_obj(empty_imported_obj())
    } else {
        {
            use crate::hash_map::HashMapExt as _;
            lean_types::lean_std::data::hash_map::basic::HashMap::<Name, lean_obj::Nat>::empty()
        }
    })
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
