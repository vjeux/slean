//! Lean/Data/NameMap/Basic.lean: `NameMap α := Std.TreeMap Name α Name.quickCmp`, `NameSet`,
//! `NameSSet`, `NameHashSet` (lean-containers' tree maps and hash sets). The declarations that
//! run Std's own algorithms (`filter`, `merge`, `ofList`) stay Lean's.

use super::super::name::{is_prefix_of, is_suffix_of};
use super::super::s_set;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{MacroScopesView, MacroScopesViewApi, Name};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{HashSetExt, TreeMapExt, TreeSetExt};

type LOption<T> = lean_types::Option<T>;
type NameMap = TreeMap<Name, Obj>;
type NameSet = TreeSet<Name>;

/// `mkNameMap α`.
#[lean_obj::lean_export("Lean.mkNameMap", erased = [0], red_arg(void), red_arg_boxed)]
pub fn mk_name_map() -> Obj {
    NameMap::empty().into_obj()
}
/// `NameMap.insert m n a`.
#[lean_obj::lean_export("Lean.NameMap.insert", erased = [0], red_arg(x1, x2, x3))]
pub fn name_map_insert(m: Obj, n: Name, a: Obj) -> NameMap {
    NameMap::from_obj(m).insert(quick_cmp, n, a)
}
/// [`name_map_insert`] at the value's view, for Rust callers holding typed views (spec 016:
/// Rust callers call it directly; the export keeps the `Obj` signature).
pub fn name_map_insert_as<T: lean_obj::Value>(
    m: Obj,
    n: Name,
    a: T,
) -> lean_types::lean_std::data::tree_map::basic::TreeMap<Name, T> {
    lean_obj::retype(name_map_insert(m, n, a.into_obj()))
}
/// `NameMap.contains m n`.
#[lean_obj::lean_export("Lean.NameMap.contains", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn name_map_contains(m: &Obj, n: &Name) -> bool {
    NameMap::cast_ref(m).contains(quick_cmp, n)
}
/// `NameMap.find? m n`.
#[lean_obj::lean_export("Lean.NameMap.find?", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn name_map_find_q(m: &Obj, n: &Name) -> LOption<Obj> {
    LOption::from_option(NameMap::cast_ref(m).get(quick_cmp, n).cloned())
}
/// [`name_map_find_q`] at the value's view, for Rust callers holding typed views (spec 016).
pub fn name_map_find_q_as<T: lean_obj::Value>(m: &Obj, n: &Name) -> LOption<T> {
    lean_obj::retype(name_map_find_q(m, n))
}
/// `NameSet.empty`.
#[lean_obj::lean_export("Lean.NameSet.empty", module = "Lean.Data.NameMap.Basic")]
pub fn name_set_empty() -> NameSet {
    NameSet::empty()
}
/// `NameSet.insert s n`.
#[lean_obj::lean_export("Lean.NameSet.insert")]
pub fn name_set_insert(s: NameSet, n: Name) -> NameSet {
    s.insert(quick_cmp, n)
}
/// `NameSet.contains s n`.
#[lean_obj::lean_export("Lean.NameSet.contains", boxed)]
pub fn name_set_contains(s: &NameSet, n: &Name) -> bool {
    s.contains(quick_cmp, n)
}
/// `NameSSet.empty` (`SSet.empty` with `Name`'s instances).
pub fn name_s_set_empty() -> Obj {
    s_set::empty(&name_beq(), &name_hashable())
}
/// `NameSSet.insert s n`.
#[lean_obj::lean_export("Lean.NameSSet.insert")]
pub fn name_s_set_insert(s: Obj, n: Name) -> Obj {
    s_set::insert(name_beq(), name_hashable(), s, n.into_obj())
}
/// `NameSSet.contains s n`.
#[lean_obj::lean_export("Lean.NameSSet.contains", boxed)]
pub fn name_s_set_contains(s: Obj, n: Name) -> bool {
    s_set::contains(name_beq(), name_hashable(), s, n.into_obj())
}
/// `NameHashSet.empty`.
pub fn name_hash_set_empty() -> HashSet<Name> {
    HashSet::empty()
}
/// `NameHashSet.insert s n`.
#[lean_obj::lean_export("Lean.NameHashSet.insert")]
pub fn name_hash_set_insert(s: HashSet<Name>, n: Name) -> HashSet<Name> {
    s.insert(n)
}
/// `NameHashSet.contains s n`.
/// `NameHashSet.filter f s`: `Std.HashSet.filter f s` (its buckets filtered in place; the instances
/// are the set's, which the filter does not use).
#[lean_obj::lean_export("Lean.NameHashSet.filter")]
pub fn name_hash_set_filter(f: Obj, s: HashSet<Name>) -> HashSet<Name> {
    ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_filter(
            ::lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_B_EQ.get()),
            ::lean_obj::retype_ref(
                slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME.get(),
            ),
            f,
            ::lean_obj::retype(s),
        ),
    )
}

#[lean_obj::lean_export("Lean.NameHashSet.contains", boxed)]
pub fn name_hash_set_contains(s: &HashSet<Name>, n: &Name) -> bool {
    s.contains(n)
}
fn same_scopes(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    use slean_rt::containers::key::Key;
    let s1: Vec<&lean_obj::Nat> = v1.scopes().iter().collect();
    let s2: Vec<&lean_obj::Nat> = v2.scopes().iter().collect();
    s1 == s2 && v1.ctx().key_eq(v2.ctx()) && v1.imported().key_eq(v2.imported())
}
/// `MacroScopesView.isPrefixOf v₁ v₂`.
#[lean_obj::lean_export("Lean.MacroScopesView.isPrefixOf", boxed)]
pub fn macro_scopes_view_is_prefix_of(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    is_prefix_of(v1.name(), v2.name()) && same_scopes(v1, v2)
}
/// `MacroScopesView.isSuffixOf v₁ v₂`.
#[lean_obj::lean_export("Lean.MacroScopesView.isSuffixOf", boxed)]
pub fn macro_scopes_view_is_suffix_of(v1: &MacroScopesView, v2: &MacroScopesView) -> bool {
    is_suffix_of(v1.name(), v2.name()) && same_scopes(v1, v2)
}

/// `Name`'s `BEq` and `Hashable` instances, as compiled closures (the instances `NameSSet`
/// passes to `SSet`): `Name.beq` and `Name.hash`.
fn name_beq() -> lean_types::init::prelude::BEq<Obj> {
    lean_types::init::prelude::BEq::from_obj(
        lean_obj::closure::Closure::from_fn(2, |mut args| {
            use slean_rt::containers::key::Key;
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
            use lean_types::BoxedApi;
            use slean_rt::containers::key::Key;
            let a = args.pop().unwrap();
            lean_types::Boxed::<u64>::new(Name::cast_ref(&a).key_hash()).into_obj()
        })
        .into_obj(),
    )
}

// ----- Building sets: arrays, unions, filters -----

/// `NameSet.ofArray l`: the names of `l` inserted in order.
#[lean_obj::lean_export("Lean.NameSet.ofArray", boxed)]
pub fn name_set_of_array(l: &lean_obj::LArray<Name>) -> NameSet {
    l.iter()
        .fold(NameSet::empty(), |s, n| s.insert(quick_cmp, n.clone()))
}

/// `NameSet.append s t` (`s.merge t`): `t`'s names added to `s`, keeping `s`'s own.
#[lean_obj::lean_export("Lean.NameSet.append")]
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
#[lean_obj::lean_export("Lean.NameSet.filter")]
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
#[lean_obj::lean_export("Lean.NameSet.ofList", boxed)]
pub fn name_set_of_list(l: &lean_types::List<Name>) -> NameSet {
    l.iter()
        .fold(NameSet::empty(), |s, n| s.insert(quick_cmp, n.clone()))
}

/// Lean/Data/NameMap/Basic.lean's instances: closed terms (spec 002 FR16), the compiled code's
/// closures of the functions or lambdas they wrap, shared as its constants are.
pub mod insts {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_obj::closure::Closure;

    lean_obj::import! {
        pap fn append_pap() -> Closure = "l_Lean_NameSet_append" / 2;
        pap fn insert_name_lam_0_pap() -> Closure = "l_Lean_NameSet_instInsertName___lam__0" / 2;
        pap fn inter_lam_1_pap() -> Closure = "l_Lean_NameSet_instInter___lam__1" / 2;
        pap fn sdiff_lam_1_pap() -> Closure = "l_Lean_NameSet_instSDiff___lam__1" / 2;
        pap fn singleton_lam_0_pap() -> Closure = "l_Lean_NameSet_instSingletonName___lam__0" / 1;
        pap fn insert_prod_lam_0_pap() -> Closure = "l_Lean_NameMap_instInsertProdName___redArg___lam__0" / 2;
    }

    /// `NameSet.instAppend._closed_0`, also `NameSet.instUnion`.
    static APPEND: LeanLazy<Obj> = LeanLazy::new(|| append_pap().into_obj());
    static INSERT_NAME: LeanLazy<Obj> = LeanLazy::new(|| insert_name_lam_0_pap().into_obj());
    static INTER: LeanLazy<Obj> = LeanLazy::new(|| inter_lam_1_pap().into_obj());
    static SDIFF: LeanLazy<Obj> = LeanLazy::new(|| sdiff_lam_1_pap().into_obj());
    static SINGLETON: LeanLazy<Obj> = LeanLazy::new(|| singleton_lam_0_pap().into_obj());
    static INSERT_PROD: LeanLazy<Obj> = LeanLazy::new(|| insert_prod_lam_0_pap().into_obj());
    /// `NameSSet.empty._closed_0`.
    static S_SET_EMPTY: LeanLazy<Obj> = LeanLazy::new(name_s_set_empty);
    /// `NameHashSet.empty._closed_1`: no names, 16 buckets.
    static HASH_SET_EMPTY: LeanLazy<HashSet<Name>> = LeanLazy::new(HashSet::empty);

    /// `NameMap.instEmptyCollection`: the empty tree.
    #[lean_obj::lean_export("Lean.NameMap.instEmptyCollection", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn name_map_inst_empty_collection() -> lean_types::init::core::EmptyCollection<Obj> {
        Value::from_obj(TreeMap::<Name, Obj>::empty().into_obj())
    }
    /// `NameMap.instInsertProdName`: `insert (n, a) m := m.insert n a`.
    #[lean_obj::lean_export("Lean.NameMap.instInsertProdName", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn name_map_inst_insert_prod_name() -> lean_types::init::core::Insert<Obj> {
        Value::from_obj(INSERT_PROD.get().clone())
    }
    #[lean_obj::lean_export("Lean.NameSet.instEmptyCollection", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_empty_collection() -> NameSet {
        NameSet::empty()
    }
    #[lean_obj::lean_export("Lean.NameSet.instAppend", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_append() -> Obj {
        APPEND.get().clone()
    }
    #[lean_obj::lean_export("Lean.NameSet.instUnion", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_union() -> Obj {
        APPEND.get().clone()
    }
    #[lean_obj::lean_export("Lean.NameSet.instInsertName", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_insert_name() -> Obj {
        INSERT_NAME.get().clone()
    }
    #[lean_obj::lean_export("Lean.NameSet.instInter", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_inter() -> Obj {
        INTER.get().clone()
    }
    #[lean_obj::lean_export("Lean.NameSet.instSDiff", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_sdiff() -> Obj {
        SDIFF.get().clone()
    }
    #[lean_obj::lean_export("Lean.NameSet.instSingletonName", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_singleton_name() -> Obj {
        SINGLETON.get().clone()
    }
    #[lean_obj::lean_export(
        "Lean.NameSSet.instEmptyCollection",
        module = "Lean.Data.NameMap.Basic"
    )]
    #[lean_obj::lean_export("Lean.NameSSet.empty", module = "Lean.Data.NameMap.Basic")]
    pub fn name_s_set_empty_closed() -> Obj {
        S_SET_EMPTY.get().clone()
    }
    #[lean_obj::lean_export(
        "Lean.NameHashSet.instEmptyCollection",
        module = "Lean.Data.NameMap.Basic"
    )]
    #[lean_obj::lean_export("Lean.NameHashSet.empty", module = "Lean.Data.NameMap.Basic")]
    pub fn name_hash_set_empty_closed() -> HashSet<Name> {
        HASH_SET_EMPTY.get().clone()
    }
    /// `NameHashSet.instInhabited`: `NameHashSet.empty`'s closed term.
    #[lean_obj::lean_export("Lean.NameHashSet.instInhabited", module = "Lean.Data.NameMap.Basic")]
    pub fn name_hash_set_inst_inhabited() -> HashSet<Name> {
        HASH_SET_EMPTY.get().clone()
    }
    /// `NameSSet.instInhabited`: `NameSSet.empty`'s closed term.
    #[lean_obj::lean_export("Lean.NameSSet.instInhabited", module = "Lean.Data.NameMap.Basic")]
    pub fn name_s_set_inst_inhabited() -> Obj {
        S_SET_EMPTY.get().clone()
    }
    /// `NameSet.instInhabited`: the empty set.
    #[lean_obj::lean_export("Lean.NameSet.instInhabited", module = "Lean.Data.NameMap.Basic")]
    pub fn name_set_inst_inhabited() -> super::NameSet {
        super::name_set_empty()
    }

    /// `NameMap.filter f m`: the entries of `m` for which `f` holds, inserted in order.
    #[lean_obj::lean_export("Lean.NameMap.filter", erased = [0], red_arg(x1, x2))]
    pub fn name_map_filter(f: Obj, m: Obj) -> Obj {
        let f = Closure::cast_ref(&f);
        let m = TreeMap::<Name, Obj>::cast_ref(&m);
        m.foldl(TreeMap::<Name, Obj>::empty(), |acc, k, v| {
            if f.apply2(k.clone().into_obj(), v.clone()).unbox() == Some(1) {
                acc.insert(quick_cmp, k.clone(), v.clone())
            } else {
                acc
            }
        })
        .into_obj()
    }

    /// The instances' lambdas.
    pub mod lambdas {
        use super::*;

        /// `instInsertName._lam_0`: `s.insert n`.
        #[lean_obj::lean_export("Lean.NameSet.instInsertName._lam_0")]
        pub fn insert_name_lam_0(n: Obj, s: Obj) -> Obj {
            name_set_insert(NameSet::from_obj(s), Name::from_obj(n)).into_obj()
        }
        /// `instInter._lam_0`: `if t.contains n then acc.insert n else acc`.
        #[lean_obj::lean_export("Lean.NameSet.instInter._lam_0", boxed)]
        pub fn inter_lam_0(t: &Obj, acc: Obj, n: Obj, _unit: Obj) -> Obj {
            let n = Name::from_obj(n);
            if name_set_contains(NameSet::cast_ref(t), &n) {
                name_set_insert(NameSet::from_obj(acc), n).into_obj()
            } else {
                acc
            }
        }
        /// `instInter._lam_1`: the names of `s` that `t` has, in `s`'s order.
        #[lean_obj::lean_export("Lean.NameSet.instInter._lam_1")]
        pub fn inter_lam_1(s: Obj, t: Obj) -> Obj {
            let t = NameSet::from_obj(t);
            NameSet::cast_ref(&s)
                .foldl(NameSet::empty(), |acc, n| {
                    if name_set_contains(&t, n) {
                        name_set_insert(acc, n.clone())
                    } else {
                        acc
                    }
                })
                .into_obj()
        }
        /// `instSDiff._lam_0`: `acc.erase n` (at `Name.quickCmp`, the captured comparison).
        #[lean_obj::lean_export("Lean.NameSet.instSDiff._lam_0")]
        pub fn sdiff_lam_0(_cmp: Obj, acc: Obj, n: Obj, _unit: Obj) -> Obj {
            NameSet::from_obj(acc)
                .erase(quick_cmp, Name::cast_ref(&n))
                .into_obj()
        }
        /// `instSDiff._lam_1`: `s` without `t`'s names, erased in `t`'s order.
        #[lean_obj::lean_export("Lean.NameSet.instSDiff._lam_1")]
        pub fn sdiff_lam_1(s: Obj, t: Obj) -> Obj {
            NameSet::cast_ref(&t)
                .foldl(NameSet::from_obj(s), |acc, n| acc.erase(quick_cmp, n))
                .into_obj()
        }
        /// `instSingletonName._lam_0`: `∅.insert n`.
        #[lean_obj::lean_export("Lean.NameSet.instSingletonName._lam_0")]
        pub fn singleton_lam_0(n: Obj) -> Obj {
            name_set_insert(NameSet::empty(), Name::from_obj(n)).into_obj()
        }
        /// `instInsertProdName._lam_0`: `m.insert p.1 p.2`.
        #[lean_obj::lean_export("Lean.NameMap.instInsertProdName._redArg._lam_0")]
        pub fn insert_prod_lam_0(p: Obj, m: Obj) -> Obj {
            use lean_types::{Prod, ProdApi};
            let p = Prod::<Name, Obj>::cast_ref(&p);
            TreeMap::<Name, Obj>::from_obj(m)
                .insert(quick_cmp, p.fst().clone(), p.snd().clone())
                .into_obj()
        }
    }
}

/// `NameMap`'s and `NameSet`'s `ForIn` instances, `Inhabited` instances and `NameMap.find?`
/// (Lean/Data/NameMap/Basic.lean), as the compiled code builds them.
pub mod for_in {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, Name, PureApi};

    lean_obj::import! {
        pap fn map_aux_1_pap(a: Obj, b: Obj, inst: Obj) -> Closure = "l_Lean_NameMap_instForInProdNameOfMonad___aux__1" / 7;
        pap fn set_aux_1_pap(a: Obj, inst: Obj) -> Closure = "l_Lean_NameSet_instForInNameOfMonad___aux__1" / 6;
        pap fn map_lam_0_pap(f: Obj) -> Closure = "l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__0" / 4;
        pap fn map_lam_1_pap(pure: Obj) -> Closure = "l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1" / 2;
        pap fn set_lam_0_pap(f: Obj) -> Closure = "l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg___lam__0" / 4;
        fn for_in_step(inst: Obj, f: Obj, init: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_forInStep___redArg";
    }

    /// `forInStep t init f >>= fun s => pure s.value`.
    fn for_in(inst_monad: Monad<Obj>, t: Obj, init: Obj, k: Closure) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        let r = for_in_step(inst_monad.into_obj(), k.into_obj(), init, t);
        Closure::from_obj(b).into_apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            r,
            map_lam_1_pap(p).into_obj(),
        )
    }

    /// `NameMap.instForInProdNameOfMonad`: `⟨forIn⟩` over the key-value pairs.
    #[lean_obj::lean_export("Lean.NameMap.instForInProdNameOfMonad", erased = [0, 1], red_arg(x2))]
    pub fn name_map_inst_for_in(inst_monad: Monad<Obj>) -> lean_types::init::core::ForIn<Obj, Obj> {
        Value::from_obj(
            map_aux_1_pap(Obj::boxed(0), Obj::boxed(0), inst_monad.into_obj()).into_obj(),
        )
    }
    /// `NameMap.instForInProdNameOfMonad`'s `forIn m init f`.
    #[lean_obj::lean_export("Lean.NameMap.instForInProdNameOfMonad._aux_1", erased = [0, 1, 3], red_arg(x2, x4, x5, x6))]
    pub fn name_map_for_in_aux_1(inst_monad: Monad<Obj>, m: Obj, init: Obj, f: Obj) -> Obj {
        for_in(inst_monad, m, init, map_lam_0_pap(f))
    }
    /// `NameSet.instForInNameOfMonad`: `⟨forIn⟩` over the names.
    #[lean_obj::lean_export("Lean.NameSet.instForInNameOfMonad", erased = [0], red_arg(x1))]
    pub fn name_set_inst_for_in(
        inst_monad: Monad<Obj>,
    ) -> lean_types::init::core::ForIn<
        Obj,
        lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
    > {
        Value::from_obj(set_aux_1_pap(Obj::boxed(0), inst_monad.into_obj()).into_obj())
    }
    /// `NameSet.instForInNameOfMonad`'s `forIn s init f`.
    #[lean_obj::lean_export("Lean.NameSet.instForInNameOfMonad._aux_1", erased = [0, 2], red_arg(x1, x3, x4, x5))]
    pub fn name_set_for_in_aux_1(
        inst_monad: Monad<Obj>,
        s: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        init: Obj,
        f: Obj,
    ) -> Obj {
        for_in(inst_monad, s.into_obj(), init, set_lam_0_pap(f))
    }

    /// The lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun k v b => f (k, v) b`.
        #[lean_obj::lean_export("Lean.NameMap.instForInProdNameOfMonad._aux_1._redArg._lam_0")]
        pub fn map_lam_0(f: Obj, k: Obj, v: Obj, b: Obj) -> Obj {
            use lean_types::ProdApi;
            let p = lean_types::Prod::<Obj, Obj>::new(k, v);
            Closure::from_obj(f).into_apply2(p.into_obj(), b)
        }
        /// `fun s => pure s.value`.
        #[lean_obj::lean_export("Lean.NameMap.instForInProdNameOfMonad._aux_1._redArg._lam_1")]
        pub fn map_lam_1(p: Obj, step: Obj) -> Obj {
            let v = step.ctor().expect("ForInStep").field(0).clone();
            Closure::from_obj(p).into_apply2(Obj::boxed(0), v)
        }
        /// `fun k _ b => f k b`.
        #[lean_obj::lean_export("Lean.NameSet.instForInNameOfMonad._aux_1._redArg._lam_0")]
        pub fn set_lam_0(f: Obj, k: Obj, _unit: Obj, b: Obj) -> Obj {
            Closure::from_obj(f).into_apply2(k, b)
        }
    }

    /// `NameMap.instInhabited`: the empty map.
    #[lean_obj::lean_export("Lean.NameMap.instInhabited", erased = [0], red_arg(void), red_arg_boxed)]
    pub fn name_map_inst_inhabited() -> lean_types::init::prelude::Inhabited<Obj> {
        use slean_rt::containers::TreeMapExt;
        Value::from_obj(
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj(),
        )
    }
}

/// The specializations of `Std.DTreeMap.Internal.Impl`'s operations at `NameMap` (`Name.quickCmp`)
/// that compiled code outside Lean core calls by symbol (the oracle's downstream and no-Rust-code
/// lists, Dec 12): each is its generic operation, the comparison fixed. Ported by elaborator core.
pub mod specs {
    use super::*;

    /// `Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg t k` (both borrowed).
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg",
        boxed
    )]
    pub fn get_q_red_arg(t: &Obj, k: &Obj) -> Obj {
        let m = NameMap::cast_ref(t);
        LOption::from_option(m.get(quick_cmp, Name::cast_ref(k)).cloned()).into_obj()
    }

    /// `Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg k t` (both borrowed).
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg",
        boxed
    )]
    pub fn contains_red_arg(k: &Obj, t: &Obj) -> u8 {
        NameMap::cast_ref(t).contains(quick_cmp, Name::cast_ref(k)) as u8
    }

    /// `Impl.insert._at_.Lean.NameMap.insert.spec_0._redArg k v t`.
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.insert._at_.Lean.NameMap.insert.spec_0._redArg"
    )]
    pub fn insert_red_arg(k: Obj, v: Obj, t: Obj) -> Obj {
        NameMap::from_obj(t)
            .insert(quick_cmp, Name::from_obj(k), v)
            .into_obj()
    }

    lean_obj::import! {
        /// `Std.DTreeMap.Internal.Impl.filter f t` (Std's compiled generic, `_redArg`): the
        /// specialization's algorithm with `f` applied as a closure (a filter needs no
        /// comparison), so the same tree.
        fn std_impl_filter_red_arg(f: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_filter___redArg";
    }

    /// `Impl.filter._at_.Lean.NameMap.filter.spec_0._redArg f t`.
    #[lean_obj::lean_export(
        "Std.DTreeMap.Internal.Impl.filter._at_.Lean.NameMap.filter.spec_0._redArg"
    )]
    pub fn filter_red_arg(f: Obj, t: Obj) -> Obj {
        std_impl_filter_red_arg(f, t)
    }
}
