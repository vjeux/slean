//! Port of `Lean.Util.ShareCommon` (`src/Lean/Util/ShareCommon.lean`, Copyright (c) 2020
//! Microsoft Corporation, Apache 2.0): the state factories of `shareCommon` (hash maps and sets,
//! or persistent ones) and its monad over `StateT`. The factory's lambdas are the `_elam_N`
//! definitions; the factories are built once (spec 002 FR16) by Init's `StateFactory.mkImpl`.

use crate::data::data::{persistent_hash_map as phm, persistent_hash_set as phs};
use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{BEq, Hashable, Monad};
use lean_types::prelude::*;

lean_obj::import! {
    fn state_share_common(tc: &Obj, s: Obj, a: Obj) -> Obj = "lean_state_sharecommon";
    fn mk_state_impl(tc: Obj) -> Obj = "l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl";
    fn state_factory_mk_impl(b: Obj) -> Obj = "l_ShareCommon_StateFactory_mk";
    pap fn of_elam_0() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__0___boxed" / 5;
    pap fn of_elam_1() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__1___boxed" / 6;
    pap fn of_elam_2() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__2" / 7;
    pap fn of_elam_3() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__3___boxed" / 4;
    pap fn of_elam_4() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__4___boxed" / 5;
    pap fn of_elam_5() -> Closure = "l_Lean_ShareCommon_objectFactory___elam__5" / 5;
    pap fn pof_elam_0() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed" / 5;
    pap fn pof_elam_1() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed" / 6;
    pap fn pof_elam_2() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__2" / 7;
    pap fn pof_elam_3() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed" / 4;
    pap fn pof_elam_4() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed" / 5;
    pap fn pof_elam_5() -> Closure = "l_Lean_ShareCommon_persistentObjectFactory___elam__5" / 5;
}

type HashMap = lean_types::lean_std::data::hash_map::basic::HashMap<Obj, Obj>;
type HashSet = lean_types::lean_std::data::hash_set::basic::HashSet<Obj>;
type PSet = lean_types::lean::data::persistent_hash_set::PersistentHashSet<Obj>;

/// `ShareCommon.StateFactoryBuilder.mk mkMap mapFind? mapInsert mkSet setFind? setInsert`.
fn builder(fields: [Closure; 6]) -> Obj {
    Obj::new_ctor(0, fields.map(|c| c.into_obj()), 0).finish()
}

// ## `objectFactory`: `Std.HashMap` and `Std.HashSet`

/// `mkMap := (Std.HashMap.emptyWithCapacity ·)` (`objectFactory._elam_0`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_0", erased = [0, 1], boxed)]
pub fn of_mk_map(beq: &Obj, h: &Obj, n: &Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_map::basic::hash_map_empty_with_capacity(
        BEq::cast_ref(beq),
        Hashable::cast_ref(h),
        Nat::cast_ref(n),
    )
    .into_obj()
}

/// `mapFind? := (·.get?)` (`_elam_1`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_1", erased = [0, 1], boxed)]
pub fn of_map_find_q(beq: Obj, h: Obj, m: &Obj, a: Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_map::basic::hash_map_get_q(
        Value::from_obj(beq),
        Value::from_obj(h),
        HashMap::cast_ref(m),
        a,
    )
    .into_obj()
}

/// `mapInsert := (·.insert)` (`_elam_2`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_2", erased = [0, 1])]
pub fn of_map_insert(beq: Obj, h: Obj, m: Obj, a: Obj, b: Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
        Value::from_obj(beq),
        Value::from_obj(h),
        HashMap::from_obj(m),
        a,
        b,
    )
    .into_obj()
}

/// `mkSet := (Std.HashSet.emptyWithCapacity ·)` (`_elam_3`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_3", erased = [0], boxed)]
pub fn of_mk_set(beq: &Obj, h: &Obj, n: &Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
        BEq::cast_ref(beq),
        Hashable::cast_ref(h),
        Nat::cast_ref(n),
    )
    .into_obj()
}

/// `setFind? := (·.get?)` (`_elam_4`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_4", erased = [0], boxed)]
pub fn of_set_find_q(beq: Obj, h: Obj, s: &Obj, a: Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_set::basic::hash_set_get_q(
        Value::from_obj(beq),
        Value::from_obj(h),
        HashSet::cast_ref(s),
        a,
    )
    .into_obj()
}

/// `setInsert := (·.insert)` (`_elam_5`).
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_5", erased = [0])]
pub fn of_set_insert(beq: Obj, h: Obj, s: Obj, a: Obj) -> Obj {
    slean_init::core_data::lean_std::data::hash_set::basic::hash_set_insert(
        Value::from_obj(beq),
        Value::from_obj(h),
        HashSet::from_obj(s),
        a,
    )
    .into_obj()
}

/// `Lean.ShareCommon.objectFactory`.
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory", module = "Lean.Util.ShareCommon")]
pub fn object_factory() -> Obj {
    static F: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        state_factory_mk_impl(builder([
            of_elam_0(),
            of_elam_1(),
            of_elam_2(),
            of_elam_3(),
            of_elam_4(),
            of_elam_5(),
        ]))
    });
    F.get().clone()
}

// ## `persistentObjectFactory`: `PersistentHashMap` and `PersistentHashSet`

/// `mkMap := fun _ => .empty` (`persistentObjectFactory._elam_0`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_0", erased = [0, 1], boxed)]
pub fn pof_mk_map(beq: &Obj, h: &Obj, _n: &Obj) -> Obj {
    phm::empty(BEq::cast_ref(beq), Hashable::cast_ref(h)).into_obj()
}

/// `mapFind? := (·.find?)` (`_elam_1`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_1", erased = [0, 1], boxed)]
pub fn pof_map_find_q(beq: Obj, h: Obj, m: &Obj, a: Obj) -> Obj {
    phm::find_q(
        Value::from_obj(beq),
        Value::from_obj(h),
        phm::PMap::cast_ref(m),
        a,
    )
    .into_obj()
}

/// `mapInsert := (·.insert)` (`_elam_2`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_2", erased = [0, 1])]
pub fn pof_map_insert(beq: Obj, h: Obj, m: Obj, a: Obj, b: Obj) -> Obj {
    phm::insert(
        Value::from_obj(beq),
        Value::from_obj(h),
        phm::PMap::from_obj(m),
        a,
        b,
    )
    .into_obj()
}

/// `mkSet := fun _ => .empty` (`_elam_3`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_3", erased = [0], boxed)]
pub fn pof_mk_set(beq: &Obj, h: &Obj, _n: &Obj) -> Obj {
    phs::empty(BEq::cast_ref(beq), Hashable::cast_ref(h)).into_obj()
}

/// `setFind? := (·.find?)` (`_elam_4`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_4", erased = [0], boxed)]
pub fn pof_set_find_q(beq: Obj, h: Obj, s: &Obj, a: Obj) -> Obj {
    phs::find_q(
        Value::from_obj(beq),
        Value::from_obj(h),
        PSet::cast_ref(s),
        a,
    )
    .into_obj()
}

/// `setInsert := (·.insert)` (`_elam_5`).
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_5", erased = [0])]
pub fn pof_set_insert(beq: Obj, h: Obj, s: Obj, a: Obj) -> Obj {
    phs::insert(
        Value::from_obj(beq),
        Value::from_obj(h),
        PSet::from_obj(s),
        a,
    )
    .into_obj()
}

/// `Lean.ShareCommon.persistentObjectFactory`.
#[lean_obj::lean_export(
    "Lean.ShareCommon.persistentObjectFactory",
    module = "Lean.Util.ShareCommon"
)]
pub fn persistent_object_factory() -> Obj {
    static F: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        state_factory_mk_impl(builder([
            pof_elam_0(),
            pof_elam_1(),
            pof_elam_2(),
            pof_elam_3(),
            pof_elam_4(),
            pof_elam_5(),
        ]))
    });
    F.get().clone()
}

// ## The monads (`ShareCommonT σ m := StateT (ShareCommon.State σ) m`)

/// `default : State σ` (`State.mk σ`), the initial state, built once per factory.
fn initial_state(persistent: bool) -> Obj {
    static S: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| mk_state_impl(object_factory()));
    static P: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| mk_state_impl(persistent_object_factory()));
    if persistent {
        P.get().clone()
    } else {
        S.get().clone()
    }
}

fn factory(persistent: bool) -> Obj {
    if persistent {
        persistent_object_factory()
    } else {
        object_factory()
    }
}

/// `withShareCommon a := modifyGet fun s => s.shareCommon a`: an action of `StateT`, waiting for
/// the state.
fn with_share_common_at(persistent: bool, inst_monad: Monad<Obj>, a: Obj, s: Obj) -> Obj {
    Dict::new(&inst_monad).pure(state_share_common(&factory(persistent), s, a))
}

/// `Lean.ShareCommon.ShareCommonT.withShareCommon a`.
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonT.withShareCommon", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn share_common_t_with_share_common(inst_monad: Monad<Obj>, a: Obj, s: Obj) -> Obj {
    with_share_common_at(false, inst_monad, a, s)
}

/// `Lean.ShareCommon.PShareCommonT.withShareCommon a`.
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonT.withShareCommon", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn p_share_common_t_with_share_common(inst_monad: Monad<Obj>, a: Obj, s: Obj) -> Obj {
    with_share_common_at(true, inst_monad, a, s)
}

/// `MonadShareCommon.mk withShareCommon`: `{α} → α → StateT ..`.
fn monad_share_common(persistent: bool, inst_monad: Monad<Obj>) -> Obj {
    Closure::from_fn_with(vec![inst_monad.into_obj()], 3, move |c, a| {
        let inst = Monad::<Obj>::from_obj(c[0].clone());
        with_share_common_at(persistent, inst, a[1].clone(), a[2].clone())
    })
    .into_obj()
}

/// `Lean.ShareCommon.ShareCommonT.monadShareCommon`.
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonT.monadShareCommon", erased = [0])]
pub fn share_common_t_monad_share_common(inst_monad: Monad<Obj>) -> Obj {
    monad_share_common(false, inst_monad)
}

/// `Lean.ShareCommon.PShareCommonT.monadShareCommon`.
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonT.monadShareCommon", erased = [0])]
pub fn p_share_common_t_monad_share_common(inst_monad: Monad<Obj>) -> Obj {
    monad_share_common(true, inst_monad)
}

/// `ShareCommonT.run x := x.run' default`: the result without the state.
fn run_at(persistent: bool, inst_monad: Monad<Obj>, x: Obj) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, FunctorApi as _, MonadApi as _};
    let fst = Closure::from_fn(1, |p| {
        lean_types::Prod::<Obj, Obj>::cast_ref(&p[0]).fst().clone()
    });
    let r = Closure::cast_ref(&x).apply1(initial_state(persistent));
    Closure::cast_ref(inst_monad.to_applicative().to_functor().map()).apply4(
        Obj::boxed(0),
        Obj::boxed(0),
        fst.into_obj(),
        r,
    )
}

/// `Lean.ShareCommon.ShareCommonT.run`.
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonT.run", erased = [0, 1])]
pub fn share_common_t_run(inst_monad: Monad<Obj>, x: Obj) -> Obj {
    run_at(false, inst_monad, x)
}

/// `Lean.ShareCommon.PShareCommonT.run`.
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonT.run", erased = [0, 1])]
pub fn p_share_common_t_run(inst_monad: Monad<Obj>, x: Obj) -> Obj {
    run_at(true, inst_monad, x)
}

/// `ShareCommonM.run x`: `ShareCommonT.run` in `Id`.
fn run_m_at(persistent: bool, x: Obj) -> Obj {
    let r = Closure::cast_ref(&x).apply1(initial_state(persistent));
    lean_types::Prod::<Obj, Obj>::cast_ref(&r).fst().clone()
}

/// `Lean.ShareCommon.ShareCommonM.run`.
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonM.run", erased = [0])]
pub fn share_common_m_run(x: Obj) -> Obj {
    run_m_at(false, x)
}

/// `Lean.ShareCommon.PShareCommonM.run`.
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonM.run", erased = [0])]
pub fn p_share_common_m_run(x: Obj) -> Obj {
    run_m_at(true, x)
}

/// `Lean.ShareCommon.shareCommon a` (internal Rust helper; v4.38 moved to `Init.ShareCommon`).
pub fn share_common(a: Obj) -> Obj {
    let r = state_share_common(&object_factory(), initial_state(false), a);
    lean_types::Prod::<Obj, Obj>::cast_ref(&r).fst().clone()
}

// ## The compiler's `_redArg` forms without an automatic `red_arg` entry (raw objects; the
// instance arguments `emptyWithCapacity` does not read are dropped)

#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_0._redArg", boxed)]
pub fn of_mk_map_red_arg(n: &Obj) -> Obj {
    of_mk_map(&Obj::boxed(0), &Obj::boxed(0), n)
}
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_1._redArg", boxed)]
pub fn of_map_find_q_red_arg(beq: Obj, h: Obj, m: &Obj, a: Obj) -> Obj {
    of_map_find_q(beq, h, m, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_2._redArg")]
pub fn of_map_insert_red_arg(beq: Obj, h: Obj, m: Obj, a: Obj, b: Obj) -> Obj {
    of_map_insert(beq, h, m, a, b)
}
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_3._redArg", boxed)]
pub fn of_mk_set_red_arg(n: &Obj) -> Obj {
    of_mk_set(&Obj::boxed(0), &Obj::boxed(0), n)
}
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_4._redArg", boxed)]
pub fn of_set_find_q_red_arg(beq: Obj, h: Obj, s: &Obj, a: Obj) -> Obj {
    of_set_find_q(beq, h, s, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.objectFactory._elam_5._redArg")]
pub fn of_set_insert_red_arg(beq: Obj, h: Obj, s: Obj, a: Obj) -> Obj {
    of_set_insert(beq, h, s, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_0._redArg", boxed)]
pub fn pof_mk_map_red_arg(beq: &Obj, h: &Obj) -> Obj {
    pof_mk_map(beq, h, &Obj::boxed(0))
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_1._redArg", boxed)]
pub fn pof_map_find_q_red_arg(beq: Obj, h: Obj, m: &Obj, a: Obj) -> Obj {
    pof_map_find_q(beq, h, m, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_2._redArg")]
pub fn pof_map_insert_red_arg(beq: Obj, h: Obj, m: Obj, a: Obj, b: Obj) -> Obj {
    pof_map_insert(beq, h, m, a, b)
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_3._redArg", boxed)]
pub fn pof_mk_set_red_arg(beq: &Obj, h: &Obj) -> Obj {
    pof_mk_set(beq, h, &Obj::boxed(0))
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_4._redArg", boxed)]
pub fn pof_set_find_q_red_arg(beq: Obj, h: Obj, s: &Obj, a: Obj) -> Obj {
    pof_set_find_q(beq, h, s, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.persistentObjectFactory._elam_5._redArg")]
pub fn pof_set_insert_red_arg(beq: Obj, h: Obj, s: Obj, a: Obj) -> Obj {
    pof_set_insert(beq, h, s, a)
}
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonM.run._redArg")]
pub fn share_common_m_run_red_arg(x: Obj) -> Obj {
    share_common_m_run(x)
}
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonM.run._redArg")]
pub fn p_share_common_m_run_red_arg(x: Obj) -> Obj {
    p_share_common_m_run(x)
}
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonT.monadShareCommon._redArg")]
pub fn share_common_t_monad_share_common_red_arg(inst: Obj) -> Obj {
    share_common_t_monad_share_common(Value::from_obj(inst))
}
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonT.monadShareCommon._redArg")]
pub fn p_share_common_t_monad_share_common_red_arg(inst: Obj) -> Obj {
    p_share_common_t_monad_share_common(Value::from_obj(inst))
}
#[lean_obj::lean_export("Lean.ShareCommon.ShareCommonT.run._redArg")]
pub fn share_common_t_run_red_arg(inst: Obj, x: Obj) -> Obj {
    share_common_t_run(Value::from_obj(inst), x)
}
#[lean_obj::lean_export("Lean.ShareCommon.PShareCommonT.run._redArg")]
pub fn p_share_common_t_run_red_arg(inst: Obj, x: Obj) -> Obj {
    p_share_common_t_run(Value::from_obj(inst), x)
}

#[lean_obj::lean_export(
    "_private.Lean.Util.ShareCommon.0.Lean.ShareCommon.objectFactory.unsafe_1",
    module = "Lean.Util.ShareCommon"
)]
pub fn object_factory_unsafe_1() -> Obj {
    object_factory()
}

#[lean_obj::lean_export(
    "_private.Lean.Util.ShareCommon.0.Lean.ShareCommon.persistentObjectFactory.unsafe_1",
    module = "Lean.Util.ShareCommon"
)]
pub fn persistent_object_factory_unsafe_1() -> Obj {
    persistent_object_factory()
}
