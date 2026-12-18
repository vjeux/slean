//! `Lean.Structure`'s `builtin_initialize` blocks (src/Lean/Structure.lean, Copyright Microsoft
//! Corporation, Apache 2.0): `structureExt` and `structureResolutionExt`, as their `initFn`s and
//! lambdas (every stored closure a partial application of an exported symbol).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanLazy, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
use lean_types::lean::structure::{StructureInfo, StructureInfoApi as _};
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::PersistentHashMapExt;
use slean_rt::containers::name::quick_cmp;

fn shared<T: Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

lean_obj::import! {
    // structureExt (1029248034)
    pap fn se_stats_pap() -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed" / 1;
    pap fn se_export_entries_ex_pap(zero: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__1_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed" / 3;
    pap fn se_export_entries_pap(zero: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__2_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed" / 2;
    pap fn se_add_entry_pap(unit: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__3_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2_" / 3;
    pap fn se_mk_initial_pap(init: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__4_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed" / 2;
    pap fn se_add_imported_pap(init: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__5_00___x40_Lean_Structure_1029248034____hygCtx___hyg_2____boxed" / 4;
    // structureResolutionExt (2045624844)
    pap fn sre_mk_initial_pap(init: Obj) -> Closure =
        "l___private_Lean_Structure_0__Lean_initFn___lam__0_00___x40_Lean_Structure_2045624844____hygCtx___hyg_2____boxed" / 2;
}

type Map = PersistentHashMap<Name, StructureInfo>;

/// `((), {})`: `structureExt`'s initial and imported state (`StructureState`, a one-field
/// structure, is its map).
static SE_INIT: LeanLazy<Obj> = LeanLazy::new(|| {
    shared(Prod::<Obj, Obj>::new(Obj::boxed(0), Map::empty().into_obj()).into_obj())
});

/// `private builtin_initialize structureExt : PersistentEnvExtension StructureInfo StructureInfo
/// (Unit × StructureState) ← registerPersistentEnvExtension { logWrites := true, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_structure_ext() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let init = SE_INIT.get().clone();
    // `decl_name%`: the extension is private
    let name = {
        use lean_obj::{LString, Nat};
        use lean_types::init::prelude::NameApi as _;
        let n = crate::core::rt::names::name(&["_private", "Lean", "Structure"]);
        let n = Name::num(n, Nat::from_u64(0));
        shared(Name::str(
            Name::str(n, LString::new("Lean")),
            LString::new("structureExt"),
        ))
    };
    let zero = Obj::boxed(0);
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name,
        shared(se_mk_initial_pap(init.clone())).into_obj(),
        shared(se_add_imported_pap(init.clone())).into_obj(),
        shared(se_add_entry_pap(Obj::boxed(0))).into_obj(),
        shared(se_export_entries_ex_pap(zero.clone())).into_obj(),
        shared(se_stats_pap()).into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        true,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        shared(se_export_entries_pap(zero)).into_obj(),
    );
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(init),
        shared(descr),
    )
    .map(|e| e.into_obj())
}

/// `statsFn`'s default (`_lam_0`): `fun _ => Format.nil`.
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_0._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    boxed
)]
pub fn se_stats_l(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFn := fun (_, s) => s.map.toArray |>.map (·.snd) |>.qsort StructureInfo.lt`
/// (`_lam_2`; `qsort`'s start index is captured): the infos in `Name.quickLt` order of their
/// structure names (distinct keys, so every sort gives `qsort`'s result).
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_2._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    boxed
)]
pub fn se_export_entries_l(_zero: Obj, s: &Obj) -> Obj {
    let map = Map::cast_ref(Prod::<Obj, Obj>::cast_ref(s).snd());
    let mut infos = map.foldl(Vec::new(), |mut a, _, v| {
        a.push(v.clone());
        a
    });
    infos.sort_by(|a, b| quick_cmp(a.struct_name(), b.struct_name()));
    LArray::from_vec(infos.into_iter().map(Value::into_obj).collect()).into_obj()
}

/// `exportEntriesFnEx` (`_lam_1`): `exportEntriesFn s` at every level.
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_1._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    boxed
)]
pub fn se_export_entries_ex_l(zero: Obj, _env: &Obj, s: &Obj) -> Obj {
    let es = se_export_entries_l(zero, s);
    OLeanEntries::<Obj>::mk(es.clone(), es.clone(), es).into_obj()
}

/// `addEntryFn := fun (_, s) e => ((), { s with map := s.map.insert e.structName e })`
/// (`_lam_3`, given `()`).
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_3._@.Lean.Structure.1029248034._hygCtx._hyg.2"
)]
pub fn se_add_entry_l(unit: Obj, s: Obj, e: Obj) -> Obj {
    let s = Prod::<Obj, Obj>::from_obj(s);
    let e = StructureInfo::from_obj(e);
    let map = Map::from_obj(s.snd().clone()).insert(e.struct_name().clone(), e);
    Prod::<Obj, Obj>::new(unit, map.into_obj()).into_obj()
}

/// `mkInitial := pure ((), {})` (`_lam_4`, given the state).
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_4._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn se_mk_initial_l(init: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

/// `addImportedFn := fun _ => pure ((), {})` (`_lam_5`, given the state).
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_5._@.Lean.Structure.1029248034._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn se_add_imported_l(init: Obj, _imported: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}

/// `builtin_initialize structureResolutionExt : EnvExtension StructureResolutionState ←
/// registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._@.Lean.Structure.2045624844._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_structure_resolution_ext() -> Result<Obj, IoError> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    // `StructureResolutionState` is a one-field structure: its map
    let init = shared(PersistentHashMap::<Name, Obj>::empty().into_obj());
    crate::env::environment::register_env_extension(
        shared(sre_mk_initial_pap(init)).into_obj(),
        lean_types::Option::none(),
        AsyncMode::local(),
        shared(crate::core::rt::names::name(&[
            "Lean",
            "structureResolutionExt",
        ])),
        false,
        true,
    )
    .map(|e| e.into_obj())
}

/// `mkInitial := pure {}` (`_lam_0`, given the state).
#[lean_obj::lean_export(
    "_private.Lean.Structure.0.Lean.initFn._lam_0._@.Lean.Structure.2045624844._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn sre_mk_initial_l(init: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(init))
}
