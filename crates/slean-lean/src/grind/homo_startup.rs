//! Startup code of `Lean.Meta.Tactic.Grind.Homo` (`src/Lean/Meta/Tactic/Grind/Homo.lean`): the
//! `@[grind hom]` theorems' extension and the two simple scoped extensions of homomorphism source
//! types and `@[grind hom_pred]` theorems, each `initFn` and descriptor lambda an exported entry
//! (spec 002 FR26). Ported by kernel perf (the all-Rust finish line's init steps).

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::containers::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::{List, Prod, ProdApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

lean_obj::import! {
    pap fn name_set_insert_pap() -> Closure = "l_Lean_NameSet_insert" / 2;
    /// `homoSourceTypesExt`'s `exportEntry` (`initFn._lam_0`).
    pap fn source_export_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homo_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Homo_1405043254____hygCtx___hyg_2____boxed" / 2;
    /// The extensions' `finalizeImport := id` (`initFn._lam_1`, shared by `homoPredExt`).
    pap fn finalize_id_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homo_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Homo_1405043254____hygCtx___hyg_2____boxed" / 1;
    /// `homoPredExt`'s `addEntry` (`initFn._lam_0`).
    pap fn pred_add_entry_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homo_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Homo_2929944344____hygCtx___hyg_2_" / 2;
    /// `homoPredExt`'s `exportEntry` (`initFn._lam_1`).
    pap fn pred_export_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homo_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Homo_2929944344____hygCtx___hyg_2____boxed" / 2;
}

/// `builtin_initialize homoExt : Sym.Simp.SymSimpExtension ← Sym.Simp.mkSymSimpExt`: its
/// `initFn` (the extension named by `decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Homo.2438845489._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_homo_ext() -> IoResult<Obj> {
    crate::sym::simp::theorems::entry_mk_sym_simp_ext(name(&["Lean", "Meta", "Grind", "homoExt"]))
}

/// `registerSimpleScopedEnvExtension { name := decl_name%, addEntry, initial }`: the descriptor's
/// other fields their defaults (`finalizeImport := id`, every `.olean` level exporting the entry,
/// no `entryDecl?`, `trackGen`/`logWrites` false).
fn register(ext: &str, add_entry: Closure, initial: Obj, export: Closure) -> IoResult<Obj> {
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        name(&["Lean", "Meta", "Grind", ext]),
        add_entry.into_obj(),
        initial,
        finalize_id_pap().into_obj(),
        export.into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    let descr = lean_obj::Shared::new(descr).into_inner();
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
}

/// `builtin_initialize homoSourceTypesExt : SimpleScopedEnvExtension Name NameSet ←
/// registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s n => s.insert n }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Homo.1405043254._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_homo_source_types_ext() -> IoResult<Obj> {
    let initial = crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    register(
        "homoSourceTypesExt",
        name_set_insert_pap(),
        initial,
        source_export_pap(),
    )
}

/// `builtin_initialize homoPredExt : SimpleScopedEnvExtension (Name × HomoPredTheorem)
/// HomoPredTheorems ← registerSimpleScopedEnvExtension { initial := {}, addEntry := … }`: its
/// `initFn` (`{}` the empty `NameMap`, a tree map's leaf).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Homo.2929944344._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_homo_pred_ext() -> IoResult<Obj> {
    let leaf = Obj::boxed(1);
    register("homoPredExt", pred_add_entry_pap(), leaf, pred_export_pap())
}

/// The default `exportEntry`: the entry at every `.olean` level (`initFn._lam_0` of
/// `homoSourceTypesExt`, `initFn._lam_1` of `homoPredExt`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Homo.1405043254._hygCtx._hyg.2",
    boxed
)]
pub fn export_entry(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let some = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `finalizeImport := id` (`initFn._lam_1` of `homoSourceTypesExt`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._lam_1._@.Lean.Meta.Tactic.Grind.Homo.1405043254._hygCtx._hyg.2",
    boxed
)]
pub fn finalize_import_id(s: &Obj) -> Obj {
    s.clone()
}

/// `homoPredExt`'s `addEntry s (key, thm) := s.insert key (thm :: (s.find? key).getD [])`
/// (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Homo.2929944344._hygCtx._hyg.2"
)]
pub fn pred_add_entry(s: Obj, entry: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    let entry = Prod::<Name, Obj>::from_obj(entry);
    let key = entry.fst().clone();
    let prev: List<Obj> =
        crate::data::data::name_map::basic::name_map_find_q_as::<List<Obj>>(&s, &key)
            .get()
            .cloned()
            .unwrap_or_else(List::nil);
    let thms = List::cons(entry.snd().clone(), prev);
    crate::data::data::name_map::basic::name_map_insert(
        s,
        key,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(thms)),
    )
    .into_obj()
}

/// `homoPredExt`'s `exportEntry` (`initFn._lam_1`): the default, as `export_entry`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Homo.0.Lean.Meta.Grind.initFn._lam_1._@.Lean.Meta.Tactic.Grind.Homo.2929944344._hygCtx._hyg.2",
    boxed
)]
pub fn pred_export_entry(env: &Obj, e: Obj) -> Obj {
    export_entry(env, e)
}
