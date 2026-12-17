//! Startup code of `Lean.Meta.Tactic.Grind.EMatchTheorem`
//! (`src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`): the private `symbolPrioExt` simple scoped
//! extension, its `initFn` and descriptor lambdas exported entries (spec 002 FR26). Ported by
//! kernel perf (the all-Rust finish line's init steps).

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::containers::OptionApi as _;
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::{Prod, ProdApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

lean_obj::import! {
    /// `addEntry` (`initFn._lam_0`).
    pap fn add_entry_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_EMatchTheorem_2275318982____hygCtx___hyg_2_" / 2;
    /// The default `exportEntry` (`initFn._lam_1`).
    pap fn export_entry_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_EMatchTheorem_2275318982____hygCtx___hyg_2____boxed" / 2;
    /// `finalizeImport := id` (`initFn._lam_2`).
    pap fn finalize_id_pap() -> Closure = "l___private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_initFn___lam__2_00___x40_Lean_Meta_Tactic_Grind_EMatchTheorem_2275318982____hygCtx___hyg_2____boxed" / 1;
}

/// `_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt`, the
/// extension's `decl_name%`.
fn ext_name() -> Name {
    let s = |p: Name, x: &str| Name::str(p, LString::new(x));
    let module = [
        "_private",
        "Lean",
        "Meta",
        "Tactic",
        "Grind",
        "EMatchTheorem",
    ]
    .iter()
    .fold(Name::anonymous(), |p, x| s(p, x));
    let private = Name::num(module, Nat::small(0));
    ["Lean", "Meta", "Grind", "symbolPrioExt"]
        .iter()
        .fold(private, |p, x| s(p, x))
}

/// `private builtin_initialize symbolPrioExt : SimpleScopedEnvExtension SymbolPriorityEntry
/// SymbolPriorities ← registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s
/// {declName, prio} => s.insert declName prio }`: its `initFn` (`{}` the derived default, an empty
/// map; the other descriptor fields their defaults).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.EMatchTheorem.2275318982._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_symbol_prio_ext() -> IoResult<Obj> {
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    let initial = ::lean_types::lean::meta::tactic::grind::extension::lean_meta_grind_inst_inhabited_symbol_priorities_default::<crate::data::derive_rt::Rt>();
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        ext_name(),
        add_entry_pap().into_obj(),
        initial.into_obj(),
        finalize_id_pap().into_obj(),
        export_entry_pap().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    let descr = lean_obj::Shared::new(descr).into_inner();
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
}

/// `addEntry s {declName, prio} := s.insert declName prio` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._lam_0._@.Lean.Meta.Tactic.Grind.EMatchTheorem.2275318982._hygCtx._hyg.2"
)]
pub fn add_entry(s: Obj, entry: Obj) -> Obj {
    use lean_types::lean::meta::tactic::grind::extension::SymbolPriorities;
    let entry = Prod::<Name, Nat>::from_obj(entry);
    crate::grind::extension::symbol_priorities_insert(
        SymbolPriorities::from_obj(s),
        entry.fst().clone(),
        entry.snd().clone(),
    )
    .into_obj()
}

/// The default `exportEntry`: the entry at every `.olean` level (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._lam_1._@.Lean.Meta.Tactic.Grind.EMatchTheorem.2275318982._hygCtx._hyg.2",
    boxed
)]
pub fn export_entry(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let some = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(some.clone(), some.clone(), some).into_obj()
}

/// `finalizeImport := id` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.initFn._lam_2._@.Lean.Meta.Tactic.Grind.EMatchTheorem.2275318982._hygCtx._hyg.2",
    boxed
)]
pub fn finalize_import_id(s: &Obj) -> Obj {
    s.clone()
}
