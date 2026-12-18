//! Startup code of `Lean.Compiler.LCNF.Simp.ConstantFold`
//! (`src/Lean/Compiler/LCNF/Simp/ConstantFold.lean`, Lean v4.35.0): the `folderExt` extension, with
//! the lambdas its `initFn` registers as exported entries (spec 002 FR26). Ported by kernel perf
//! (the Sym/LCNF startup slice, for compiler-ir's startup work).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Shared, Value as _};
use lean_types::containers::ListApi as _;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compiler::lcnf::simp::constant_fold::{
    FolderEntry, FolderEntryApi as _, FolderOleanEntry, FolderOleanEntryApi as _,
};
use lean_types::{List, Prod, ProdApi as _};
use slean_rt::containers::smap::SMapExt as _;

/// The folders by declaration: `SMap Name Folder`.
type Folders = lean_types::lean::data::s_map::SMap<Name, Obj>;

crate::static_name! {
    FOLDER_EXT = "Lean.Compiler.LCNF.Simp.ConstantFold.folderExt";
}

lean_obj::import! {
    /// `folderExt`'s `exportEntriesFnEx` (`initFn._lam_0`).
    pap fn export_entries_fn_ex() -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__0_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2____boxed" / 2;
    /// Its `statsFn` (`initFn._lam_1`).
    pap fn stats_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__1_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2____boxed" / 1;
    /// Its `exportEntriesFn` (`initFn._lam_2`).
    pap fn export_entries_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__2_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2_" / 1;
    /// Its `addEntryFn` (`initFn._lam_3`).
    pap fn add_entry_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__3_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2_" / 2;
    /// Its `replay?` (`initFn._lam_4`).
    pap fn replay_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__4_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2____boxed" / 4;
    /// Its `addImportedFn` (`initFn._lam_5`, over the hoisted `builtinFolders` and `[]`).
    pap fn add_imported_fn(builtin: Obj, nil: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__5_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2____boxed" / 5;
    /// Its `mkInitial` (`initFn._lam_6`, over the hoisted `([], builtinFolders)`).
    pap fn mk_initial(initial: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_Simp_ConstantFold_0__Lean_Compiler_LCNF_Simp_ConstantFold_initFn___lam__6_00___x40_Lean_Compiler_LCNF_Simp_ConstantFold_4249470166____hygCtx___hyg_2____boxed" / 2;
}

/// `builtinFolders`.
fn builtin_folders() -> Obj {
    crate::compiler::lcnf::constant_fold_tables::builtin_folders_entry()
}

/// `entries.reverse.toArray.map (·.toFolderOleanEntry)` of a state `(entries, _)`.
fn olean_entries(s: &Obj) -> LArray<Obj> {
    let entries: Vec<Obj> = List::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(s).fst())
        .iter()
        .map(|e| {
            FolderEntry::cast_ref(e)
                .to_folder_olean_entry()
                .clone()
                .into_obj()
        })
        .collect();
    LArray::from_iter(entries.into_iter().rev())
}

/// `builtin_initialize folderExt : PersistentEnvExtension FolderOleanEntry FolderEntry (List
/// FolderEntry × SMap Name Folder) ← registerPersistentEnvExtension {…}`: its `initFn` (`name :=
/// decl_name%`, `asyncMode := .sync`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_folder_ext() -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let nil = List::<Obj>::nil().into_obj();
    // `mkInitial := return ([], builtinFolders)`
    let initial = Prod::<Obj, Obj>::new(nil.clone(), builtin_folders());
    let core = lean_types::compat::persistent_env_ext_descr_core_mk::<Obj, Obj, Obj>(
        FOLDER_EXT.get().clone(),
        mk_initial(initial.clone().into_obj()).into_obj(),
        add_imported_fn(builtin_folders(), nil).into_obj(),
        add_entry_fn().into_obj(),
        export_entries_fn_ex().into_obj(),
        stats_fn().into_obj(),
        AsyncMode::sync(),
        lean_types::Option::some(replay_fn().into_obj()),
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_fn().into_obj());
    // `Inhabited σ`, unused by the registration (the compiled `_redArg` drops it).
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(initial.into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `exportEntriesFnEx _ s := exportEntriesFn s` at every level (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_0._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(_env: &Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = olean_entries(&s);
    OLeanEntries::<LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `statsFn _ := .nil` (the field's default, `initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_1._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_1(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFn (entries, _) := entries.reverse.toArray.map (·.toFolderOleanEntry)`
/// (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_2._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2"
)]
pub fn init_fn_lam_2(s: Obj) -> Obj {
    olean_entries(&s).into_obj()
}

/// `addEntryFn (entries, map) entry := (entry :: entries, map.insert entry.declName
/// entry.folder)` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_3._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2"
)]
pub fn init_fn_lam_3(s: Obj, entry: Obj) -> Obj {
    let s = Prod::<Obj, Obj>::from_obj(s);
    let e = FolderEntry::cast_ref(&entry);
    let map = Folders::from_obj(s.snd().clone()).insert(
        e.to_folder_olean_entry().decl_name().clone(),
        e.folder().clone(),
    );
    let entries = List::<Obj>::cons(entry, List::<Obj>::from_obj(s.fst().clone()));
    Prod::<Obj, Obj>::new(entries.into_obj(), map.into_obj()).into_obj()
}

/// `replay? := some fun oldState newState _ s => let newEntries := newState.1.take
/// (newState.1.length - oldState.1.length); (newEntries ++ s.1, newEntries.foldl (init := s.2) fun
/// s e => s.insert e.declName (newState.2.find! e.declName))` (`initFn._lam_4`). Every new entry is
/// in `newState.2` (its `addEntryFn` put it there), so `find!` is taken at insertion rather than in
/// the compiled code's eta-expanded closure: the same folder either way.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_4._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_4(old_state: &Obj, new_state: Obj, _consts: &Obj, s: Obj) -> Obj {
    let new_state = Prod::<Obj, Obj>::from_obj(new_state);
    let old = Prod::<Obj, Obj>::cast_ref(old_state);
    let new_list = List::<Obj>::cast_ref(new_state.fst());
    let new_entries: Vec<Obj> = new_list
        .iter()
        .take(
            new_list
                .len()
                .saturating_sub(List::<Obj>::cast_ref(old.fst()).len()),
        )
        .cloned()
        .collect();
    let s = Prod::<Obj, Obj>::from_obj(s);
    let new_map = Folders::cast_ref(new_state.snd());
    let mut map = Folders::from_obj(s.snd().clone());
    for e in new_entries.iter() {
        let n = FolderEntry::cast_ref(e)
            .to_folder_olean_entry()
            .decl_name()
            .clone();
        let folder = new_map
            .find(&n)
            .cloned()
            .expect("folderExt's replay: a new entry's folder is in the new state");
        map = map.insert(n, folder);
    }
    let entries: Vec<Obj> = new_entries
        .iter()
        .cloned()
        .chain(List::<Obj>::cast_ref(s.fst()).iter().cloned())
        .collect();
    Prod::<Obj, Obj>::new(List::from_vec(entries).into_obj(), map.into_obj()).into_obj()
}

/// `addImportedFn entriesArray := do let ctx ← read; … folders.insert declName (← IO.ofExcept <|
/// getFolderCore ctx.env ctx.opts folderDeclName) …; return ([], folders.switch)`
/// (`initFn._lam_5`, over the hoisted `builtinFolders` and `[]`): the `EST.Out` the compiled
/// lambda returns.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_5._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_5(builtin: Obj, nil: Obj, entries: &Obj, ctx: &Obj) -> Obj {
    use lean_types::lean::environment::{Context, ContextApi as _};
    let ctx = Context::cast_ref(ctx);
    let mut folders = Folders::from_obj(builtin);
    for es in LArray::<LArray<FolderOleanEntry>>::cast_ref(entries).iter() {
        for e in es.iter() {
            let r = crate::compiler::lcnf::constant_fold::get_folder_core_unsafe_entry(
                ctx.env().clone(),
                ctx.opts(),
                e.folder_decl_name().clone(),
            );
            // `IO.ofExcept`: `Except.error msg` (tag 0) is `IO.userError msg`.
            let c = r.ctor().expect("Except: a constructor object");
            if c.tag() == 0 {
                let msg = lean_obj::LString::from_obj(c.field(0).clone());
                let err = slean_init::system::init::system::io_error::user_error(msg);
                return lean_obj::closure::est_out(Err(err.into_obj()));
            }
            folders = folders.insert(e.decl_name().clone(), c.field(0).clone());
        }
    }
    let state = Prod::<Obj, Obj>::new(nil, folders.switch().into_obj());
    lean_obj::closure::est_out(Ok(state.into_obj()))
}

/// `mkInitial := return ([], builtinFolders)` (`initFn._lam_6`, over its hoisted value): the
/// `EST.Out` the compiled lambda returns.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.Simp.ConstantFold.0.Lean.Compiler.LCNF.Simp.ConstantFold.initFn._lam_6._@.Lean.Compiler.LCNF.Simp.ConstantFold.4249470166._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_6(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}
