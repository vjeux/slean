//! Startup code of `Lean.Compiler.LCNF.Passes` (`src/Lean/Compiler/LCNF/Passes.lean`): the
//! `passManagerExt` extension, with the lambdas its `initFn` registers as exported entries (spec
//! 002 FR26). Ported by kernel perf (the Sym/LCNF startup slice, for compiler-ir's startup work).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Shared, Value as _};
use lean_types::containers::ListApi as _;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::{List, Prod, ProdApi as _};

slean_core::static_name! {
    PASS_MANAGER_EXT = "Lean.Compiler.LCNF.passManagerExt";
}

lean_obj::import! {
    /// `passManagerExt`'s `exportEntriesFn` (`initFn._lam_0`).
    pap fn export_entries_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__0_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2_" / 1;
    /// Its `statsFn` (`initFn._lam_1`).
    pap fn stats_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__1_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2____boxed" / 1;
    /// Its `exportEntriesFnEx` (`initFn._lam_2`).
    pap fn export_entries_fn_ex() -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__2_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2____boxed" / 2;
    /// Its `addEntryFn` (`initFn._lam_3`).
    pap fn add_entry_fn() -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__3_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2_" / 2;
    /// Its `addImportedFn` (`initFn._lam_4`, over a hoisted `[]`).
    pap fn add_imported_fn(nil: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__4_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2____boxed" / 4;
    /// Its `mkInitial` (`initFn._lam_5`, over the hoisted `([], builtinPassManager)`).
    pap fn mk_initial(initial: Obj) -> Closure = "l___private_Lean_Compiler_LCNF_Passes_0__Lean_Compiler_LCNF_initFn___lam__5_00___x40_Lean_Compiler_LCNF_Passes_3698839830____hygCtx___hyg_2____boxed" / 2;
    /// `runImportedDecls importedDeclNames` as a `CoreM` action.
    pap fn run_imported_decls(imported: Obj) -> Closure = "l_Lean_Compiler_LCNF_runImportedDecls___boxed" / 4;
    /// `ImportM.runCoreM x`.
    fn import_m_run_core_m(x: Obj, ctx: &Obj) -> core::result::Result<Obj, IoError> = "l_Lean_ImportM_runCoreM___redArg"(x, ctx);
}

/// `s.1.reverse.toArray`: the installers' names in registration order.
fn installers(s: &Obj) -> LArray<Obj> {
    let names: Vec<Obj> = List::<Obj>::cast_ref(Prod::<Obj, Obj>::cast_ref(s).fst())
        .iter()
        .cloned()
        .collect();
    LArray::from_iter(names.into_iter().rev())
}

/// `builtin_initialize passManagerExt : PersistentEnvExtension Name (Name × PassManager) (List
/// Name × PassManager) ← registerPersistentEnvExtension {…}`: its `initFn` (`name := decl_name%`,
/// `asyncMode := .mainOnly`, no replay).
pub fn init_fn_pass_manager_ext() -> Result<Obj, IoError> {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _, PersistentEnvExtensionDescrCore,
        PersistentEnvExtensionDescrCoreApi as _,
    };
    // `mkInitial := return ([], builtinPassManager)`
    let initial = Prod::<Obj, Obj>::new(
        List::<Obj>::nil().into_obj(),
        crate::lcnf::passes::BUILTIN_PASS_MANAGER_VALUE
            .get()
            .clone(),
    );
    let core = PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        PASS_MANAGER_EXT.get().clone(),
        mk_initial(initial.clone().into_obj()).into_obj(),
        add_imported_fn(List::<Obj>::nil().into_obj()).into_obj(),
        add_entry_fn().into_obj(),
        export_entries_fn_ex().into_obj(),
        stats_fn().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_fn().into_obj());
    // `Inhabited σ`, unused by the registration (the compiled `_redArg` drops it).
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(initial.into_obj());
    lean_calls::lean::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `exportEntriesFn s := s.1.reverse.toArray` (`initFn._lam_0`).
pub fn init_fn_lam_0(s: Obj) -> Obj {
    installers(&s).into_obj()
}

/// `statsFn _ := .nil` (the field's default, `initFn._lam_1`).
pub fn init_fn_lam_1(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `exportEntriesFnEx _ s := exportEntriesFn s` at every level (`initFn._lam_2`).
pub fn init_fn_lam_2(_env: &Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = installers(&s);
    OLeanEntries::<LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `addEntryFn (installerDeclNames, _) (installerDeclName, managerNew) := (installerDeclName ::
/// installerDeclNames, managerNew)` (`initFn._lam_3`).
pub fn init_fn_lam_3(s: Obj, e: Obj) -> Obj {
    let s = Prod::<Obj, Obj>::from_obj(s);
    let e = Prod::<Obj, Obj>::from_obj(e);
    let names = List::<Obj>::cons(e.fst().clone(), List::<Obj>::from_obj(s.fst().clone()));
    Prod::<Obj, Obj>::new(names.into_obj(), e.snd().clone()).into_obj()
}

/// `addImportedFn ns := return ([], ← ImportM.runCoreM <| runImportedDecls ns)` (`initFn._lam_4`;
/// its first argument is the hoisted `[]`): the `EST.Out` the compiled lambda returns.
pub fn init_fn_lam_4(nil: Obj, ns: Obj, ctx: &Obj) -> Obj {
    let r = import_m_run_core_m(run_imported_decls(ns).into_obj(), ctx)
        .map(|manager| Prod::<Obj, Obj>::new(nil, manager).into_obj())
        .map_err(lean_obj::Value::into_obj);
    lean_obj::closure::est_out(r)
}

/// `mkInitial := return ([], builtinPassManager)` (`initFn._lam_5`, over its hoisted value): the
/// `EST.Out` the compiled lambda returns.
pub fn init_fn_lam_5(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}
