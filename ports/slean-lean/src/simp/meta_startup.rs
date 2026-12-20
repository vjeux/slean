//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.Simp.Attr Lean.Meta.Tactic.Simp.Main Lean.Meta.Tactic.Simp.SimpAll

#[allow(unused_imports)]
use crate::meta::startup::*;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Simp", "SimpAll"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.SimpAll.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpAll.816399212._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_simp_all = 816399212: "Meta.Tactic.simp.all", false;
}

/// `builtin_initialize … ← registerSimpAttr `seval` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Attr.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.Attr.1436443379._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_seval_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["seval"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("symbolic evaluator theorem")).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "sevalSimpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerSimpAttr `simp` (Lean.Meta.Tactic.Simp.Attr): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Attr.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.Attr.3725168437._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simp_simp_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simplification theorem")).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "simpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … ← registerInternalExceptionId `congrHypothesisFailed` (Lean.Meta.Tactic.Simp.Main): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Main.774992428._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_congr_hypothesis_failed_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["congrHypothesisFailed"]))
            .into_inner(),
    )
}

/// SimpCongrTheorems' `builtin_initialize congrExtension : SimpleScopedEnvExtension
/// SimpCongrTheorem SimpCongrTheorems ← registerSimpleScopedEnvExtension { initial := {},
/// addEntry := addSimpCongrTheoremEntry, finalizeImport := fun s => { s with lemmas :=
/// s.lemmas.switch } }` (`SimpCongrTheorems` is its `SMap`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpCongrTheorems.3898756595._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_congr_extension() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::data::s_map::SMap;
    use lean_types::lean::meta::tactic::simp::simp_congr_theorems::{
        SimpCongrTheorem, SimpCongrTheorems,
    };
    use slean_rt::containers::SMapExt as _;
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "congrExtension"]),
        |s, e| {
            crate::simp::simp_congr_theorems::add_simp_congr_theorem_entry(
                SimpCongrTheorems::from_obj(s),
                SimpCongrTheorem::from_obj(e),
            )
            .into_obj()
        },
        SMap::<lean_types::init::prelude::Name, lean_obj::Obj>::empty().into_obj(),
        |s| {
            SMap::<lean_types::init::prelude::Name, lean_obj::Obj>::from_obj(s)
                .switch()
                .into_obj()
        },
        export_uniform,
    )
}

/// SimpCongrTheorems' `congr` attribute's `add` (`_lam_0`; two hoisted constants first): the
/// priority from `stx[1]`, then `addSimpCongrTheorem declName attrKind prio` at `MetaM.run`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.Tactic.Simp.SimpCongrTheorems.3428004144._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn congr_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let prio = crate::env::attributes::get_attr_param_opt_prio(
        c,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(1)),
    )?;
    run_meta(c, |m| {
        crate::simp::simp_congr_theorems::add_simp_congr_theorem(m, &decl, kind, prio)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// SimpCongrTheorems' `congr` attribute's `erase` (`_lam_1`; the attribute's name captured): the
/// default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn._lam_2._@.Lean.Meta.Tactic.Simp.SimpCongrTheorems.3428004144._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn congr_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// SimpCongrTheorems' `builtin_initialize registerBuiltinAttribute { name := `congr, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Simp.SimpCongrTheorems.3428004144._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_congr_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Simp", "SimpCongrTheorems"],
        &["Lean", "Meta", "initFn"],
        3428004144,
        2,
    );
    let name = crate::core::rt::names::name(&["congr"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "congruence theorem",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        congr_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        congr_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn congr_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_SimpCongrTheorems_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Tactic_Simp_SimpCongrTheorems_3428004144____hygCtx___hyg_2____boxed" / 8;
    pap fn congr_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_SimpCongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Tactic_Simp_SimpCongrTheorems_3428004144____hygCtx___hyg_2____boxed" / 5;
}

// ---- Simp.Simproc (its refs and extensions are global: built `Shared`, Rust closures) ----

/// `IO.mkRef v` of a `Shared` value: a builtin ref's `initFn` result.
fn shared_ref(v: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Shared::new(v).into_inner())
        .as_obj()
        .clone()
}

/// `{}` of `Simprocs`: two empty discrimination trees and two empty name sets.
fn empty_simprocs() -> lean_obj::Obj {
    use lean_types::lean::meta::tactic::simp::types::{Simprocs, SimprocsApi as _};
    use slean_rt::containers::PersistentHashSetExt as _;
    let tree = || {
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(
            crate::meta::discr_tree::basic::empty(),
        ))
    };
    let set = || {
        lean_obj::Value::into_obj(
            lean_types::lean::data::persistent_hash_set::PersistentHashSet::<
                lean_types::init::prelude::Name,
            >::empty(),
        )
    };
    lean_obj::Value::into_obj(Simprocs::mk(tree(), tree(), set(), set()))
}

/// Simp.Simproc's `builtin_initialize builtinSimprocDeclsRef : IO.Ref BuiltinSimprocs ← IO.mkRef
/// {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1481072680._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_simproc_decls_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::tactic::simp::simproc::{BuiltinSimprocs, BuiltinSimprocsApi as _};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::HashMapExt as _;
    Ok(shared_ref(lean_obj::Value::into_obj(BuiltinSimprocs::mk(
        HashMap::empty(),
        HashMap::empty(),
    ))))
}

/// Simp.Simproc's `builtin_initialize builtinSimprocsRef : IO.Ref Simprocs ← IO.mkRef {}`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.4225812397._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_simprocs_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(shared_ref(empty_simprocs()))
}

/// Simp.Simproc's `builtin_initialize builtinSEvalprocsRef : IO.Ref Simprocs ← IO.mkRef {}`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1207380286._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_s_evalprocs_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(shared_ref(empty_simprocs()))
}

/// Simp.Simproc's `builtin_initialize simprocExtensionMapRef : IO.Ref SimprocExtensionMap ←
/// IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.2499117766._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simproc_extension_map_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::HashMapExt as _;
    Ok(shared_ref(lean_obj::Value::into_obj(
        lean_types::lean_std::data::hash_map::basic::HashMap::<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        >::empty(),
    )))
}

/// `{ builtin := (← builtinSimprocDeclsRef.get).keys }` (`newEntries := {}`).
fn simproc_decl_ext_initial() -> lean_obj::Obj {
    use lean_types::lean::meta::tactic::simp::simproc::{
        BuiltinSimprocs, BuiltinSimprocsApi as _, SimprocDeclExtState, SimprocDeclExtStateApi as _,
    };
    let r = lean_obj::monad::LeanRef::<BuiltinSimprocs>::new(
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_SIMPROC_DECLS_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref");
    lean_obj::Value::into_obj(SimprocDeclExtState::mk(
        r.get().keys().clone(),
        empty_phash_map(),
    ))
}

/// Simp.Simproc's `builtin_initialize simprocDeclExt : PersistentEnvExtension SimprocDecl
/// SimprocDecl SimprocDeclExtState ← registerPersistentEnvExtension { mkInitial, addImportedFn,
/// addEntryFn, exportEntriesFn }`: its `initFn`. The initial and imported states take the builtin
/// keys from `builtinSimprocDeclsRef`; a module exports its new entries sorted by
/// `SimprocDecl.lt` (`Name.quickLt`), the same at every level.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1881898657._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simproc_decl_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_obj::closure::{Closure, est_out};
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
        PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    };
    use lean_types::lean::meta::discr_tree::types::Key;
    use lean_types::lean::meta::tactic::simp::simproc::{
        SimprocDecl, SimprocDeclApi as _, SimprocDeclExtState, SimprocDeclExtStateApi as _,
    };
    use slean_rt::containers::PersistentHashMapExt as _;
    type Entries = PersistentHashMap<lean_types::init::prelude::Name, LArray<Key>>;
    // `exportEntriesFn`: `s.newEntries.foldl (init := #[]) (·.push { declName, keys })`, then
    // `qsort SimprocDecl.lt` (the names are distinct, so any sort gives the same array).
    fn export_entries(s: &lean_obj::Obj) -> LArray<lean_obj::Obj> {
        let s = SimprocDeclExtState::cast_ref(s);
        let entries = Entries::from_obj(s.new_entries().clone());
        let mut decls: Vec<SimprocDecl> = entries.foldl(Vec::new(), |mut v, n, keys| {
            v.push(SimprocDecl::mk(n.clone(), keys.clone()));
            v
        });
        decls.sort_by(|a, b| slean_rt::containers::name::quick_cmp(a.decl_name(), b.decl_name()));
        LArray::from_vec(decls.into_iter().map(|d| d.into_obj()).collect())
    }
    let mk_initial = Closure::from_fn(1, |_| est_out(Ok(simproc_decl_ext_initial())));
    let add_imported = Closure::from_fn(3, |_| est_out(Ok(simproc_decl_ext_initial())));
    let add_entry = Closure::from_fn(2, |mut args| {
        let d = args.pop().expect("two arguments");
        let s = SimprocDeclExtState::from_obj(args.pop().expect("two arguments"));
        let d = SimprocDecl::cast_ref(&d);
        let entries = Entries::from_obj(s.new_entries().clone())
            .insert(d.decl_name().clone(), d.keys().clone());
        s.with_new_entries(entries.into_obj()).into_obj()
    });
    let export_ex = Closure::from_fn(2, |mut args| {
        let s = args.pop().expect("two arguments");
        let es = export_entries(&s);
        OLeanEntries::<LArray<lean_obj::Obj>>::mk(es.clone(), es.clone(), es).into_obj()
    });
    let stats = Closure::from_fn(1, |_| {
        use lean_types::init::data::format::basic::{Format, FormatApi as _};
        Format::nil().into_obj()
    });
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::mk(
        crate::core::rt::names::name(&["Lean", "Meta", "Simp", "simprocDeclExt"]),
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        false,
        false,
    );
    let export = Closure::from_fn(1, |mut args| {
        export_entries(&args.pop().expect("one argument")).into_obj()
    });
    let descr = PersistentEnvExtensionDescr::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::mk(
        core,
        export.into_obj(),
    );
    let default = {
        use slean_rt::containers::HashMapExt as _;
        SimprocDeclExtState::mk(
            lean_types::lean_std::data::hash_map::basic::HashMap::empty(),
            empty_phash_map(),
        )
        .into_obj()
    };
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Shared::new(default).into_inner()),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `registerSimprocAttr attrName attrDescr (some ref) (name := decl)`.
fn register_simproc_attr_with(
    attr: &str,
    descr: &str,
    r: &lean_obj::Obj,
    decl: &str,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::OptionApi as _;
    crate::simp::simproc::register_simproc_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&[attr])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_types::Option::some(r.clone()),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean", "Meta", "Simp", decl,
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// Simp.Simproc's `builtin_initialize simprocExtension : SimprocExtension ← registerSimprocAttr
/// `simprocAttr "Simplification procedure" (some builtinSimprocsRef)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.3132623482._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simproc_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_simproc_attr_with(
        "simprocAttr",
        "Simplification procedure",
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_SIMPROCS_REF.get(),
        "simprocExtension",
    )
}

/// Simp.Simproc's `builtin_initialize simprocSEvalExtension : SimprocExtension ←
/// registerSimprocAttr `sevalprocAttr "Symbolic evaluator procedure" (some
/// builtinSEvalprocsRef)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.302158981._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simproc_s_eval_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_simproc_attr_with(
        "sevalprocAttr",
        "Symbolic evaluator procedure",
        crate::lean_globals::lean::meta::tactic::simp::simproc::BUILTIN_S_EVALPROCS_REF.get(),
        "simprocSEvalExtension",
    )
}

/// The builtin simproc attributes' `add` (`_lam_1`; the strings `Lean`, `Meta`, `Simp`
/// captured): `addBuiltin declName stx` with `Lean.Meta.Simp.<add>` (`addSimprocBuiltinAttr` or
/// `addSEvalprocBuiltinAttr`).
fn builtin_simproc_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    add: &str,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    crate::simp::simproc::add_builtin(
        c,
        lean_types::init::prelude::Name::from_obj(decl),
        lean_types::init::prelude::Syntax::cast_ref(stx),
        crate::core::rt::names::name(&["Lean", "Meta", "Simp", add]),
    )?;
    Ok(lean_obj::Obj::boxed(0))
}

/// `simprocBuiltinAttr`'s `add` (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._lam_2._@.Lean.Meta.Tactic.Simp.Simproc.1616411946._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn simproc_builtin_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _lean: lean_obj::Obj,
    _meta: lean_obj::Obj,
    _simp: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    _kind: u8,
) -> CoreR<lean_obj::Obj> {
    builtin_simproc_attr_add(c, decl, stx, "addSimprocBuiltinAttr")
}

/// `sevalprocBuiltinAttr`'s `add` (`_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._lam_2._@.Lean.Meta.Tactic.Simp.Simproc.1544969214._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn seval_proc_builtin_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _lean: lean_obj::Obj,
    _meta: lean_obj::Obj,
    _simp: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    _kind: u8,
) -> CoreR<lean_obj::Obj> {
    builtin_simproc_attr_add(c, decl, stx, "addSEvalprocBuiltinAttr")
}

/// `throwError msg` at `CoreM`.
fn throw_core(c: &mut lean_types::monad::CoreM<'_>, msg: &str) -> CoreR<lean_obj::Obj> {
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let r = crate::core::rt::core_m::CoreOps::ref_(c);
    let msg = c.add_message_context(crate::core::rt::message::of_text(msg))?;
    Err(lean_types::lean::exception::Exception::error(r, msg))
}

/// `simprocBuiltinAttr`'s `erase` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._lam_0._@.Lean.Meta.Tactic.Simp.Simproc.1616411946._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn simproc_builtin_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    throw_core(c, "Not implemented yet, [-builtin_simproc]")
}

/// `sevalprocBuiltinAttr`'s `erase` (`_lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._lam_0._@.Lean.Meta.Tactic.Simp.Simproc.1544969214._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn seval_proc_builtin_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    throw_core(c, "Not implemented yet, [-builtin_sevalproc]")
}

/// The `Lean`, `Meta`, `Simp` strings the builtin attributes' `add` closures capture.
fn lean_meta_simp() -> [lean_obj::Obj; 3] {
    ["Lean", "Meta", "Simp"].map(|s| {
        lean_obj::Value::into_obj(lean_obj::Shared::new(lean_obj::LString::new(s)).into_inner())
    })
}

/// Simp.Simproc's `builtin_initialize registerBuiltinAttribute { name := `simprocBuiltinAttr, …
/// }` (after compilation): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1616411946._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simproc_builtin_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Simp", "Simproc"],
        &["Lean", "Meta", "Simp", "initFn"],
        1616411946,
        2,
    );
    let [l, m, s] = lean_meta_simp();
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["simprocBuiltinAttr"]),
        "Builtin simplification procedure",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        simproc_builtin_attr_add_pap(l, m, s),
        simproc_builtin_attr_erase_pap(),
    )
}

/// Simp.Simproc's `builtin_initialize registerBuiltinAttribute { name := `sevalprocBuiltinAttr,
/// … }` (after compilation): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1544969214._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_seval_proc_builtin_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Simp", "Simproc"],
        &["Lean", "Meta", "Simp", "initFn"],
        1544969214,
        2,
    );
    let [l, m, s] = lean_meta_simp();
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["sevalprocBuiltinAttr"]),
        "Builtin symbolic evaluation procedure",
        lean_types::lean::attributes::AttributeApplicationTime::AfterCompilation,
        seval_proc_builtin_attr_add_pap(l, m, s),
        seval_proc_builtin_attr_erase_pap(),
    )
}

lean_obj::import! {
    pap fn simproc_builtin_attr_add_pap(lean: lean_obj::Obj, meta: lean_obj::Obj, simp: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_Simproc_0__Lean_Meta_Simp_initFn___lam__2_00___x40_Lean_Meta_Tactic_Simp_Simproc_1616411946____hygCtx___hyg_2____boxed" / 9;
    pap fn simproc_builtin_attr_erase_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_Simproc_0__Lean_Meta_Simp_initFn___lam__0_00___x40_Lean_Meta_Tactic_Simp_Simproc_1616411946____hygCtx___hyg_2____boxed" / 4;
    pap fn seval_proc_builtin_attr_add_pap(lean: lean_obj::Obj, meta: lean_obj::Obj, simp: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_Simproc_0__Lean_Meta_Simp_initFn___lam__2_00___x40_Lean_Meta_Tactic_Simp_Simproc_1544969214____hygCtx___hyg_2____boxed" / 9;
    pap fn seval_proc_builtin_attr_erase_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Simp_Simproc_0__Lean_Meta_Simp_initFn___lam__0_00___x40_Lean_Meta_Tactic_Simp_Simproc_1544969214____hygCtx___hyg_2____boxed" / 4;
}

/// Lean.Meta.Tactic.Simp.SimpCongrTheorems's attribute `initFn`'s doc string (`@[builtin_doc]`, the `_regBuiltin….docString_1`
/// entry): `addBuiltinDocString` on the `initFn`'s name (spec 002 FR24).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn._regBuiltin._private.Lean.Meta.Tactic.Simp.SimpCongrTheorems.0.Lean.Meta.initFn.docString_1._@.Lean.Meta.Tactic.Simp.SimpCongrTheorems.3428004144._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_congr_attr_doc() -> Result<(), lean_types::init::system::io_error::Error> {
    let n = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Simp", "SimpCongrTheorems"],
        &["Lean", "Meta", "initFn"],
        3428004144,
        2,
    );
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        lean_obj::Shared::new(n).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(DOC_INIT_FN_CONGR_ATTR_DOC)).into_inner(),
    )
    .map(drop)
}

const DOC_INIT_FN_CONGR_ATTR_DOC: &str = "Registers `simp` congruence lemmas.\n\nA `simp` congruence lemma should prove the equality of two applications of the same function from\nthe equality of the individual arguments. They are used by `simp` to visit subexpressions of an\napplication where the default congruence algorithm fails. This is particularly important for\nfunctions where some parameters depend on previous parameters.\n\nCongruence lemmas should have an equality for every parameter, possibly bounded by foralls, with\nthe right hand side being an application of a parameter on the right-hand side. When applying\ncongruence theorems, `simp` will first infer parameters from the right-hand side, then try to\nsimplify each left-hand side of the parameter equalities and finally infer the right-hand side\nparameters from the result.\n\nExample:\n```\ndef Option.pbind (o : Option α) (f : (a : α) → o = some a → Option β) : Option β := ...\n\n@[congr]\ntheorem Option.pbind_congr\n    {o o' : Option α} (ho : o = o') -- equality for first parameter\n    {f : (a : α) → o = some a → Option β} {f' : (a : α) → o' = some a → Option β}\n    (hf : ∀ (a : α) (h : _), f a (ho.trans h) = f' a h) : -- equality for second parameter\n    o.pbind f = o'.pbind f' := -- conclusion: equality of the whole application\n  ...\n```";
