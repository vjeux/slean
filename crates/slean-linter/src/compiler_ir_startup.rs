//! Startup code of linter modules the oracle's all-Rust finish line lists as init steps (spec 002
//! FR24). Ported by compiler-ir (the coordinator's reassignment of runtime's remaining init steps,
//! Dec 11).

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Linter/DocsOnAlt.lean`'s `builtin_initialize addLinter docsOnAlt`: its `initFn`, the
/// linter as its closed term builds it (`run` the pap of the ported `docsOnAlt._lam_3` over the
/// paps of `_lam_2`, `_lam_1` and `_lam_0`; `name` its private declaration name), FR25/FR26.
pub fn init_fn_add_docs_on_alt() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::{Linter, LinterApi as _};
    let run = docs_on_alt_run(
        docs_on_alt_lam_2().into_obj(),
        docs_on_alt_lam_1().into_obj(),
        docs_on_alt_lam_0().into_obj(),
    );
    let linter = Linter::mk(
        lean_obj::Shared::new(run.into_obj()).into_inner(),
        lean_obj::Shared::new(slean_data::data::options::private_name(
            "Lean.Linter.DocsOnAlt",
            "Lean.Linter.DocsOnAlt.docsOnAlt",
        ))
        .into_inner(),
    );
    lean_calls::lean::elab::command::add_linter(lean_obj::Shared::new(linter).into_inner())
        .map(|_| Obj::boxed(0))
}

lean_obj::import! {
    pap fn docs_on_alt_run(a: Obj, b: Obj, c: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__3___boxed" / 7;
    pap fn docs_on_alt_lam_0() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__0___boxed" / 1;
    pap fn docs_on_alt_lam_1() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__1___boxed" / 1;
    pap fn docs_on_alt_lam_2() -> lean_obj::closure::Closure = "l___private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt___lam__2___boxed" / 1;
}

type NameMap =
    lean_types::lean_std::data::tree_map::basic::TreeMap<lean_types::init::prelude::Name, Obj>;

/// `src/Lean/Linter/MissingDocs.lean`'s `builtin_initialize missingDocsExt : PersistentEnvExtension
/// (Name × Name) (Name × Name × Handler) (List (Name × Name) × NameMap Handler) ←
/// registerPersistentEnvExtension { mkInitial, addImportedFn, addEntryFn, exportEntriesFn, statsFn
/// }`: its `initFn`, every callback the pap of an exported lambda the compiled closed terms build
/// (`mkInitial`/`addImportedFn` over `builtinHandlersRef`), FR25/FR26.
pub fn init_fn_missing_docs_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _, PersistentEnvExtensionDescrCore,
        PersistentEnvExtensionDescrCoreApi as _,
    };
    let r = crate::missing_docs::BUILTIN_HANDLERS_REF.get().clone();
    let core = PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        slean_core::rt::names::name(&["Lean", "Linter", "MissingDocs", "missingDocsExt"]),
        md_mk_initial(r.clone()).into_obj(),
        md_add_imported(r).into_obj(),
        md_add_entry().into_obj(),
        md_export_entries_ex().into_obj(),
        md_stats().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr =
        PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, md_export_entries().into_obj());
    // `σ`'s default (the original's `_redArg` drops it): `([], {})`.
    let default =
        lean_types::Prod::<lean_types::List<Obj>, Obj>::new(lean_types::List::nil(), Obj::boxed(1));
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(default.into_obj());
    lean_calls::lean::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// The local entries of `missingDocsExt`'s state `(entries, handlers)`, oldest first.
fn local_entries(s: &Obj) -> lean_obj::LArray<Obj> {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::cast_ref(s);
    let mut v: Vec<Obj> = st.fst().iter().cloned().collect();
    v.reverse();
    lean_obj::LArray::from_vec(v)
}

/// `missingDocsExt`'s `exportEntriesFn := fun s => s.1.reverse.toArray` (`initFn._lam_0`).
pub fn missing_docs_ext_lam_0(s: Obj) -> Obj {
    use lean_obj::Value as _;
    local_entries(&s).into_obj()
}

/// `missingDocsExt`'s `statsFn := fun s => format "number of local entries: " ++ format
/// s.1.length` (`initFn._lam_1`).
pub fn missing_docs_ext_lam_1(s: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::cast_ref(&s);
    let n = st.fst().iter().count();
    Format::append(
        Format::text(lean_obj::LString::new("number of local entries: ")),
        Format::text(lean_obj::LString::new(&n.to_string())),
    )
    .into_obj()
}

/// `missingDocsExt`'s `exportEntriesFnEx`, derived from `exportEntriesFn` (`initFn._lam_2`): the
/// entries at every `.olean` level.
pub fn missing_docs_ext_lam_2(_env: &Obj, s: Obj) -> Obj {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = local_entries(&s).into_obj();
    OLeanEntries::<Obj>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `missingDocsExt`'s `addEntryFn := fun (entries, s) (n, k, h) => ((n, k)::entries, s.insert k
/// h)` (`initFn._lam_3`).
pub fn missing_docs_ext_lam_3(st: Obj, e: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let st = lean_types::Prod::<lean_types::List<Obj>, Obj>::from_obj(st);
    let e = lean_types::Prod::<lean_types::init::prelude::Name, Obj>::from_obj(e);
    let kh = lean_types::Prod::<lean_types::init::prelude::Name, Obj>::cast_ref(e.snd());
    let (k, h) = (kh.fst().clone(), kh.snd().clone());
    let entry =
        lean_types::Prod::<lean_types::init::prelude::Name, lean_types::init::prelude::Name>::new(
            e.fst().clone(),
            k.clone(),
        );
    let entries = lean_types::List::cons(entry.into_obj(), st.fst().clone());
    let s = NameMap::from_obj(st.snd().clone()).insert(lean_containers::name::quick_cmp, k, h);
    lean_types::Prod::<lean_types::List<Obj>, Obj>::new(entries, s.into_obj()).into_obj()
}

/// `missingDocsExt`'s `mkInitial := return ([], ← builtinHandlersRef.get)` (`initFn._lam_4`).
pub fn missing_docs_ext_lam_4(r: &Obj) -> Obj {
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let handlers = lean_obj::monad::LeanRef::<NameMap>::new(r.clone())
        .expect("builtinHandlersRef is an IO.Ref")
        .get();
    lean_obj::closure::est_out(Ok(lean_types::Prod::<lean_types::List<Obj>, Obj>::new(
        lean_types::List::nil(),
        handlers.into_obj(),
    )
    .into_obj()))
}

/// `missingDocsExt`'s `addImportedFn` (`initFn._lam_5`, at `ImportM`): the builtin handlers, then
/// every imported `(declName, key)` inserted with `mkHandler declName`.
pub fn missing_docs_ext_lam_5(r: &Obj, mods: &Obj, ctx: &Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::ProdApi as _;
    use lean_types::containers::ListApi as _;
    let mut s = lean_obj::monad::LeanRef::<NameMap>::new(r.clone())
        .expect("builtinHandlersRef is an IO.Ref")
        .get();
    let ctx = lean_types::lean::environment::Context::cast_ref(ctx);
    for es in lean_obj::LArray::<lean_obj::LArray<Obj>>::cast_ref(mods).iter() {
        for e in es.iter() {
            let nk = lean_types::Prod::<
                lean_types::init::prelude::Name,
                lean_types::init::prelude::Name,
            >::cast_ref(e);
            match crate::missing_docs::mk_handler_unsafe(nk.fst().clone(), ctx) {
                Ok(h) => s = s.insert(lean_containers::name::quick_cmp, nk.snd().clone(), h),
                Err(err) => return lean_obj::closure::est_out(Err(err.into_obj())),
            }
        }
    }
    lean_obj::closure::est_out(Ok(lean_types::Prod::<lean_types::List<Obj>, Obj>::new(
        lean_types::List::nil(),
        s.into_obj(),
    )
    .into_obj()))
}

lean_obj::import! {
    pap fn md_mk_initial(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__4_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 2;
    pap fn md_add_imported(r: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__5_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 4;
    pap fn md_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__3_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 2;
    pap fn md_export_entries_ex() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__2_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2____boxed" / 2;
    pap fn md_stats() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__1_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 1;
    pap fn md_export_entries() -> lean_obj::closure::Closure = "l___private_Lean_Linter_MissingDocs_0__Lean_Linter_MissingDocs_initFn___lam__0_00___x40_Lean_Linter_MissingDocs_103323494____hygCtx___hyg_2_" / 1;
}
