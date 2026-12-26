//! Startup code of `Lean.Parser.Term.Doc` (`src/Lean/Parser/Term/Doc.lean`): the
//! `recommendedSpellingExt` and `recommendedSpellingByNameExt` persistent extensions, the
//! `initFn`s and their exported lambdas (spec 002 FR24/FR26). Ported by compiler-ir (runtime's
//! finish-line init steps).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;

/// `registerPersistentEnvExtension descr` with the given callbacks (`asyncMode := .mainOnly`, no
/// `replay?`), the state's default `default`.
#[allow(clippy::too_many_arguments)]
fn register(
    name: &[&str],
    mk_initial: Closure,
    add_imported: Closure,
    add_entry: Closure,
    export_entries_ex: Closure,
    stats: Closure,
    export_entries: Closure,
    default: Obj,
) -> Result<Obj, IoError> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        crate::core::rt::names::name(name),
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_entries_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries.into_obj());
    let inhabited = lean_types::init::prelude::Inhabited::<Obj>::from_obj(default);
    crate::env::environment::register_persistent_env_extension_unsafe(
        &inhabited,
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `mkInitial := pure {}` (`initFn._lam_3`/`_lam_4`, over the hoisted `{}`).
fn pure_initial(v: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(v))
}

/// `statsFn`, the default (`initFn._lam_2`): `Format.nil`.
fn stats_nil() -> Obj {
    Obj::boxed(0)
}

/// `builtin_initialize recommendedSpellingExt : PersistentEnvExtension RecommendedSpelling
/// RecommendedSpelling (Array RecommendedSpelling) ← registerPersistentEnvExtension { mkInitial :=
/// pure {}, addImportedFn := fun _ => pure {}, addEntryFn := Array.push, exportEntriesFn := id }`
/// (Doc.lean:45): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_recommended_spelling_ext() -> Result<Obj, IoError> {
    let empty = || lean_obj::LArray::<Obj>::new().into_obj();
    // `addEntryFn := Array.push`.
    let push = Closure::from_fn(2, |a| {
        let mut a = a.into_iter();
        let (xs, x) = (a.next().unwrap(), a.next().unwrap());
        lean_obj::LArray::<Obj>::from_obj(xs).push(x).into_obj()
    });
    register(
        &["Lean", "Parser", "Term", "Doc", "recommendedSpellingExt"],
        rs_mk_initial(empty()),
        rs_add_imported(empty()),
        push,
        rs_export_entries_ex(),
        rs_stats(),
        rs_export_entries(),
        empty(),
    )
}

/// `recommendedSpellingExt`'s `exportEntriesFn := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_0._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    boxed
)]
pub fn rs_lam_0(s: &Obj) -> Obj {
    s.clone()
}

/// `recommendedSpellingExt`'s `exportEntriesFnEx` (`initFn._lam_1`): `exportEntriesFn s` at every
/// level.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_1._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    boxed
)]
pub fn rs_lam_1(_env: &Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    OLeanEntries::<Obj>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `recommendedSpellingExt`'s `statsFn` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_2._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    boxed
)]
pub fn rs_lam_2(_s: &Obj) -> Obj {
    stats_nil()
}

/// `recommendedSpellingExt`'s `mkInitial` (`initFn._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_3._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rs_lam_3(v: Obj) -> Obj {
    pure_initial(v)
}

/// `recommendedSpellingExt`'s `addImportedFn` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_4._@.Lean.Parser.Term.Doc.205972326._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rs_lam_4(v: Obj, _imported: &Obj, _ctx: &Obj) -> Obj {
    pure_initial(v)
}

type ByName = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::LArray<Obj>>;

fn name_cmp(a: &Name, b: &Name) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

/// `recommendedSpellingByNameExt`'s exported entries: `es.foldl (fun a src tgt => a.push (src,
/// tgt)) #[] |>.qsort (Name.quickLt ·.1 ·.1)`.
fn by_name_entries(es: &Obj) -> lean_obj::LArray<Obj> {
    use lean_types::{Prod, ProdApi as _};
    let mut v: Vec<(Name, Obj)> =
        slean_rt::containers::tree_map::raw::foldl(es, Vec::new(), |mut acc, k, t| {
            acc.push((Name::cast_ref(k).clone(), t.clone()));
            acc
        });
    slean_base::sort::qsort(&mut v, |a, b| name_cmp(&a.0, &b.0).is_lt());
    lean_obj::LArray::from_iter(
        v.into_iter()
            .map(|(n, t)| Prod::<Name, Obj>::new(n, t).into_obj()),
    )
}

/// `builtin_initialize recommendedSpellingByNameExt : PersistentEnvExtension (Name × Array
/// RecommendedSpelling) (RecommendedSpelling × Array Name) (NameMap (Array RecommendedSpelling))`
/// (Doc.lean:32): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_recommended_spelling_by_name_ext() -> Result<Obj, IoError> {
    register(
        &[
            "Lean",
            "Parser",
            "Term",
            "Doc",
            "recommendedSpellingByNameExt",
        ],
        rsn_mk_initial(Obj::boxed(1)),
        rsn_add_imported(Obj::boxed(1)),
        rsn_add_entry(),
        rsn_export_entries_ex(),
        rsn_stats(),
        rsn_export_entries(),
        Obj::boxed(1),
    )
}

/// `recommendedSpellingByNameExt`'s `addEntryFn := fun es (rec, xs) => xs.foldl (init := es) fun
/// es x => es.insert x (es.getD x #[] |>.push rec)` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_0._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2"
)]
pub fn rsn_lam_0(es: Obj, e: Obj) -> Obj {
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::TreeMapExt as _;
    let e = Prod::<Obj, lean_obj::LArray<Name>>::from_obj(e);
    let rec = e.fst().clone();
    let mut es = ByName::from_obj(es);
    for x in e.snd().iter() {
        let old = es
            .get(name_cmp, x)
            .cloned()
            .unwrap_or_else(lean_obj::LArray::new);
        es = es.insert(name_cmp, x.clone(), old.push(rec.clone()));
    }
    es.into_obj()
}

/// `recommendedSpellingByNameExt`'s `exportEntriesFnEx` (`initFn._lam_1`): the sorted entries at
/// every level.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_1._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    boxed
)]
pub fn rsn_lam_1(_env: &Obj, es: &Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = by_name_entries(es);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `recommendedSpellingByNameExt`'s `statsFn` (`initFn._lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_2._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    boxed
)]
pub fn rsn_lam_2(_s: &Obj) -> Obj {
    stats_nil()
}

/// `recommendedSpellingByNameExt`'s `exportEntriesFn` (`initFn._lam_3`): the sorted entries.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_3._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    boxed
)]
pub fn rsn_lam_3(es: &Obj) -> Obj {
    by_name_entries(es).into_obj()
}

/// `recommendedSpellingByNameExt`'s `mkInitial` (`initFn._lam_4`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_4._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rsn_lam_4(v: Obj) -> Obj {
    pure_initial(v)
}

/// `recommendedSpellingByNameExt`'s `addImportedFn` (`initFn._lam_5`).
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Doc.0.Lean.Parser.Term.Doc.initFn._lam_5._@.Lean.Parser.Term.Doc.383197578._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rsn_lam_5(v: Obj, _imported: &Obj, _ctx: &Obj) -> Obj {
    pure_initial(v)
}

lean_obj::import! {
    pap fn rs_export_entries() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__0_00___x40_Lean_Parser_Term_Doc_205972326____hygCtx___hyg_2____boxed" / 1;
    pap fn rs_export_entries_ex() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__1_00___x40_Lean_Parser_Term_Doc_205972326____hygCtx___hyg_2____boxed" / 2;
    pap fn rs_stats() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__2_00___x40_Lean_Parser_Term_Doc_205972326____hygCtx___hyg_2____boxed" / 1;
    pap fn rs_mk_initial(v: Obj) -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__3_00___x40_Lean_Parser_Term_Doc_205972326____hygCtx___hyg_2____boxed" / 2;
    pap fn rs_add_imported(v: Obj) -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__4_00___x40_Lean_Parser_Term_Doc_205972326____hygCtx___hyg_2____boxed" / 4;
    pap fn rsn_add_entry() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__0_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2_" / 2;
    pap fn rsn_export_entries_ex() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__1_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2____boxed" / 2;
    pap fn rsn_stats() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__2_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2____boxed" / 1;
    pap fn rsn_export_entries() -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__3_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2____boxed" / 1;
    pap fn rsn_mk_initial(v: Obj) -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__4_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2____boxed" / 2;
    pap fn rsn_add_imported(v: Obj) -> Closure = "l___private_Lean_Parser_Term_Doc_0__Lean_Parser_Term_Doc_initFn___lam__5_00___x40_Lean_Parser_Term_Doc_383197578____hygCtx___hyg_2____boxed" / 4;
}
