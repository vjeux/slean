//! `Lean.IdentifierSuggestion` (`src/Lean/IdentifierSuggestion.lean`): the `suggest_for`
//! attribute's two persistent extensions (`mkExistingToIncorrect`, `mkIncorrectToExisting`, their
//! descriptors' lambdas exported entries, spec 002 FR26), the `builtin_initialize
//! identifierSuggestionsImpl` registering them and the attribute (FR24), and the lookups
//! `getSuggestions`/`getStoredSuggestions`. Ported by kernel perf for olean/db (the all-Rust
//! finish line's unported modules).

use crate::core::rt::core_m::CoreOps as _;
use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::prelude::{Inhabited, Name, NameApi as _, Syntax, SyntaxView};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    AsyncMode, AsyncModeApi as _, EnvExtensionApi as _, LeanEnvironment, OLeanEntries,
    OLeanEntriesApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    PersistentEnvExtensionStateApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::{ListApi as _, OptionApi as _, Prod, ProdApi as _};
use slean_rt::containers::tree_map::TreeMapExt as _;
use slean_rt::containers::tree_set::TreeSetExt as _;
use std::cmp::Ordering;

type IoError = lean_types::init::system::io_error::Error;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
/// `NameMap NameSet`, an extension's state.
type Table = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, NameSet>;
/// `Name × Array Name`, an extension's entry.
type Entry = Prod<Name, LArray<Name>>;
type Ext = PersistentEnvExtension<Entry, Entry, Obj>;

fn cmp(a: &Name, b: &Name) -> Ordering {
    slean_rt::containers::name::quick_cmp(a, b)
}

lean_obj::import! {
    /// `mkExistingToIncorrect`'s `addEntryFn` (`_lam_0`).
    pap fn existing_to_incorrect_add_entry_pap() -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__0" / 2;
    /// `mkIncorrectToExisting`'s `addEntryFn` (`_lam_0`).
    pap fn incorrect_to_existing_add_entry_pap() -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkIncorrectToExisting___lam__0" / 2;
    /// The extensions' `exportEntriesFnEx` (`mkExistingToIncorrect._lam_1`, shared).
    pap fn export_entries_ex_pap() -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__1___boxed" / 2;
    /// The extensions' `statsFn` (`_lam_2`, shared).
    pap fn stats_pap() -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__2___boxed" / 1;
    /// The extensions' `exportEntriesFn` (`_lam_3`, shared).
    pap fn export_entries_pap() -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__3___boxed" / 1;
    /// The extensions' `mkInitial`, `pure {}` (`_lam_4`, over `{}`).
    pap fn mk_initial_pap(empty: Obj) -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__4___boxed" / 2;
    /// The extensions' `addImportedFn`, `fun _ => pure {}` (`_lam_5`, over `{}`).
    pap fn add_imported_pap(empty: Obj) -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_mkExistingToIncorrect___lam__5___boxed" / 4;
    /// The attribute's default `erase` (`initFn._lam_1`, over the attribute's name).
    pap fn erase_pap(attr: Obj) -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_initFn___lam__1_00___x40_Lean_IdentifierSuggestion_3030853032____hygCtx___hyg_2____boxed" / 5;
    /// The attribute's `add` (`initFn._lam_2`, over both extensions and its constants).
    pap fn add_pap(i2e: Obj, anon: Obj, e2i: Obj, zero: Obj, lean: Obj, sf: Obj, attr: Obj) -> Closure = "l___private_Lean_IdentifierSuggestion_0__Lean_initFn___lam__2_00___x40_Lean_IdentifierSuggestion_3030853032____hygCtx___hyg_2____boxed" / 13;
}

// ----- the two extensions -----

/// `mkExistingToIncorrect`'s `addEntryFn` (`_lam_0`): `table.alter trueName fun old =>
/// altNames.foldl (init := old.getD {}) fun accum altName => accum.insert altName`.
#[lean_obj::lean_export("_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_0")]
pub fn existing_to_incorrect_add_entry(table: Obj, entry: Obj) -> Obj {
    let table = Table::from_obj(table);
    let entry = Entry::from_obj(entry);
    let true_name = entry.fst().clone();
    let init = table
        .get(cmp, &true_name)
        .cloned()
        .unwrap_or_else(NameSet::empty);
    let set = entry
        .snd()
        .iter()
        .fold(init, |acc, alt| acc.insert(cmp, alt.clone()));
    table.insert(cmp, true_name, set).into_obj()
}

/// `mkIncorrectToExisting`'s `addEntryFn` (`_lam_0`): `altNames.foldl (init := table) fun accum
/// altName => accum.alter altName fun old => old.getD {} |>.insert trueName`.
#[lean_obj::lean_export("_private.Lean.IdentifierSuggestion.0.Lean.mkIncorrectToExisting._lam_0")]
pub fn incorrect_to_existing_add_entry(table: Obj, entry: Obj) -> Obj {
    let entry = Entry::from_obj(entry);
    let true_name = entry.fst();
    entry
        .snd()
        .iter()
        .fold(Table::from_obj(table), |acc, alt| {
            let set = acc
                .get(cmp, alt)
                .cloned()
                .unwrap_or_else(NameSet::empty)
                .insert(cmp, true_name.clone());
            acc.insert(cmp, alt.clone(), set)
        })
        .into_obj()
}

/// `exportEntriesFn table` (both extensions): `table.toArray.map (fun (k, s) => (k, s.toArray))
/// |>.qsort (lt := fun a b => Name.quickLt a.1 b.1)` (the table's order is already `quickCmp`'s;
/// its keys are distinct, so the sort keeps it).
fn sorted_entries(table: &Obj) -> LArray<Entry> {
    let mut es: Vec<Entry> = Table::cast_ref(table).foldl(Vec::new(), |mut acc, k, s| {
        let names: Vec<Name> = s.foldl(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
        acc.push(Entry::new(k.clone(), LArray::from_vec(names)));
        acc
    });
    es.sort_by(|a, b| cmp(a.fst(), b.fst()));
    LArray::from_vec(es)
}

/// The extensions' `exportEntriesFn` (`mkExistingToIncorrect._lam_3`).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_3",
    boxed
)]
pub fn export_entries(table: &Obj) -> Obj {
    sorted_entries(table).into_obj()
}

/// The extensions' `exportEntriesFnEx`, the default over `exportEntriesFn`: every level the same
/// entries (`mkExistingToIncorrect._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_1",
    boxed
)]
pub fn export_entries_ex(_env: &Obj, table: &Obj) -> Obj {
    let es = sorted_entries(table).into_obj();
    OLeanEntries::<Obj>::mk(es.clone(), es.clone(), es).into_obj()
}

/// The extensions' `statsFn`, the default `fun _ => Format.nil` (`_lam_2`).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_2",
    boxed
)]
pub fn stats(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// The extensions' `mkInitial := pure {}` (`_lam_4`, over `{}`).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_4",
    world,
    boxed
)]
pub fn mk_initial(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// The extensions' `addImportedFn := fun _ => pure {}` (`_lam_5`, over `{}`).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect._lam_5",
    world,
    boxed
)]
pub fn add_imported(empty: Obj, _arrays: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerPersistentEnvExtension { name, mkInitial := pure {}, addImportedFn := fun _ => pure
/// {}, addEntryFn, exportEntriesFn }`, the other fields their defaults.
fn register(ext_name: Name, add_entry: Closure) -> Result<Ext, IoError> {
    // `{}`: an empty tree map, a leaf.
    let empty = Table::empty().into_obj();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        ext_name,
        mk_initial_pap(empty.clone()).into_obj(),
        add_imported_pap(empty).into_obj(),
        add_entry.into_obj(),
        export_entries_ex_pap().into_obj(),
        stats_pap().into_obj(),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
        false,
    );
    let d = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_entries_pap().into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::<Obj>::from_obj(Obj::boxed(0)),
        Shared::new(d).into_inner(),
    )
    .map(|e| Ext::from_obj(e.into_obj()))
    .map_err(|e| IoError::from_obj(e.into_obj()))
}

/// `mkExistingToIncorrect`: the extension from existing identifiers to the incorrect alternatives
/// suggested for them.
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkExistingToIncorrect",
    io,
    boxed
)]
pub fn mk_existing_to_incorrect() -> Result<Ext, IoError> {
    register(
        name(&["Lean", "identifierSuggestForAttr", "existingToIncorrect"]),
        existing_to_incorrect_add_entry_pap(),
    )
}

/// `mkIncorrectToExisting`: the extension from incorrect identifiers to the existing ones to
/// suggest.
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.mkIncorrectToExisting",
    io,
    boxed
)]
pub fn mk_incorrect_to_existing() -> Result<Ext, IoError> {
    register(
        name(&["Lean", "identifierSuggestForAttr", "incorrectToExisting"]),
        incorrect_to_existing_add_entry_pap(),
    )
}

// ----- the attribute and `identifierSuggestionsImpl` -----

/// `_private.Lean.IdentifierSuggestion.0.Lean.identifierSuggestionsImpl`: the attribute's `ref`.
fn impl_decl_name() -> Name {
    let n = Name::num(
        name(&["_private", "Lean", "IdentifierSuggestion"]),
        lean_obj::Nat::from_u64(0),
    );
    Name::str(
        Name::str(n, LString::new("Lean")),
        LString::new("identifierSuggestionsImpl"),
    )
}

/// `builtin_initialize identifierSuggestionsImpl ← do let existingToIncorrect ←
/// mkExistingToIncorrect; let incorrectToExisting ← mkIncorrectToExisting;
/// registerBuiltinAttribute { name := `suggest_for, … }; return (existingToIncorrect,
/// incorrectToExisting)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.initFn._@.Lean.IdentifierSuggestion.3030853032._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<Prod<Ext, Ext>, IoError> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let e2i = mk_existing_to_incorrect()?.into_obj();
    let i2e = mk_incorrect_to_existing()?.into_obj();
    let attr = name(&["suggest_for"]);
    let core = AttributeImplCore::mk(
        impl_decl_name(),
        attr.clone(),
        LString::new(
            "suggest other (incorrect, not-existing) identifiers that someone might use when they actually want this definition",
        ),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let add = add_pap(
        i2e.clone(),
        Name::anonymous().into_obj(),
        e2i.clone(),
        Obj::boxed(0),
        LString::new("Lean").into_obj(),
        LString::new("suggest_for").into_obj(),
        attr.clone().into_obj(),
    );
    let r#impl = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase_pap(attr.into_obj()).into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(r#impl)?;
    Ok(Prod::<Ext, Ext>::new(
        Ext::from_obj(e2i),
        Ext::from_obj(i2e),
    ))
}

/// The attribute's default `erase`: ``throwError m!"Attribute `[{name}]` cannot be erased"``
/// (`initFn._lam_1`, over the attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.initFn._lam_1._@.Lean.IdentifierSuggestion.3030853032._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> Result<Obj, Exception> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let msg = MessageData::compose(
        MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Attribute `[",
            )),
            crate::data::vocab::message::message_of_name(Name::from_obj(attr)),
        ),
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "]` cannot be erased",
        )),
    );
    crate::core::rt::monad_env::throw_error(m, msg)
}

/// Whether `n` is the name `` `{a}.{b} `` (`` `a.b ``, two string components).
fn is_name2(n: &Name, a: &str, b: &str) -> bool {
    lean_types::externs::init::prelude::name_beq(n, &name(&[a, b]))
}

/// The ids of a `suggest_for` attribute's syntax: `@[suggest_for a b …]` (`` `Lean.suggest_for ``,
/// parsed after the notation exists) or `@[suggest_for a]` (`Parser.Attr.simple`, parsed before).
fn suggest_for_ids(stx: &Syntax) -> Option<LArray<Syntax>> {
    let null = name(&["null"]);
    let is_null_node = |s: &Syntax| match s.view() {
        SyntaxView::Node { kind, args, .. }
            if lean_types::externs::init::prelude::name_beq(kind, &null) =>
        {
            Some(args.clone())
        }
        _ => None,
    };
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        return None;
    };
    if is_name2(kind, "Lean", "suggest_for") && args.len() == 2 {
        let a0 = args.get(0).expect("in bounds");
        let is_kw =
            matches!(a0.view(), SyntaxView::Atom { val, .. } if val.as_str() == "suggest_for");
        if is_kw && let Some(ids) = is_null_node(args.get(1).expect("in bounds")) {
            return Some(ids);
        }
    }
    let simple = name(&["Lean", "Parser", "Attr", "simple"]);
    if lean_types::externs::init::prelude::name_beq(kind, &simple) && args.len() == 2 {
        let a0 = args.get(0).expect("in bounds");
        let is_kw = matches!(a0.view(), SyntaxView::Ident { val, preresolved, .. }
            if lean_types::externs::init::prelude::name_beq(val, &name(&["suggest_for"])) && preresolved.is_nil());
        if is_kw
            && let Some(ids) = is_null_node(args.get(1).expect("in bounds"))
            && ids.len() == 1
        {
            return Some(ids);
        }
    }
    None
}

/// The attribute's `add decl stx kind` (`initFn._lam_2`, over the two extensions and its
/// constants): the alternatives recorded in both extensions.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.IdentifierSuggestion.0.Lean.initFn._lam_2._@.Lean.IdentifierSuggestion.3030853032._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn add(
    m: &mut CoreM<'_>,
    i2e: Obj,
    _anon: Obj,
    e2i: Obj,
    _zero: &Obj,
    _lean: &Obj,
    _suggest_for: &Obj,
    attr: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Result<Obj, Exception> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    // `AttributeKind.global`
    if kind != 0 {
        return crate::env::attributes::throw_attr_must_be_global(m, &Name::from_obj(attr), kind);
    }
    let Some(ids) = suggest_for_ids(&stx) else {
        let repr = slean_init::core_data::init::meta::defs::derived::lean_syntax_inst_repr_repr(
            stx.clone(),
            &lean_obj::Nat::from_u64(0),
        );
        let msg = MessageData::compose(
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Invalid `[suggest_for]` attribute syntax ",
            )),
            crate::data::vocab::message::message_of_format(repr),
        );
        return crate::core::rt::monad_env::throw_error(m, msg);
    };
    if crate::core::private_name::is_private_name(&decl) {
        return crate::core::rt::monad_env::throw_error(
            m,
            crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                "Cannot make suggestions for private names",
            )),
        );
    }
    let alt_ids: Vec<Name> = ids
        .iter()
        .map(|s| slean_init::core_data::init::prelude::syntax_get_id(s))
        .collect();
    let entry = Entry::new(decl, LArray::from_vec(alt_ids));
    for ext in [e2i, i2e] {
        let ext = Ext::from_obj(ext);
        let mode = ext.to_env_extension().async_mode().clone();
        let entry = entry.clone();
        m.modify_env(|env| {
            crate::env::typed::persistent_ext_add_entry(
                ext.clone(),
                env,
                entry,
                &mode,
                Name::anonymous(),
                lean_types::lean::environment::WriteLog::missing(),
            )
        });
    }
    Ok(Obj::boxed(0))
}

// ----- the lookups -----

/// The names an extension's state and imported entries record for `key`: `state.find? key |>.getD
/// {}` and each imported module's binary-searched entry, accumulated.
fn lookup(env: &LeanEnvironment, ext: &Obj, key: &Name) -> NameSet {
    let ext = PersistentEnvExtension::<Entry, Entry, Table>::cast_ref(ext);
    let mode = ext.to_env_extension().async_mode().clone();
    let inst: Inhabited<lean_types::lean::environment::PersistentEnvExtensionState<Entry, Table>> =
        lean_obj::retype(
            crate::env::environment::inst_inhabited_persistent_env_extension_state(
                lean_obj::retype(Inhabited::<Table>::from_obj(Table::empty().into_obj())),
            ),
        );
    let st = crate::env::typed::env_ext_get_state_unsafe(
        &inst,
        ext.to_env_extension(),
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    );
    let local: NameSet = st
        .state()
        .get(cmp, key)
        .cloned()
        .unwrap_or_else(NameSet::empty);
    st.imported_entries()
        .iter()
        .fold(local, |results, entries| {
            let entries = LArray::<Entry>::cast_ref(entries.as_obj());
            // `moduleEntry.binSearch (key, default) (fun a b => Name.quickLt a.1 b.1)`
            let (mut lo, mut hi) = (0usize, entries.len());
            while lo < hi {
                let mid = (lo + hi) / 2;
                let e = entries.get(mid).expect("in bounds");
                match cmp(e.fst(), key) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid,
                    Ordering::Equal => {
                        return e
                            .snd()
                            .iter()
                            .fold(results, |acc, n| acc.insert(cmp, n.clone()));
                    }
                }
            }
            results
        })
}

lean_obj::global! {
    /// `identifierSuggestionsImpl`: the two extensions, existing-to-incorrect and
    /// incorrect-to-existing (this module's init step sets it).
    pub static IDENTIFIER_SUGGESTIONS_IMPL: Obj = "l___private_Lean_IdentifierSuggestion_0__Lean_identifierSuggestionsImpl";
}

fn impl_pair() -> Prod<Obj, Obj> {
    Prod::<Obj, Obj>::from_obj(IDENTIFIER_SUGGESTIONS_IMPL.get().clone())
}

/// `getSuggestions incorrectName`: the existing identifiers whose `suggest_for` names
/// `incorrectName`.
pub fn get_suggestions(env: &LeanEnvironment, incorrect: &Name) -> NameSet {
    lookup(env, impl_pair().snd(), incorrect)
}

/// `getStoredSuggestions trueName`: the `suggest_for` names given for `trueName`.
pub fn get_stored_suggestions(env: &LeanEnvironment, true_name: &Name) -> NameSet {
    lookup(env, impl_pair().fst(), true_name)
}

// ----- the `TermElabM` functions -----

lean_obj::import! {
    /// A `suggest_for` suggestion's code-action title, `(s!"Change to {·}")` (the suggestion
    /// map's `_lam_0`).
    pap fn change_to_pap() -> Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_throwUnknownNameWithSuggestions_spec__2___lam__0___boxed" / 1;
}

/// `s!"Change to {·}"`: a suggestion's code-action title (the suggestion map's `_lam_0`).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.throwUnknownNameWithSuggestions.spec_2._lam_0",
    boxed
)]
pub fn change_to(s: &Obj) -> Obj {
    let s = LString::cast_ref(s);
    LString::new(&format!("Change to {}", s.as_str())).into_obj()
}

fn md(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn compose(
    a: lean_types::lean::message::MessageData,
    b: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    MessageData::compose(a, b)
}

/// `` m!"`{.ofConstName n}`" ``.
fn ticked_const(n: Name) -> lean_types::lean::message::MessageData {
    compose(
        compose(
            md("`"),
            crate::data::vocab::message_format::of_const_name_port(n, false),
        ),
        md("`"),
    )
}

/// `throwUnknownNameWithSuggestions constName idOrConst declHint ref? extraMsg`: the unknown
/// identifier error, with a hint suggesting the identifiers whose `suggest_for` names `constName`
/// (each given the path structure of the written identifier when that resolves unambiguously).
#[allow(clippy::too_many_arguments)]
pub fn throw_unknown_name_with_suggestions_typed(
    m: &mut lean_types::monad::TermM<'_>,
    const_name: Name,
    id_or_const: LString,
    decl_hint: Name,
    ref_q: lean_types::Option<Syntax>,
    extra_msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    use lean_types::lean::meta::hint::{
        DiffGranularity, Suggestion as HintSuggestion, SuggestionApi as _,
    };
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    let env = m.inner().inner().with_state(|s| s.env().clone());
    let suggestions: Vec<Name> =
        get_suggestions(&env, &const_name).foldl(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
    let r#ref = match ref_q.get() {
        Some(r) => r.clone(),
        None => m.inner().inner().ctx().r#ref().clone(),
    };
    let hint = if suggestions.is_empty() {
        crate::lean_globals::lean::message::NIL.get().clone()
    } else {
        let raw_id = slean_init::core_data::init::prelude::syntax_get_id(&r#ref);
        let env = m.inner().inner().with_state(|s| s.env().clone());
        let ns = m.inner().inner().ctx().to_cold().curr_namespace().clone();
        let open_decls = m.inner().inner().ctx().to_cold().open_decls().clone();
        let prefix = slean_init::core_data::init::meta::defs::name_erase_suffix_q(
            const_name.clone(),
            &raw_id,
        );
        let alternative = if suggestions.len() == 1 {
            ticked_const(suggestions[0].clone())
        } else {
            md("one of these")
        };
        let in_place_of_this = if matches!(
            raw_id.view(),
            lean_types::init::prelude::NameView::Anonymous
        ) {
            crate::lean_globals::lean::message::NIL.get().clone()
        } else {
            compose(
                compose(
                    md(" in place of `"),
                    crate::data::vocab::message::message_of_name(raw_id.clone()),
                ),
                md("`"),
            )
        };
        let hint_msg = compose(
            compose(
                compose(md("Perhaps you meant "), alternative),
                in_place_of_this,
            ),
            md(":"),
        );
        let opts = crate::data::data::options::consts::options_empty();
        let suggs: Vec<HintSuggestion> = suggestions
            .iter()
            .map(|s| {
                let modified = match prefix.get() {
                    None => s.clone(),
                    Some(p) => {
                        let candidate =
                            slean_init::core_data::init::meta::defs::name_replace_prefix(
                                s.clone(),
                                p,
                                &Name::anonymous(),
                            );
                        let resolved = crate::env::resolve_name::resolve_global_name(
                            env.clone(),
                            &opts,
                            ns.clone(),
                            open_decls.clone(),
                            candidate.clone(),
                        );
                        if resolved.iter().count() != 1 {
                            s.clone()
                        } else {
                            candidate
                        }
                    }
                };
                let text = SuggestionText::string(
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        modified, true,
                    ),
                );
                let t = Suggestion::mk(
                    text,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::some(ticked_const(s.clone())),
                    lean_types::Option::some(change_to_pap().into_obj()),
                );
                HintSuggestion::mk(
                    t,
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    DiffGranularity::Auto,
                )
            })
            .collect();
        crate::meta::hint::message_data_hint(
            m.inner_mut().inner_mut(),
            hint_msg,
            &LArray::from_vec(suggs),
            Some(r#ref.clone()),
            lean_types::Option::none(),
            false,
        )?
    };
    let msg = compose(
        compose(
            compose(
                compose(
                    compose(compose(md("Unknown "), md_owned(id_or_const)), md(" `")),
                    crate::data::vocab::message_format::of_const_name_port(const_name, false),
                ),
                md("`"),
            ),
            extra_msg,
        ),
        hint,
    );
    crate::elab::term::term_elab_m::throw_unknown_identifier_at(m, &r#ref, msg, &decl_hint)
}

fn md_owned(s: LString) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(s)
}

/// `Elab.Term.hintAutoImplicitFailure exp expected`: when `exp` is an auto-bound implicit, the
/// hint that its unknown identifier was taken as one (with the identifiers suggested for it), else
/// `.nil`.
#[lean_obj::lean_export("Lean.Elab.Term.hintAutoImplicitFailure", boxed, red_arg(x0 borrowed, x1, x2 borrowed, x4 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn hint_auto_implicit_failure(
    m: &mut lean_types::monad::TermM<'_>,
    exp: &lean_types::lean::expr::Expr,
    expected: LString,
) -> Result<lean_types::lean::message::MessageData, Exception> {
    use lean_types::lean::elab::auto_bound::AutoBoundImplicitContextApi as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let nil = crate::lean_globals::lean::message::NIL.get().clone();
    let auto_bound = m.ctx().auto_bound_implicit_context().clone();
    let Some(ab) = auto_bound.get() else {
        return Ok(nil);
    };
    let ExprView::Fvar { fvar_id } = exp.view() else {
        return Ok(nil);
    };
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(ab.bound_variables());
    if !(0..vars.size())
        .any(|i| slean_leanobj::expr_eq::expr_eqv(vars.get(i).expect("in bounds"), exp))
    {
        return Ok(nil);
    }
    let name =
        crate::meta::meta_basic::exports::fvar_id_get_user_name(m.inner_mut(), fvar_id.clone())?;
    let of_name = crate::data::vocab::message::message_of_name(name.clone());
    let expected_md = md_owned(expected);
    let base = compose(
        compose(
            compose(
                compose(
                    compose(
                        compose(md("The identifier `"), of_name.clone()),
                        md(
                            "` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be ",
                        ),
                    ),
                    expected_md.clone(),
                ),
                md(", and "),
            ),
            expected_md,
        ),
        md(
            " is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.",
        ),
    );
    let env = m.inner().inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    let opts: Vec<Name> = get_suggestions(&env, &name).foldl(Vec::new(), |mut v, n| {
        v.push(n.clone());
        v
    });
    let line2 = || {
        let line = crate::data::vocab::message::message_of_format(
            <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::line(),
        );
        compose(line.clone(), line)
    };
    let extra = match opts.as_slice() {
        [] => nil,
        [opt] => compose(
            line2(),
            compose(
                compose(
                    compose(
                        compose(
                            md("Perhaps you meant `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                opt.clone(),
                                false,
                            ),
                        ),
                        md("` in place of `"),
                    ),
                    of_name,
                ),
                md("`?"),
            ),
        ),
        _ => {
            let head = compose(
                line2(),
                compose(
                    compose(md("Perhaps you meant one of these in place of `"), of_name),
                    md("`:"),
                ),
            );
            let items: Vec<lean_types::lean::message::MessageData> = opts
                .iter()
                .map(|o| {
                    crate::data::vocab::message::indent_d(compose(
                        compose(
                            md("• `"),
                            crate::data::vocab::message_format::of_const_name_port(
                                o.clone(),
                                false,
                            ),
                        ),
                        md("`"),
                    ))
                })
                .collect();
            compose(
                head,
                crate::data::vocab::message::message_join_sep(
                    lean_types::List::from_vec(items),
                    nil.clone(),
                ),
            )
        }
    };
    Ok(crate::data::vocab::message::message_hint_prime(compose(
        base, extra,
    )))
}

/// `throwUnknownNameWithSuggestions` (the declaration itself; its `_redArg` is
/// [`throw_unknown_name_with_suggestions`]).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.throwUnknownNameWithSuggestions", erased = [0], boxed)]
pub fn throw_unknown_name_with_suggestions_entry(
    m: &mut lean_types::monad::TermM<'_>,
    const_name: Name,
    id_or_const: LString,
    decl_hint: Name,
    ref_q: lean_types::Option<Syntax>,
    extra_msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    throw_unknown_name_with_suggestions_typed(
        m,
        const_name,
        id_or_const,
        decl_hint,
        ref_q,
        extra_msg,
    )
}

/// `throwUnknownNameWithSuggestions._redArg` (its arguments raw): [`throw_unknown_name_with_suggestions_typed`].
#[lean_obj::lean_export(
    "Lean.throwUnknownNameWithSuggestions._redArg",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn throw_unknown_name_with_suggestions(
    m: &mut lean_types::monad::TermM<'_>,
    const_name: Obj,
    id_or_const: Obj,
    decl_hint: Obj,
    ref_q: Obj,
    extra_msg: Obj,
) -> Result<Obj, Exception> {
    throw_unknown_name_with_suggestions_typed(
        m,
        Name::from_obj(const_name),
        LString::from_obj(id_or_const),
        Name::from_obj(decl_hint),
        lean_types::Option::from_obj(ref_q),
        lean_types::lean::message::MessageData::from_obj(extra_msg),
    )
}

/// `getSuggestions`/`getStoredSuggestions` over the caller's `Monad` and `MonadEnv`: `return
/// lookup (← getEnv) n`.
fn lookup_m(monad: Obj, menv: Obj, n: Obj, stored: bool) -> Obj {
    use crate::data::monad::Dict;
    use lean_types::init::prelude::Monad;
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    let d = Dict::new(&Monad::<Obj>::from_obj(monad.clone()));
    let get_env = MonadEnv::<Obj>::cast_ref(&menv).get_env().clone();
    d.bind_with(
        get_env,
        vec![monad, n, Obj::boxed(usize::from(stored))],
        |c, env| {
            let env = LeanEnvironment::cast_ref(&env);
            let n = Name::cast_ref(&c[1]);
            let set = if c[2].unbox() == Some(1) {
                get_stored_suggestions(env, n)
            } else {
                get_suggestions(env, n)
            };
            Dict::of(&c[0]).pure(set.into_obj())
        },
    )
}

/// `getSuggestions._redArg`: [`get_suggestions`] in the caller's monad.
#[lean_obj::lean_export("Lean.getSuggestions._redArg")]
pub fn get_suggestions_red_arg(monad: Obj, menv: Obj, n: Obj) -> Obj {
    lookup_m(monad.into_obj(), menv.into_obj(), n.into_obj(), false)
}

/// `getSuggestions` (the declaration itself).
#[lean_obj::lean_export("Lean.getSuggestions", erased = [0])]
pub fn get_suggestions_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    n: Name,
) -> Obj {
    lookup_m(monad.into_obj(), menv.into_obj(), n.into_obj(), false)
}

/// `getStoredSuggestions._redArg`: [`get_stored_suggestions`] in the caller's monad.
#[lean_obj::lean_export("Lean.getStoredSuggestions._redArg")]
pub fn get_stored_suggestions_red_arg(monad: Obj, menv: Obj, n: Obj) -> Obj {
    lookup_m(monad.into_obj(), menv.into_obj(), n.into_obj(), true)
}

/// `getStoredSuggestions` (the declaration itself).
#[lean_obj::lean_export("Lean.getStoredSuggestions", erased = [0])]
pub fn get_stored_suggestions_m(
    monad: lean_types::init::prelude::Monad<Obj>,
    menv: lean_types::lean::environment::MonadEnv<Obj>,
    n: Name,
) -> Obj {
    lookup_m(monad.into_obj(), menv.into_obj(), n.into_obj(), true)
}
