//! `Lean.IdentifierSuggestion` (`src/Lean/IdentifierSuggestion.lean`): the `suggest_for`
//! attribute's two persistent extensions (`mkExistingToIncorrect`, `mkIncorrectToExisting`, their
//! descriptors' lambdas exported entries, spec 002 FR26), the `builtin_initialize
//! identifierSuggestionsImpl` registering them and the attribute (FR24), and the lookups
//! `getSuggestions`/`getStoredSuggestions`. Ported by kernel perf for olean/db (the all-Rust
//! finish line's unported modules).

use lean_containers::tree_map::TreeMapExt as _;
use lean_containers::tree_set::TreeSetExt as _;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::prelude::{Inhabited, Name, NameApi as _, Syntax, SyntaxView};
use lean_types::lean::environment::{
    AsyncMode, AsyncModeApi as _, EnvExtensionApi as _, LeanEnvironment, OLeanEntries,
    OLeanEntriesApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
    PersistentEnvExtensionDescrCore, PersistentEnvExtensionDescrCoreApi as _,
    PersistentEnvExtensionStateApi as _, WriteLog, WriteLogApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::{ListApi as _, OptionApi as _, Prod, ProdApi as _};
use slean_core::rt::core_m::CoreOps as _;
use std::cmp::Ordering;

type IoError = lean_types::init::system::io_error::Error;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
/// `NameMap NameSet`, an extension's state.
type Table = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, NameSet>;
/// `Name × Array Name`, an extension's entry.
type Entry = Prod<Name, LArray<Name>>;
type Ext = PersistentEnvExtension<Entry, Entry, Obj>;

fn cmp(a: &Name, b: &Name) -> Ordering {
    lean_containers::name::quick_cmp(a, b)
}

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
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
pub fn export_entries(table: &Obj) -> Obj {
    sorted_entries(table).into_obj()
}

/// The extensions' `exportEntriesFnEx`, the default over `exportEntriesFn`: every level the same
/// entries (`mkExistingToIncorrect._lam_1`).
pub fn export_entries_ex(_env: &Obj, table: &Obj) -> Obj {
    let es = sorted_entries(table).into_obj();
    OLeanEntries::<Obj>::mk(es.clone(), es.clone(), es).into_obj()
}

/// The extensions' `statsFn`, the default `fun _ => Format.nil` (`_lam_2`).
pub fn stats(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// The extensions' `mkInitial := pure {}` (`_lam_4`, over `{}`).
pub fn mk_initial(empty: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// The extensions' `addImportedFn := fun _ => pure {}` (`_lam_5`, over `{}`).
pub fn add_imported(empty: Obj, _arrays: &Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `registerPersistentEnvExtension { name, mkInitial := pure {}, addImportedFn := fun _ => pure
/// {}, addEntryFn, exportEntriesFn }`, the other fields their defaults.
fn register(ext_name: Name, add_entry: Closure) -> Result<Ext, IoError> {
    // `{}`: an empty tree map, a leaf.
    let empty = Table::empty().into_obj();
    let core = PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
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
    slean_env::environment::register_persistent_env_extension_unsafe(
        &Inhabited::<Obj>::from_obj(Obj::boxed(0)),
        Shared::new(d).into_inner(),
    )
    .map(|e| Ext::from_obj(e.into_obj()))
    .map_err(|e| IoError::from_obj(e.into_obj()))
}

/// `mkExistingToIncorrect`: the extension from existing identifiers to the incorrect alternatives
/// suggested for them.
pub fn mk_existing_to_incorrect() -> Result<Ext, IoError> {
    register(
        name(&["Lean", "identifierSuggestForAttr", "existingToIncorrect"]),
        existing_to_incorrect_add_entry_pap(),
    )
}

/// `mkIncorrectToExisting`: the extension from incorrect identifiers to the existing ones to
/// suggest.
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
    let r#impl = AttributeImpl::mk(core, add.into_obj(), erase_pap(attr.into_obj()).into_obj());
    slean_env::attributes::register_builtin_attribute(r#impl)?;
    Ok(Prod::<Ext, Ext>::new(
        Ext::from_obj(e2i),
        Ext::from_obj(i2e),
    ))
}

/// The attribute's default `erase`: ``throwError m!"Attribute `[{name}]` cannot be erased"``
/// (`initFn._lam_1`, over the attribute's name).
pub fn erase(m: &mut CoreM<'_>, attr: Obj, _decl: &Obj) -> Result<Obj, Exception> {
    use lean_calls::lean::message::{of_name, string_to_message_data};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let msg = MessageData::compose(
        MessageData::compose(
            string_to_message_data(LString::new("Attribute `[")),
            of_name(Name::from_obj(attr)),
        ),
        string_to_message_data(LString::new("]` cannot be erased")),
    );
    slean_core::rt::monad_env::throw_error(m, msg)
}

/// Whether `n` is the name `` `{a}.{b} `` (`` `a.b ``, two string components).
fn is_name2(n: &Name, a: &str, b: &str) -> bool {
    lean_calls::init::prelude::name_beq(n, &name(&[a, b]))
}

/// The ids of a `suggest_for` attribute's syntax: `@[suggest_for a b …]` (`` `Lean.suggest_for ``,
/// parsed after the notation exists) or `@[suggest_for a]` (`Parser.Attr.simple`, parsed before).
fn suggest_for_ids(stx: &Syntax) -> Option<LArray<Syntax>> {
    let null = name(&["null"]);
    let is_null_node = |s: &Syntax| match s.view() {
        SyntaxView::Node { kind, args, .. } if lean_calls::init::prelude::name_beq(kind, &null) => {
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
    if lean_calls::init::prelude::name_beq(kind, &simple) && args.len() == 2 {
        let a0 = args.get(0).expect("in bounds");
        let is_kw = matches!(a0.view(), SyntaxView::Ident { val, preresolved, .. }
            if lean_calls::init::prelude::name_beq(val, &name(&["suggest_for"])) && preresolved.is_nil());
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
    use lean_calls::lean::message::string_to_message_data;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let decl = Name::from_obj(decl);
    let stx = Syntax::from_obj(stx);
    // `AttributeKind.global`
    if kind != 0 {
        return slean_env::attributes::throw_attr_must_be_global(m, &Name::from_obj(attr), kind);
    }
    let Some(ids) = suggest_for_ids(&stx) else {
        let repr =
            lean_calls::init::meta::defs::inst_repr_repr(stx.clone(), &lean_obj::Nat::from_u64(0));
        let msg = MessageData::compose(
            string_to_message_data(LString::new("Invalid `[suggest_for]` attribute syntax ")),
            lean_calls::lean::message::of_format(repr),
        );
        return slean_core::rt::monad_env::throw_error(m, msg);
    };
    if lean_calls::lean::private_name::is_private_name(&decl) {
        return slean_core::rt::monad_env::throw_error(
            m,
            string_to_message_data(LString::new("Cannot make suggestions for private names")),
        );
    }
    let alt_ids: Vec<Name> = ids
        .iter()
        .map(|s| lean_calls::init::prelude::get_id(s))
        .collect();
    let entry = Entry::new(decl, LArray::from_vec(alt_ids));
    for ext in [e2i, i2e] {
        let ext = Ext::from_obj(ext);
        let mode = ext.to_env_extension().async_mode().clone();
        let entry = entry.clone();
        m.modify_env(|env| {
            lean_calls::lean::environment::add_entry(
                ext.clone(),
                env,
                entry,
                &mode,
                Name::anonymous(),
                WriteLog::missing(),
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
    let inst = lean_calls::lean::environment::inst_inhabited_persistent_env_extension_state::<
        Entry,
        Table,
    >(Inhabited::<Table>::from_obj(Table::empty().into_obj()));
    let st = lean_calls::lean::environment::get_state_unsafe(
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
