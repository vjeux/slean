//! Port of Lean v4.37.0's `src/Lean/Parser/Tactic/Doc.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: `isTactic` and the docstring appendix of tactic extensions.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::parser::basic::ParserCategoryApi as _;
use lean_types::prelude::*;

lean_obj::import! {
    /// `getTacticExtensions env tactic`.
    fn get_tactic_extensions(env: LeanEnvironment, tactic: Name) -> LArray<LString> = "l_Lean_Parser_Tactic_Doc_getTacticExtensions";
}

/// `isTactic env kind`: `kind` is a node kind of the `tactic` category.
pub fn is_tactic(env: &LeanEnvironment, kind: &Name) -> bool {
    use slean_rt::containers::PersistentHashMapExt;
    match super::extension::get_parser_category_env(env, &name(&["tactic"])).get() {
        Some(cat) => cat.kinds().contains(kind),
        None => false,
    }
}

/// `Char.isWhitespace`: space, tab, carriage return or newline.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `getTacticExtensionString.indentLine str` (private).
fn indent_line(s: &str) -> String {
    let mut out = if s.chars().all(is_whitespace) {
        s.to_string()
    } else {
        format!("   {s}")
    };
    out.push('\n');
    out
}

/// `getTacticExtensionString.bullet str` (private).
fn bullet(s: &str) -> String {
    let lines: Vec<&str> = s.split('\n').collect();
    match lines.as_slice() {
        [] => String::new(),
        [l] => format!(" * {l}\n\n"),
        [l, ls @ ..] => {
            let body: String = ls.iter().map(|x| indent_line(x)).collect();
            format!(" * {l}\n{body}\n\n")
        }
    }
}

/// `getTacticExtensionString env tactic`: the docstring appendix listing the tactic's documented
/// extensions, or "".
pub fn get_tactic_extension_string(env: LeanEnvironment, tactic: Name) -> String {
    let exts = get_tactic_extensions(env, tactic);
    if exts.is_empty() {
        return String::new();
    }
    let mut s = String::from("\n\nExtensions:\n\n");
    for e in exts.iter() {
        s.push_str(&bullet(e.as_str()));
    }
    s.trim_end_matches(is_whitespace).to_string()
}

/// Port entries of `Lean.Parser.Tactic.Doc`.
pub mod entries {
    use super::*;

    /// `isTactic`.
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.isTactic", boxed)]
    pub fn is_tactic(env: LeanEnvironment, kind: &Name) -> bool {
        super::is_tactic(&env, kind)
    }
    /// `getTacticExtensionString`.
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.getTacticExtensionString")]
    pub fn get_tactic_extension_string(env: LeanEnvironment, tactic: Name) -> LString {
        LString::new(&super::get_tactic_extension_string(env, tactic))
    }
    /// `getTacticExtensionString.bullet str` (private; tactic-meta, module handed over by runtime).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.getTacticExtensionString.bullet"
    )]
    pub fn bullet(s: LString) -> LString {
        LString::new(&super::bullet(s.as_str()))
    }
    /// `getTacticExtensionString.indentLine str` (private; its slice copied).
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.getTacticExtensionString.indentLine",
        boxed
    )]
    pub fn indent_line(s: &lean_types::init::data::string::defs::Slice) -> LString {
        let s = slean_init::core_data::init::data::string::basic::string_slice_copy(s);
        LString::new(&super::indent_line(s.as_str()))
    }
}

lean_obj::global! {
    /// `tacticAlternativeExt : PersistentEnvExtension (Name × Name) (Name × Name) (NameMap Name)`
    /// (registered at startup).
    pub static TACTIC_ALTERNATIVE_EXT: lean_obj::Obj = "l_Lean_Parser_Tactic_Doc_tacticAlternativeExt";
}

/// `alternativeOfTactic env tac` (src/Lean/Parser/Tactic/Doc.lean): an imported tactic's
/// alternative from its module's entries (sorted by `Name.quickLt` on the tactic), else the current
/// module's from the extension's state.
#[lean_obj::lean_export("Lean.Parser.Tactic.Doc.alternativeOfTactic")]
pub fn alternative_of_tactic(env: LeanEnvironment, tac: Name) -> lean_types::Option<Name> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::PersistentEnvExtension;
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    type Ext = PersistentEnvExtension<
        Prod<Name, Name>,
        Prod<Name, Name>,
        lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Name>,
    >;
    let ext = Ext::cast_ref(TACTIC_ALTERNATIVE_EXT.get());
    // `Inhabited (NameMap Name)`: `{}`
    let inst = || {
        Inhabited::mk(lean_types::lean_std::data::tree_map::basic::TreeMap::<
            Name,
            Name,
        >::empty())
    };
    match crate::env::environment::get_module_idx_for_q(&env, &tac)
        .get()
        .cloned()
    {
        Some(mod_idx) => {
            // `level := .exported`
            let entries: lean_obj::LArray<Prod<Name, Name>> =
                lean_obj::retype(crate::env::environment::get_module_entries(
                    lean_obj::retype(inst()),
                    lean_obj::retype_ref(ext),
                    &env,
                    &mod_idx,
                    lean_types::lean::environment::OLeanLevel::from_repr(0),
                ));
            // `Array.binSearch (tac, .anonymous) (Name.quickLt ·.1 ·.1)`
            let (mut lo, mut hi) = (0usize, entries.len());
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let e = entries.get(mid).expect("in bounds");
                match quick_cmp(e.fst(), &tac) {
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                    std::cmp::Ordering::Equal => return lean_types::Option::some(e.snd().clone()),
                }
            }
            lean_types::Option::none()
        }
        None => {
            use lean_types::lean::environment::{
                EnvExtensionApi as _, PersistentEnvExtensionApi as _,
            };
            let mode = ext.to_env_extension().async_mode().clone();
            let st = crate::env::typed::persistent_ext_get_state(
                inst(),
                ext,
                env,
                &mode,
                Name::anonymous(),
                false,
            );
            match st.get(quick_cmp, &tac) {
                Some(v) => lean_types::Option::some(v.clone()),
                None => lean_types::Option::none(),
            }
        }
    }
}

/// `ext.toEnvExtension.getState env` for a persistent extension whose state is a `NameMap`
/// (`asyncMode := ext.asyncMode`, `asyncDecl := .anonymous`, `genRecorded := false`): the imported
/// entries per module and the current state (`ext.getState env` is its `state`).
pub(crate) fn name_map_ext_state(
    ext: &lean_obj::Obj,
    env: LeanEnvironment,
) -> (
    LArray<LArray<lean_obj::Obj>>,
    lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>,
) {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi as _,
    };
    use slean_rt::containers::tree_map::TreeMapExt as _;
    type Map = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>;
    type St = PersistentEnvExtensionState<lean_obj::Obj, Map>;
    let ext = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, Map>::cast_ref(ext)
        .to_env_extension();
    // `Inhabited (PersistentEnvExtensionState α (NameMap _))`: `{ importedEntries := #[], state := {} }`
    let inst = Inhabited::mk(St::mk(LArray::new(), Map::empty()));
    let mode = ext.async_mode().clone();
    let st: St = crate::env::typed::env_ext_get_state_unsafe(
        &inst,
        ext,
        env,
        &mode,
        Name::anonymous(),
        false,
    );
    (st.imported_entries().clone(), st.state().clone())
}

/// The second halves of the entries `(n, xs)` with `n == key` in the sorted module arrays
/// (`binSearch (key, #[]) (Name.quickLt ·.1 ·.1)`), then the state's, appended in that order.
pub(crate) fn name_map_ext_lookup(
    ext: &lean_obj::Obj,
    env: LeanEnvironment,
    key: &Name,
) -> LArray<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let (imported, state) = name_map_ext_state(ext, env);
    let mut out: Vec<lean_obj::Obj> = Vec::new();
    for arr in imported.iter() {
        let (mut lo, mut hi) = (0usize, arr.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let e = Prod::<Name, LArray<lean_obj::Obj>>::cast_ref(arr.get(mid).expect("in bounds"));
            match quick_cmp(e.fst(), key) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    out.extend(e.snd().iter().cloned());
                    break;
                }
            }
        }
    }
    if let Some(xs) = state.get(quick_cmp, key) {
        out.extend(LArray::<lean_obj::Obj>::cast_ref(xs).iter().cloned());
    }
    LArray::from_vec(out)
}

lean_obj::global! {
    /// `tacticDocExtExt : PersistentEnvExtension (Name × Array String) (Name × String)
    /// (NameMap (Array String))` (registered at startup).
    pub static TACTIC_DOC_EXT_EXT: lean_obj::Obj = "l_Lean_Parser_Tactic_Doc_tacticDocExtExt";
}

/// `getTacticExtensions env tactic` (src/Lean/Parser/Tactic/Doc.lean): the extension docs of
/// `tactic` from every module (each sorted by `Name.quickLt`), then the current module's.
#[lean_obj::lean_export("Lean.Parser.Tactic.Doc.getTacticExtensions")]
pub fn get_tactic_extensions_rs(env: LeanEnvironment, tactic: Name) -> LArray<LString> {
    use lean_obj::Value as _;
    LArray::from_obj(name_map_ext_lookup(TACTIC_DOC_EXT_EXT.get(), env, &tactic).into_obj())
}

// ---------------------------------------------------------------------------------------------
// tagInfo and customTacticName (tactic-meta track, module handed over by runtime on Dec 10).

lean_obj::global! {
    /// `knownTacticTagExt : PersistentEnvExtension (Name × String × Option String) (…)
    /// (NameMap (String × Option String))`.
    pub static KNOWN_TACTIC_TAG_EXT: lean_obj::Obj = "l_Lean_Parser_Tactic_Doc_knownTacticTagExt";
    /// `tacticNameExt : PersistentEnvExtension (Name × String) (Name × String) (NameMap String)`.
    pub static TACTIC_NAME_EXT: lean_obj::Obj = "l_Lean_Parser_Tactic_Doc_tacticNameExt";
}

/// `match env.getModuleIdxFor? key with | some i => (ext.getModuleEntries env i).binSearch (key,
/// default) (Name.quickLt ·.1 ·.1) |>.map (·.2) | none => ext.getState env |>.find? key` for a
/// `PersistentEnvExtension (Name × β) (Name × β) (NameMap β)` (`alternativeOfTactic`'s lookup).
fn name_map_ext_find(
    ext: &lean_obj::Obj,
    env: LeanEnvironment,
    key: &Name,
) -> Option<lean_obj::Obj> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::PersistentEnvExtension;
    use lean_types::{Prod, ProdApi as _};
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    type Map = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>;
    type Ext = PersistentEnvExtension<Prod<Name, lean_obj::Obj>, Prod<Name, lean_obj::Obj>, Map>;
    let ext = Ext::cast_ref(ext);
    let inst = || Inhabited::mk(Map::empty());
    match crate::env::environment::get_module_idx_for_q(&env, key)
        .get()
        .cloned()
    {
        Some(mod_idx) => {
            // `level := .exported`
            let entries: lean_obj::LArray<Prod<Name, lean_obj::Obj>> =
                lean_obj::retype(crate::env::environment::get_module_entries(
                    lean_obj::retype(inst()),
                    lean_obj::retype_ref(ext),
                    &env,
                    &mod_idx,
                    lean_types::lean::environment::OLeanLevel::from_repr(0),
                ));
            let (mut lo, mut hi) = (0usize, entries.len());
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let e = entries.get(mid).expect("in bounds");
                match quick_cmp(e.fst(), key) {
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                    std::cmp::Ordering::Equal => return Some(e.snd().clone()),
                }
            }
            None
        }
        None => {
            use lean_types::lean::environment::{
                EnvExtensionApi as _, PersistentEnvExtensionApi as _,
            };
            let mode = ext.to_env_extension().async_mode().clone();
            let st = crate::env::typed::persistent_ext_get_state(
                inst(),
                ext,
                env,
                &mode,
                Name::anonymous(),
                false,
            );
            st.get(quick_cmp, key).cloned()
        }
    }
}

/// `do let env ← getEnv; pure (f caps env)` at a monad with `Monad` and `MonadEnv` (`f` sees the
/// captured values `caps`).
fn with_env_pure(
    inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    caps: Vec<lean_obj::Obj>,
    f: fn(&[lean_obj::Obj], LeanEnvironment) -> lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_obj::closure::Closure;
    use lean_types::init::prelude::{
        ApplicativeApi as _, BindApi as _, MonadApi as _, PureApi as _,
    };
    use lean_types::lean::environment::MonadEnvApi as _;
    let pure = inst_monad.to_applicative().to_pure().pure().clone();
    let mut caps = caps;
    caps.push(pure);
    let k = Closure::from_fn_with(caps, 1, move |caps, args| {
        let env = LeanEnvironment::from_obj(args[0].clone());
        let n = caps.len();
        let v = f(&caps[..n - 1], env);
        Closure::cast_ref(&caps[n - 1]).apply2(lean_obj::Obj::boxed(0), v)
    });
    Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        inst_env.get_env().clone(),
        k.into_obj(),
    )
}

/// `customTacticName tac` on an environment (the generic entry's pure core): the tactic's custom
/// name in `tacticNameExt`.
pub fn custom_tactic_name_in(env: LeanEnvironment, tac: &Name) -> Option<lean_obj::LString> {
    use lean_obj::Value as _;
    name_map_ext_find(TACTIC_NAME_EXT.get(), env, tac).map(lean_obj::LString::from_obj)
}

/// `tagInfo tag` on an environment (the generic entry's pure core): the tag's user-facing name and
/// docstring.
pub fn tag_info_in(env: LeanEnvironment, tag: &Name) -> Option<lean_obj::Obj> {
    name_map_ext_find(KNOWN_TACTIC_TAG_EXT.get(), env, tag)
}

/// `(ext.getState env).find? key` for a persistent extension whose state is a `NameMap` (the
/// current module's entries only).
pub fn name_map_state_find(
    ext: &lean_obj::Obj,
    env: LeanEnvironment,
    key: &Name,
) -> Option<lean_obj::Obj> {
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let (_, st) = name_map_ext_state(ext, env);
    st.get(slean_rt::containers::name::quick_cmp, key).cloned()
}

/// Entries of `tagInfo` and `customTacticName`.
pub mod lookup_entries {
    use super::*;
    use lean_obj::Value as _;

    fn find_entry(
        ext: &lean_obj::Obj,
        caps: &[lean_obj::Obj],
        env: LeanEnvironment,
    ) -> lean_obj::Obj {
        match name_map_ext_find(ext, env, Name::cast_ref(&caps[0])) {
            Some(v) => lean_types::Option::some(v).into_obj(),
            None => lean_types::Option::<lean_obj::Obj>::none().into_obj(),
        }
    }

    /// `tagInfo tag`: the tag's user-facing name and docstring (`knownTacticTagExt`).
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.tagInfo", erased = [0], red_arg(x1, x2, x3))]
    pub fn tag_info(
        inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
        tag: Name,
    ) -> lean_obj::Obj {
        with_env_pure(inst_monad, inst_env, vec![tag.into_obj()], |caps, env| {
            find_entry(KNOWN_TACTIC_TAG_EXT.get(), caps, env)
        })
    }

    /// `customTacticName tac`: the tactic's custom name (`tacticNameExt`).
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.customTacticName", erased = [0], red_arg(x1, x2, x3))]
    pub fn custom_tactic_name(
        inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
        tac: Name,
    ) -> lean_obj::Obj {
        with_env_pure(inst_monad, inst_env, vec![tac.into_obj()], |caps, env| {
            find_entry(TACTIC_NAME_EXT.get(), caps, env)
        })
    }
}

/// Entries of `aliases`, `allTags` and `allTagsWithInfo` (tactic-meta track).
pub mod enumerate_entries {
    use super::*;
    use lean_obj::Value as _;
    use lean_types::Prod;
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;

    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

    /// `{} : NameSet` (a `TreeSet` is its `TreeMap _ Unit`).
    fn empty_name_set() -> NameSet {
        NameSet::from_obj(
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_obj::Obj>::empty()
                .into_obj(),
        )
    }

    /// The state's entries in order, then each module's imported entries, as `(key, value)`.
    fn ext_entries(ext: &lean_obj::Obj, env: LeanEnvironment) -> Vec<(Name, lean_obj::Obj)> {
        let (imported, state) = super::name_map_ext_state(ext, env);
        let mut out = state.foldl(Vec::new(), |mut v, k, x| {
            v.push((k.clone(), x.clone()));
            v
        });
        for arr in imported.iter() {
            for e in arr.iter() {
                let p = Prod::<Name, lean_obj::Obj>::cast_ref(e);
                out.push((p.fst().clone(), p.snd().clone()));
            }
        }
        out
    }

    fn name_string(n: &Name) -> String {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
            .as_str()
            .to_string()
    }

    /// `aliases tac`: the tactics whose canonical form is `tac` (`tacticAlternativeExt`).
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.aliases", erased = [0], red_arg(x1, x2, x3))]
    pub fn aliases(
        inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
        tac: Name,
    ) -> lean_obj::Obj {
        with_env_pure(inst_monad, inst_env, vec![tac.into_obj()], |caps, env| {
            let tac = Name::cast_ref(&caps[0]);
            let mut found = empty_name_set();
            for (src, tgt) in ext_entries(TACTIC_ALTERNATIVE_EXT.get(), env) {
                if Name::cast_ref(&tgt) == tac {
                    found = crate::data::data::name_map::basic::name_set_insert(found, src);
                }
            }
            found.into_obj()
        })
    }

    /// `allTags`: the known tactic tags, sorted by their strings.
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.allTags", erased = [0], red_arg(x1, x2))]
    pub fn all_tags(
        inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    ) -> lean_obj::Obj {
        with_env_pure(inst_monad, inst_env, vec![], |_, env| {
            lean_types::List::from_vec(all_tags_in(env)).into_obj()
        })
    }

    /// `allTags` on an environment (the generic entry's pure core): the known tags, sorted by
    /// their strings.
    pub fn all_tags_in(env: LeanEnvironment) -> Vec<Name> {
        let mut found = empty_name_set();
        for (tag, _) in ext_entries(KNOWN_TACTIC_TAG_EXT.get(), env) {
            found = crate::data::data::name_map::basic::name_set_insert(found, tag);
        }
        // `found.toArray` (in order), `qsort (·.toString < ·.toString)`
        let set =
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_obj::Obj>::from_obj(
                found.into_obj(),
            );
        let mut names = set.foldl(Vec::new(), |mut v, k, _| {
            v.push(k.clone());
            v
        });
        names.sort_by_cached_key(name_string);
        names
    }

    /// `allTagsWithInfo`: the known tactic tags with their names and docstrings, sorted by the
    /// tags' strings.
    #[lean_obj::lean_export("Lean.Parser.Tactic.Doc.allTagsWithInfo", erased = [0], red_arg(x1, x2))]
    pub fn all_tags_with_info(
        inst_monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
        inst_env: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    ) -> lean_obj::Obj {
        with_env_pure(inst_monad, inst_env, vec![], |_, env| {
            all_tags_with_info_in(env)
        })
    }

    /// `allTagsWithInfo` on an environment (the generic entry's pure core).
    pub fn all_tags_with_info_in(env: LeanEnvironment) -> lean_obj::Obj {
        {
            type Map = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>;
            let mut found = Map::empty();
            for (tag, info) in ext_entries(KNOWN_TACTIC_TAG_EXT.get(), env) {
                found = found.insert(quick_cmp, tag, info);
            }
            let mut arr = found.foldl(Vec::new(), |mut v, k, x| {
                v.push((k.clone(), x.clone()));
                v
            });
            arr.sort_by_cached_key(|(k, _)| name_string(k));
            let out: Vec<Prod<Name, lean_obj::Obj>> =
                arr.into_iter().map(|(k, v)| Prod::new(k, v)).collect();
            lean_types::List::from_vec(out).into_obj()
        }
    }
}

/// Startup code of `Lean.Parser.Tactic.Doc`: its five persistent extensions, each descriptor
/// function a Rust closure (`mkInitial := pure {}`, `addImportedFn := fun _ => pure {}`, the
/// extension's `addEntryFn` and `exportEntriesFn`, `exportEntriesFnEx`'s default
/// `fun _ s => .uniform (exportEntriesFn s)`, `statsFn`'s `fun _ => Format.nil`).
pub mod startup {
    use lean_obj::closure::{Closure, est_out};
    use lean_obj::{LArray, Obj, Value};
    use lean_types::Prod;
    use lean_types::init::prelude::{Inhabited, Name};
    use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use lean_types::prelude::*;
    use slean_rt::containers::TreeMapExt as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;

    type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;
    type Map = TreeMap<Name, Obj>;

    fn q(a: &Name, b: &Name) -> std::cmp::Ordering {
        slean_rt::containers::name::quick_cmp(a, b)
    }

    use crate::core::rt::names::name;

    fn register(
        ext_name: &str,
        add_entry: fn(Map, Obj) -> Map,
        export: fn(&Map) -> LArray<Obj>,
    ) -> IoResult {
        use lean_types::lean::environment::{
            AsyncMode, AsyncModeApi as _, OLeanEntries, OLeanEntriesApi as _,
            PersistentEnvExtensionDescr, PersistentEnvExtensionDescrApi as _,
        };
        let empty = || Map::empty().into_obj();
        let mk_initial = Closure::from_fn(1, move |_| est_out(Ok(empty())));
        let add_imported = Closure::from_fn(3, move |_| est_out(Ok(empty())));
        let add_entry_fn = Closure::from_fn(2, move |mut args| {
            let e = args.pop().expect("two arguments");
            let s = Map::from_obj(args.pop().expect("two arguments"));
            add_entry(s, e).into_obj()
        });
        let export_fn = Closure::from_fn(1, move |mut args| {
            let s = Map::from_obj(args.pop().expect("one argument"));
            export(&s).into_obj()
        });
        let export_ex = Closure::from_fn(2, move |mut args| {
            let s = Map::from_obj(args.pop().expect("two arguments"));
            let es = export(&s).into_obj();
            OLeanEntries::<Obj>::mk(es.clone(), es.clone(), es).into_obj()
        });
        let stats = Closure::from_fn(1, |_| {
            use lean_types::init::data::format::basic::{Format, FormatApi as _};
            Format::nil().into_obj()
        });
        let core =
            lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
                name(&["Lean", "Parser", "Tactic", "Doc", ext_name]),
                mk_initial.into_obj(),
                add_imported.into_obj(),
                add_entry_fn.into_obj(),
                export_ex.into_obj(),
                stats.into_obj(),
                AsyncMode::main_only(),
                lean_types::Option::none(),
                false,
                false,
            );
        let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export_fn.into_obj());
        crate::env::environment::register_persistent_env_extension_unsafe(
            &Inhabited::<Obj>::from_obj(Map::empty().into_obj()),
            descr,
        )
        .map(Value::into_obj)
    }

    /// `fun as (src, tgt) => as.insert src tgt`.
    fn insert_pair(m: Map, e: Obj) -> Map {
        let p = Prod::<Name, Obj>::from_obj(e);
        m.insert(q, p.fst().clone(), p.snd().clone())
    }

    /// `fun es => es.foldl (fun a src tgt => a.push (src, tgt)) #[] |>.qsort (Name.quickLt ·.1 ·.1)`
    /// (the map's keys are distinct, so the order by `quickLt` is the only one).
    fn export_pairs(m: &Map) -> LArray<Obj> {
        let mut v: Vec<(Name, Obj)> = m.foldl(Vec::new(), |mut v, k, d| {
            v.push((k.clone(), d.clone()));
            v
        });
        v.sort_by(|a, b| q(&a.0, &b.0));
        LArray::from_vec(
            v.into_iter()
                .map(|(k, d)| Prod::<Name, Obj>::new(k, d).into_obj())
                .collect(),
        )
    }

    /// `tacticAlternativeExt : PersistentEnvExtension (Name × Name) (Name × Name) (NameMap Name)`.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.44007290._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_tactic_alternative_ext() -> IoResult {
        register("tacticAlternativeExt", insert_pair, export_pairs)
    }

    /// `knownTacticTagExt : PersistentEnvExtension (Name × String × Option String) … (NameMap (String × Option String))`.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.3047250029._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_known_tactic_tag_ext() -> IoResult {
        register("knownTacticTagExt", insert_pair, export_pairs)
    }

    /// `tacticTagExt : PersistentEnvExtension (Name × Name) (Name × Name) (NameMap NameSet)`:
    /// `addEntryFn := fun tags (decl, newTag) => tags.insert decl (tags.getD decl {} |>.insert
    /// newTag)`, `exportEntriesFn` every `(decl, tag)` pair in order.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.2845012366._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_tactic_tag_ext() -> IoResult {
        register(
            "tacticTagExt",
            |tags, e| {
                let p = Prod::<Name, Name>::from_obj(e);
                let set = match tags.get(q, p.fst()) {
                    Some(s) => TreeSet::<Name>::from_obj(s.clone()),
                    None => TreeSet::<Name>::empty(),
                };
                let set = set.insert(q, p.snd().clone());
                tags.insert(q, p.fst().clone(), set.into_obj())
            },
            |tags| {
                let mut out: Vec<Obj> = Vec::new();
                tags.foldl((), |(), decl, d_tags| {
                    TreeSet::<Name>::cast_ref(d_tags).foldl((), |(), t| {
                        out.push(Prod::<Name, Name>::new(decl.clone(), t.clone()).into_obj());
                    });
                });
                LArray::from_vec(out)
            },
        )
    }

    /// `tacticDocExtExt : PersistentEnvExtension (Name × Array String) (Name × String) (NameMap
    /// (Array String))`: `addEntryFn := fun es (x, ext) => es.insert x (es.getD x #[] |>.push ext)`.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.291731992._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_tactic_doc_ext_ext() -> IoResult {
        register(
            "tacticDocExtExt",
            |es, e| {
                let p = Prod::<Name, Obj>::from_obj(e);
                let arr = match es.get(q, p.fst()) {
                    Some(a) => LArray::<Obj>::from_obj(a.clone()),
                    None => LArray::<Obj>::new(),
                };
                es.insert(q, p.fst().clone(), arr.push(p.snd().clone()).into_obj())
            },
            export_pairs,
        )
    }

    /// `tacticNameExt : PersistentEnvExtension (Name × String) (Name × String) (NameMap String)`.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Tactic.Doc.0.Lean.Parser.Tactic.Doc.initFn._@.Lean.Parser.Tactic.Doc.754966946._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_tactic_name_ext() -> IoResult {
        register("tacticNameExt", insert_pair, export_pairs)
    }
}
