//! Port of Lean v4.36.0's `src/Lean/Parser/Tactic/Doc.lean` (Copyright Lean FRO, Apache 2.0) on
//! lean-obj's safe API: `isTactic` and the docstring appendix of tactic extensions.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::parser::basic::ParserCategoryApi as _;
use lean_types::prelude::*;

lean_obj::import! {
    /// `getTacticExtensions env tactic`.
    fn get_tactic_extensions(env: LeanEnvironment, tactic: Name) -> LArray<LString> = "l_Lean_Parser_Tactic_Doc_getTacticExtensions";
}

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `isTactic env kind`: `kind` is a node kind of the `tactic` category.
pub fn is_tactic(env: &LeanEnvironment, kind: &Name) -> bool {
    use lean_containers::PersistentHashMapExt;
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
    pub fn is_tactic(env: LeanEnvironment, kind: &Name) -> bool {
        super::is_tactic(&env, kind)
    }
    /// `getTacticExtensionString`.
    pub fn get_tactic_extension_string(env: LeanEnvironment, tactic: Name) -> LString {
        LString::new(&super::get_tactic_extension_string(env, tactic))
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
pub fn alternative_of_tactic(env: LeanEnvironment, tac: Name) -> lean_types::Option<Name> {
    use lean_containers::name::quick_cmp;
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::PersistentEnvExtension;
    use lean_types::{Prod, ProdApi as _};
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
    match lean_calls::lean::environment::get_module_idx_for_q(&env, &tac)
        .get()
        .cloned()
    {
        Some(mod_idx) => {
            // `level := .exported`
            let entries =
                lean_calls::lean::environment::get_module_entries(inst(), ext, &env, &mod_idx, 0);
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
            let st = lean_calls::lean::environment::get_state(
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
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
        PersistentEnvExtensionState, PersistentEnvExtensionStateApi as _,
    };
    type Map = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, lean_obj::Obj>;
    type St = PersistentEnvExtensionState<lean_obj::Obj, Map>;
    let ext = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, Map>::cast_ref(ext)
        .to_env_extension();
    // `Inhabited (PersistentEnvExtensionState α (NameMap _))`: `{ importedEntries := #[], state := {} }`
    let inst = Inhabited::mk(St::mk(LArray::new(), Map::empty()));
    let mode = ext.async_mode().clone();
    let st: St = lean_calls::lean::environment::get_state_unsafe(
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
    use lean_containers::name::quick_cmp;
    use lean_containers::tree_map::TreeMapExt as _;
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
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
pub fn get_tactic_extensions_rs(env: LeanEnvironment, tactic: Name) -> LArray<LString> {
    use lean_obj::Value as _;
    LArray::from_obj(name_map_ext_lookup(TACTIC_DOC_EXT_EXT.get(), env, &tactic).into_obj())
}
