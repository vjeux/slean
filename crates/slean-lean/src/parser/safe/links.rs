//! Port of Lean v4.36.0's `src/Lean/DocString/Links.lean` (Copyright Lean FRO, LLC, Apache 2.0) on
//! lean-obj's safe API: the `lean-manual://` link rewriting applied to every docstring.

#![forbid(unsafe_code)]

use lean_obj::LString;

/// `domainMap`, in its `toList` order (`Std.HashMap.ofList` of these two keys yields `section`
/// first).
const DOMAINS: [(&str, &str); 2] = [
    ("section", "Verso.Genre.Manual.section"),
    ("errorExplanation", "Manual.errorExplanation"),
];

fn domain(kind: &str) -> Option<&'static str> {
    DOMAINS.iter().find(|(k, _)| *k == kind).map(|(_, d)| *d)
}

fn manual_root() -> String {
    crate::lean_globals::lean::doc_string::links::MANUAL_ROOT
        .get()
        .as_str()
        .to_owned()
}

fn unknown_kind(kind: &str) -> String {
    let acceptable: Vec<String> = DOMAINS.iter().map(|(k, _)| format!("`{k}`")).collect();
    format!(
        "Unknown documentation type `{kind}`. Expected one of the following: {}",
        acceptable.join(", ")
    )
}

/// `manualLink kind name`.
pub fn manual_link(kind: &str, name: &str) -> Result<String, String> {
    match domain(kind) {
        Some(d) => Ok(format!("{}find/?domain={d}&name={name}", manual_root())),
        None => Err(unknown_kind(kind)),
    }
}

/// `rw path` (private): the manual path of a `lean-manual://` link.
fn rw(path: &str) -> Result<String, String> {
    let parts: Vec<&str> = path.split('/').collect();
    match parts.as_slice() {
        [] | [""] => Err("Missing documentation type".to_owned()),
        [kind, args @ ..] => match domain(kind) {
            Some(d) => {
                if let [s] = args {
                    if s.is_empty() {
                        return Err(format!("Empty {kind} ID"));
                    }
                    Ok(format!("find/?domain={d}&name={s}"))
                } else {
                    Err(format!(
                        "Expected one item after `{kind}`, but got [{}]",
                        args.join(", ")
                    ))
                }
            }
            None => Err(unknown_kind(kind)),
        },
    }
}

/// `rewriteManualLinksCore.urlChar`.
fn url_char(c: char) -> bool {
    // `Char.isAlphanum` is ASCII letters and digits
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            '-' | '.'
                | '_'
                | '~'
                | ':'
                | '/'
                | '?'
                | '#'
                | '['
                | ']'
                | '@'
                | '!'
                | '$'
                | '&'
                | '\''
                | '*'
                | '+'
                | ','
                | ';'
                | '='
        )
}

/// `rewriteManualLinksCore s`: the errors (byte ranges and messages) and the rewritten string.
pub fn rewrite_manual_links_core(s: &str) -> (Vec<((usize, usize), String)>, String) {
    const SCHEME: &str = "lean-manual://";
    let mut out = String::new();
    let mut errors = Vec::new();
    let mut iter = 0usize;
    let root = manual_root();
    while iter < s.len() {
        let c = s[iter..].chars().next().unwrap_or('\0');
        let pre = iter;
        iter += c.len_utf8();
        if !s[pre..].starts_with(SCHEME) {
            out.push(c);
            continue;
        }
        let start = pre + SCHEME.len();
        let mut iter2 = start;
        while iter2 < s.len() {
            let c2 = s[iter2..].chars().next().unwrap_or('\0');
            let pre2 = iter2;
            iter2 += c2.len_utf8();
            if url_char(c2) && iter2 < s.len() {
                continue;
            }
            match rw(&s[start..pre2]) {
                Err(err) => {
                    errors.push(((pre, pre2), err));
                    out.push(c);
                }
                Ok(path) => {
                    out.push_str(&root);
                    out.push_str(&path);
                    out.push(c2);
                    iter = iter2;
                }
            }
            break;
        }
    }
    (errors, out)
}

/// `rewriteManualLinks docString`: the rewritten docstring, with a report of the link errors.
pub fn rewrite_manual_links(doc: &str) -> String {
    let (errs, out) = rewrite_manual_links_core(doc);
    if errs.is_empty() {
        return out;
    }
    let mut report = String::from(
        "**❌ Syntax Errors in Lean Language Reference Links**\n\nThe `lean-manual` URL scheme is used to link to the version of the Lean reference manual that\ncorresponds to this version of Lean. Errors occurred while processing the links in this documentation\ncomment:\n",
    );
    for ((b, e), msg) in &errs {
        report.push_str(&format!(" * ```{}```: {msg}\n\n", &doc[*b..*e]));
    }
    format!("{out}\n\n{report}")
}

/// The entries' string types.
pub fn ls(s: &str) -> LString {
    LString::new(s)
}

/// Port entries of `Lean.DocString.Links`, with abi-gen's signatures.
/// `fallbackManualRoot` (private).
#[lean_obj::lean_export(
    "_private.Lean.DocString.Links.0.Lean.fallbackManualRoot",
    module = "Lean.DocString.Links"
)]
pub fn fallback_manual_root() -> lean_obj::LString {
    lean_obj::LString::new("https://lean-lang.org/doc/reference/latest/")
}

/// `errorExplanationManualDomain`: the manual domain of error explanations.
#[lean_obj::lean_export("Lean.errorExplanationManualDomain", module = "Lean.DocString.Links")]
pub fn error_explanation_manual_domain() -> lean_obj::LString {
    lean_obj::LString::new("Manual.errorExplanation")
}

/// `manualDomains`: `domainMap.keys`, in the map's order (`["section", "errorExplanation"]`,
/// as Lean prints it).
#[lean_obj::lean_export("Lean.manualDomains", module = "Lean.DocString.Links")]
pub fn manual_domains() -> lean_types::List<lean_obj::LString> {
    use lean_types::ListApi as _;
    lean_types::List::from_vec(DOMAINS.iter().map(|(k, _)| LString::new(k)).collect())
}

/// `validateBuiltinDocString docString`: an error listing the manual links that do not resolve.
pub fn validate_builtin_doc_string(doc: &str) -> Result<(), String> {
    let (errs, _) = rewrite_manual_links_core(doc);
    if errs.is_empty() {
        return Ok(());
    }
    let mut msg = String::from("Errors in builtin documentation comment:\n");
    for ((b, e), m) in errs {
        let quoted = slean_init::core_data::init::data::repr::string_quote(lean_obj::LString::new(
            &doc[b..e],
        ));
        msg.push_str(&format!(" * {}:\n    {m}\n", quoted.as_str()));
    }
    Err(msg)
}

pub mod entries {
    use super::super::types::pos;
    use lean_obj::{LArray, LString, Obj};
    use lean_types::containers::Prod;
    use lean_types::init::prelude::Except;
    use lean_types::lean::syntax::{Range, RangeApi};
    use lean_types::prelude::*;

    fn except(r: Result<String, String>) -> Except<LString, LString> {
        match r {
            Ok(s) => Except::ok(LString::new(&s)),
            Err(e) => Except::error(LString::new(&e)),
        }
    }

    /// `rewriteManualLinksCore`.
    #[lean_obj::lean_export("Lean.rewriteManualLinksCore")]
    pub fn rewrite_manual_links_core(s: LString) -> Obj {
        let (errs, out) = super::rewrite_manual_links_core(s.as_str());
        let errs: Vec<Prod<Range, LString>> = errs
            .into_iter()
            .map(|((b, e), msg)| Prod::new(Range::mk(pos(b), pos(e)), LString::new(&msg)))
            .collect();
        Prod::new(LArray::from_vec(errs), LString::new(&out)).into_obj()
    }

    /// `manualLink`.
    #[lean_obj::lean_export("Lean.manualLink", boxed)]
    pub fn manual_link(kind: &LString, name: &LString) -> Except<LString, LString> {
        except(super::manual_link(kind.as_str(), name.as_str()))
    }

    /// `rewriteManualLinks`.
    #[lean_obj::lean_export("Lean.rewriteManualLinks", world, boxed)]
    pub fn rewrite_manual_links(doc: LString) -> LString {
        LString::new(&super::rewrite_manual_links(doc.as_str()))
    }

    /// `rw` (private).
    #[lean_obj::lean_export("_private.Lean.DocString.Links.0.Lean.rw")]
    pub fn rw(path: LString) -> Except<LString, LString> {
        except(super::rw(path.as_str()))
    }

    /// `rewriteManualLinksCore.urlChar` (private; tactic-meta).
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Links.0.Lean.rewriteManualLinksCore.urlChar",
        boxed
    )]
    pub fn url_char(c: char) -> bool {
        super::url_char(c)
    }

    /// `validateBuiltinDocString`.
    #[lean_obj::lean_export("Lean.validateBuiltinDocString", io, boxed, types(ret = "()"))]
    pub fn validate_builtin_doc_string(
        doc: LString,
    ) -> Result<Obj, lean_types::init::system::io_error::Error> {
        super::validate_builtin_doc_string(doc.as_str())
            .map(|()| Obj::boxed(0))
            .map_err(|m| slean_init::system::init::system::io_error::user_error(LString::new(&m)))
    }
}

/// `builtin_initialize manualRoot : String ← …`: its `initFn`. `LEAN_MANUAL_ROOT` from the
/// environment, else the root configured for this executable (`getManualRoot ()`, the runtime's
/// `LEAN_MANUAL_ROOT` constant), else `fallbackManualRoot`; with a trailing `/`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.Links.0.Lean.initFn._@.Lean.DocString.Links.3730308748._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_manual_root() -> Result<LString, lean_types::init::system::io_error::Error> {
    let r = match std::env::var_os("LEAN_MANUAL_ROOT") {
        Some(root) => root.to_string_lossy().into_owned(),
        None => {
            let root = slean_rt::lean::LEAN_MANUAL_ROOT;
            if root.is_empty() {
                "https://lean-lang.org/doc/reference/latest/".to_string()
            } else {
                root.to_string()
            }
        }
    };
    Ok(LString::new(&if r.ends_with('/') { r } else { r + "/" }))
}

mod domain_map_imports {
    lean_obj::import! {
        /// `Std.DHashMap.Internal.Raw₀.insert m k v` (its instances passed).
        pub fn raw0_insert(beq: lean_obj::Obj, hashable: lean_obj::Obj, m: lean_obj::Obj, k: lean_obj::Obj, v: lean_obj::Obj) -> lean_obj::Obj =
            "l_Std_DHashMap_Internal_Raw_u2080_insert___redArg";
        /// `String.decEq`, `BEq String`'s function as `instBEqOfDecidableEq` gives it.
        pub pap fn string_dec_eq() -> lean_obj::closure::Closure = "l_String_decEq___boxed" / 2;
    }
}

/// `List.forIn'.loop` at `domainMap`'s `Std.HashMap.ofList` (`Raw₀.Const.insertMany`
/// specialized, Lean/DocString/Links.lean): each `(key, value)` of the list inserted in order,
/// keys compared by `String.decEq` and hashed by `String.hash`.
#[lean_obj::lean_export(
    "List.forIn'.loop._at_.Std.DHashMap.Internal.Raw₀.Const.insertMany._at_._private.Lean.DocString.Links.0.Lean.domainMap.spec_0.spec_1._redArg",
    boxed
)]
pub fn domain_map_insert_many_loop(pairs: &lean_obj::Obj, m: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::ListApi as _;
    let beq = domain_map_imports::string_dec_eq().into_obj();
    let hashable = slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
        .get()
        .clone()
        .into_obj();
    let mut m = m;
    for pair in lean_types::List::<lean_obj::Obj>::cast_ref(pairs).iter() {
        let p = pair.ctor().expect("a Prod");
        m = domain_map_imports::raw0_insert(
            beq.clone(),
            hashable.clone(),
            m,
            p.field(0).clone(),
            p.field(1).clone(),
        );
    }
    m
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_list_forin_x27_loop_at_00std_dhashmap_internal_raw_u2080_const_insertmany_at_00_private_lean_docstring_links_0_lean_domainmap_spec_0_spec_1_redarg(a0: &lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00__private_Lean_DocString_Links_0__Lean_domainMap_spec__0_spec__1___redArg";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.DocString.Links.0.Lean.domainMap", module = "Lean.DocString.Links")] pub c_l_private_lean_docstring_links_0_lean_domainmap "_private.Lean.DocString.Links.0.Lean.domainMap" = {
        let v1919_x_1 = boxed(0);
        let v1919_x_2 = nat(16);
        let v1920_x_1 = { let n = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v1919_x_2).to_u64().expect("a replicate count") as usize; obj(lean_obj::LArray::<lean_obj::Obj>::from_vec(vec![v1919_x_1.clone(); n])) };
        let v1920_x_2 = nat(0);
        let v1921_x_1 = ctor(0, [v1920_x_2.clone(), v1920_x_1.clone()], 0).finish();
        let v1917_x_1 = boxed(0);
        let v1916_x_1 = s("Manual.errorExplanation");
        let v1916_x_2 = s("errorExplanation");
        let v1917_x_2 = ctor(0, [v1916_x_2.clone(), v1916_x_1.clone()], 0).finish();
        let v1918_x_1 = ctor(1, [v1917_x_2.clone(), v1917_x_1.clone()], 0).finish();
        let v1914_x_1 = s("Verso.Genre.Manual.section");
        let v1914_x_2 = s("section");
        let v1918_x_2 = ctor(0, [v1914_x_2.clone(), v1914_x_1.clone()], 0).finish();
        let v1921_x_2 = ctor(1, [v1918_x_2.clone(), v1918_x_1.clone()], 0).finish();
        f_l_list_forin_x27_loop_at_00std_dhashmap_internal_raw_u2080_const_insertmany_at_00_private_lean_docstring_links_0_lean_domainmap_spec_0_spec_1_redarg(&v1921_x_2, v1921_x_1.clone())
    } }
}
