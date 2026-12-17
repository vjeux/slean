//! `cargo xtask migrate-types-to-macro <Lean.Module>...` (spec 016 FR68, FR69; DEC-7): moves a
//! Lean module's types out of lean-types' generated views (`src/gen`, `lean_structure!`,
//! `lean_inductive!`, `lean_enum!` and the kind markers' lean-derive attributes) into an ordinary
//! Rust source file at the module's path (`Lean.Message` → `crates/lean-types/src/lean/message.rs`):
//! each structure a `#[lean_struct]` struct, each inductive a `#[lean_enum]` enum, with its
//! instances as `#[derive(Lean..)]`.
//!
//! The migration is mechanical and checked: every field's place in the generated view (object
//! index, scalar offset, shape) must be the one `#[lean_struct]`/`#[lean_enum]` computes from the
//! field's type (lean-layout), and lean-derive's description of each instance must be the one the
//! item macro derives from the fields, or it is written out on the item. It also writes the
//! layout tests (`src/macro_abi_tests.rs`), which build each type's objects through the new
//! constructors and check them against the generated view's places. `cargo xtask abi-gen --safe`
//! then leaves the module to its file (a `#[path]` module in `src/gen`).

use proc_macro2::TokenStream;
use quote::ToTokens;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use syn::parse::{ParseStream, Parser};
use syn::{Attribute, Ident, LitInt, LitStr, Token, Type, braced, bracketed, parenthesized};

pub const USAGE: &str = "  migrate-types-to-macro [--check] [--all | <Lean.Module>...]
      Move Lean modules' lean-types views (e.g. Lean.Message) to #[lean_struct]/#[lean_enum]
      items in crates/lean-types/src/<module path>.rs, each field's place checked against the
      generated view, and write their layout tests (spec 016 FR68). --check reports the modules
      the migration refuses, and why, and writes nothing; --all takes every generated module";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut modules: Vec<String> = args.collect();
    let check = modules.iter().any(|m| m == "--check");
    let all = modules.iter().any(|m| m == "--all");
    modules.retain(|m| m != "--check" && m != "--all");
    if (check || all) && modules.is_empty() {
        modules = gen_modules()?;
    }
    if modules.is_empty() || modules.iter().any(|m| m.starts_with('-')) {
        return Err(format!("usage:\n{USAGE}"));
    }
    if check {
        // The rollout's worklist: every module the migration refuses, and why.
        let mut failed = 0;
        for m in &modules {
            if let Err(e) = plan(m) {
                failed += 1;
                println!("{m}: {e}");
            }
        }
        use std::sync::atomic::Ordering::Relaxed;
        for why in ELIMS_KEPT.lock().map(|k| k.clone()).unwrap_or_default() {
            println!("keeps abi-gen's eliminators: {why}");
        }
        println!(
            "migrate-types-to-macro --check: the derive defines {} functions of parametric types' \
             instances",
            PARAMETRIC_COVERED.load(Relaxed)
        );
        println!(
            "migrate-types-to-macro --check: the derive defines {} eliminators of {} types; {} types \
             keep abi-gen's (skip(Elim))",
            ELIMS_COVERED.load(Relaxed),
            ELIM_TYPES_COVERED.load(Relaxed),
            ELIM_TYPES_KEPT.load(Relaxed)
        );
        println!(
            "migrate-types-to-macro --check: {} of {} modules migrate as they are",
            modules.len() - failed,
            modules.len()
        );
        return Ok(());
    }
    let mut outs = Vec::new();
    let mut sections = Vec::new();
    let mut types = 0;
    for m in &modules {
        let (out, count, tests) = migrate(m)?;
        types += count;
        outs.push(out);
        sections.push((m.clone(), lean_abi_gen::types::module_path(m), tests));
    }
    for chunk in outs.chunks(500) {
        rustfmt(chunk)?;
    }
    write_tests(&sections)?;
    let callers = rewrite_derived_callers(&modules)?;
    println!(
        "migrate-types-to-macro: {} modules ({types} types) moved to crates/lean-types/src, {callers} calls of their derived functions moved to the derive's; now run `cargo xtask abi-gen --safe`",
        modules.len()
    );
    Ok(())
}

/// The runtime a crate's derived functions run on, from that crate (as the port lists name it).
fn derive_rt_of(krate: &str) -> &'static str {
    match krate {
        "slean-init" => "crate::derive_rt::Rt",
        "slean-lean" => "crate::data::derive_rt::Rt",
        _ => "::slean_lean::data::derive_rt::Rt",
    }
}

/// The `.rs` files under `dir`, recursively, but `gen/` directories.
fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "gen") {
                rust_files(&p, out);
            }
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// The generated derived functions, by crate and Rust name: their declaration, and whether they
/// return an object.
type OldFns = std::collections::HashMap<(String, String), (String, bool)>;
/// The derive's functions, by declaration: module path, Rust name, extra generics, whether they
/// return an object.
type NewFns = std::collections::HashMap<String, (String, String, usize, bool)>;

/// [`rewrite_derived_callers`] on one file of crate `krate`: the text, and how many calls moved.
fn rewrite_calls(text: &str, krate: &str, old: &OldFns, new_fns: &NewFns) -> (String, usize) {
    let mut count = 0;
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find("derived::") {
        // The path before `derived::`: which crate's derived module.
        let before = &rest[..i];
        let start = before
            .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
            .map_or(0, |j| j + 1);
        let prefix = &before[start..];
        let target = match prefix.trim_start_matches("::") {
            "crate::" => Some(krate.to_string()),
            "slean_init::" => Some("slean-init".to_string()),
            "slean_lean::" => Some("slean-lean".to_string()),
            _ => None,
        };
        let after = &rest[i + "derived::".len()..];
        let name: String = after
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let hit = target
            .and_then(|t| old.get(&(t, name.clone())))
            .and_then(|(d, old_obj)| new_fns.get(d).map(|n| (n, *old_obj)));
        match hit {
            Some(((rel, rust, extra, new_obj), old_obj)) => {
                out.push_str(&rest[..start]);
                let path = format!(
                    "::lean_types::{rel}::{rust}::<{}{}>",
                    derive_rt_of(krate),
                    ", _".repeat(*extra)
                );
                let tail = &after[name.len()..];
                // A call whose generated function returned an object, of a typed function
                // now: the object of its result, as before.
                let mut args_end = None;
                if old_obj && !new_obj && tail.starts_with('(') {
                    let mut depth = 0i32;
                    for (j, c) in tail.char_indices() {
                        match c {
                            '(' | '[' | '{' => depth += 1,
                            ')' | ']' | '}' => {
                                depth -= 1;
                                if depth == 0 {
                                    args_end = Some(j + 1);
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                match args_end {
                    Some(end) => {
                        out.push_str(&format!(
                            "::lean_obj::Value::into_obj({path}{})",
                            &tail[..end]
                        ));
                        rest = &tail[end..];
                    }
                    None => {
                        out.push_str(&path);
                        rest = tail;
                    }
                }
                count += 1;
            }
            None => {
                out.push_str(&rest[..i + "derived::".len()]);
                rest = after;
            }
        }
    }
    out.push_str(rest);
    (out, count)
}

/// spec 016 FR69: the ports that call a migrated module's derived functions by their generated
/// names (`crate::derived::f`, `slean_init::derived::f`) call the derive's instead,
/// `::lean_types::<module>::<f>::<RT, _ × extra>` (the calling crate's runtime). Returns the
/// number of calls moved.
fn rewrite_derived_callers(modules: &[String]) -> Result<usize, String> {
    use lean_export_abi::derived::DerivedKind;
    // The derive's functions, by declaration.
    let mut new_fns = NewFns::default();
    for m in modules {
        let Some(file) = migrated_file(m) else {
            continue;
        };
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        let rel = lean_abi_gen::types::module_path(m);
        for item in &parsed.items {
            for e in lean_export_abi::derived::exports(item)
                .map_err(|e| format!("{}: {e}", file.display()))?
            {
                if let DerivedKind::Fn { rust, extra } = e.kind {
                    let out = match &e.sig.output {
                        syn::ReturnType::Type(_, t) => t.to_token_stream().to_string(),
                        syn::ReturnType::Default => String::new(),
                    };
                    let obj = out.replace(' ', "").trim_start_matches("::") == "lean_obj::Obj";
                    new_fns.insert(e.lean, (rel.clone(), rust.to_string(), extra, obj));
                }
            }
        }
    }
    let mut old = OldFns::default();
    let crates: Vec<PathBuf> = std::fs::read_dir("crates")
        .map_err(|e| format!("crates: {e}"))?
        .flatten()
        .map(|e| e.path())
        .collect();
    for dir in &crates {
        let krate = dir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let Ok(rd) = std::fs::read_dir(dir.join("src/gen/derived")) else {
            continue;
        };
        for e in rd.flatten() {
            let Ok(text) = std::fs::read_to_string(e.path()) else {
                continue;
            };
            // Each function's doc names its declaration: `/// `Lean.X`...` then `pub fn f`.
            let mut decl: Option<String> = None;
            for (at, line) in text.lines().enumerate() {
                let l = line.trim();
                if let Some(d) = l.strip_prefix("/// `") {
                    decl = d.split('`').next().map(str::to_string);
                } else if let Some(rest) = l.strip_prefix("pub fn ") {
                    let f: String = rest
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_')
                        .collect();
                    // Its signature, up to its body (a `lean_elim!` one ends with `;`: an object).
                    let sig: String = text.lines().skip(at).take(6).collect::<Vec<_>>().join(" ");
                    let sig = sig.split('{').next().unwrap_or_default().replace(' ', "");
                    let obj = sig.ends_with("->lean_obj::Obj") || sig.contains(");");
                    if let Some(d) = decl.take() {
                        old.insert((krate.clone(), f), (d, obj));
                    }
                } else if !l.starts_with("///") && !l.starts_with("#[") {
                    decl = None;
                }
            }
        }
    }
    let mut count = 0;
    for dir in &crates {
        let krate = dir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut files = Vec::new();
        rust_files(&dir.join("src"), &mut files);
        for file in files {
            let Ok(text) = std::fs::read_to_string(&file) else {
                continue;
            };
            if !text.contains("derived::") {
                continue;
            }
            let (out, n) = rewrite_calls(&text, &krate, &old, &new_fns);
            if n > 0 {
                count += n;
                std::fs::write(&file, out).map_err(|e| format!("{}: {e}", file.display()))?;
            }
        }
    }
    Ok(count)
}

/// The file of module `rel` (`lean::message`) under `root`.
fn module_file(root: &Path, rel: &str) -> PathBuf {
    let parts: Vec<&str> = rel
        .split("::")
        .map(|p| p.trim_start_matches("r#"))
        .collect();
    root.join(parts.join("/") + ".rs")
}

/// The hand-written file of a migrated Lean module, if it was migrated (spec 016 FR68):
/// `crates/lean-types/src/<path>.rs`, which `abi-gen --safe` leaves the module to.
pub fn migrated_file(module: &str) -> Option<PathBuf> {
    let rel = lean_abi_gen::types::module_path(module);
    let p = module_file(Path::new("crates/lean-types/src"), &rel);
    p.exists().then_some(p)
}

/// The generated file's text, for items and attributes kept as written.
struct Source {
    text: String,
    /// The byte offset of each line's start.
    lines: Vec<usize>,
}

impl Source {
    fn new(text: String) -> Source {
        let mut lines = vec![0];
        lines.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        Source { text, lines }
    }
    fn byte(&self, lc: proc_macro2::LineColumn) -> usize {
        let start = self.lines[lc.line - 1];
        self.text[start..]
            .char_indices()
            .nth(lc.column)
            .map_or(self.text.len(), |(i, _)| start + i)
    }
    /// The text `span` covers.
    fn slice(&self, span: proc_macro2::Span) -> String {
        self.text[self.byte(span.start())..self.byte(span.end())].to_string()
    }
}

/// spec 016 FR69: the derived declarations of the migrated modules' `#[derive(Lean..)]`
/// (lean-export-abi's `derived`), each with its module's path in lean-types (`lean::message`) and
/// whether it is a function the derive defines (else an instance the swapping crate builds as the
/// closure over its method).
pub fn derived_exports_of_migrated<'a>(
    modules: impl IntoIterator<Item = &'a String>,
) -> Result<std::collections::HashMap<String, (String, bool)>, String> {
    let mut out = std::collections::HashMap::new();
    for m in modules {
        let Some(file) = migrated_file(m) else {
            continue;
        };
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        let rel = lean_abi_gen::types::module_path(m);
        for item in &parsed.items {
            let exports = lean_export_abi::derived::exports(item)
                .map_err(|e| format!("{}: {e}", file.display()))?;
            for e in exports {
                let f = matches!(e.kind, lean_export_abi::derived::DerivedKind::Fn { .. });
                out.insert(e.lean, (rel.clone(), f));
            }
        }
    }
    Ok(out)
}

/// spec 016 FR69: the functions abi-gen's derived pass wrote for a module's derived instances
/// (`src/gen/derived/<module>.rs` of the crate that swaps it), by Lean declaration: whether each
/// argument is borrowed.
type Existing = BTreeMap<String, Vec<bool>>;

/// The eliminators among them, by declaration: the arms of a `lean_elim!` table per constructor
/// tag (`None`: the default arm), each the values passed to the continuation (`o0`, `s u8 0`,
/// `b u64 u64 8`, `u 0`) or `k`/`unreachable`; `None` for a straight-line translation.
type ElimTables = BTreeMap<String, Option<Vec<(Option<usize>, Vec<String>)>>>;

/// A `lean_elim!` invocation's declaration, argument borrows and arms.
fn parse_elim_macro(tokens: proc_macro2::TokenStream) -> Option<(String, Vec<bool>, ElimArms)> {
    let text = tokens.to_string();
    let doc = text.split("\"").nth(1)?;
    let decl = doc.trim().strip_prefix('`')?.split('`').next()?.to_string();
    let sig_start = text.find("pub fn")?;
    let params_start = sig_start + text[sig_start..].find('(')?;
    let params_end = params_start + text[params_start..].find(')')?;
    let borrows = text[params_start + 1..params_end]
        .split(',')
        .filter(|p| !p.trim().is_empty())
        .map(|p| {
            p.split(':')
                .nth(1)
                .is_some_and(|t| t.trim().starts_with('&'))
        })
        .collect();
    // The `case` line after the signature (the doc names `case` too).
    let arms_start = params_end + text[params_end..].find("case")?;
    let arms_text = &text[arms_start..];
    let arms_text = &arms_text[arms_text.find(';')? + 1..];
    let mut arms = Vec::new();
    let mut rest = arms_text.trim();
    while !rest.is_empty() {
        let (tag, after) = rest.split_once("=>")?;
        let tag = tag.trim();
        let tag = if tag == "_" {
            None
        } else {
            Some(tag.parse().ok()?)
        };
        let after = after.trim_start();
        let (vals, next) = if let Some(r) = after.strip_prefix('(') {
            let mut depth = 1;
            let mut end = 0;
            for (i, ch) in r.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            end = i;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let inner = &r[..end];
            let vals: Vec<String> = if inner.contains('[') {
                inner
                    .split('[')
                    .skip(1)
                    .map(|v| {
                        v.split(']')
                            .next()
                            .unwrap_or_default()
                            .split_whitespace()
                            .collect::<Vec<_>>()
                            .join(" ")
                    })
                    .collect()
            } else {
                inner
                    .split(',')
                    .map(str::trim)
                    .filter(|v| !v.is_empty())
                    .map(|v| format!("o {v}"))
                    .collect()
            };
            (vals, &r[end + 1..])
        } else {
            let word: String = after
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let n = word.len();
            (vec![word], &after[n..])
        };
        arms.push((tag, vals));
        rest = next.trim_start().trim_start_matches(',').trim_start();
    }
    Some((decl, borrows, arms))
}

/// Whether `decl` is an eliminator (`T.c.elim`, `T.ctorElim`; a hygienic type's macro scopes
/// come last).
fn is_elim_decl(decl: &str) -> bool {
    let d = decl.split("._@.").next().unwrap_or(decl);
    d.ends_with(".elim") || d.ends_with(".ctorElim")
}

/// The arms of one eliminator table.
type ElimArms = Vec<(Option<usize>, Vec<String>)>;

fn existing_derived(module: &str) -> Result<(Existing, ElimTables), String> {
    let name: String = module
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                '_'
            }
        })
        .collect();
    let mut out = Existing::new();
    let mut elims = ElimTables::new();
    let Ok(rd) = std::fs::read_dir("crates") else {
        return Ok((out, elims));
    };
    for e in rd.flatten() {
        let p = e.path().join(format!("src/gen/derived/{name}.rs"));
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let file = syn::parse_file(&text).map_err(|e| format!("{}: {e}", p.display()))?;
        let mut items: Vec<syn::Item> = Vec::new();
        for it in file.items {
            match it {
                // The functions sit in `lean_types::lean_items! { .. }`.
                syn::Item::Macro(m)
                    if m.mac
                        .path
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == "lean_items") =>
                {
                    let f: syn::File = syn::parse2(m.mac.tokens.clone())
                        .map_err(|e| format!("{}: {e}", p.display()))?;
                    items.extend(f.items);
                }
                it => items.push(it),
            }
        }
        for it in items {
            let f = match it {
                syn::Item::Fn(f) => f,
                syn::Item::Macro(m)
                    if m.mac
                        .path
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == "lean_elim") =>
                {
                    if let Some((decl, borrows, arms)) = parse_elim_macro(m.mac.tokens.clone()) {
                        out.insert(decl.clone(), borrows);
                        elims.insert(decl, Some(arms));
                    }
                    continue;
                }
                _ => continue,
            };
            let doc = doc_text(&f.attrs);
            let Some(decl) = doc.strip_prefix('`').and_then(|d| d.split('`').next()) else {
                continue;
            };
            let borrows = f
                .sig
                .inputs
                .iter()
                .map(|a| matches!(a, syn::FnArg::Typed(t) if matches!(*t.ty, Type::Reference(_))))
                .collect();
            if is_elim_decl(decl) {
                elims.insert(decl.to_string(), None);
            }
            out.insert(decl.to_string(), borrows);
        }
    }
    Ok((out, elims))
}

/// The item's text with the `#[lean(..)]` export options its derived instances need to export
/// what abi-gen's derived pass exported (`existing`): an instance's own name, how a method takes
/// its value, a class left to its crate (not exported there), an instance that is no constant.
fn with_export_overrides(
    item: String,
    existing: &Existing,
    elim_tables: &ElimTables,
) -> Result<String, String> {
    const CLASSES: &[(&str, &str)] = &[
        ("BEq", "beq"),
        ("Hashable", "hash"),
        ("Repr", "repr"),
        ("ToJson", "toJson"),
        ("FromJson", "fromJson"),
        ("Inhabited", "default"),
        ("Ord", "ord"),
        ("DecidableEq", "decEq"),
    ];
    let parse = |t: &str| -> Result<syn::Item, String> {
        syn::parse_str(t).map_err(|e| format!("migrated item: {e}: {t}"))
    };
    let exports = |t: &str| -> Result<Vec<lean_export_abi::derived::DerivedExport>, String> {
        lean_export_abi::derived::exports(&parse(t)?).map_err(|e| e.to_string())
    };
    let first = exports(&item)?;
    if first.is_empty() {
        return Ok(item);
    }
    // A parametric type's methods take its type parameters' instances first (stage 3c).
    let k = match parse(&item)? {
        syn::Item::Struct(s) => s.generics.type_params().count(),
        syn::Item::Enum(e) => e.generics.type_params().count(),
        _ => 0,
    };
    let is_ref =
        |a: &syn::FnArg| matches!(a, syn::FnArg::Typed(t) if matches!(*t.ty, Type::Reference(_)));
    let mut opts: Vec<String> = Vec::new();
    for (class, method) in CLASSES {
        // The derive's default method for this class, if the item derives it.
        let suffix = format!(".{method}");
        let Some(dflt) = first.iter().find(|e| {
            e.lean.ends_with(&suffix)
                && e.lean[..e.lean.len() - suffix.len()]
                    .rsplit('.')
                    .next()
                    .is_some_and(|i| i.starts_with(&format!("inst{class}")))
        }) else {
            continue;
        };
        let dinst = dflt.lean[..dflt.lean.len() - suffix.len()].to_string();
        let last = dinst.rsplit('.').next().unwrap_or_default().to_string();
        let decl = if existing.contains_key(&dflt.lean) {
            dflt.lean.clone()
        } else {
            // A numbered or private instance of the same name.
            let cands: Vec<&String> = existing
                .keys()
                .filter(|d| {
                    d.ends_with(&suffix)
                        && d[..d.len() - suffix.len()]
                            .rsplit('.')
                            .next()
                            .is_some_and(|i| i == last || i.starts_with(&format!("{last}_")))
                })
                .collect();
            match cands.as_slice() {
                [d] => {
                    opts.push(format!(
                        "inst({class} = {:?})",
                        &d[..d.len() - suffix.len()]
                    ));
                    (*d).clone()
                }
                _ => {
                    // abi-gen exports no such instance (hand-ported, or its module unswapped).
                    opts.push(format!("skip({class})"));
                    continue;
                }
            }
        };
        let inst = decl[..decl.len() - suffix.len()].to_string();
        let arity = match *class {
            "BEq" | "Ord" | "DecidableEq" | "Repr" => 2,
            "Inhabited" => 0,
            _ => 1,
        };
        if k > 0 {
            // `Inhabited`'s instance is the derive's when it takes just the instances; the other
            // classes' instances (closures over the method) are abi-gen's.
            if *class == "Inhabited" && existing.get(&inst).is_none_or(|b| b.len() != k) {
                opts.push(format!("no_inst({class})"));
            }
            match existing.get(&decl) {
                // Another arity: value parameters, or a parameter without an instance.
                Some(had) if had.len() != k + arity => opts.push(format!("skip({class})")),
                Some(had) => {
                    if let (Some(&h), Some(o)) = (had.get(k), dflt.sig.inputs.iter().nth(k))
                        && h != is_ref(o)
                    {
                        opts.push(format!("{}({class})", if h { "borrowed" } else { "owned" }));
                    }
                }
                None => opts.push(format!("skip({class})")),
            }
            continue;
        }
        // An instance that is no constant (none, or over the type's value parameters: abi-gen
        // translates those from the IR) is not the derive's.
        if existing.get(&inst).is_none_or(|b| !b.is_empty()) && *class != "DecidableEq" {
            opts.push(format!("no_inst({class})"));
        }
        // The type's value parameters the method takes first (LCNF's `pu : Purity`).
        let had_arity = existing.get(&decl).map_or(arity, Vec::len);
        let extra = had_arity.saturating_sub(arity);
        if extra > 0 {
            opts.push(format!("extra({class} = {extra})"));
        }
        // How the method takes its value: its first argument after those (`fromJson?`'s Json).
        if let (Some(had), Some(ours)) = (
            existing.get(&decl).and_then(|b| b.get(extra).copied()),
            dflt.sig
                .inputs
                .first()
                .map(|a| matches!(a, syn::FnArg::Typed(t) if matches!(*t.ty, Type::Reference(_)))),
        ) && had != ours
            && dflt.args.reprs.is_empty()
        {
            opts.push(format!(
                "{}({class})",
                if had { "borrowed" } else { "owned" }
            ));
        }
    }
    // The eliminators: abi-gen's must all be there with the derive's arguments (an indexed
    // family's take its indices too), take the value as the derive's do (else `borrowed(Elim)`)
    // and pass the continuation the constructors' fields as the derive's table does (else they
    // stay abi-gen's: `skip(Elim)`).
    let is_elim = is_elim_decl;
    let ours: Vec<&lean_export_abi::derived::DerivedExport> =
        first.iter().filter(|e| is_elim(&e.lean)).collect();
    if !ours.is_empty() {
        let table = elim_table(&parse(&item)?)?;
        let value_borrowed = |e: &lean_export_abi::derived::DerivedExport| {
            // The value: `x_2` of `.elim`, `x_3` of `.ctorElim` (after its index).
            let i = usize::from(e.lean.ends_with(".ctorElim"));
            existing.get(&e.lean).and_then(|b| b.get(i).copied())
        };
        let enumeration = ours
            .iter()
            .all(|e| e.body.to_string().contains("as_obj (x_"));
        // An indexed family's take its indices too: those stay abi-gen's.
        let fits = ours.iter().all(|e| {
            existing
                .get(&e.lean)
                .is_some_and(|b| b.len() == e.sig.inputs.len())
                && match elim_tables.get(&e.lean) {
                    // A straight-line translation: an enumeration's returns its continuation; an
                    // inductive's is the same function with its `case` folded (its constructors'
                    // fields alike), which the tables above check the derive's rule against.
                    Some(None) => true,
                    Some(Some(arms)) => !enumeration && arms_match(arms, &table),
                    None => false,
                }
        });
        use std::sync::atomic::Ordering::Relaxed;
        if !fits {
            // Why, for `--check`'s worklist: the first eliminator that differs.
            for e in &ours {
                let why = match (existing.get(&e.lean), elim_tables.get(&e.lean)) {
                    (None, _) => "abi-gen writes no such function".to_string(),
                    (Some(b), _) if b.len() != e.sig.inputs.len() => {
                        format!("abi-gen's takes {} arguments (an indexed family)", b.len())
                    }
                    (_, Some(Some(arms))) if enumeration || !arms_match(arms, &table) => {
                        format!("abi-gen's table {arms:?}, the derive's {table:?}")
                    }
                    _ => continue,
                };
                if let Ok(mut kept) = ELIMS_KEPT.lock() {
                    kept.push(format!("{}: {why}", e.lean));
                }
                break;
            }
        }
        if !fits {
            opts.push("skip(Elim)".to_string());
            ELIM_TYPES_KEPT.fetch_add(1, Relaxed);
        } else {
            if !enumeration && ours.iter().any(|e| value_borrowed(e) == Some(true)) {
                opts.push("borrowed(Elim)".to_string());
            }
            ELIMS_COVERED.fetch_add(ours.len(), Relaxed);
            ELIM_TYPES_COVERED.fetch_add(1, Relaxed);
        }
    }
    let out = if opts.is_empty() {
        item
    } else {
        // After the `#[derive(..)]` line, else after the macro's.
        let line = format!("#[lean({})]\n", opts.join(", "));
        let at = item
            .find("#[derive(")
            .or_else(|| item.find("#[lean_obj::lean_enum("))
            .and_then(|i| item[i..].find('\n').map(|j| i + j + 1))
            .ok_or("an item with exports has a derive or a macro")?;
        format!("{}{line}{}", &item[..at], &item[at..])
    };
    // The options must give abi-gen's exports exactly.
    for e in exports(&out)? {
        if k > 0 && !is_elim_decl(&e.lean) {
            PARAMETRIC_COVERED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        let ours: Vec<bool> = e
            .sig
            .inputs
            .iter()
            .map(|a| matches!(a, syn::FnArg::Typed(t) if matches!(*t.ty, Type::Reference(_))))
            .collect();
        match existing.get(&e.lean) {
            Some(had) if *had == ours => {}
            Some(had) => {
                return Err(format!(
                    "{}: abi-gen's function borrows {had:?}, the derive's {ours:?}",
                    e.lean
                ));
            }
            None => return Err(format!("{}: abi-gen exported no such function", e.lean)),
        }
    }
    Ok(out)
}

/// `--check`'s counts of the eliminators the derive defines and of the types that keep abi-gen's.
static ELIMS_COVERED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static ELIM_TYPES_COVERED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static ELIM_TYPES_KEPT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static ELIMS_KEPT: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
/// `--check`'s count of the derived functions of parametric types the derive defines.
static PARAMETRIC_COVERED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The values the derive's eliminators pass each constructor's continuation, by tag, as
/// [`ElimTables`] spells them (`k` for a nullary constructor).
fn elim_table(item: &syn::Item) -> Result<Vec<Vec<String>>, String> {
    use lean_export_abi::derived::{ElimVal, elim_vals};
    let syn::Item::Enum(e) = item else {
        return Ok(Vec::new());
    };
    e.variants
        .iter()
        .map(|v| {
            let vals = elim_vals(&v.fields).map_err(|e| e.to_string())?;
            Ok(if vals.is_empty() {
                vec!["k".to_string()]
            } else {
                vals.iter()
                    .map(|v| match v {
                        ElimVal::Obj(i) => format!("o {i}"),
                        ElimVal::Small(acc, off) => format!("s {acc} {off}"),
                        ElimVal::Boxed(t, off) => format!("b {t} {t} {off}"),
                        ElimVal::USize(i) => format!("u {i}"),
                    })
                    .collect()
            })
        })
        .collect()
}

/// Whether a `lean_elim!` table's arms give every tag the derive's values.
fn arms_match(arms: &[(Option<usize>, Vec<String>)], ours: &[Vec<String>]) -> bool {
    ours.iter().enumerate().all(|(tag, vals)| {
        let arm = arms
            .iter()
            .find(|(t, _)| *t == Some(tag))
            .or_else(|| arms.iter().find(|(t, _)| t.is_none()));
        arm.is_some_and(|(_, v)| v == vals)
    })
}

/// A field's place in a generated view.
#[derive(Clone, Debug, PartialEq)]
enum Place {
    Obj(usize),
    Bool(usize),
    /// An enumeration stored as `repr` (`u8`).
    Enm(String, usize),
    /// A Rust scalar read with accessor `acc`.
    Scalar(String, usize),
    USize(usize, usize),
}

struct DslField {
    lean: String,
    ident: Ident,
    ty: Type,
    place: Place,
}

struct DslStruct {
    lean: String,
    name: Ident,
    view: Ident,
    api: Ident,
    gs: Vec<Ident>,
    tag: usize,
    shape: (usize, usize),
    ctor: String,
    fields: Vec<DslField>,
}

struct DslCtor {
    full: String,
    variant: Ident,
    func: Ident,
    tag: usize,
    /// `None` for a boxed (nullary) constructor.
    shape: Option<(usize, usize)>,
    fields: Vec<DslField>,
}

struct DslInductive {
    lean: String,
    name: Ident,
    view: Ident,
    api: Ident,
    gs: Vec<Ident>,
    ctors: Vec<DslCtor>,
}

struct DslEnum {
    lean: String,
    name: Ident,
    repr: Ident,
    attrs: Vec<Attribute>,
    ctors: Vec<(String, Ident, usize)>,
}

struct Trivial {
    lean: String,
    name: Ident,
    gs: Vec<Ident>,
    field: Ident,
    lean_field: String,
    ty: Type,
    ctor: String,
}

enum Ty {
    Struct(DslStruct),
    Inductive(DslInductive),
    Enum(DslEnum),
    Trivial(Trivial),
    /// Any other item of the module, kept as written (`impl lean_obj::HashEq for kinds::X`).
    Other(String),
}

fn kw(input: ParseStream, k: &str) -> syn::Result<()> {
    let id: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    if id != k {
        return Err(syn::Error::new(id.span(), format!("expected `{k}`")));
    }
    Ok(())
}

fn lit_usize(input: ParseStream) -> syn::Result<usize> {
    input.parse::<LitInt>()?.base10_parse()
}

fn gens(input: ParseStream) -> syn::Result<Vec<Ident>> {
    let c;
    bracketed!(c in input);
    let p = syn::punctuated::Punctuated::<Ident, Token![,]>::parse_terminated(&c)?;
    Ok(p.into_iter().collect())
}

/// `obj(T, i)`, `bool(acc, off)`, `enm(F, R, acc, off)`, `scalar(F, acc, off)`, `usize(i, b)`.
fn field_kind(input: ParseStream) -> syn::Result<(Type, Place)> {
    let k: Ident = input.call(syn::ext::IdentExt::parse_any)?;
    let c;
    parenthesized!(c in input);
    let r = match k.to_string().as_str() {
        "obj" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            (t, Place::Obj(lit_usize(&c)?))
        }
        "bool" => {
            let _acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            (syn::parse_quote!(bool), Place::Bool(lit_usize(&c)?))
        }
        "enm" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let r: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let _acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            let r = r.to_token_stream().to_string();
            (t, Place::Enm(r, lit_usize(&c)?))
        }
        "scalar" => {
            let t: Type = c.parse()?;
            c.parse::<Token![,]>()?;
            let acc: Ident = c.parse()?;
            c.parse::<Token![,]>()?;
            (t, Place::Scalar(acc.to_string(), lit_usize(&c)?))
        }
        "usize" => {
            let i = lit_usize(&c)?;
            c.parse::<Token![,]>()?;
            (syn::parse_quote!(usize), Place::USize(i, lit_usize(&c)?))
        }
        _ => {
            return Err(syn::Error::new(
                k.span(),
                "a field kind #[lean_struct] does not model",
            ));
        }
    };
    Ok(r)
}

fn parse_structure(input: ParseStream) -> syn::Result<DslStruct> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let view: Ident = input.parse()?;
    let api: Ident = input.parse()?;
    let gs = gens(input)?;
    kw(input, "tag")?;
    let tag = lit_usize(input)?;
    kw(input, "shape")?;
    let c;
    parenthesized!(c in input);
    let no = lit_usize(&c)?;
    c.parse::<Token![,]>()?;
    let ss = lit_usize(&c)?;
    kw(input, "mk")?;
    let ctor = input.parse::<LitStr>()?.value();
    let mk;
    bracketed!(mk in input);
    let _: TokenStream = mk.parse()?;
    let body;
    braced!(body in input);
    let mut fields = Vec::new();
    while !body.is_empty() {
        let flean = body.parse::<LitStr>()?.value();
        let ident: Ident = body.call(syn::ext::IdentExt::parse_any)?;
        body.parse::<Token![:]>()?;
        let (ty, place) = field_kind(&body)?;
        // `with with_f`, `update update_f i`: the generated subset of what the macro emits.
        while !body.peek(Token![;]) {
            let _: proc_macro2::TokenTree = body.parse()?;
        }
        body.parse::<Token![;]>()?;
        fields.push(DslField {
            lean: flean,
            ident,
            ty,
            place,
        });
    }
    Ok(DslStruct {
        lean,
        name,
        view,
        api,
        gs,
        tag,
        shape: (no, ss),
        ctor,
        fields,
    })
}

fn parse_inductive(input: ParseStream) -> syn::Result<DslInductive> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let view: Ident = input.parse()?;
    let api: Ident = input.parse()?;
    let gs = gens(input)?;
    let mut ctors = Vec::new();
    kw(input, "boxed")?;
    let b;
    braced!(b in input);
    while !b.is_empty() {
        let full = b.parse::<LitStr>()?.value();
        let variant: Ident = b.parse()?;
        let func: Ident = b.call(syn::ext::IdentExt::parse_any)?;
        let tag = lit_usize(&b)?;
        b.parse::<Token![;]>()?;
        ctors.push(DslCtor {
            full,
            variant,
            func,
            tag,
            shape: None,
            fields: Vec::new(),
        });
    }
    kw(input, "units")?;
    let u;
    braced!(u in input);
    if !u.is_empty() {
        return Err(u.error("scalar-only constructors (`units`) are not modelled"));
    }
    kw(input, "objs")?;
    let o;
    braced!(o in input);
    while !o.is_empty() {
        let full = o.parse::<LitStr>()?.value();
        let variant: Ident = o.parse()?;
        let func: Ident = o.call(syn::ext::IdentExt::parse_any)?;
        let tag = lit_usize(&o)?;
        kw(&o, "shape")?;
        let c;
        parenthesized!(c in o);
        let no = lit_usize(&c)?;
        c.parse::<Token![,]>()?;
        let ss = lit_usize(&c)?;
        let fs;
        braced!(fs in o);
        let mut fields = Vec::new();
        while !fs.is_empty() {
            let flean = fs.parse::<LitStr>()?.value();
            let ident: Ident = fs.call(syn::ext::IdentExt::parse_any)?;
            fs.parse::<Token![:]>()?;
            let (ty, place) = field_kind(&fs)?;
            fs.parse::<Token![;]>()?;
            fields.push(DslField {
                lean: flean,
                ident,
                ty,
                place,
            });
        }
        let mk;
        bracketed!(mk in o);
        let _: TokenStream = mk.parse()?;
        o.parse::<Token![;]>()?;
        ctors.push(DslCtor {
            full,
            variant,
            func,
            tag,
            shape: Some((no, ss)),
            fields,
        });
    }
    ctors.sort_by_key(|c| c.tag);
    Ok(DslInductive {
        lean,
        name,
        view,
        api,
        gs,
        ctors,
    })
}

fn parse_enum(input: ParseStream) -> syn::Result<DslEnum> {
    let lean = input.parse::<LitStr>()?.value();
    let name: Ident = input.parse()?;
    let repr: Ident = input.parse()?;
    let attrs = input.call(Attribute::parse_outer)?;
    let b;
    braced!(b in input);
    let mut ctors = Vec::new();
    while !b.is_empty() {
        let full = b.parse::<LitStr>()?.value();
        let v: Ident = b.parse()?;
        b.parse::<Token![=]>()?;
        let i = lit_usize(&b)?;
        let _vattrs = b.call(Attribute::parse_outer)?;
        b.parse::<Token![;]>()?;
        ctors.push((full, v, i));
    }
    Ok(DslEnum {
        lean,
        name,
        repr,
        attrs,
        ctors,
    })
}

/// The doc comment text of `attrs`, joined.
fn doc_text(attrs: &[Attribute]) -> String {
    attrs
        .iter()
        .filter_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) if nv.path.is_ident("doc") => match &nv.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => Some(s.value().trim().to_string()),
                _ => None,
            },
            _ => None,
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn generic_idents(g: &syn::Generics) -> Vec<Ident> {
    g.type_params().map(|t| t.ident.clone()).collect()
}

/// `file_name` → `fileName` (lean-obj-macros' default Lean name of a field).
fn lower_camel(rust: &str) -> String {
    let rust = rust.strip_prefix("r#").unwrap_or(rust);
    let mut out = String::new();
    let mut up = false;
    for (i, c) in rust.chars().enumerate() {
        if c == '_' && i > 0 {
            up = true;
        } else if up {
            out.extend(c.to_uppercase());
            up = false;
        } else {
            out.push(c);
        }
    }
    out
}

/// The full name of constructor `short` of type `lean`, macro scopes last (lean-obj-macros'
/// `ctor_full`).
fn ctor_full(lean: &str, short: &str) -> String {
    match lean.split_once("._@.") {
        Some((base, scopes)) => format!("{base}.{short}._@.{scopes}"),
        None => format!("{lean}.{short}"),
    }
}

/// The last component of constructor `full` of type `lean` (`ctor_full`'s inverse).
fn ctor_short(lean: &str, full: &str) -> Option<String> {
    match lean.split_once("._@.") {
        Some((base, scopes)) => full
            .strip_prefix(&format!("{base}."))?
            .strip_suffix(&format!("._@.{scopes}"))
            .map(str::to_string),
        None => full.strip_prefix(&format!("{lean}.")).map(str::to_string),
    }
    .filter(|s| !s.is_empty() && !s.contains('.'))
}

/// `OfGoal` → `ofGoal` (the default Lean constructor name of a variant).
fn lower_first(v: &str) -> String {
    let mut cs = v.chars();
    match cs.next() {
        Some(c) => c.to_lowercase().chain(cs).collect(),
        None => String::new(),
    }
}

/// `ofGoal` → `of_goal` (the default constructor function), as lean-obj-macros computes it.
fn snake_fn(lean_ctor: &str) -> String {
    let mut s = String::new();
    for (i, c) in lean_ctor.chars().enumerate() {
        if c.is_uppercase() {
            if i > 0 {
                s.push('_');
            }
            s.extend(c.to_lowercase());
        } else {
            s.push(c);
        }
    }
    let s = s.replace(['?', '!', '\''], "");
    if syn::parse_str::<Ident>(&s).is_ok() {
        s
    } else {
        format!("r#{s}")
    }
}

/// The store lean-obj-macros gives a field of type `ty` (`None`: an object), mirroring
/// `lean_struct::store_of` without `#[lean(scalar = ..)]`.
fn prim_store(ty: &Type) -> Option<lean_layout::FieldKind> {
    use lean_layout::FieldKind;
    let Type::Path(p) = ty else { return None };
    let id = p.path.get_ident()?.to_string();
    Some(match id.as_str() {
        "bool" | "u8" | "i8" => FieldKind::Scalar(1),
        "u16" | "i16" => FieldKind::Scalar(2),
        "u32" | "i32" | "f32" => FieldKind::Scalar(4),
        "u64" | "i64" | "f64" => FieldKind::Scalar(8),
        "usize" | "isize" => FieldKind::USize,
        _ => return None,
    })
}

fn repr_size(r: &str) -> Option<u8> {
    Some(match r {
        "u8" => 1,
        "u16" => 2,
        "u32" => 4,
        "u64" => 8,
        _ => return None,
    })
}

/// Checks that lean-layout, from the fields' types, puts every field where the generated view
/// does, with the view's shape.
fn check_layout(
    what: &str,
    fields: &[DslField],
    shape: (usize, usize),
) -> Result<lean_layout::Layout, String> {
    use lean_layout::{FieldKind, Place as P};
    let mut kinds = Vec::new();
    for f in fields {
        let derived = prim_store(&f.ty);
        let k = match &f.place {
            Place::Obj(_) => {
                if derived.is_some() {
                    return Err(format!(
                        "{what}.{}: an object field of a scalar type",
                        f.lean
                    ));
                }
                FieldKind::Object
            }
            Place::Enm(r, _) => {
                if derived.is_some() {
                    return Err(format!(
                        "{what}.{}: an enumeration of a scalar type",
                        f.lean
                    ));
                }
                FieldKind::Scalar(repr_size(r).ok_or(format!("{what}.{}: repr {r}", f.lean))?)
            }
            Place::Bool(_) | Place::Scalar(..) | Place::USize(..) => {
                derived.ok_or(format!("{what}.{}: a scalar of a non-scalar type", f.lean))?
            }
        };
        kinds.push(k);
    }
    let l = lean_layout::layout(&kinds).map_err(|e| format!("{what}: {e}"))?;
    if (l.num_objs, l.scalar_size) != shape {
        return Err(format!(
            "{what}: the view's shape is {shape:?}, lean-layout's ({}, {})",
            l.num_objs, l.scalar_size
        ));
    }
    for (f, p) in fields.iter().zip(&l.places) {
        let ok = match (&f.place, p) {
            (Place::Obj(i), P::Object(j)) => i == j,
            (Place::Bool(o), P::Scalar { size: 1, offset }) => o == offset,
            (Place::Enm(_, o), P::Scalar { offset, .. }) => o == offset,
            (Place::Scalar(_, o), P::Scalar { offset, .. }) => o == offset,
            (Place::USize(i, b), P::USize { index, byte }) => i == index && b == byte,
            _ => false,
        };
        if !ok {
            return Err(format!(
                "{what}.{}: the view's place {:?}, lean-layout's {p:?}",
                f.lean, f.place
            ));
        }
    }
    Ok(l)
}

/// Token text, normalized (`quote`'s spacing), with module prefix `pre` (`crate::lean::message::`)
/// dropped.
fn norm(s: &str, pre: &str) -> String {
    let t: TokenStream = s.parse().unwrap_or_default();
    let p: TokenStream = pre.trim_end_matches("::").parse().unwrap_or_default();
    let pre_n = format!("{} :: ", p);
    t.to_string().replace(&pre_n, "")
}

/// Shortens paths into the module itself (`crate::lean::message::X` → `X`).
/// Shortens paths to the module's own items (`crate::lean::message::X` → `X`), not to its child
/// modules' (`crate::lean::elab::app::Y` stays: the migrated items do not see the children).
fn short(s: &str, pre: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find(pre) {
        out.push_str(&rest[..i]);
        let after = &rest[i + pre.len()..];
        let ident = after
            .char_indices()
            .find(|(k, c)| !(c.is_alphanumeric() || *c == '_' || (*k == 1 && *c == '#')))
            .map_or(after.len(), |(k, _)| k);
        if after[ident..].starts_with("::") {
            out.push_str(pre);
        }
        out.push_str(&after[..ident]);
        rest = &after[ident..];
    }
    out.push_str(rest);
    out
}

fn ty_text(t: &Type, pre: &str) -> String {
    short(&tokens_text(t.to_token_stream()), pre)
}

/// Tokens as Rust source text (prettyplease-free: rustfmt formats the file afterwards).
fn tokens_text(t: TokenStream) -> String {
    let s = t.to_string();
    // `quote` spaces every token; rustfmt joins most, these not.
    s.replace(" :: ", "::")
        .replace(":: ", "::")
        .replace(" < ", "<")
        .replace("< ", "<")
        .replace(" >", ">")
        .replace(" ,", ",")
        .replace("& ", "&")
        .replace(" (", "(")
        .replace("( ", "(")
        .replace(" )", ")")
}

/// lean-derive's derive names → the `Lean*` names `#[lean_struct]`/`#[lean_enum]` take.
fn derive_name(p: &str) -> Option<&'static str> {
    Some(match p.trim().trim_start_matches("lean_derive ::").trim() {
        "BEq" => "LeanBEq",
        "Hashable" => "LeanHashable",
        "Repr" => "LeanRepr",
        "ToJson" => "LeanToJson",
        "FromJson" => "LeanFromJson",
        "Inhabited" => "LeanInhabited",
        "Ord" => "LeanOrd",
        "DecidableEq" => "LeanDecidableEq",
        "LeanConfig" => "LeanConfig",
        "RpcEncodable" => "LeanRpcEncodable",
        _ => return None,
    })
}

/// A kind marker's derives and lean-derive items.
#[derive(Default)]
struct Marker {
    derives: Vec<&'static str>,
    /// `(kind, item tokens, attribute source)` of each `#[lean(..)]`, the type item
    /// (`name = ..`) left out.
    items: Vec<(String, String, String)>,
    /// The type item's kind (`structure`, `inductive`, `trivial`).
    kind: Option<String>,
}

fn marker_of(attrs: &[Attribute], src: &Source) -> Result<Marker, String> {
    let mut m = Marker::default();
    for a in attrs {
        if a.path().is_ident("derive") {
            let list = a.meta.require_list().map_err(|e| e.to_string())?;
            for p in list.tokens.to_string().split(',') {
                if p.trim().is_empty() {
                    continue;
                }
                m.derives
                    .push(derive_name(p).ok_or(format!("unknown derive {p}"))?);
            }
        } else if a.path().is_ident("lean") {
            let list = a.meta.require_list().map_err(|e| e.to_string())?;
            let text = list.tokens.to_string();
            let k = text
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .next()
                .unwrap_or_default()
                .to_string();
            if k == "name" {
                m.kind = text.rsplit(',').next().map(|s| s.trim().to_string());
            } else {
                m.items
                    .push((k, text, src.slice(syn::spanned::Spanned::span(a))));
            }
        }
    }
    Ok(m)
}

/// Which item kinds lean-derive's derives read (lean-obj-macros' `lean_derive.rs` derives each
/// of them for exactly these).
fn wants(derives: &[&str], kind: &str) -> bool {
    let users: &[&str] = match kind {
        "field" => &[
            "LeanToJson",
            "LeanFromJson",
            "LeanConfig",
            "LeanRpcEncodable",
        ],
        "mk" => &["LeanFromJson", "LeanRpcEncodable"],
        "raw" => &["LeanBEq", "LeanHashable", "LeanDecidableEq", "LeanOrd"],
        "reprfield" | "reprctor" => &["LeanRepr"],
        "ctor" => &[
            "LeanToJson",
            "LeanFromJson",
            "LeanHashable",
            "LeanBEq",
            "LeanConfig",
            "LeanDecidableEq",
            "LeanOrd",
            "LeanRpcEncodable",
        ],
        _ => return false,
    };
    derives.iter().any(|d| users.contains(d))
}

/// The `#[derive(..)]` line and the `#[lean(..)]` items an item must state: lean-derive items of a
/// kind the macro derives are left out when equal to the derived ones (`derived`, as abi-gen wrote
/// them), written out otherwise; lean-derive's other items pass through.
fn derive_lines(
    what: &str,
    m: &Marker,
    derived: &BTreeMap<&str, Vec<String>>,
    pre: &str,
) -> Result<String, String> {
    if m.derives.is_empty() {
        if !m.items.is_empty() {
            return Err(format!("{what}: lean-derive items without a derive"));
        }
        return Ok(String::new());
    }
    let mut out = format!("#[derive({})]\n", m.derives.join(", "));
    let mut by_kind: BTreeMap<&str, Vec<(&String, &String)>> = BTreeMap::new();
    for (k, t, a) in &m.items {
        by_kind.entry(k.as_str()).or_default().push((t, a));
    }
    let described = ["field", "mk", "raw", "reprfield", "ctor", "reprctor"];
    for (k, _, a) in &m.items {
        if described.contains(&k.as_str()) {
            continue;
        }
        let _ = writeln!(out, "{}", short(a, pre));
    }
    for k in described {
        let given = by_kind.get(k).cloned().unwrap_or_default();
        if !wants(&m.derives, k) {
            continue;
        }
        let ours = derived.get(k).cloned().unwrap_or_default();
        let same = given.len() == ours.len()
            && given
                .iter()
                .zip(&ours)
                .all(|((g, _), o)| norm(g, pre) == norm(o, pre));
        if same {
            continue;
        }
        if given.is_empty() {
            return Err(format!(
                "{what}: the derives read `{k}` items abi-gen did not write"
            ));
        }
        for (_, a) in given {
            let _ = writeln!(out, "{}", short(a, pre));
        }
    }
    Ok(out)
}

fn gparams(gs: &[Ident]) -> String {
    if gs.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            gs.iter()
                .map(|g| g.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

/// One field line of a struct or a struct-like variant, with its `#[lean(..)]`.
fn field_line(f: &DslField, pre: &str) -> String {
    let mut opts = Vec::new();
    if f.lean != lower_camel(&f.ident.to_string()) {
        opts.push(format!("{:?}", f.lean));
    }
    if let Place::Enm(r, _) = &f.place {
        opts.push(format!("scalar = {r}"));
    }
    let attr = if opts.is_empty() {
        String::new()
    } else {
        format!("#[lean({})] ", opts.join(", "))
    };
    format!("{attr}{}: {},", f.ident, ty_text(&f.ty, pre))
}

/// The Lean modules of lean-types' generated views (their `//! Lean module `M`.` lines).
fn gen_modules() -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut stack = vec![PathBuf::from("crates/lean-types/src/gen")];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                stack.push(p);
            } else if let Ok(t) = std::fs::read_to_string(&p)
                && let Some(m) = t
                    .lines()
                    .find_map(|l| l.strip_prefix("//! Lean module `")?.strip_suffix("`."))
            {
                out.push(m.to_string());
            }
        }
    }
    out.sort();
    Ok(out)
}

fn migrate(module: &str) -> Result<(PathBuf, usize, String), String> {
    let rel = lean_abi_gen::types::module_path(module);
    let out = module_file(Path::new("crates/lean-types/src"), &rel);
    if out.exists() {
        return Err(format!("{module}: already migrated ({})", out.display()));
    }
    let (text, tests, count) = plan(module)?;
    std::fs::create_dir_all(out.parent().unwrap()).map_err(|e| e.to_string())?;
    std::fs::write(&out, text).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok((out, count, tests))
}

/// Module `module`'s migrated file, its layout tests and its type count, every check passed.
fn plan(module: &str) -> Result<(String, String, usize), String> {
    let rel = lean_abi_gen::types::module_path(module);
    let gen_file = module_file(Path::new("crates/lean-types/src/gen"), &rel);
    let text =
        std::fs::read_to_string(&gen_file).map_err(|e| format!("{}: {e}", gen_file.display()))?;
    let file = syn::parse_file(&text).map_err(|e| format!("{}: {e}", gen_file.display()))?;
    let src = Source::new(text);
    let (existing, elim_tables) = existing_derived(module)?;
    let pre = format!("crate::{rel}::");
    let mut tys: Vec<Ty> = Vec::new();
    // Each kind marker: its type parameters, derives, and source (kept whole for a type whose
    // views stay as written, its derives included).
    let mut markers: BTreeMap<String, (Vec<Ident>, Marker, String)> = BTreeMap::new();
    let mut macro_items: std::collections::HashSet<String> = Default::default();
    let mut marker_order: Vec<String> = Vec::new();
    let items = &file.items;
    let mut i = 0;
    while i < items.len() {
        let item = &items[i];
        i += 1;
        match item {
            syn::Item::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .get_ident()
                    .map(|i| i.to_string())
                    .unwrap_or_default();
                let tokens = m.mac.tokens.clone();
                let ty = match name.as_str() {
                    "lean_structure" => Ty::Struct(
                        parse_structure
                            .parse2(tokens)
                            .map_err(|e| format!("{module}: lean_structure!: {e}"))?,
                    ),
                    "lean_inductive" => Ty::Inductive(
                        parse_inductive
                            .parse2(tokens)
                            .map_err(|e| format!("{module}: lean_inductive!: {e}"))?,
                    ),
                    "lean_enum" => Ty::Enum(
                        parse_enum
                            .parse2(tokens)
                            .map_err(|e| format!("{module}: lean_enum!: {e}"))?,
                    ),
                    _ => Ty::Other(src.slice(syn::spanned::Spanned::span(item))),
                };
                tys.push(ty);
            }
            syn::Item::Impl(imp)
                if doc_text(&imp.attrs).contains(", represented by its field `") =>
            {
                // `impl Kind`, then the alias, `<N>Api` and its impl.
                let doc = doc_text(&imp.attrs);
                let lean = doc
                    .trim_start_matches('`')
                    .split('`')
                    .next()
                    .unwrap_or_default()
                    .to_string();
                let lean_field = doc
                    .rsplit("represented by its field `")
                    .next()
                    .and_then(|s| s.split('`').next())
                    .unwrap_or_default()
                    .to_string();
                let (
                    Some(syn::Item::Type(alias)),
                    Some(syn::Item::Trait(tr)),
                    Some(syn::Item::Impl(_)),
                ) = (items.get(i), items.get(i + 1), items.get(i + 2))
                else {
                    return Err(format!(
                        "{module}: {lean}: not the trivial structure's four items"
                    ));
                };
                i += 3;
                let mk = tr
                    .items
                    .iter()
                    .find_map(|t| match t {
                        syn::TraitItem::Fn(f) if f.sig.ident == "mk" => Some(f),
                        _ => None,
                    })
                    .ok_or(format!("{module}: {lean}: no mk"))?;
                let Some(syn::FnArg::Typed(arg)) = mk.sig.inputs.first() else {
                    return Err(format!("{module}: {lean}: mk takes no field"));
                };
                let syn::Pat::Ident(field) = &*arg.pat else {
                    return Err(format!("{module}: {lean}: mk's field"));
                };
                tys.push(Ty::Trivial(Trivial {
                    lean,
                    name: alias.ident.clone(),
                    gs: generic_idents(&alias.generics),
                    field: field.ident.clone(),
                    lean_field,
                    ty: (*arg.ty).clone(),
                    ctor: doc_text(&mk.attrs).trim_matches('`').to_string(),
                }));
            }
            // A child module's declaration stays in the generated tree.
            syn::Item::Mod(md) if md.content.is_none() => {}
            syn::Item::Mod(md) if md.ident == "kinds" => {
                for it in md.content.as_ref().map(|c| &c.1).into_iter().flatten() {
                    let syn::Item::Struct(s) = it else {
                        return Err(format!("{module}: kinds: an item other than a marker"));
                    };
                    let m = marker_of(&s.attrs, &src)
                        .map_err(|e| format!("{module}: {}: {e}", s.ident))?;
                    marker_order.push(s.ident.to_string());
                    markers.insert(
                        s.ident.to_string(),
                        (
                            generic_idents(&s.generics),
                            m,
                            src.slice(syn::spanned::Spanned::span(s)),
                        ),
                    );
                }
            }
            _ => tys.push(Ty::Other(src.slice(syn::spanned::Spanned::span(item)))),
        }
    }
    let mut body = String::new();
    let mut tests = String::new();
    let mut count = 0;
    let marker = |n: &Ident| -> Marker {
        markers
            .get(&n.to_string())
            .map(|(_, m, _)| Marker {
                derives: m.derives.clone(),
                items: m.items.clone(),
                kind: m.kind.clone(),
            })
            .unwrap_or_default()
    };
    for t in &tys {
        match t {
            Ty::Other(s) => {
                let _ = writeln!(body, "{s}\n");
            }
            Ty::Trivial(tr) => {
                count += 1;
                macro_items.insert(tr.name.to_string());
                let m = marker(&tr.name);
                // lean-obj-macros: kind `trivial` for a configuration structure's descriptor,
                // `structure` (over the one field) for every other instance.
                let config = m.derives.contains(&"LeanConfig");
                let kind = if config { "trivial" } else { "structure" };
                if !m.derives.is_empty() && m.kind.as_deref() != Some(kind) {
                    return Err(format!(
                        "{module}: {}: derives of kind {:?}",
                        tr.lean, m.kind
                    ));
                }
                let mut derived: BTreeMap<&str, Vec<String>> = BTreeMap::new();
                if !config {
                    let g = gparams(&tr.gs);
                    let ty = tokens_text(tr.ty.to_token_stream());
                    derived.insert(
                        "field",
                        vec![format!(
                            "field = {:?}, get = {}, ty = {ty}",
                            tr.lean_field, tr.field
                        )],
                    );
                    derived.insert("raw", vec![format!("raw = {}", tr.field)]);
                    derived.insert(
                        "reprfield",
                        vec![format!(
                            "reprfield = {:?}, get = {}",
                            tr.lean_field, tr.field
                        )],
                    );
                    derived.insert(
                        "mk",
                        vec![format!(
                            "mk = <{pre}{}{g} as {pre}{}Api{g}>::mk({})",
                            tr.name, tr.name, tr.field
                        )],
                    );
                }
                let mut opts = format!("{:?}", tr.lean);
                if tr.ctor != ctor_full(&tr.lean, "mk") {
                    let _ = write!(opts, ", ctor = {:?}", tr.ctor);
                }
                opts.push_str(", trivial");
                let fattr = if tr.lean_field != lower_camel(&tr.field.to_string()) {
                    format!("#[lean({:?})] ", tr.lean_field)
                } else {
                    String::new()
                };
                let derives = derive_lines(&tr.lean, &m, &derived, &pre)?;
                let item = format!(
                    "#[lean_obj::lean_struct({opts})]\n{derives}pub struct {}{} {{\n    {fattr}{}: {},\n}}\n",
                    tr.name,
                    gparams(&tr.gs),
                    tr.field,
                    ty_text(&tr.ty, &pre)
                );
                let _ = writeln!(
                    body,
                    "{}",
                    with_export_overrides(item, &existing, &elim_tables)?
                );
            }
            Ty::Struct(s) => {
                count += 1;
                macro_items.insert(s.name.to_string());
                if s.tag != 0 {
                    return Err(format!(
                        "{module}: {}: a structure of tag {}",
                        s.lean, s.tag
                    ));
                }
                check_layout(&s.lean, &s.fields, s.shape)?;
                let m = marker(&s.name);
                // An `inductive` of one constructor is described to its derives as one.
                let inductive = m.kind.as_deref() == Some("inductive");
                if !m.derives.is_empty() && !inductive && m.kind.as_deref() != Some("structure") {
                    return Err(format!(
                        "{module}: {}: derives of kind {:?}",
                        s.lean, m.kind
                    ));
                }
                let mut opts = format!("{:?}", s.lean);
                if s.ctor != ctor_full(&s.lean, "mk") {
                    let _ = write!(opts, ", ctor = {:?}", s.ctor);
                }
                if inductive {
                    opts.push_str(", inductive");
                }
                if s.view != format!("{}View", s.name) {
                    let _ = write!(opts, ", view = {}", s.view);
                }
                if s.api != format!("{}Api", s.name) {
                    let _ = write!(opts, ", api = {}", s.api);
                }
                let g = gparams(&s.gs);
                let rust = format!("{pre}{}{g}", s.name);
                let api = format!("{pre}{}{g}", s.api);
                let mut derived: BTreeMap<&str, Vec<String>> = BTreeMap::new();
                for f in &s.fields {
                    let ty = tokens_text(f.ty.to_token_stream());
                    derived.entry("field").or_default().push(format!(
                        "field = {:?}, get = {}, ty = {ty}",
                        f.lean, f.ident
                    ));
                    derived
                        .entry("raw")
                        .or_default()
                        .push(format!("raw = {}", f.ident));
                    derived
                        .entry("reprfield")
                        .or_default()
                        .push(format!("reprfield = {:?}, get = {}", f.lean, f.ident));
                }
                let args: Vec<String> = s.fields.iter().map(|f| f.ident.to_string()).collect();
                derived.insert(
                    "mk",
                    vec![format!("mk = <{rust} as {api}>::mk({})", args.join(", "))],
                );
                if inductive {
                    let short = if s.lean.contains("._@.") {
                        "mk".to_string()
                    } else {
                        s.ctor.rsplit('.').next().unwrap_or("mk").to_string()
                    };
                    let mut cs = short.chars();
                    let variant: String = cs
                        .next()
                        .map(|c| c.to_uppercase().chain(cs).collect())
                        .unwrap_or_default();
                    let binders: Vec<String> = s
                        .fields
                        .iter()
                        .map(|f| {
                            format!(
                                "{}: {} = {:?}",
                                f.ident,
                                tokens_text(f.ty.to_token_stream()),
                                f.lean
                            )
                        })
                        .collect();
                    // abi-gen wrote the inductive's constructor function (`mk_`), which a
                    // structure's view does not have; no derive of these types builds one.
                    derived.insert(
                        "ctor",
                        vec![format!(
                            "ctor = {short:?}, variant = {variant}, mk = <{rust} as {api}>::mk_({}), fields({})",
                            args.join(", "),
                            binders.join(", ")
                        )],
                    );
                    derived.insert(
                        "reprctor",
                        vec![format!(
                            "reprctor = {:?}, variant = {variant}, args({})",
                            s.ctor,
                            args.join(", ")
                        )],
                    );
                }
                let derives = derive_lines(&s.lean, &m, &derived, &pre)?;
                let fields: String = s
                    .fields
                    .iter()
                    .map(|f| format!("    {}\n", field_line(f, &pre)))
                    .collect();
                let item = format!(
                    "#[lean_obj::lean_struct({opts})]\n{derives}pub struct {}{g} {{\n{fields}}}\n",
                    s.name
                );
                let _ = writeln!(
                    body,
                    "{}",
                    with_export_overrides(item, &existing, &elim_tables)?
                );
                tests.push_str(&struct_test(s, &pre));
            }
            Ty::Inductive(d) => {
                count += 1;
                macro_items.insert(d.name.to_string());
                let m = marker(&d.name);
                // A structure whose fields are all erased: one boxed constructor.
                let structure = m.kind.as_deref() == Some("structure")
                    && matches!(d.ctors.as_slice(), [c] if c.shape.is_none());
                if !m.derives.is_empty() && !structure && m.kind.as_deref() != Some("inductive") {
                    return Err(format!(
                        "{module}: {}: derives of kind {:?}",
                        d.lean, m.kind
                    ));
                }
                for (k, c) in d.ctors.iter().enumerate() {
                    if c.tag != k {
                        return Err(format!(
                            "{module}: {}: constructor {} has tag {}, not its position {k}",
                            d.lean, c.full, c.tag
                        ));
                    }
                    if let Some(shape) = c.shape {
                        check_layout(&c.full, &c.fields, shape)?;
                    }
                }
                let mut opts = format!("{:?}", d.lean);
                if d.view != format!("{}View", d.name) {
                    let _ = write!(opts, ", view = {}", d.view);
                }
                if d.api != format!("{}Api", d.name) {
                    let _ = write!(opts, ", api = {}", d.api);
                }
                if structure {
                    opts.push_str(", structure");
                } else if d.ctors.iter().all(|c| c.shape.is_none()) {
                    opts.push_str(", inductive");
                }
                let g = gparams(&d.gs);
                let rust = format!("{pre}{}{g}", d.name);
                let api = format!("{pre}{}{g}", d.api);
                let mut derived: BTreeMap<&str, Vec<String>> = BTreeMap::new();
                let mut variants = String::new();
                for c in &d.ctors {
                    let short_name = &ctor_short(&d.lean, &c.full).ok_or(format!(
                        "{module}: {}: not a constructor of {}",
                        c.full, d.lean
                    ))?;
                    if structure {
                        derived.insert("mk", vec![format!("mk = <{rust} as {api}>::{}()", c.func)]);
                    }
                    let tuple = !c.fields.is_empty()
                        && c.fields
                            .iter()
                            .enumerate()
                            .all(|(k, f)| f.ident == format!("a{k}") && f.lean.contains("._@."));
                    let args: Vec<String> = c.fields.iter().map(|f| f.ident.to_string()).collect();
                    let binders: Vec<String> = c
                        .fields
                        .iter()
                        .map(|f| {
                            let user = if tuple {
                                "_".to_string()
                            } else {
                                format!("{:?}", f.lean)
                            };
                            format!(
                                "{}: {} = {user}",
                                f.ident,
                                tokens_text(f.ty.to_token_stream())
                            )
                        })
                        .collect();
                    derived.entry("ctor").or_default().push(format!(
                        "ctor = {short_name:?}, variant = {}, mk = <{rust} as {api}>::{}({}), fields({})",
                        c.variant,
                        c.func,
                        args.join(", "),
                        binders.join(", ")
                    ));
                    derived.entry("reprctor").or_default().push(format!(
                        "reprctor = {:?}, variant = {}, args({})",
                        c.full,
                        c.variant,
                        args.join(", ")
                    ));
                    let mut vopts = Vec::new();
                    if *short_name != lower_first(&c.variant.to_string()) {
                        vopts.push(format!("{short_name:?}"));
                    }
                    if c.func != snake_fn(short_name) {
                        vopts.push(format!("fn = {}", c.func));
                    }
                    let vattr = if vopts.is_empty() {
                        String::new()
                    } else {
                        format!("#[lean({})]\n    ", vopts.join(", "))
                    };
                    let fields = if c.shape.is_none() {
                        String::new()
                    } else if tuple {
                        format!(
                            "({})",
                            c.fields
                                .iter()
                                .map(|f| match &f.place {
                                    Place::Enm(r, _) => {
                                        format!("#[lean(scalar = {r})] {}", ty_text(&f.ty, &pre))
                                    }
                                    _ => ty_text(&f.ty, &pre),
                                })
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    } else {
                        format!(
                            " {{ {} }}",
                            c.fields
                                .iter()
                                .map(|f| field_line(f, &pre))
                                .collect::<Vec<_>>()
                                .join(" ")
                        )
                    };
                    let _ = writeln!(variants, "    {vattr}{}{fields},", c.variant);
                }
                if structure {
                    // Described as a structure: no constructor items.
                    derived.remove("ctor");
                    derived.remove("reprctor");
                }
                let derives = derive_lines(&d.lean, &m, &derived, &pre)?;
                let item = format!(
                    "#[lean_obj::lean_enum({opts})]\n{derives}pub enum {}{g} {{\n{variants}}}\n",
                    d.name
                );
                let _ = writeln!(
                    body,
                    "{}",
                    with_export_overrides(item, &existing, &elim_tables)?
                );
                tests.push_str(&inductive_test(d, &pre));
            }
            Ty::Enum(e) => {
                count += 1;
                let n = e.ctors.len();
                let want = if n < 256 {
                    "u8"
                } else if n < 65536 {
                    "u16"
                } else {
                    "u32"
                };
                if e.repr != want {
                    return Err(format!(
                        "{module}: {}: repr {} for {n} constructors",
                        e.lean, e.repr
                    ));
                }
                let m = marker_of(&e.attrs, &src)
                    .map_err(|err| format!("{module}: {}: {err}", e.lean))?;
                let mut variants = String::new();
                for (k, (full, v, idx)) in e.ctors.iter().enumerate() {
                    if *idx != k {
                        return Err(format!(
                            "{module}: {full}: index {idx}, not its position {k}"
                        ));
                    }
                    let short_name = &ctor_short(&e.lean, full)
                        .ok_or(format!("{module}: {full}: not a constructor of {}", e.lean))?;
                    let vattr = if *short_name != lower_first(&v.to_string()) {
                        format!("#[lean({short_name:?})]\n    ")
                    } else {
                        String::new()
                    };
                    let _ = writeln!(variants, "    {vattr}{v},");
                }
                let derives = derive_lines(&e.lean, &m, &BTreeMap::new(), &pre)?;
                let item = format!(
                    "#[lean_obj::lean_enum({:?})]\n{derives}pub enum {} {{\n{variants}}}\n",
                    e.lean, e.name
                );
                let _ = writeln!(
                    body,
                    "{}",
                    with_export_overrides(item, &existing, &elim_tables)?
                );
                tests.push_str(&enum_test(e));
            }
        }
    }
    let mut kinds = String::new();
    for n in &marker_order {
        let (gs, _, text) = &markers[n];
        if !macro_items.contains(n) {
            let _ = writeln!(kinds, "    {text}");
        } else if gs.is_empty() {
            let _ = writeln!(kinds, "    pub struct {n};");
        } else {
            let _ = writeln!(
                kinds,
                "    pub struct {n}{}(core::marker::PhantomData<fn() -> ({},)>);",
                gparams(gs),
                gs.iter()
                    .map(|g| g.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
    let text = format!(
        "//! Lean module `{module}`: its structures and inductive types as Rust items (spec 016 FR68):\n//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and\n//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).\n\n{body}/// The kind markers of this module's types (`lean_obj::Kind`).\npub mod kinds {{\n{kinds}}}\n"
    );
    Ok((text, unique_test_names(&tests), count))
}

/// Test names made unique within a module (`Lean.OptionDecl`'s and `Lean.Option.Decl`'s both
/// read `lean_option_decl`): a repeated name gets `_2`, `_3`, ….
fn unique_test_names(tests: &str) -> String {
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = String::new();
    for line in tests.lines() {
        if let Some(name) = line
            .strip_prefix("fn ")
            .and_then(|l| l.strip_suffix("() {"))
        {
            let n = seen.entry(name.to_string()).or_default();
            *n += 1;
            if *n > 1 {
                let _ = writeln!(out, "fn {name}_{n}() {{");
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn rustfmt(paths: &[PathBuf]) -> Result<(), String> {
    let st = std::process::Command::new("rustfmt")
        .args(["--edition", "2024"])
        .args(paths)
        .status()
        .map_err(|e| format!("rustfmt: {e}"))?;
    if !st.success() {
        return Err(format!("rustfmt failed on {} files", paths.len()));
    }
    Ok(())
}

/// The value a `Bool` field `k` of `fields` gets in the layout tests: `true` and `false` in turn,
/// so two neighbouring flags read in each other's place fail.
fn bool_dummy(fields: &[DslField], k: usize) -> bool {
    fields[..k]
        .iter()
        .filter(|f| matches!(f.place, Place::Bool(_)))
        .count()
        % 2
        == 0
}

/// A dummy value of field `k` of `fields` for the layout tests: object `k` boxed, scalars
/// distinct.
fn dummy(fields: &[DslField], k: usize, pre: &str) -> String {
    let f = &fields[k];
    let t = ty_text(&f.ty, pre);
    match &f.place {
        Place::Obj(_) => format!(
            "lean_obj::Value::from_obj(lean_obj::Obj::boxed({}))",
            100 + k
        ),
        Place::Bool(_) => bool_dummy(fields, k).to_string(),
        Place::Enm(..) => format!("<{t}>::from_repr(1)"),
        Place::Scalar(acc, _) => match acc.as_str() {
            "f64" | "f32" => format!("{}.5{acc}", k),
            _ => format!("{}{acc}", 0x11 * (k + 1) % 251),
        },
        Place::USize(..) => format!("{}usize", 7 + k),
    }
}

/// The assertions that the constructor object `c` holds `fields` (given `dummy` values, object
/// field `updated` the boxed 200 instead) at the generated view's places, and that the getters of
/// `x` read them back.
fn field_asserts(fields: &[DslField], pre: &str, getters: bool, updated: Option<usize>) -> String {
    let mut s = String::new();
    for (k, f) in fields.iter().enumerate() {
        let id = &f.ident;
        match &f.place {
            Place::Obj(i) => {
                let v = if updated == Some(k) { 200 } else { 100 + k };
                let _ = writeln!(s, "    assert_eq!(c.field({i}).unbox(), Some({v}));");
                if getters {
                    let _ = writeln!(
                        s,
                        "    assert_eq!(lean_obj::Value::as_obj(x.{id}()).unbox(), Some({v}));"
                    );
                }
            }
            Place::Bool(o) => {
                let b = bool_dummy(fields, k);
                let _ = writeln!(s, "    assert_eq!(c.u8({o}), {});", u8::from(b));
                if getters {
                    let not = if b { "" } else { "!" };
                    let _ = writeln!(s, "    assert!({not}x.{id}());");
                }
            }
            Place::Enm(r, o) => {
                let _ = writeln!(s, "    assert_eq!(c.{r}({o}), 1);");
                if getters {
                    let _ = writeln!(s, "    assert_eq!(x.{id}() as {r}, 1);");
                }
            }
            Place::Scalar(acc, o) => {
                let v = dummy(fields, k, pre);
                let _ = writeln!(s, "    assert_eq!(c.{acc}({o}), {v});");
                if getters {
                    let _ = writeln!(s, "    assert_eq!(x.{id}(), {v});");
                }
            }
            Place::USize(i, _) => {
                let _ = writeln!(s, "    assert_eq!(c.usize({i}), {});", 7 + k);
                if getters {
                    let _ = writeln!(s, "    assert_eq!(x.{id}(), {});", 7 + k);
                }
            }
        }
    }
    s
}

fn obj_gens(gs: &[Ident]) -> String {
    if gs.is_empty() {
        String::new()
    } else {
        format!(
            "<{}>",
            gs.iter()
                .map(|_| "lean_obj::Obj")
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn test_name(lean: &str) -> String {
    let s: String = lean
        .chars()
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if c.is_uppercase() && i > 0 && !s[..i].ends_with('_') {
            out.push('_');
        }
        out.extend(c.to_lowercase());
    }
    out
}

fn struct_test(s: &DslStruct, pre: &str) -> String {
    let g = obj_gens(&s.gs);
    let args: Vec<String> = (0..s.fields.len())
        .map(|k| dummy(&s.fields, k, pre))
        .collect();
    let (no, ss) = s.shape;
    let mut t = format!(
        "/// spec 016 FR68: `{}` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:\n/// tag 0, shape({no}, {ss}) (its scalar area allocated in 8-byte words), each field at the view's\n/// place, read back by its getter.\n#[test]\nfn {}_layout() {{\n    let x = <{n}{g} as {a}{g}>::mk({});\n    let c = lean_obj::Value::as_obj(&x).ctor().unwrap();\n    assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, {no}, {alloc}));\n    assert!(c.has_shape({no}, {ss}));\n",
        s.lean,
        test_name(&s.lean),
        args.join(", "),
        n = s.name,
        a = s.api,
        alloc = ss.next_multiple_of(8),
    );
    t.push_str(&field_asserts(&s.fields, pre, true, None));
    // A functional update writes its field in place and keeps the others.
    if let Some((k, f)) = s
        .fields
        .iter()
        .enumerate()
        .find(|(_, f)| matches!(f.place, Place::Obj(_)))
    {
        let _ = writeln!(
            t,
            "    let x = x.with_{}(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));\n    let c = lean_obj::Value::as_obj(&x).ctor().unwrap();",
            f.ident.to_string().trim_start_matches("r#"),
        );
        t.push_str(&field_asserts(&s.fields, pre, true, Some(k)));
    }
    t.push_str("}\n\n");
    t
}

fn inductive_test(d: &DslInductive, pre: &str) -> String {
    let g = obj_gens(&d.gs);
    let mut t = format!(
        "/// spec 016 FR68: `{}` (`#[lean_enum]`) builds each constructor where abi-gen's view did: a\n/// nullary one boxed, the others of the view's tag and shape, each field at the view's place.\n#[test]\nfn {}_layout() {{\n",
        d.lean,
        test_name(&d.lean)
    );
    for c in &d.ctors {
        let args: Vec<String> = (0..c.fields.len())
            .map(|k| dummy(&c.fields, k, pre))
            .collect();
        let _ = writeln!(
            t,
            "    let x = <{n}{g} as {a}{g}>::{}({});",
            c.func,
            args.join(", "),
            n = d.name,
            a = d.api
        );
        match c.shape {
            None => {
                let _ = writeln!(
                    t,
                    "    assert_eq!(lean_obj::Value::as_obj(&x).unbox(), Some({}));\n    assert!(matches!(x.view(), {}::{} {{ .. }}));",
                    c.tag, d.view, c.variant
                );
            }
            Some((no, ss)) => {
                let _ = writeln!(
                    t,
                    "    let c = lean_obj::Value::as_obj(&x).ctor().unwrap();\n    assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), ({}, {no}, {}));\n    assert!(c.has_shape({no}, {ss}));\n    assert!(matches!(x.view(), {}::{} {{ .. }}));",
                    c.tag,
                    ss.next_multiple_of(8),
                    d.view,
                    c.variant
                );
                t.push_str(&field_asserts(&c.fields, pre, false, None));
            }
        }
    }
    t.push_str("}\n\n");
    t
}

fn enum_test(e: &DslEnum) -> String {
    let mut t = format!(
        "/// spec 016 FR68: `{}` (`#[lean_enum]`) is an enumeration of `{}` constructor indices.\n#[test]\nfn {}_indices() {{\n    assert_eq!(core::mem::size_of::<{n}>(), core::mem::size_of::<{r}>());\n",
        e.lean,
        e.repr,
        test_name(&e.lean),
        n = e.name,
        r = e.repr
    );
    for (_, v, i) in &e.ctors {
        let _ = writeln!(
            t,
            "    assert_eq!({n}::{v} as {r}, {i});\n    assert_eq!({n}::from_repr({i}), {n}::{v});\n    assert_eq!(<{n} as crate::BoxedScalar>::from_bits({i}), {n}::{v});",
            n = e.name,
            r = e.repr
        );
    }
    t.push_str("}\n\n");
    t
}

/// Writes module `module`'s layout tests into `src/macro_abi_tests.rs` (one submodule per
/// migrated module, sorted).
fn write_tests(new: &[(String, String, String)]) -> Result<(), String> {
    let path = Path::new("crates/lean-types/src/macro_abi_tests.rs");
    let header = "//! spec 016 FR68: the layout tests of the modules `cargo xtask migrate-types-to-macro` moved to\n//! `#[lean_struct]`/`#[lean_enum]`: each type's objects, built through the macros' constructors,\n//! hold their fields where abi-gen's generated views put them (written by the migration from the\n//! views' places, which lean-layout recomputed from the fields' types).\n\n";
    let old = std::fs::read_to_string(path).unwrap_or_default();
    let mut sections: BTreeMap<String, String> = BTreeMap::new();
    // Sections: `/// Lean module `M`.` + `mod m { .. }`, up to the next section.
    let mut cur: Option<String> = None;
    for line in old.lines() {
        if let Some(m) = line
            .strip_prefix("/// Lean module `")
            .and_then(|s| s.strip_suffix("`."))
        {
            cur = Some(m.to_string());
        }
        if let Some(c) = &cur {
            let e = sections.entry(c.clone()).or_default();
            e.push_str(line);
            e.push('\n');
        }
    }
    for (module, rel, tests) in new {
        if tests.is_empty() {
            continue;
        }
        let modname = rel.replace("::", "_").replace("r#", "");
        sections.insert(
            module.to_string(),
            format!(
                "/// Lean module `{module}`.\n{}mod {modname} {{\n    use crate::{rel}::*;\n\n{}}}\n\n",
                // Lake's views compile only with lean-types' `lake` feature.
                if module.starts_with("Lake") {
                    "#[cfg(feature = \"lake\")]\n"
                } else {
                    ""
                },
                tests
                    .lines()
                    .map(|l| if l.is_empty() {
                        String::new()
                    } else {
                        format!("    {l}")
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            ),
        );
    }
    let mut text = String::from(header);
    for s in sections.values() {
        text.push_str(s.trim_end());
        text.push_str("\n\n");
    }
    std::fs::write(path, text.trim_end().to_string() + "\n").map_err(|e| e.to_string())?;
    rustfmt(&[path.to_path_buf()])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR68: a hygienic type's constructor keeps the macro scopes last, as `Name.mkStr`
    /// puts them (`Lean.Widget.RpcEncodablePacket.strict._@…` of
    /// `Lean.Widget.RpcEncodablePacket._@…`), both ways.
    #[test]
    fn hygienic_constructor_names_keep_their_scopes_last() {
        let t = "Lean.Widget.RpcEncodablePacket._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1";
        let c = "Lean.Widget.RpcEncodablePacket.strict._@.Lean.Widget.InteractiveDiagnostic.2157017296._hygCtx._hyg.1";
        assert_eq!(ctor_full(t, "strict"), c);
        assert_eq!(ctor_short(t, c).as_deref(), Some("strict"));
        assert_eq!(
            ctor_full("Lean.MessageData", "ofGoal"),
            "Lean.MessageData.ofGoal"
        );
        assert_eq!(
            ctor_short("Lean.MessageData", "Lean.MessageData.ofGoal").as_deref(),
            Some("ofGoal")
        );
        assert_eq!(ctor_short("Lean.MessageData", "Lean.Other.ofGoal"), None);
    }

    /// spec 016 FR68: a migrated module's items are checked against abi-gen's view of the module
    /// (from the IR): the same layout passes; a field moved, a scalar retyped, a missing or an
    /// extra type fail, naming the type.
    #[test]
    fn migrated_items_are_checked_against_the_view() {
        let view = r#"
lean_structure! {
    "Lean.TraceData" TraceData TraceDataView TraceDataApi []
    tag 0 shape(3, 17)
    mk "Lean.TraceData.mk" [0 [cls, result_q, tag] 17 [(start_time, f64, 0)(stop_time, f64, 8)(collapsed bool, u8, 16)]]
    {
        "cls" cls: obj(crate::init::prelude::Name, 0);
        "result?" result_q: obj(crate::Option<crate::Boxed<crate::lean::message::TraceResult>>, 1) with with_result_q;
        "startTime" start_time: scalar(f64, f64, 0);
        "stopTime" stop_time: scalar(f64, f64, 8);
        "collapsed" collapsed: bool(u8, 16) with with_collapsed;
        "tag" tag: obj(lean_obj::LString, 2);
    }
}
lean_enum! {
    "Lean.TraceResult" TraceResult u8
    {
        "Lean.TraceResult.success" Success = 0;
        "Lean.TraceResult.failure" Failure = 1;
        "Lean.TraceResult.error" Error = 2;
    }
}
"#;
        let file = r#"
#[lean_obj::lean_struct("Lean.TraceData")]
pub struct TraceData {
    cls: crate::init::prelude::Name,
    #[lean("result?")]
    result_q: crate::Option<crate::Boxed<TraceResult>>,
    start_time: f64,
    stop_time: f64,
    collapsed: bool,
    tag: lean_obj::LString,
}
#[lean_obj::lean_enum("Lean.TraceResult")]
pub enum TraceResult { Success, Failure, Error }
"#;
        verify_text("Lean.Message", view, file, "message.rs").unwrap();
        // The tag before the times: object 2 is still `tag`, but `collapsed` and the times move.
        let moved = file.replace("    stop_time: f64,\n", "    stop_time: u32,\n");
        let e = verify_text("Lean.Message", view, &moved, "message.rs").unwrap_err();
        assert!(e.contains("Lean.TraceData"), "{e}");
        let missing = file.replace(
            "#[lean_obj::lean_enum(\"Lean.TraceResult\")]\npub enum TraceResult { Success, Failure, Error }",
            "",
        );
        let e = verify_text("Lean.Message", view, &missing, "message.rs").unwrap_err();
        assert!(e.contains("Lean.TraceResult: in the IR"), "{e}");
        let renamed = file.replace("Failure, Error", "Failed, Error");
        assert!(verify_text("Lean.Message", view, &renamed, "message.rs").is_err());
        // A constructor's `fn = name` and rustfmt's trailing comma in generic arguments are no
        // difference.
        let laid_out = file
            .replace(
                "Success, Failure",
                "#[lean(\"success\", fn = succeeded)] Success, Failure",
            )
            .replace(
                "crate::Option<crate::Boxed<TraceResult>>",
                "crate::Option<crate::Boxed<TraceResult,>,>",
            );
        verify_text("Lean.Message", view, &laid_out, "message.rs").unwrap();
    }

    /// spec 016 FR69: a port's call of a migrated module's generated derived function becomes the
    /// derive's, with the calling crate's runtime and the function's extra generics; a call whose
    /// generated function returned an object takes the object of the typed result; other
    /// functions stay.
    #[test]
    fn calls_of_generated_derived_functions_move_to_the_derive() {
        let mut old = OldFns::default();
        old.insert(
            ("slean-lean".into(), "lean_inst_beq_foo_beq".into()),
            ("Lean.instBEqFoo.beq".into(), false),
        );
        old.insert(
            ("slean-init".into(), "inst_from_json_bar_from_json".into()),
            ("instFromJsonBar.fromJson".into(), true),
        );
        let mut new_fns = NewFns::default();
        new_fns.insert(
            "Lean.instBEqFoo.beq".into(),
            ("lean::foo".into(), "lean_inst_beq_foo_beq".into(), 0, false),
        );
        new_fns.insert(
            "instFromJsonBar.fromJson".into(),
            (
                "init::bar".into(),
                "inst_from_json_bar_from_json".into(),
                2,
                false,
            ),
        );
        let text = "let a = crate::derived::lean_inst_beq_foo_beq(&x, &y);\n\
                    let b = slean_init::derived::inst_from_json_bar_from_json(i, (j));\n\
                    let c = crate::derived::other(z);\n";
        let (out, n) = rewrite_calls(text, "slean-lean", &old, &new_fns);
        assert_eq!(n, 2);
        assert_eq!(
            out,
            "let a = ::lean_types::lean::foo::lean_inst_beq_foo_beq::<crate::data::derive_rt::Rt>(&x, &y);\n\
             let b = ::lean_obj::Value::into_obj(::lean_types::init::bar::inst_from_json_bar_from_json::<crate::data::derive_rt::Rt, _, _>(i, (j)));\n\
             let c = crate::derived::other(z);\n"
        );
    }

    /// spec 016 FR68: a migrated module names its own items without its path, but its child
    /// modules' items by their full path (the migrated items are mounted beside the children).
    #[test]
    fn own_paths_shorten_but_child_module_paths_stay() {
        let pre = "crate::lean_std::time::date_time::";
        assert_eq!(
            short(
                "crate::Thunk<crate::lean_std::time::date_time::DateTime>, crate::lean_std::time::date_time::timestamp::Timestamp",
                pre
            ),
            "crate::Thunk<DateTime>, crate::lean_std::time::date_time::timestamp::Timestamp"
        );
        assert_eq!(
            short("crate::lean::message::r#Type", "crate::lean::message::"),
            "r#Type"
        );
    }
}

/// One field as a migrated module's check compares it: its Rust and Lean names, its type
/// (module paths dropped, spacing normalized) and its place.
#[derive(Debug, PartialEq)]
struct FieldDesc {
    ident: String,
    lean: String,
    ty: String,
    place: Place,
}

/// One type as the check compares it.
#[derive(Debug, PartialEq)]
enum TypeDesc {
    Struct {
        rust: String,
        trivial: bool,
        fields: Vec<FieldDesc>,
        shape: (usize, usize),
    },
    Inductive {
        rust: String,
        /// Variant, Lean constructor (last component), and its fields and shape (`None`: boxed).
        ctors: Vec<(String, String, Option<(Vec<FieldDesc>, (usize, usize))>)>,
    },
    Enum {
        rust: String,
        ctors: Vec<(String, String)>,
    },
}

fn norm_ty(t: &Type, pre: &str) -> String {
    let p: String = pre.chars().filter(|c| !c.is_whitespace()).collect();
    t.to_token_stream()
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .replace(&p, "")
        // rustfmt's trailing comma in generic arguments laid out over lines.
        .replace(",>", ">")
        .replace(",)", ")")
}

fn field_descs(fields: &[DslField], pre: &str) -> Vec<FieldDesc> {
    fields
        .iter()
        .map(|f| FieldDesc {
            ident: f.ident.to_string(),
            lean: f.lean.clone(),
            ty: norm_ty(&f.ty, pre),
            place: f.place.clone(),
        })
        .collect()
}

/// The types of a module's generated view (abi-gen's, from the IR), by Lean name.
fn generated_types(text: &str, pre: &str) -> Result<BTreeMap<String, TypeDesc>, String> {
    let file = syn::parse_file(text).map_err(|e| format!("generated view: {e}"))?;
    let mut out = BTreeMap::new();
    let items = &file.items;
    for (i, item) in items.iter().enumerate() {
        match item {
            syn::Item::Macro(m) => {
                let name = m
                    .mac
                    .path
                    .get_ident()
                    .map(|i| i.to_string())
                    .unwrap_or_default();
                let t = m.mac.tokens.clone();
                match name.as_str() {
                    "lean_structure" => {
                        let s = parse_structure.parse2(t).map_err(|e| e.to_string())?;
                        out.insert(
                            s.lean.clone(),
                            TypeDesc::Struct {
                                rust: s.name.to_string(),
                                trivial: false,
                                fields: field_descs(&s.fields, pre),
                                shape: s.shape,
                            },
                        );
                    }
                    "lean_inductive" => {
                        let d = parse_inductive.parse2(t).map_err(|e| e.to_string())?;
                        let ctors = d
                            .ctors
                            .iter()
                            .map(|c| {
                                (
                                    c.variant.to_string(),
                                    ctor_short(&d.lean, &c.full).unwrap_or_default(),
                                    c.shape.map(|sh| (field_descs(&c.fields, pre), sh)),
                                )
                            })
                            .collect();
                        out.insert(
                            d.lean.clone(),
                            TypeDesc::Inductive {
                                rust: d.name.to_string(),
                                ctors,
                            },
                        );
                    }
                    "lean_enum" => {
                        let e = parse_enum.parse2(t).map_err(|e| e.to_string())?;
                        let ctors = e
                            .ctors
                            .iter()
                            .map(|(full, v, _)| {
                                (v.to_string(), ctor_short(&e.lean, full).unwrap_or_default())
                            })
                            .collect();
                        out.insert(
                            e.lean.clone(),
                            TypeDesc::Enum {
                                rust: e.name.to_string(),
                                ctors,
                            },
                        );
                    }
                    _ => {}
                }
            }
            syn::Item::Impl(imp)
                if doc_text(&imp.attrs).contains(", represented by its field `") =>
            {
                let doc = doc_text(&imp.attrs);
                let lean = doc
                    .trim_start_matches('`')
                    .split('`')
                    .next()
                    .unwrap_or_default();
                let lean_field = doc
                    .rsplit("represented by its field `")
                    .next()
                    .and_then(|s| s.split('`').next())
                    .unwrap_or_default();
                let (Some(syn::Item::Type(alias)), Some(syn::Item::Trait(tr))) =
                    (items.get(i + 1), items.get(i + 2))
                else {
                    return Err(format!("{lean}: not a trivial structure's items"));
                };
                let Some((field, ty)) = tr.items.iter().find_map(|t| match t {
                    syn::TraitItem::Fn(f) if f.sig.ident == "mk" => match f.sig.inputs.first() {
                        Some(syn::FnArg::Typed(a)) => match &*a.pat {
                            syn::Pat::Ident(p) => Some((p.ident.to_string(), (*a.ty).clone())),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                }) else {
                    return Err(format!("{lean}: a trivial structure without mk"));
                };
                out.insert(
                    lean.to_string(),
                    TypeDesc::Struct {
                        rust: alias.ident.to_string(),
                        trivial: true,
                        fields: vec![FieldDesc {
                            ident: field,
                            lean: lean_field.to_string(),
                            ty: norm_ty(&ty, pre),
                            place: Place::Obj(0),
                        }],
                        shape: (1, 0),
                    },
                );
            }
            _ => {}
        }
    }
    Ok(out)
}

/// The Lean name of a field as `#[lean_struct]` reads it (`#[lean("..")]`, else lower camel
/// case), and its `#[lean(scalar = R)]`.
fn written_field(attrs: &[Attribute], ident: &str) -> Result<(String, Option<String>), String> {
    let mut lean = None;
    let mut scalar = None;
    for a in attrs.iter().filter(|a| a.path().is_ident("lean")) {
        a.parse_args_with(|input: ParseStream| {
            while !input.is_empty() {
                if input.peek(LitStr) {
                    lean = Some(input.parse::<LitStr>()?.value());
                } else {
                    // `scalar = u8`, or a constructor's `fn = name`.
                    let k = <Ident as syn::ext::IdentExt>::parse_any(input)?;
                    input.parse::<Token![=]>()?;
                    let v: Ident = input.parse()?;
                    if k == "scalar" {
                        scalar = Some(v.to_string());
                    }
                }
                if !input.is_empty() {
                    input.parse::<Token![,]>()?;
                }
            }
            Ok(())
        })
        .map_err(|e| e.to_string())?;
    }
    Ok((lean.unwrap_or_else(|| lower_camel(ident)), scalar))
}

/// The places `#[lean_struct]` gives `fields` (lean-layout over their types, as the macro does).
fn written_fields(
    fields: Vec<(String, Type, Vec<Attribute>)>,
    pre: &str,
    what: &str,
) -> Result<(Vec<FieldDesc>, (usize, usize)), String> {
    use lean_layout::{FieldKind, Place as P};
    let mut descs = Vec::new();
    let mut kinds = Vec::new();
    let mut scalars = Vec::new();
    for (ident, ty, attrs) in fields {
        let (lean, scalar) = written_field(&attrs, &ident)?;
        let kind = match &scalar {
            Some(r) => {
                FieldKind::Scalar(repr_size(r).ok_or(format!("{what}.{lean}: scalar = {r}"))?)
            }
            None => prim_store(&ty).unwrap_or(FieldKind::Object),
        };
        kinds.push(kind);
        scalars.push((scalar, ty_ident(&ty)));
        descs.push(FieldDesc {
            ident,
            lean,
            ty: norm_ty(&ty, pre),
            place: Place::Obj(0),
        });
    }
    let l = lean_layout::layout(&kinds).map_err(|e| format!("{what}: {e}"))?;
    for ((d, p), (scalar, ty)) in descs.iter_mut().zip(&l.places).zip(&scalars) {
        d.place = match (p, scalar) {
            (P::Object(i), _) => Place::Obj(*i),
            (P::Scalar { offset, .. }, Some(r)) => Place::Enm(r.clone(), *offset),
            (P::Scalar { offset, .. }, None) if ty == "bool" => Place::Bool(*offset),
            (P::Scalar { offset, .. }, None) => Place::Scalar(ty.clone(), *offset),
            (P::USize { index, byte }, _) => Place::USize(*index, *byte),
        };
    }
    Ok((descs, (l.num_objs, l.scalar_size)))
}

fn ty_ident(t: &Type) -> String {
    match t {
        Type::Path(p) => p
            .path
            .get_ident()
            .map(|i| i.to_string())
            .unwrap_or_default(),
        _ => String::new(),
    }
}

/// The types of a migrated module's file (its `#[lean_struct]`/`#[lean_enum]` items), by Lean
/// name, laid out as the macros lay them out.
fn written_types(text: &str, pre: &str) -> Result<BTreeMap<String, TypeDesc>, String> {
    let file = syn::parse_file(text).map_err(|e| e.to_string())?;
    let mut out = BTreeMap::new();
    for item in &file.items {
        let attrs = match item {
            syn::Item::Struct(s) => &s.attrs,
            syn::Item::Enum(e) => &e.attrs,
            _ => continue,
        };
        let Some(head) = attrs.iter().find(|a| {
            a.path()
                .segments
                .last()
                .is_some_and(|s| s.ident == "lean_struct" || s.ident == "lean_enum")
        }) else {
            continue;
        };
        let (lean, opts) = head
            .parse_args_with(|input: ParseStream| {
                let lean = input.parse::<LitStr>()?.value();
                let mut opts = Vec::new();
                while !input.is_empty() {
                    input.parse::<Token![,]>()?;
                    if input.is_empty() {
                        break;
                    }
                    let k: Ident = input.parse()?;
                    if input.peek(Token![=]) {
                        input.parse::<Token![=]>()?;
                        let _: syn::Expr = input.parse()?;
                    }
                    opts.push(k.to_string());
                }
                Ok((lean, opts))
            })
            .map_err(|e| e.to_string())?;
        match item {
            syn::Item::Struct(s) => {
                let fields: Vec<(String, Type, Vec<Attribute>)> = s
                    .fields
                    .iter()
                    .map(|f| {
                        (
                            f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default(),
                            f.ty.clone(),
                            f.attrs.clone(),
                        )
                    })
                    .collect();
                let trivial = opts.iter().any(|o| o == "trivial");
                let (fields, shape) = written_fields(fields, pre, &lean)?;
                out.insert(
                    lean,
                    TypeDesc::Struct {
                        rust: s.ident.to_string(),
                        trivial,
                        fields,
                        shape: if trivial { (1, 0) } else { shape },
                    },
                );
            }
            syn::Item::Enum(e) => {
                let all_unit = e
                    .variants
                    .iter()
                    .all(|v| matches!(v.fields, syn::Fields::Unit));
                let variant_lean = |v: &syn::Variant| -> Result<String, String> {
                    Ok(written_field(&v.attrs, &lower_first(&v.ident.to_string()))?.0)
                };
                if all_unit && !opts.iter().any(|o| o == "inductive" || o == "structure") {
                    let ctors = e
                        .variants
                        .iter()
                        .map(|v| Ok((v.ident.to_string(), variant_lean(v)?)))
                        .collect::<Result<_, String>>()?;
                    out.insert(
                        lean,
                        TypeDesc::Enum {
                            rust: e.ident.to_string(),
                            ctors,
                        },
                    );
                } else {
                    let mut ctors = Vec::new();
                    for v in &e.variants {
                        let fields: Vec<(String, Type, Vec<Attribute>)> = match &v.fields {
                            syn::Fields::Unit => Vec::new(),
                            syn::Fields::Unnamed(u) => u
                                .unnamed
                                .iter()
                                .enumerate()
                                .map(|(k, f)| (format!("a{k}"), f.ty.clone(), f.attrs.clone()))
                                .collect(),
                            syn::Fields::Named(n) => n
                                .named
                                .iter()
                                .map(|f| {
                                    (
                                        f.ident.as_ref().map(|i| i.to_string()).unwrap_or_default(),
                                        f.ty.clone(),
                                        f.attrs.clone(),
                                    )
                                })
                                .collect(),
                        };
                        let tuple = matches!(v.fields, syn::Fields::Unnamed(_));
                        let laid = if fields.is_empty() {
                            None
                        } else {
                            let (mut fs, sh) = written_fields(fields, pre, &lean)?;
                            if tuple {
                                // A tuple's fields are macro-scoped binders in Lean.
                                for f in &mut fs {
                                    f.lean = String::new();
                                }
                            }
                            Some((fs, sh))
                        };
                        ctors.push((v.ident.to_string(), variant_lean(v)?, laid));
                    }
                    out.insert(
                        lean,
                        TypeDesc::Inductive {
                            rust: e.ident.to_string(),
                            ctors,
                        },
                    );
                }
            }
            _ => {}
        }
    }
    Ok(out)
}

/// spec 016 FR68 (FR70's layout check): a migrated module's `#[lean_struct]`/`#[lean_enum]` items
/// still lay out Lean's types as abi-gen's view of them does (`generated`, computed from the
/// oleans): the same types, fields, names, types, places and shapes. abi-gen --safe runs it on
/// every migrated module (gen-check), since nothing regenerates their files.
pub fn verify(module: &str, generated: &str) -> Result<(), String> {
    let Some(file) = migrated_file(module) else {
        return Ok(());
    };
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    verify_text(module, generated, &text, &file.display().to_string())
}

/// [`verify`] on the migrated file's `text` (`file` for messages).
fn verify_text(module: &str, generated: &str, text: &str, file: &str) -> Result<(), String> {
    let rel = lean_abi_gen::types::module_path(module);
    let pre = format!("crate::{rel}::");
    let mut expected = generated_types(generated, &pre)?;
    // A tuple constructor's fields are macro-scoped binders: their Lean names are not compared.
    for t in expected.values_mut() {
        if let TypeDesc::Inductive { ctors, .. } = t {
            for (_, _, laid) in ctors.iter_mut() {
                if let Some((fs, _)) = laid
                    && fs
                        .iter()
                        .enumerate()
                        .all(|(k, f)| f.ident == format!("a{k}") && f.lean.contains("._@."))
                {
                    for f in fs.iter_mut() {
                        f.lean = String::new();
                    }
                }
            }
        }
    }
    let written = written_types(text, &pre).map_err(|e| format!("{file}: {e}"))?;
    let mut diffs = Vec::new();
    for (lean, want) in &expected {
        match written.get(lean) {
            None => diffs.push(format!("{lean}: in the IR, not in {file}")),
            Some(have) if have != want => diffs.push(format!(
                "{lean}: the IR lays it out as\n    {want:?}\n  the file as\n    {have:?}"
            )),
            Some(_) => {}
        }
    }
    for lean in written.keys().filter(|l| !expected.contains_key(*l)) {
        diffs.push(format!("{lean}: in {file}, not in the IR"));
    }
    if diffs.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{module} (spec 016 FR68): its migrated items do not match Lean's layout:\n  {}",
            diffs.join("\n  ")
        ))
    }
}
