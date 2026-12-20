//! spec 016: crates whose ports are `#[lean_export]` attributes on their Rust functions.
//! This module reads a crate's port list from those attributes and its `lean_obj::lean_ports!`
//! table, in the port-list text format ([`ports_text`], which every reader of a crate's ports
//! goes through); checks each attribute against the port block abi-gen derives from the
//! declaration's IR ([`check_items`], run by `cargo xtask abi-verify` and `abi-gen --module-init`); and
//! keeps the attributes of the generated files (derived instances, closed constants) canonical.

use lean_abi::{ExportArgs, RedItem, Skeleton};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;

pub const VERIFY_USAGE: &str = "  abi-verify [--crate NAME]... [--init-gaps]
      spec 016: check every #[lean_export] attribute of the attributed crates against its
      declaration's IR, and each crate's module-initializer table (FR67) and the no-op
      initializer list against the module tables derived from the IR (writes nothing; `cargo
      xtask abi-gen --module-init [--crate NAME]...` rewrites what the IR decides). --init-gaps
      also lists each module's computed constants with no Rust behind them.";

/// One function of a crate, as its source declares it.
#[derive(Clone)]
pub(crate) struct FnSite {
    pub file: PathBuf,
    /// The function's path from the crate root (`basic::dump_name`, `derived::f`).
    pub rust: String,
    /// The line its `fn` (or visibility) starts on, 1-based, and that line's indentation.
    pub line: usize,
    pub indent: String,
    pub sig: syn::Signature,
    /// Its `#[lean_export]`: the attribute's first and last lines and arguments.
    pub attr: Option<((usize, usize), ExportArgs)>,
    /// The file's `use … as …` renames and `type … = …;` aliases (name → original name).
    pub renames: std::sync::Arc<HashMap<String, String>>,
    /// A function a crate's own macro writes (`mbe`): its attribute is written in the
    /// invocation, inline before the function's name there.
    pub inline: Option<Inline>,
    /// A function a listed derived item's instantiation macro writes where the crate's
    /// lean_ports! table lists it (`derived ::lean_types::m::{"Lean.T"}`, spec 016): the
    /// item's Lean type.
    pub derived_item: Option<String>,
}

/// Where a macro-written function's attribute is, in its macro's invocation.
#[derive(Clone)]
pub(crate) struct Inline {
    /// The function's name in the invocation: its line (1-based) and column; `None` when the
    /// macro writes the name itself (no attribute can go before it in the invocation).
    pub at: Option<(usize, usize)>,
    /// Its `#[lean_export]`'s first and last positions (line, column), if it has one.
    pub attr: Option<((usize, usize), (usize, usize))>,
}

impl FnSite {
    pub fn args(&self) -> &ExportArgs {
        &self.attr.as_ref().expect("an attributed function").1
    }

    /// A closed constant (spec 016: a module's `lean_consts`).
    pub fn generated(&self) -> bool {
        self.rust.contains("lean_consts::")
    }

    fn rename(&self) -> impl Fn(&str) -> String + '_ {
        |s: &str| {
            self.renames
                .get(s)
                .cloned()
                .unwrap_or_else(|| s.to_string())
        }
    }
}

/// The crate's `lean_ports!` lines.
#[derive(Clone, Debug, Default)]
pub(crate) struct PortsTable {
    pub modules: Vec<String>,
    pub owns: Vec<String>,
    pub unreferenced: Vec<(String, String)>,
    /// `export "Lean.X" = ::other_crate::path::f;`: a declaration of a module this crate swaps,
    /// ported by another crate's `#[lean_export]` function.
    pub exports: Vec<(String, String)>,
    /// `derived ::lean_types::module;`: the derived instances that module's `#[derive(Lean..)]`
    /// items export (spec 016).
    pub derived: Vec<String>,
}

/// A crate's functions and port table.
#[derive(Clone, Default)]
pub(crate) struct CrateSource {
    pub fns: Vec<FnSite>,
    pub table: PortsTable,
    /// Its table's `derived` entries (spec 016): a declaration and the instantiated derive
    /// function its port block calls.
    pub derived: Vec<(String, String)>,
    /// Its `pub use crate::a::f as g;` re-exports: the alias's path (`m::g`), the function's
    /// (`a::f`), and where the item is (file, line).
    pub aliases: Vec<(String, String, PathBuf, usize)>,
}

impl CrateSource {
    /// The attributed functions.
    pub fn exports(&self) -> impl Iterator<Item = &FnSite> {
        self.fns.iter().filter(|f| f.attr.is_some())
    }
}

/// Whether `dir` is a ported crate: its ports are attributes and its module initializers one
/// `lean_module_init!` table (spec 016).
pub(crate) fn is_attributed(dir: &Path) -> bool {
    dir.join(crate::module_init::FILE).exists()
}

/// A ported crate for other modules' tests: `src/lib.rs` as given (its attributes and table are
/// its port list), and an empty module-initializer table.
#[cfg(test)]
pub(crate) fn attributed_crate_for_test(dir: &Path, lib: &str) {
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join(crate::module_init::FILE), EMPTY_TABLE_FOR_TEST).unwrap();
    std::fs::write(dir.join("src").join("lib.rs"), lib).unwrap();
}

/// An empty module-initializer table, which marks a test's crate as ported.
#[cfg(test)]
pub(crate) const EMPTY_TABLE_FOR_TEST: &str = "lean_obj::lean_module_init! {}\n";

/// `dir`'s port list as written: the text read from its attributes and port table (the writers
/// of a generated section read this); not found for a crate without ports.
pub(crate) fn ports_text_raw(dir: &Path) -> std::io::Result<String> {
    if !is_attributed(dir) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            format!("{}: no ports", dir.display()),
        ));
    }
    scan(dir)
        .map(|c| render_text(&c))
        .map_err(std::io::Error::other)
}

/// `dir`'s port list, every `derived ::module` line expanded into the port lines of the derived
/// instances that module's `#[derive(Lean..)]` items define (spec 016): what every reader of
/// a crate's ports reads.
pub(crate) fn ports_text(dir: &Path) -> std::io::Result<String> {
    let raw = ports_text_raw(dir)?;
    expand_derived(&root_of(dir), &raw, runtime_of(dir)).map_err(std::io::Error::other)
}

/// The repository root of crate `dir` (`crates/<name>`).
fn root_of(dir: &Path) -> PathBuf {
    dir.parent()
        .and_then(Path::parent)
        .unwrap_or(Path::new(""))
        .to_path_buf()
}

/// The derived-instance runtime crate `dir`'s ports instantiate a derive's functions with
/// (`R: JsonRt + ReprRt`): its own for slean-init (which cannot name slean-lean), slean-lean's
/// (`data::derive_rt`) for slean-lean and the others, as their generated derived functions use.
fn runtime_of(dir: &Path) -> &'static str {
    match dir.file_name().and_then(|n| n.to_str()) {
        Some("slean-init") => "crate::derive_rt::Rt",
        Some("slean-lean") => "crate::data::derive_rt::Rt",
        _ => "::slean_lean::data::derive_rt::Rt",
    }
}

/// spec 016: the port entries of the module `path` (`::lean_types::lean::message`): its
/// `#[derive(Lean..)]` items' functions (lean-export-abi's `derived::exports`, read from the
/// module's file, `src/lean/message.rs` or `src/lean/message/mod.rs`), each a declaration and the
/// function instantiated with the runtime `rt` (`::lean_types::lean::message::f::<Rt, _>`). An
/// instance that is the closure over its method stays its crate's generated derived function.
pub(crate) fn derived_entries(
    root: &Path,
    path: &str,
    rt: &str,
) -> Result<Vec<(String, String)>, String> {
    let file = derived_module_file(root, path)?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut out = Vec::new();
    for item in &parsed.items {
        let line = item.span().start().line;
        for d in lean_abi::derived::exports(item)
            .map_err(|e| format!("{}:{line}: {e}", file.display()))?
        {
            if let lean_abi::derived::DerivedKind::Fn { rust, extra } = &d.kind {
                let inferred = ", _".repeat(*extra);
                out.push((d.lean, format!("{path}::{rust}::<{rt}{inferred}>")));
            }
        }
    }
    Ok(out)
}

/// The file of a `derived` line's module (`::lean_types::lean::message`).
fn derived_module_file(root: &Path, path: &str) -> Result<PathBuf, String> {
    let segs: Vec<&str> = path.trim_start_matches("::").split("::").collect();
    let Some((krate, module)) = segs.split_first() else {
        return Err(format!("derived {path}: not a module path"));
    };
    let src = crate::util::crate_dir(&root, krate.replace('_', "-")).join("src");
    let rel = module
        .iter()
        .map(|s| s.trim_start_matches("r#"))
        .collect::<Vec<_>>()
        .join("/");
    [src.join(format!("{rel}.rs")), src.join(&rel).join("mod.rs")]
        .into_iter()
        .find(|f| f.exists())
        .ok_or_else(|| {
            format!(
                "derived {path}: no file for module {rel} in {}",
                src.display()
            )
        })
}

/// `abi-verify --keep-going`: a port the IR cannot back (a derived line's item that instantiates
/// nothing, a declaration with no compiled code) is recorded here, and its crate checked on
/// without it, instead of failing the check.
pub(crate) static DEFERRED_FAILURES: std::sync::Mutex<Option<Vec<String>>> =
    std::sync::Mutex::new(None);

/// spec 016: the functions a `derived ::lean_types::m::{"Lean.T", ..}` line's items'
/// instantiation macros write where the table sits (the crate root): each item's
/// `derived::instantiation` expanded at this crate's runtime (and the line's `in "Lean.M"`, the
/// module of its nullary exports), walked as written there. Their `#[lean_export]`s are the
/// crate's ports (abi-verify checks them like any attribute).
fn instantiated_items(
    root: &Path,
    dir: &Path,
    line: &DerivedLine,
    items: &[String],
    rt: &str,
) -> Result<Vec<FnSite>, String> {
    let path = line.path.as_str();
    let file = derived_module_file(root, path)?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let module = path
        .trim_start_matches("::")
        .split_once("::")
        .map_or("", |(_, m)| m);
    let lean_module = line
        .module
        .as_ref()
        .map_or(String::new(), |m| format!(", {m:?}"));
    let input: proc_macro2::TokenStream = format!("{rt}, {module}{lean_module}")
        .parse()
        .map_err(|e| format!("derived {path}: {e}"))?;
    let lib = dir.join("src/lib.rs");
    let mut out = CrateSource::default();
    let mut found = Vec::new();
    for item in &parsed.items {
        let Some(lean) = lean_abi::derived::item_lean_name(item) else {
            continue;
        };
        if !items.contains(&lean) {
            continue;
        }
        let err = |e: String| format!("derived {path}: {lean}'s instantiation: {e}");
        let mac = match lean_abi::derived::instantiation(item) {
            Ok(Some(mac)) => mac,
            Ok(None) | Err(_) => {
                let e = match lean_abi::derived::instantiation(item) {
                    Err(e) => err(e.to_string()),
                    _ => err("the item derives no function".into()),
                };
                match DEFERRED_FAILURES.lock().unwrap().as_mut() {
                    Some(failures) => {
                        failures.push(e);
                        found.push(lean);
                        continue;
                    }
                    None => return Err(e),
                }
            }
        };
        let mac: syn::ItemMacro = syn::parse2(mac).map_err(|e| err(e.to_string()))?;
        let m = crate::mbe::parse_macro_rules(mac.mac.tokens).map_err(err)?;
        let expanded = crate::mbe::expand(&m, &input)
            .ok_or_else(|| err(format!("no rule matches `{input}`")))?;
        let f: syn::File = syn::parse2(expanded).map_err(|e| err(e.to_string()))?;
        let cx = WalkCtx {
            file: &lib,
            lines: &[],
            renames: &std::sync::Arc::new(HashMap::new()),
            macros: &HashMap::new(),
            depth: 0,
            invocation: None,
        };
        let before = out.fns.len();
        walk(&f.items, "", &cx, &mut out)?;
        for s in &mut out.fns[before..] {
            s.derived_item = Some(lean.clone());
        }
        found.push(lean);
    }
    for missing in items.iter().filter(|i| !found.contains(i)) {
        let e = format!(
            "derived {path}: no #[lean_struct]/#[lean_enum] item \"{missing}\" in {}",
            file.display()
        );
        match DEFERRED_FAILURES.lock().unwrap().as_mut() {
            Some(failures) => failures.push(e),
            None => return Err(e),
        }
    }
    Ok(out.fns)
}

/// A port list's `derived ::module` lines (optionally `# pending (why): `, which each of its
/// entries then is) expanded into one port line per entry (`derived_entries`).
pub(crate) fn expand_derived(root: &Path, text: &str, rt: &str) -> Result<String, String> {
    if !text.contains("derived ::") {
        return Ok(text.to_string());
    }
    let mut out = String::with_capacity(text.len());
    for l in text.split_inclusive('\n') {
        let t = l.trim();
        let (prefix, rest) = match t
            .strip_prefix("# pending (")
            .and_then(|r| r.split_once("): "))
        {
            Some((why, e)) if e.starts_with("derived ") => (format!("# pending ({why}): "), e),
            _ => (String::new(), t),
        };
        let Some(path) = rest.strip_prefix("derived ") else {
            out.push_str(l);
            continue;
        };
        // A listed item's functions are its instantiation's attributes (`instantiated_items`),
        // in the port list as such: no port line.
        let line = DerivedLine::parse(path.trim());
        if line.items.is_some() {
            continue;
        }
        for (lean, rust) in derived_entries(root, &line.path, rt)? {
            out.push_str(&format!("{prefix}{lean} = {rust}\n"));
        }
    }
    Ok(out)
}

/// The modules declared with `#[path = "…"]` (`#[path = "for_.rs"] pub mod r#for;`), by file:
/// the module path its name alone would not give. A `#[path]` outside inline modules is relative
/// to its file's directory; inside one, to a mod-rs file's directory (a non-mod-rs file's with its
/// name as a directory) and the inline modules' names.
fn path_attr_modules(src: &Path, files: &[PathBuf]) -> HashMap<PathBuf, String> {
    fn walk(
        items: &[syn::Item],
        top: &Path,
        inline: &Path,
        module: &str,
        out: &mut HashMap<PathBuf, String>,
    ) {
        for item in items {
            let syn::Item::Mod(m) = item else {
                continue;
            };
            let name = m.ident.to_string();
            let sub = if module.is_empty() {
                name.clone()
            } else {
                format!("{module}::{name}")
            };
            let path = m.attrs.iter().find_map(|a| match &a.meta {
                syn::Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
                    syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(s),
                        ..
                    }) => Some(s.value()),
                    _ => None,
                },
                _ => None,
            });
            match (&m.content, path) {
                (None, Some(p)) => {
                    out.insert(top.join(p), sub);
                }
                (Some((_, items)), p) => {
                    let dir =
                        inline.join(p.unwrap_or_else(|| name.trim_start_matches("r#").into()));
                    walk(items, &dir, &dir, &sub, out);
                }
                (None, None) => {}
            }
        }
    }
    let mut out = HashMap::new();
    for f in files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        if !text.contains("#[path") {
            continue;
        }
        let (Ok(parsed), Ok(rel)) = (syn::parse_file(&text), f.strip_prefix(src)) else {
            continue;
        };
        let Some(module) = out.get(f).cloned().or_else(|| module_of(rel)) else {
            continue;
        };
        let Some(parent) = f.parent() else {
            continue;
        };
        let mod_rs = matches!(
            f.file_name().and_then(|n| n.to_str()),
            Some("mod.rs" | "lib.rs" | "main.rs")
        );
        let inline = if mod_rs {
            parent.to_path_buf()
        } else {
            parent.join(f.file_stem().unwrap_or_default())
        };
        walk(&parsed.items, parent, &inline, &module, &mut out);
    }
    out
}

/// The module a source file (relative to `src/`) defines, as a path from the crate root; `None`
/// for the generated `lean_globals.rs`, which holds no port, and the binaries.
fn module_of(rel: &Path) -> Option<String> {
    let s = rel.to_string_lossy().replace('\\', "/");
    if s == "gen/lean_globals.rs" || s.starts_with("bin/") {
        return None;
    }
    let s = s.strip_suffix(".rs")?;
    let s = s.strip_suffix("/mod").unwrap_or(s);
    if s == "lib" || s == "main" {
        return Some(String::new());
    }
    // A module named after a keyword is written raw (`impl.rs` is `r#impl`).
    Some(
        s.split('/')
            .map(|seg| {
                if syn::parse_str::<syn::Ident>(seg).is_ok() {
                    seg.to_string()
                } else {
                    format!("r#{seg}")
                }
            })
            .collect::<Vec<_>>()
            .join("::"),
    )
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            rs_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "rs") {
            out.push(p);
        }
    }
}

fn is_lean_export(a: &syn::Attribute) -> bool {
    a.path()
        .segments
        .last()
        .is_some_and(|s| s.ident == "lean_export")
}

/// Whether an item derives `lean_derive::LakeConfig` (spec 016).
fn derives_lake_config(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .filter(|a| a.path().is_ident("derive"))
        .any(|a| {
            a.parse_args_with(
                syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
            )
            .is_ok_and(|ps| {
                ps.iter()
                    .any(|p| p.segments.last().is_some_and(|s| s.ident == "LakeConfig"))
            })
        })
}

fn collect_renames(items: &[syn::Item], out: &mut HashMap<String, String>) {
    fn tree(t: &syn::UseTree, out: &mut HashMap<String, String>) {
        match t {
            syn::UseTree::Path(p) => tree(&p.tree, out),
            syn::UseTree::Rename(r) => {
                out.insert(r.rename.to_string(), r.ident.to_string());
            }
            syn::UseTree::Group(g) => g.items.iter().for_each(|t| tree(t, out)),
            _ => {}
        }
    }
    for item in items {
        match item {
            syn::Item::Use(u) => tree(&u.tree, out),
            // `type Al = AssocList<Obj, Obj>;`, `type LOption<T> = lean_types::Option<T>;`: the
            // alias names its target's type.
            syn::Item::Type(t) => {
                if let syn::Type::Path(p) = &*t.ty
                    && let Some(seg) = p.path.segments.last()
                {
                    out.insert(t.ident.to_string(), seg.ident.to_string());
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    collect_renames(items, out);
                }
            }
            syn::Item::Macro(m) => {
                if let Ok(f) = syn::parse2::<syn::File>(m.mac.tokens.clone()) {
                    collect_renames(&f.items, out);
                }
            }
            _ => {}
        }
    }
}

/// A `derived` line (spec 016): the module's path, its listed items if any, and the Lean
/// module their nullary exports belong to (`::lean_types::m::{"Lean.A", "Lean.B"} in "Lean.M"`).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct DerivedLine {
    pub path: String,
    pub items: Option<Vec<String>>,
    pub module: Option<String>,
}

impl DerivedLine {
    /// The line's text, as the table and the derived writer write it.
    pub fn render(&self) -> String {
        let mut s = self.path.clone();
        if let Some(items) = &self.items {
            let l: Vec<String> = items.iter().map(|i| format!("{i:?}")).collect();
            s.push_str(&format!("::{{{}}}", l.join(", ")));
        }
        if let Some(m) = &self.module {
            s.push_str(&format!(" in {m:?}"));
        }
        s
    }

    /// The line read back from its text ([`DerivedLine::render`]'s).
    pub fn parse(line: &str) -> DerivedLine {
        let (rest, module) = match line.rsplit_once(" in \"") {
            Some((r, m)) => (r, Some(m.trim_end_matches('"').to_string())),
            None => (line, None),
        };
        let (path, items) = match rest.split_once("::{") {
            Some((path, list)) => {
                let items = list
                    .trim_end_matches('}')
                    .split(',')
                    .map(|s| s.trim().trim_matches('"').to_string())
                    .filter(|s| !s.is_empty())
                    .collect();
                (path, Some(items))
            }
            None => (rest, None),
        };
        DerivedLine {
            path: path.to_string(),
            items,
            module,
        }
    }
}

fn parse_table(tokens: proc_macro2::TokenStream, t: &mut PortsTable) -> Result<(), String> {
    let parser = |input: syn::parse::ParseStream| -> syn::Result<()> {
        while !input.is_empty() {
            let k: syn::Ident = input.parse()?;
            if k == "derived" {
                // `derived ::lean_types::m;` or `derived ::lean_types::m::{"Lean.T", ..};` (the
                // listed items only, each instantiated by its macro; spec 016).
                input.parse::<Option<syn::Token![::]>>()?;
                let mut segs = vec![
                    input
                        .call(<syn::Ident as syn::ext::IdentExt>::parse_any)?
                        .to_string(),
                ];
                let mut items = None;
                while input.peek(syn::Token![::]) {
                    input.parse::<syn::Token![::]>()?;
                    if input.peek(syn::token::Brace) {
                        let c;
                        syn::braced!(c in input);
                        let l = syn::punctuated::Punctuated::<syn::LitStr, syn::Token![,]>::parse_terminated(&c)?;
                        items = Some(l.into_iter().map(|s| s.value()).collect::<Vec<_>>());
                        break;
                    }
                    segs.push(
                        input
                            .call(<syn::Ident as syn::ext::IdentExt>::parse_any)?
                            .to_string(),
                    );
                }
                // `in "Lean.M"`: the Lean module of the listed items' nullary exports.
                let module = if input.peek(syn::Token![in]) {
                    input.parse::<syn::Token![in]>()?;
                    Some(input.parse::<syn::LitStr>()?.value())
                } else {
                    None
                };
                t.derived.push(
                    DerivedLine {
                        path: format!("::{}", segs.join("::")),
                        items,
                        module,
                    }
                    .render(),
                );
                input.parse::<syn::Token![;]>()?;
                continue;
            }
            let v: syn::LitStr = input.parse()?;
            match k.to_string().as_str() {
                "module" => t.modules.push(v.value()),
                "owns" => t.owns.push(v.value()),
                "unreferenced" => {
                    input.parse::<syn::Token![=]>()?;
                    let why: syn::LitStr = input.parse()?;
                    t.unreferenced.push((v.value(), why.value()));
                }
                "export" => {
                    input.parse::<syn::Token![=]>()?;
                    let p: syn::Path = input.parse()?;
                    if p.leading_colon.is_none() {
                        return Err(syn::Error::new(
                            k.span(),
                            "lean_ports!: an `export` names another crate's function: `::crate::path::f`",
                        ));
                    }
                    let path = quote::quote!(#p).to_string().replace(' ', "");
                    t.exports.push((v.value(), path));
                }
                w => return Err(syn::Error::new(k.span(), format!("lean_ports!: `{w}`"))),
            }
            input.parse::<syn::Token![;]>()?;
        }
        Ok(())
    };
    syn::parse::Parser::parse2(parser, tokens).map_err(|e| e.to_string())
}

/// The function an `export` entry names in another crate (`::slean_lean::data::a::b::f`), with its
/// `#[lean_export]`: read from that crate's file for module `a::b` (`src/a/b.rs`, `src/a/b/mod.rs`,
/// or an inline module of a parent's file); its path stays absolute.
fn foreign_fn(root: &Path, path: &str) -> Result<FnSite, String> {
    let segs: Vec<&str> = path.trim_start_matches("::").split("::").collect();
    let Some((krate, rest)) = segs.split_first() else {
        return Err(format!("{path}: not a path"));
    };
    let Some((_, module)) = rest.split_last() else {
        return Err(format!("{path}: not a function's path"));
    };
    let dir = crate::util::crate_dir(&root, krate.replace('_', "-"));
    let src = dir.join("src");
    let local = rest.join("::");
    for k in (0..=module.len()).rev() {
        let prefix = module[..k]
            .iter()
            .map(|s| s.trim_start_matches("r#"))
            .collect::<Vec<_>>()
            .join("/");
        let candidates = if k == 0 {
            vec![src.join("lib.rs")]
        } else {
            vec![
                src.join(format!("{prefix}.rs")),
                src.join(&prefix).join("mod.rs"),
            ]
        };
        for f in candidates {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", f.display()))?;
            let mut renames = HashMap::new();
            collect_renames(&parsed.items, &mut renames);
            let mut macros = HashMap::new();
            collect_macros(&parsed.items, &f, &mut macros);
            let lines: Vec<&str> = text.lines().collect();
            let mut found = CrateSource::default();
            let cx = WalkCtx {
                file: &f,
                lines: &lines,
                renames: &std::sync::Arc::new(renames),
                macros: &macros,
                depth: 0,
                invocation: None,
            };
            walk(&parsed.items, &module[..k].join("::"), &cx, &mut found)?;
            if let Some(mut site) = found.fns.into_iter().find(|s| s.rust == local) {
                site.rust = path.to_string();
                return Ok(site);
            }
        }
    }
    Err(format!("{path}: no such function in {}", dir.display()))
}

/// The functions other crates' `lean_ports!` tables name (`export`), by absolute path: their
/// own crate's port list leaves them out.
fn claimed_by_others(root: &Path, krate: &str) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    let Ok(rd) = crate::util::read_crate_dirs(&root) else {
        return out;
    };
    for e in rd.flatten() {
        if e.file_name().to_string_lossy() == krate {
            continue;
        }
        let lib = e.path().join("src").join("lib.rs");
        let Ok(text) = std::fs::read_to_string(&lib) else {
            continue;
        };
        if !text.contains("lean_ports!") {
            continue;
        }
        let Ok(parsed) = syn::parse_file(&text) else {
            continue;
        };
        let mut t = PortsTable::default();
        for item in &parsed.items {
            if let syn::Item::Macro(m) = item
                && m.mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|s| s.ident == "lean_ports")
            {
                let _ = parse_table(m.mac.tokens.clone(), &mut t);
            }
        }
        out.extend(t.exports.into_iter().map(|(_, p)| p));
    }
    out
}

/// The first line of a function after its attributes, and its indentation in `lines`.
fn fn_start(f: &syn::ItemFn, lines: &[&str]) -> (usize, String) {
    let vis = match &f.vis {
        syn::Visibility::Inherited => None,
        v => Some(v.span().start().line),
    };
    let sig = f.sig.span().start().line;
    let line = vis.map_or(sig, |v| v.min(sig));
    let text = lines.get(line.saturating_sub(1)).copied().unwrap_or("");
    let indent = text[..text.len() - text.trim_start().len()].to_string();
    (line, indent)
}

/// What a walk over one file's items reads besides the items: the file, its lines, its renames,
/// its own macros (`macro_rules!`, expanded where invoked), and whether the items are a macro's
/// expansion (how deep).
struct WalkCtx<'a> {
    file: &'a Path,
    lines: &'a [&'a str],
    renames: &'a std::sync::Arc<HashMap<String, String>>,
    macros: &'a Macros,
    depth: usize,
    /// The outermost invocation being expanded: its first and last positions (line, column).
    invocation: Option<((usize, usize), (usize, usize))>,
}

/// The `macro_rules!` a file defines (at any module depth), by name.
/// A macro definition: the macro, and the file defining it.
type MacroDef = (std::rc::Rc<crate::mbe::Macro>, PathBuf);
/// Macro definitions by name.
type Macros = HashMap<String, MacroDef>;

fn collect_macros(items: &[syn::Item], file: &Path, out: &mut Macros) {
    for item in items {
        match item {
            syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
                if let Some(id) = &m.ident
                    && let Ok(def) = crate::mbe::parse_macro_rules(m.mac.tokens.clone())
                {
                    out.insert(id.to_string(), (std::rc::Rc::new(def), file.to_path_buf()));
                }
            }
            syn::Item::Mod(md) => {
                if let Some((_, items)) = &md.content {
                    collect_macros(items, file, out);
                }
            }
            _ => {}
        }
    }
}

fn walk(
    items: &[syn::Item],
    module: &str,
    cx: &WalkCtx,
    out: &mut CrateSource,
) -> Result<(), String> {
    let file = cx.file;
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                let rust = if module.is_empty() {
                    name
                } else {
                    format!("{module}::{name}")
                };
                // A macro-written function: its attribute goes inline in the invocation, before
                // its name there.
                let inside = |s: proc_macro2::LineColumn| {
                    cx.invocation
                        .is_some_and(|(a, b)| (s.line, s.column) >= a && (s.line, s.column) <= b)
                };
                // Whether a token is this file's text, there: a token a macro defined in another
                // file transcribes carries a position in that file (spans do not say which file),
                // which may fall inside this invocation by chance (`lean_items! { … }` wrapping a
                // whole file, a `lean_types::lean_elim!` inside it).
                let written_here = |s: proc_macro2::LineColumn, text: &str| {
                    inside(s)
                        && cx.lines.get(s.line.wrapping_sub(1)).is_some_and(|l| {
                            let rest: String = l.chars().skip(s.column).collect();
                            rest.starts_with(text)
                                && !rest[text.len()..]
                                    .starts_with(|c: char| c.is_alphanumeric() || c == '_')
                        })
                };
                // A function written out in a macro's invocation (`lean_items! { pub fn … }`) is
                // edited as written; one the macro writes has its attribute in the invocation.
                let written_out = cx.depth == 0 || written_here(f.sig.fn_token.span.start(), "fn");
                let (line, indent, at) = if written_out {
                    let (l, i) = fn_start(f, cx.lines);
                    (l, i, None)
                } else {
                    let s = f.sig.ident.span().start();
                    // Before the name's visibility when the invocation writes one
                    // (`pub c_x "X" = …`): an attribute precedes it (a matcher's
                    // `$(#[$m:meta])* $vis:vis $name:ident`).
                    let col = cx.lines.get(s.line - 1).map_or(s.column, |l| {
                        let before: String = l.chars().take(s.column).collect();
                        // Back over the qualifiers the invocation writes before the name
                        // (`pub`, `pub(crate)`, `unsafe`, `const`, `extern "C"`, `fn`): an
                        // attribute precedes them (a matcher's `$(#[$m:meta])* pub fn $f:ident`,
                        // `$(#[$m:meta])* $vis:vis $name:ident`).
                        let mut t = before.trim_end();
                        loop {
                            let word_start = |s: &str, b: usize| {
                                s[..b]
                                    .chars()
                                    .last()
                                    .is_none_or(|c| !c.is_alphanumeric() && c != '_')
                            };
                            let next = if t.ends_with(')') {
                                t.rfind("pub(").filter(|&b| {
                                    word_start(t, b) && !t[b..t.len() - 1].contains(')')
                                })
                            } else if t.ends_with('"') {
                                t[..t.len() - 1]
                                    .rfind('"')
                                    .map(|q| t[..q].trim_end())
                                    .and_then(|u| u.strip_suffix("extern"))
                                    .map(str::len)
                                    .filter(|&b| word_start(t, b))
                            } else {
                                ["fn", "pub", "unsafe", "const", "async", "extern"]
                                    .iter()
                                    .find_map(|w| t.strip_suffix(w).map(str::len))
                                    .filter(|&b| word_start(t, b))
                            };
                            match next {
                                Some(b) => t = t[..b].trim_end(),
                                None => break,
                            }
                        }
                        let b = t.len()
                            + before[t.len()..]
                                .find(|c: char| !c.is_whitespace())
                                .unwrap_or(before.len() - t.len());
                        before[..b].chars().count()
                    });
                    (
                        s.line,
                        String::new(),
                        Some(written_here(s, &f.sig.ident.to_string()).then_some((s.line, col))),
                    )
                };
                // One site per `#[lean_export]` (a function may port several declarations: its
                // own and its `_redArg`'s, each its own C entry); one with none.
                let mut attrs = Vec::new();
                for a in f.attrs.iter().filter(|a| is_lean_export(a)) {
                    let args: ExportArgs = a.parse_args().map_err(|e| {
                        format!(
                            "{}:{}: #[lean_export]: {e}",
                            file.display(),
                            a.span().start().line
                        )
                    })?;
                    let (s, e) = if !written_out {
                        // A forwarded attribute's `#[ ]` are the macro's own tokens; its meta is
                        // the invocation's (`edited_texts` widens it to the `#[…]` there).
                        (a.meta.span().start(), a.meta.span().end())
                    } else {
                        (a.span().start(), a.span().end())
                    };
                    attrs.push(Some((
                        ((s.line, e.line), args),
                        ((s.line, s.column), (e.line, e.column)),
                    )));
                }
                if attrs.is_empty() {
                    attrs.push(None);
                }
                for attr in attrs {
                    let inline = at.map(|at| Inline {
                        at,
                        attr: attr.as_ref().map(|(_, cols)| *cols),
                    });
                    out.fns.push(FnSite {
                        file: file.to_path_buf(),
                        rust: rust.clone(),
                        line,
                        indent: indent.clone(),
                        sig: f.sig.clone(),
                        attr: attr.map(|(a, _)| a),
                        renames: cx.renames.clone(),
                        inline,
                        derived_item: None,
                    });
                }
            }
            // `#[derive(lean_derive::LakeConfig)]` (spec 016): the functions the derive
            // writes, described by lean-export-abi's `lake_config::exports`; under the item's
            // `export` flag the derive writes their `#[lean_export]` too.
            syn::Item::Struct(s) if derives_lake_config(&s.attrs) => {
                let input = syn::DeriveInput::from(s.clone());
                let err = |e: syn::Error| {
                    format!(
                        "{}:{}: #[derive(LakeConfig)]: {e}",
                        file.display(),
                        s.span().start().line
                    )
                };
                let exported = lean_abi::lake_config::exported(&input).map_err(err)?;
                let line = s.span().start().line;
                for e in lean_abi::lake_config::exports(&input).map_err(err)? {
                    let lean_abi::derived::DerivedKind::Fn { rust, .. } = &e.kind else {
                        continue;
                    };
                    out.fns.push(FnSite {
                        file: file.to_path_buf(),
                        rust: if module.is_empty() {
                            rust.to_string()
                        } else {
                            format!("{module}::{rust}")
                        },
                        line,
                        indent: String::new(),
                        sig: e.sig.clone(),
                        attr: exported.then(|| ((line, line), e.args.clone())),
                        renames: cx.renames.clone(),
                        inline: None,
                        derived_item: None,
                    });
                }
            }
            syn::Item::Use(u) if matches!(u.vis, syn::Visibility::Public(_)) => {
                // `pub use crate::a::f as g;`, `pub use super::{f, h};`: a function named again
                // here (its path from the crate root resolved through `crate`, `super`, `self`).
                fn names_in(
                    t: &syn::UseTree,
                    prefix: &mut Vec<String>,
                    out: &mut Vec<(String, Vec<String>)>,
                ) {
                    match t {
                        syn::UseTree::Path(p) => {
                            prefix.push(p.ident.to_string());
                            names_in(&p.tree, prefix, out);
                            prefix.pop();
                        }
                        syn::UseTree::Rename(r) => {
                            let mut path = prefix.clone();
                            path.push(r.ident.to_string());
                            out.push((r.rename.to_string(), path));
                        }
                        syn::UseTree::Name(n) => {
                            let mut path = prefix.clone();
                            path.push(n.ident.to_string());
                            out.push((n.ident.to_string(), path));
                        }
                        syn::UseTree::Group(g) => {
                            g.items.iter().for_each(|t| names_in(t, prefix, out))
                        }
                        syn::UseTree::Glob(_) => {}
                    }
                }
                let mut found = Vec::new();
                names_in(&u.tree, &mut Vec::new(), &mut found);
                let here: Vec<String> = if module.is_empty() {
                    Vec::new()
                } else {
                    module.split("::").map(String::from).collect()
                };
                for (name, path) in found {
                    let (mut target, mut rest): (Vec<String>, &[String]) =
                        match path.first().map(String::as_str) {
                            Some("crate") => (Vec::new(), &path[1..]),
                            Some("self") => (here.clone(), &path[1..]),
                            Some("super") => {
                                (here[..here.len().saturating_sub(1)].to_vec(), &path[1..])
                            }
                            // A child module's (`pub use initialize::{init, new};`); another
                            // crate's path names no function of this one, so it resolves to none.
                            Some(_) => (here.clone(), &path[..]),
                            None => continue,
                        };
                    while rest.first().map(String::as_str) == Some("super") {
                        target.pop();
                        rest = &rest[1..];
                    }
                    target.extend(rest.iter().cloned());
                    let alias = if module.is_empty() {
                        name
                    } else {
                        format!("{module}::{name}")
                    };
                    out.aliases.push((
                        alias,
                        target.join("::"),
                        file.to_path_buf(),
                        u.span().start().line,
                    ));
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    let sub = if module.is_empty() {
                        m.ident.to_string()
                    } else {
                        format!("{module}::{}", m.ident)
                    };
                    walk(items, &sub, cx, out)?;
                }
            }
            syn::Item::Macro(m) => {
                let last = m.mac.path.segments.last().map(|s| s.ident.to_string());
                if last.as_deref() == Some("lean_ports") {
                    parse_table(m.mac.tokens.clone(), &mut out.table)
                        .map_err(|e| format!("{}: {e}", file.display()))?;
                } else if m.ident.is_some() {
                    // A `macro_rules!` definition (collected before the walk).
                } else if let Some(def) = macro_named(&m.mac.path, cx) {
                    // An invocation of a crate's own macro (this file's, this crate's, or another
                    // workspace crate's exported one): the items it writes, as rustc would expand
                    // them (a macro that expands to another stops at a depth of 8).
                    let expanded = (cx.depth < 8)
                        .then(|| crate::mbe::expand(&def.0, &m.mac.tokens))
                        .flatten()
                        .and_then(|ts| syn::parse2::<syn::File>(ts).ok());
                    if let Some(f) = expanded {
                        let span = m.mac.delimiter.span().join();
                        let deeper = WalkCtx {
                            file: cx.file,
                            lines: cx.lines,
                            renames: cx.renames,
                            macros: cx.macros,
                            depth: cx.depth + 1,
                            invocation: cx.invocation.or(Some((
                                (span.start().line, span.start().column),
                                (span.end().line, span.end().column),
                            ))),
                        };
                        walk(&f.items, module, &deeper, out)?;
                    } else if carries_export(&m.mac.tokens) {
                        return Err(unread_invocation(file, m, "does not expand to items"));
                    }
                } else if let Ok(f) = syn::parse2::<syn::File>(m.mac.tokens.clone()) {
                    // A macro of items it writes as they are (`lean_items! { … }`).
                    walk(&f.items, module, cx, out)?;
                } else if carries_export(&m.mac.tokens) {
                    return Err(unread_invocation(
                        file,
                        m,
                        "names no macro_rules! xtask reads (or one that does not parse)",
                    ));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Whether a macro invocation's tokens carry a `#[lean_export]` (a port that must not go unread).
fn carries_export(tokens: &proc_macro2::TokenStream) -> bool {
    let t = tokens.to_string();
    t.contains("lean_export (") || t.contains("lean_export ]")
}

/// spec 016: an invocation whose ports the scanner cannot read is an error, never a port list
/// silently short of them.
fn unread_invocation(file: &Path, m: &syn::ItemMacro, why: &str) -> String {
    let name = m
        .mac
        .path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default();
    format!(
        "{}:{}: `{name}!` carries #[lean_export] but {why}: its ports would go unread",
        file.display(),
        m.mac.path.span().start().line
    )
}

thread_local! {
    /// Every crate's own `macro_rules!`, by crate directory, read once (`macro_named`).
    static CRATE_MACROS: std::cell::RefCell<
        HashMap<PathBuf, std::rc::Rc<Macros>>,
    > = Default::default();
}

/// The macros a crate's sources define, by name (`#[macro_export]` ones included).
fn crate_macros(dir: &Path) -> std::rc::Rc<Macros> {
    let read = || {
        let mut out = HashMap::new();
        for f in source_files(&dir.join("src")) {
            if let Ok(text) = std::fs::read_to_string(&f)
                && text.contains("macro_rules!")
                && let Ok(parsed) = syn::parse_file(&text)
            {
                collect_macros(&parsed.items, &f, &mut out);
            }
        }
        std::rc::Rc::new(out)
    };
    CRATE_MACROS.with(|c| {
        c.borrow_mut()
            .entry(dir.to_path_buf())
            .or_insert_with(read)
            .clone()
    })
}

/// The macro an invocation names: the file's own, its crate's (`name!`, `crate::name!`), or a
/// workspace crate's (`slean_lean::builtin_options!`).
fn macro_named(path: &syn::Path, cx: &WalkCtx) -> Option<MacroDef> {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    // The crate the file is in: the directory above its `src`.
    let own = cx
        .file
        .ancestors()
        .find(|p| p.file_name().is_some_and(|n| n == "src"))
        .and_then(Path::parent)?;
    match segs.as_slice() {
        [name] => cx
            .macros
            .get(name)
            .cloned()
            .or_else(|| crate_macros(own).get(name).cloned()),
        // `crate::name!`, `crate::a::b::name!`, `super::name!`, `self::name!` (a `pub(crate) use`
        // re-export): the file's or the crate's macro of that name.
        [k, .., name] if matches!(k.as_str(), "crate" | "super" | "self") => cx
            .macros
            .get(name)
            .cloned()
            .or_else(|| crate_macros(own).get(name).cloned()),
        // `krate::name!`, `krate::a::name!`: a workspace crate's.
        [k, .., name] => {
            // Under crates/, engines/ or ports/: the repository root is two levels up.
            let dir = crate::util::crate_dir(own.parent()?.parent()?, k.replace('_', "-"));
            dir.join("src")
                .is_dir()
                .then(|| crate_macros(&dir).get(name).cloned())
                .flatten()
        }
        _ => None,
    }
}

/// A crate's source files, sorted.
fn source_files(src: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    rs_files(src, &mut files);
    files
}

/// Every function of crate `dir` (with its `#[lean_export]`, if any) and its port table.
pub(crate) fn scan(dir: &Path) -> Result<CrateSource, String> {
    let src = dir.join("src");
    let files = source_files(&src);
    let path_mods = path_attr_modules(&src, &files);
    let mut out = CrateSource::default();
    for f in files {
        let rel = f.strip_prefix(&src).unwrap_or(&f);
        // A file `module_of` leaves out (`lean_globals.rs`) stays out when a `#[path]` declares
        // it (`#[path = "gen/lean_globals.rs"] mod lean_globals;`).
        let Some(module) = module_of(rel).map(|m| path_mods.get(&f).cloned().unwrap_or(m)) else {
            continue;
        };
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        let mut renames = HashMap::new();
        collect_renames(&parsed.items, &mut renames);
        let mut macros = HashMap::new();
        collect_macros(&parsed.items, &f, &mut macros);
        let lines: Vec<&str> = text.lines().collect();
        let cx = WalkCtx {
            file: &f,
            lines: &lines,
            renames: &std::sync::Arc::new(renames),
            macros: &macros,
            depth: 0,
            invocation: None,
        };
        walk(&parsed.items, &module, &cx, &mut out)?;
    }
    // Another crate's table may name one of these functions (its module is that crate's): it is
    // that crate's port, not this one's.
    let root = dir.parent().and_then(Path::parent).unwrap_or(Path::new(""));
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let claimed = claimed_by_others(root, &name);
    if !claimed.is_empty() {
        let ident = name.replace('-', "_");
        for f in &mut out.fns {
            if f.attr.is_some() && claimed.contains(&format!("::{ident}::{}", f.rust)) {
                f.attr = None;
            }
        }
    }
    // This crate's table's `export` entries: other crates' functions.
    for (lean, path) in out.table.exports.clone() {
        let site = foreign_fn(root, &path)?;
        match &site.attr {
            Some((_, a)) if a.lean == lean => out.fns.push(site),
            Some((_, a)) => {
                return Err(format!(
                    "{}: lean_ports! export \"{lean}\" names {path}, whose #[lean_export] is \"{}\"",
                    dir.display(),
                    a.lean
                ));
            }
            None => {
                return Err(format!(
                    "{}: lean_ports! export \"{lean}\" names {path}, which has no #[lean_export]",
                    dir.display()
                ));
            }
        }
    }
    // Its `derived` entries: the functions of the modules whose `#[derive(Lean..)]` items define
    // instances of modules this crate swaps; abi-gen writes their port blocks from the IR.
    let rt = runtime_of(dir);
    for text in out.table.derived.clone() {
        let line = DerivedLine::parse(&text);
        match &line.items {
            None => out.derived.extend(derived_entries(root, &line.path, rt)?),
            Some(items) => {
                let fns = instantiated_items(root, dir, &line, items, rt)?;
                out.fns.extend(fns);
            }
        }
    }
    Ok(out)
}

/// spec 016: a `derived ::module` line stands in one crate's port list only: the module's
/// derived functions' C entries are that crate's ports (two would define them twice).
pub(crate) fn check_derived_unique(root: &Path) -> Result<(), String> {
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    for e in crate::util::read_crate_dirs(&root)
        .into_iter()
        .flatten()
        .flatten()
    {
        let name = e.file_name().to_string_lossy().into_owned();
        let lines = match is_attributed(&e.path()).then(|| scan(&e.path())) {
            Some(Ok(src)) => src.table.derived,
            _ => continue,
        };
        for line in lines {
            // A bare module stands for every item; a listed one for its items (`path "Lean.T"`).
            let DerivedLine { path, items, .. } = DerivedLine::parse(&line);
            let keys: Vec<String> = match items {
                None => vec![path.clone()],
                Some(items) => items.iter().map(|i| format!("{path} {i:?}")).collect(),
            };
            for key in keys {
                if let Some(other) = seen.insert(key.clone(), name.clone())
                    && other != name
                {
                    errors.push(format!(
                        "derived {key}: in {other}'s port list and {name}'s"
                    ));
                }
            }
        }
    }
    // A module listed whole in one crate and by item in another.
    for (key, krate) in &seen {
        if let Some((path, _)) = key.split_once(' ')
            && let Some(other) = seen.get(path)
            && other != krate
        {
            errors.push(format!(
                "derived {key}: in {krate}'s port list, and its whole module in {other}'s"
            ));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "abi-gen: a module's derived instances belong to one crate (spec 016):\n  {}",
            errors.join("\n  ")
        ))
    }
}

/// A port list line for an attributed function (`[# pending (why): ]Lean.X = path[ (via M)][ (ir)]`).
fn entry_line(f: &FnSite) -> String {
    let a = f.args();
    let mut e = format!("{} = {}", a.lean, f.rust);
    if let Some(v) = &a.via {
        e.push_str(&format!(" (via {v})"));
    }
    if a.ir {
        e.push_str(" (ir)");
    }
    match &a.pending {
        Some(why) => format!("# pending ({why}): {e}\n"),
        None => format!("{e}\n"),
    }
}

/// The port list of an attributed crate, in ports.txt's format: its hand entries, its table, and
/// its generated sections (derived instances, generated constants).
pub(crate) fn render_text(c: &CrateSource) -> String {
    let mut s = String::from(
        "# Read from this crate's #[lean_export] attributes and lean_ports! table (spec 016).\n",
    );
    let (mut derived, mut constants) = (String::new(), String::new());
    for f in c.exports() {
        if f.derived_item.is_some() {
            derived.push_str(&entry_line(f));
        } else if f.rust.contains("lean_consts::") {
            constants.push_str(&entry_line(f));
        } else {
            s.push_str(&entry_line(f));
        }
    }
    for m in &c.table.modules {
        s.push_str(&format!("{m} = module\n"));
    }
    for m in &c.table.owns {
        s.push_str(&format!("# owns: {m}\n"));
    }
    for (d, why) in &c.table.unreferenced {
        s.push_str(&format!("# unreferenced ({why}): {d}\n"));
    }
    // The table's `derived` modules head the derived section, as a ports.txt's do (`ports_text`
    // expands them; abi-gen's derived writer rewrites them).
    let lines: String = c
        .table
        .derived
        .iter()
        .map(|p| format!("derived {p}\n"))
        .collect();
    if !derived.is_empty() || !lines.is_empty() {
        let sec = &crate::abi_gen::DERIVED_SECTION;
        s.push_str(&format!("\n{}\n{lines}{derived}{}\n", sec.begin, sec.end));
    }
    if !constants.is_empty() {
        s.push_str(&format!(
            "\n{}\n{constants}{}\n",
            crate::abi_gen::CONSTANTS_BEGIN,
            crate::abi_gen::CONSTANTS_END
        ));
    }
    s
}

// ---- Checking attributes against the IR

/// A result's class (`()`, a scalar's C type, or an object), with `eio ` for an `EIO` result:
/// what the glue's encoding depends on (export! converts an object result through its type's
/// `Value` impl, whatever the type).
fn ret_class(r: &str) -> String {
    // An `EIO` result is the IO result object whatever its value's type (a scalar's boxed in it:
    // `eio u32` and `eio Boxed<u32>` are one ABI).
    if r.starts_with("eio ") {
        return "eio".to_string();
    }
    // `()` is `box(0)`, an object in C.
    let c = match r {
        "u8" | "u16" | "u32" | "u64" | "usize" | "f32" | "f64" => r,
        _ => "object",
    };
    c.to_string()
}

fn is_object(k: &str) -> bool {
    !matches!(
        k,
        "_ O" | "void" | "slot" | "slot owned" | "slot scalar u8" | "u8" | "u16" | "u32" | "u64"
    ) && !matches!(k, "usize" | "f32" | "f64")
        && !k.contains(" as ")
}

/// Whether an argument's kind matches the IR's (spec 016): equal, or two object views of
/// the same ownership — in C an object argument is a `lean_object*`, borrowed or owned, whatever
/// view of it either side names (`Environment` and `LeanEnvironment`, `Trie` and `Trie<Obj>`).
fn param_matches(expected: &str, actual: &str) -> bool {
    if expected == actual {
        return true;
    }
    let split = |k: &str| match k.strip_prefix('&') {
        Some(k) => (true, k.to_string()),
        None => (false, k.to_string()),
    };
    let ((eb, e), (ab, a)) = (split(expected), split(actual));
    eb == ab && is_object(&e) && is_object(&a)
}

/// What differs between the ABI abi-gen derives from the IR (`expected`) and an attribute's
/// (`actual`); empty when they agree.
pub(crate) fn abi_differences(expected: &Skeleton, actual: &Skeleton) -> Vec<String> {
    let mut d = Vec::new();
    if expected.symbol != actual.symbol {
        d.push(format!(
            "symbol {} (IR: {}): add `symbol = \"{}\"`",
            actual.symbol, expected.symbol, expected.symbol
        ));
    }
    if expected.params.len() != actual.params.len() {
        d.push(format!(
            "C arguments ({}) (IR: ({}))",
            actual.params.join(", "),
            expected.params.join(", ")
        ));
    } else {
        for (i, (e, a)) in expected.params.iter().zip(&actual.params).enumerate() {
            if !param_matches(e, a) {
                d.push(format!("x{i}: {a} (IR: {e})"));
            }
        }
        if expected.reprs != actual.reprs {
            d.push(format!(
                "enumerations passed as their representation: {:?} (IR: {:?})",
                actual.reprs, expected.reprs
            ));
        }
    }
    if ret_class(&expected.ret) != ret_class(&actual.ret) || expected.ret_repr != actual.ret_repr {
        d.push(format!("result {} (IR: {})", actual.ret, expected.ret));
    }
    if expected.via != actual.via {
        d.push(format!(
            "monad handle {:?} (IR: {:?})",
            actual.via, expected.via
        ));
    }
    if expected.boxed != actual.boxed {
        d.push(format!(
            "boxed form {:?} (IR: {:?})",
            actual.boxed, expected.boxed
        ));
    }
    if expected.red_arg != actual.red_arg {
        d.push(format!(
            "_redArg form {:?} (IR: {:?})",
            actual.red_arg, expected.red_arg
        ));
    }
    d
}

/// The skeleton of the port block the attribute on `f` stands for (`None`: a constant).
fn actual_skeleton(f: &FnSite, args: &ExportArgs) -> Result<Option<Skeleton>, String> {
    let rust: proc_macro2::TokenStream = f.rust.parse().map_err(|e| format!("{e}"))?;
    let Some(block) = lean_abi::port_block(args, &f.sig, &rust)? else {
        return Ok(None);
    };
    Skeleton::parse(&block.to_string(), &f.rename()).map(Some)
}

/// The C symbols an attributed function's glue defines: its full form, `___boxed`, `_redArg` and
/// `_redArg___boxed` forms (none for a constant).
pub(crate) fn entry_symbols(f: &FnSite) -> Vec<String> {
    let Ok(Some(sk)) = actual_skeleton(f, f.args()) else {
        return Vec::new();
    };
    let mut v = vec![sk.symbol];
    v.extend(sk.boxed);
    if let Some((r, _, rb)) = sk.red_arg {
        v.push(r);
        v.extend(rb);
    }
    v
}

/// The handle a function's first argument names (`&mut MetaM<'_>`), if any.
fn first_handle(sig: &syn::Signature) -> Option<String> {
    let syn::FnArg::Typed(pt) = sig.inputs.first()? else {
        return None;
    };
    let syn::Type::Reference(r) = &*pt.ty else {
        return None;
    };
    r.mutability?;
    let syn::Type::Path(p) = &*r.elem else {
        return None;
    };
    p.path.segments.last().map(|s| s.ident.to_string())
}

/// A type as a block's tokens print it, written back as Rust is (`&lean_types::List<…>`).
fn written_type(raw: &str) -> String {
    raw.replace(" :: ", "::")
        .replace(":: ", "::")
        .replace("< ", "<")
        .replace(" >", ">")
        .replace(" <", "<")
        .replace("& ", "&")
        .replace(" ,", ",")
}

/// The attribute that stands for the port block `block` (abi-gen's, from the declaration's IR) on
/// the function `f`: what the C ABI has that `f`'s signature does not say, over `base` (the Lean
/// name, `via`, `ir`, `pending`); checked to expand to the same ABI.
pub(crate) fn args_from_block(
    block: &str,
    f: &FnSite,
    base: &ExportArgs,
) -> Result<ExportArgs, String> {
    let sk = Skeleton::parse(block, &|s: &str| s.to_string())?;
    let mut a = ExportArgs {
        lean: base.lean.clone(),
        via: base.via.clone(),
        ir: base.ir,
        pending: base.pending.clone(),
        ..Default::default()
    };
    if sk.symbol != lean_abi::mangle(&a.lean) {
        a.symbol = Some(sk.symbol.clone());
    }
    let mut slot = 0;
    for (i, p) in sk.params.iter().enumerate() {
        match p.as_str() {
            "_ O" => a.erased.push(i),
            "slot owned" => {
                a.owned_slots.push(slot);
                slot += 1;
            }
            "slot" | "slot scalar u8" => slot += 1,
            _ => {}
        }
    }
    // A world argument with no monad: `io` when the result is `EIO`, `world` (BaseIO) when plain.
    let world = sk.params.iter().any(|p| p == "void") && sk.via.is_none();
    a.io = world && sk.ret.starts_with("eio ");
    a.world = world && !sk.ret.starts_with("eio ");
    // An argument the function takes generically (`P0`, `&A2`) has the block's C type
    // (`types`): the instance the glue calls it at.
    let generics: Vec<String> = f
        .sig
        .generics
        .type_params()
        .map(|t| t.ident.to_string())
        .collect();
    // An argument-position `impl Trait` (`impl Borrow<Expr>`) is a type parameter too.
    let has_impl = f.sig.inputs.iter().any(
        |x| matches!(x, syn::FnArg::Typed(t) if quote::quote!(#t).to_string().contains("impl ")),
    );
    if !generics.is_empty() || has_impl {
        let rust: Vec<&syn::Type> = f
            .sig
            .inputs
            .iter()
            .filter_map(|x| match x {
                syn::FnArg::Typed(t) => Some(&*t.ty),
                syn::FnArg::Receiver(_) => None,
            })
            .collect();
        let rust = if first_handle(&f.sig).is_some() {
            &rust[1..]
        } else {
            &rust[..]
        };
        let mentions_generic = |t: &syn::Type| {
            quote::quote!(#t)
                .to_string()
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|w| w == "impl" || generics.iter().any(|g| g == w))
        };
        let mut j = 0;
        for (i, p) in sk.params.iter().enumerate() {
            if p == "_ O" {
                continue;
            }
            if p == "void" || p.starts_with("slot") {
                break;
            }
            let Some(t) = rust.get(j) else {
                break;
            };
            j += 1;
            if mentions_generic(t)
                && let Some(Some(raw)) = sk.tys.get(i)
            {
                a.types.push((i, written_type(raw)));
            }
        }
    }
    if let Some(h) = &sk.via {
        let implied = a
            .via
            .as_deref()
            .and_then(lean_abi::handle_of_monad)
            .map(|x| x.name.to_string());
        if implied.as_deref() != Some(h.as_str()) && first_handle(&f.sig).as_deref() != Some(h) {
            a.monad = Some(h.clone());
        }
    }
    a.boxed = sk.boxed.is_some();
    if let Some((_, items, rb)) = &sk.red_arg {
        let mut red = Vec::new();
        for it in items {
            if it == "void" {
                red.push(RedItem::Void);
                continue;
            }
            let (x, borrowed) = match it.strip_suffix(" borrowed") {
                Some(x) => (x, true),
                None => (it.as_str(), false),
            };
            let index = x
                .strip_prefix('x')
                .and_then(|n| n.parse().ok())
                .ok_or_else(|| format!("{}: red_arg item `{it}`", a.lean))?;
            red.push(RedItem::Param { index, borrowed });
        }
        a.red_arg = Some(red);
        a.red_arg_boxed = rb.is_some();
    }
    a.reprs = sk
        .reprs
        .iter()
        .map(|&i| (i, sk.params[i].clone()))
        .collect();
    if sk.ret_repr {
        a.ret_repr = Some(sk.ret.trim_start_matches("eio ").to_string());
    }
    // An argument (or result) the function takes as another type than the IR's C one, which its
    // port block converted (`impl Borrow<Name>` for `&Name`, an enumeration's view for its
    // `u16`), or names through a type alias the attribute's expansion cannot see (`type R =
    // Result<(), E>`, `type LLVMType = usize`): the attribute names the C type (`types(..)`), so
    // its glue converts as the block's. Compared as the expansion sees the signature, unaliased.
    let rust: proc_macro2::TokenStream = f.rust.parse().map_err(|e| format!("{e}"))?;
    let raw = lean_abi::port_block(&a, &f.sig, &rust)
        .ok()
        .flatten()
        .and_then(|b| Skeleton::parse(&b.to_string(), &|s: &str| s.to_string()).ok());
    if let Some(actual) = raw {
        for (i, (want, got)) in sk.params.iter().zip(&actual.params).enumerate() {
            // Not a borrow of what the IR passes owned: no glue converts an owned argument into
            // a borrow it then drops (refused below, FR70).
            let borrows_owned = got.starts_with('&') && !want.starts_with('&');
            if !param_matches(want, got)
                && !borrows_owned
                && !a.types.iter().any(|(j, _)| *j == i)
                && let Some(Some(raw)) = sk.tys.get(i)
            {
                a.types.push((i, written_type(raw)));
            }
        }
        a.types.sort();
        let (want, got) = (sk.ret.as_str(), actual.ret.as_str());
        let differs = match (want.strip_prefix("eio "), got.strip_prefix("eio ")) {
            // An `EIO` value: its class, and whether it is `()` (the glue's unit), must agree.
            (Some(w), Some(g)) => ret_class(w) != ret_class(g) || (w == "()") != (g == "()"),
            _ => ret_class(want) != ret_class(got),
        };
        if differs && let Some(raw) = &sk.ret_ty {
            a.ret_type = Some(written_type(raw));
        }
    }
    match actual_skeleton(f, &a)? {
        Some(actual) => {
            let d = abi_differences(&sk, &actual);
            if !d.is_empty() {
                return Err(format!(
                    "{} ({}): the function's signature does not expand to the IR's ABI: {}",
                    a.lean,
                    f.rust,
                    d.join("; ")
                ));
            }
        }
        None => {
            return Err(format!(
                "{} ({}): a function of no argument, but the IR's has arguments",
                a.lean, f.rust
            ));
        }
    }
    Ok(a)
}

/// A Rust string literal's content (the port block's `"…"`).
fn unescape(s: &str) -> String {
    syn::parse_str::<syn::LitStr>(&format!("\"{s}\""))
        .map(|l| l.value())
        .unwrap_or_else(|_| s.to_string())
}

/// A single parameter borrow flip (`x: T` <-> `x: &T`) to apply to a Rust function.
#[derive(Clone, Debug)]
pub(crate) struct BorrowFlip {
    pub file: PathBuf,
    pub fn_line: usize,
    pub rust_param_idx: usize,
    pub want_ref: bool,
}

/// What `check_items` found: generated functions whose attributes to rewrite, and attributes that
/// do not match the IR.
#[derive(Default)]
pub(crate) struct Check {
    pub fixes: Vec<(FnSite, ExportArgs)>,
    pub errors: Vec<String>,
    /// The C entries of the attributed `@[extern]` declarations checked since the last module's
    /// items ([`check_natives`]): the next module's `keep [..]` references them.
    pub native_keep: Vec<String>,
    pub sync_borrows: bool,
    pub borrow_flips: Vec<BorrowFlip>,
}

/// spec 016: an attributed crate's module items (`port` blocks and `global` lines abi-gen
/// derived from the IR) of module `module`: each port block checked against its function's
/// attribute (a generated function's attribute set to it) and replaced by the module's
/// `keep [..];`, the symbols the attributes define; each `global` of an attributed function
/// checked to be a function of no argument, its attribute's `module` set to `module` (spec 016
/// FR22: the attribute defines the global and its module's initializer stores it), and left out.
/// The blocks and globals of its table's `derived` entries stay (their glue is the module
/// table's, spec 016); any other block with no attributed function is an error.
pub(crate) fn check_items(
    items: &str,
    src: &CrateSource,
    module: &str,
    check: &mut Check,
) -> String {
    let by_lean: HashMap<&str, &FnSite> =
        src.exports().map(|f| (f.args().lean.as_str(), f)).collect();
    // A constant's site by its C symbol (a function may carry several constants' attributes).
    let by_symbol: HashMap<String, &FnSite> =
        src.exports().map(|f| (f.args().symbol(), f)).collect();
    let derived: std::collections::HashSet<&str> =
        src.derived.iter().map(|(l, _)| l.as_str()).collect();
    let mut blocks = Vec::new();
    let mut out = String::new();
    let mut cur: Option<(String, String)> = None;
    for l in items.lines() {
        if let Some((_, b)) = &mut cur {
            b.push_str(l);
            b.push('\n');
            if l == "    }" {
                let (lean, block) = cur.take().expect("in a block");
                if derived.contains(lean.as_str()) {
                    out.push_str(&block);
                } else {
                    blocks.push((lean, block));
                }
            }
            continue;
        }
        if let Some(rest) = l.strip_prefix("    port \"") {
            let lean = rest.split_once("\" = ").map_or(rest, |(n, _)| n);
            cur = Some((unescape(lean), format!("{l}\n")));
            continue;
        }
        if let Some(rest) = l.trim().strip_prefix("global ") {
            let sym: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if let Some(f) = by_symbol.get(&sym) {
                match actual_skeleton(f, f.args()) {
                    Ok(None) => {
                        if f.args().module.as_deref() != Some(module) {
                            let mut a = f.args().clone();
                            a.module = Some(module.to_string());
                            check.fixes.push(((*f).clone(), a));
                        }
                    }
                    Ok(Some(_)) => check.errors.push(format!(
                        "{} ({}): a constant in the IR, but the function takes arguments",
                        f.args().lean,
                        f.rust
                    )),
                    Err(e) => check.errors.push(format!("{}: {e}", f.args().lean)),
                }
                continue;
            }
        }
        out.push_str(l);
        out.push('\n');
    }
    let mut keep = Vec::new();
    for (lean, block) in &blocks {
        let Some(f) = by_lean.get(lean.as_str()) else {
            check
                .errors
                .push(format!("{lean}: a port with no #[lean_export] function"));
            continue;
        };
        let expected = match Skeleton::parse(block, &|s: &str| s.to_string()) {
            Ok(s) => s,
            Err(e) => {
                check.errors.push(format!("{lean}: {e}"));
                continue;
            }
        };
        if f.args().pending.is_none() {
            keep.push(expected.symbol.clone());
            keep.extend(expected.boxed.clone());
            if let Some((r, _, rb)) = &expected.red_arg {
                keep.push(r.clone());
                keep.extend(rb.clone());
            }
        }
        if f.generated() {
            match args_from_block(block, f, f.args()) {
                Ok(a) if &a != f.args() => check.fixes.push(((*f).clone(), a)),
                Ok(_) => {}
                Err(e) => check.errors.push(e),
            }
            continue;
        }
        match actual_skeleton(f, f.args()) {
            Ok(Some(actual)) => {
                let d = abi_differences(&expected, &actual);
                if !d.is_empty() {
                    if check.sync_borrows && f.inline.is_none() && f.derived_item.is_none() {
                        // First check for pure parameter borrow flips (`T` <-> `&T`).
                        let mut flips = Vec::new();
                        if expected.params.len() == actual.params.len()
                            && expected.via == actual.via
                        {
                            let mut rust_idx = usize::from(expected.via.is_some());
                            for (w, g) in expected.params.iter().zip(&actual.params) {
                                if matches!(
                                    w.as_str(),
                                    "_ O" | "void" | "slot" | "slot owned" | "slot scalar u8"
                                ) {
                                    continue;
                                }
                                let w_ref = w.starts_with('&');
                                let g_ref = g.starts_with('&');
                                let w_base = w.trim_start_matches('&');
                                let g_base = g.trim_start_matches('&');
                                if w_ref != g_ref && w_base == g_base {
                                    flips.push(BorrowFlip {
                                        file: f.file.clone(),
                                        fn_line: f.line,
                                        rust_param_idx: rust_idx,
                                        want_ref: w_ref,
                                    });
                                }
                                rust_idx += 1;
                            }
                        }
                        if !flips.is_empty() {
                            check.borrow_flips.extend(flips);
                            continue;
                        }
                        // No parameter borrow flips: try syncing pure attribute flags
                        // (`owned_slots`, `boxed`, `red_arg`, `red_arg_boxed`).
                        if let Ok(a) = args_from_block(block, f, f.args())
                            && &a != f.args()
                        {
                            check.fixes.push(((*f).clone(), a));
                            continue;
                        }
                    }
                    check.errors.push(format!(
                        "{}:{}: #[lean_export(\"{lean}\")] on {}: {}",
                        f.file.display(),
                        f.attr.as_ref().map_or(f.line, |a| a.0.0),
                        f.rust,
                        d.join("; ")
                    ));
                }
            }
            Ok(None) => check.errors.push(format!(
                "{lean} ({}): a function of no argument, but the IR's has arguments",
                f.rust
            )),
            Err(e) => check.errors.push(format!("{lean} ({}): {e}", f.rust)),
        }
    }
    keep.append(&mut check.native_keep);
    if !keep.is_empty() {
        out.push_str(&format!("    keep [{}];\n", keep.join(", ")));
    }
    out
}

/// spec 016: an attributed crate's `@[extern]` declarations whose C entry Rust
/// defines (abi-gen's `native fn` items from the IR, one a line): each checked against its
/// function's attribute, whose `symbol = "<the extern's C symbol>"` makes the attribute's glue
/// that entry, its symbols kept by the module's `keep [..]`. The items no attribute covers are
/// returned.
pub(crate) fn check_natives(natives: &str, src: &CrateSource, check: &mut Check) -> String {
    let by_rust: HashMap<&str, &FnSite> = src.exports().map(|f| (f.rust.as_str(), f)).collect();
    let mut out = String::new();
    for l in natives.lines() {
        let Some((sig, path, boxed)) = native_parts(l) else {
            out.push_str(l);
            out.push('\n');
            continue;
        };
        let Some(f) = by_rust.get(path.strip_prefix("crate::").unwrap_or(path)) else {
            out.push_str(l);
            out.push('\n');
            continue;
        };
        let lean = &f.args().lean;
        let block = native_block(lean, sig, path, boxed);
        let expected = match Skeleton::parse(&block, &|s: &str| s.to_string()) {
            Ok(s) => s,
            Err(e) => {
                check.errors.push(format!("{lean}: {e}"));
                continue;
            }
        };
        match actual_skeleton(f, f.args()) {
            Ok(Some(actual)) => {
                let d = abi_differences(&expected, &actual);
                if !d.is_empty() {
                    check.errors.push(format!(
                        "{}:{}: #[lean_export(\"{lean}\")] on {} (an @[extern] declaration): {}",
                        f.file.display(),
                        f.attr.as_ref().map_or(f.line, |a| a.0.0),
                        f.rust,
                        d.join("; ")
                    ));
                }
            }
            Ok(None) => check.errors.push(format!(
                "{lean} ({}): a function of no argument, but the IR's extern has arguments",
                f.rust
            )),
            Err(e) => check.errors.push(format!("{lean} ({}): {e}", f.rust)),
        }
        if f.args().pending.is_none() {
            check.native_keep.push(expected.symbol.clone());
            check.native_keep.extend(expected.boxed.clone());
        }
    }
    out
}

/// A `native fn sym(..) -> R [via H] = path [boxed b];` item's signature, path and boxed form.
fn native_parts(line: &str) -> Option<(&str, &str, Option<&str>)> {
    let item = line.trim().strip_prefix("native fn ")?.strip_suffix(';')?;
    let (sig, tail) = item.rsplit_once(" = ")?;
    Some(match tail.split_once(" boxed ") {
        Some((p, b)) => (sig, p.trim(), Some(b.trim())),
        None => (sig, tail.trim(), None),
    })
}

/// A native item as the port block of declaration `lean` (the same C entry: the extern's symbol,
/// its boxed form), so it reads as a port's [`Skeleton`].
fn native_block(lean: &str, sig: &str, path: &str, boxed: Option<&str>) -> String {
    let mut b = format!("    port {lean:?} = {path} {{\n        fn {sig};\n");
    if let Some(bs) = boxed {
        b.push_str(&format!("        boxed {bs};\n"));
    }
    b.push_str("    }\n");
    b
}

/// spec 004 FR20: the `lean_ports!` table's `unreferenced "D"` marks for a declaration one of the
/// crate's attributes ports (`#[lean_export("D")]`, not pending): stale by construction (the mark
/// says no Rust provides it).
pub(crate) fn stale_marks(src: &CrateSource) -> Vec<String> {
    let ported: std::collections::HashSet<&str> = src
        .exports()
        .filter(|f| f.args().pending.is_none())
        .map(|f| f.args().lean.as_str())
        .collect();
    src.table
        .unreferenced
        .iter()
        .filter(|(d, _)| ported.contains(d.as_str()))
        .map(|(d, _)| {
            format!("lean_ports! unreferenced {d:?}: a #[lean_export] ports it (delete the mark)")
        })
        .collect()
}

/// Rewrites each function's `#[lean_export]` to its new arguments (inserting one where it has
/// none).
/// spec 016: a generated file's regeneration (`grammar-gen --emit …`) keeps the
/// `#[lean_obj::lean_export(..)]` attributes its functions carried: each goes back before the
/// function of the same name in the new text, as written (a generator writes the functions, the
/// attributes are the crate's port list).
pub(crate) fn carry_attributes(old: &str, new: &str) -> String {
    let mut attrs: HashMap<String, Vec<String>> = HashMap::new();
    let mut pending: Vec<String> = Vec::new();
    let mut lines = old.lines();
    while let Some(l) = lines.next() {
        let t = l.trim_start();
        if t.starts_with("#[lean_obj::lean_export(") {
            // The whole attribute, over several lines when rustfmt broke it.
            let mut attr = l.to_string();
            let mut depth: i32 =
                attr.matches('[').count() as i32 - attr.matches(']').count() as i32;
            while depth > 0 {
                let Some(next) = lines.next() else {
                    break;
                };
                attr.push('\n');
                attr.push_str(next);
                depth += next.matches('[').count() as i32 - next.matches(']').count() as i32;
            }
            pending.push(attr);
            continue;
        }
        if pending.is_empty() {
            continue;
        }
        if let Some(name) = fn_name(t) {
            attrs.entry(name).or_default().append(&mut pending);
        } else if !(t.starts_with("#[") || t.starts_with("///") || t.starts_with("//")) {
            // Not this attribute's function after all (an attribute inside a macro's text).
            pending.clear();
        }
    }
    if attrs.is_empty() {
        return new.to_string();
    }
    let mut out = String::with_capacity(new.len());
    for l in new.lines() {
        let t = l.trim_start();
        if let Some(name) = fn_name(t)
            && let Some(list) = attrs.remove(&name)
        {
            // As it was written (its lines' own indentation): the generator writes the function
            // where it was.
            for a in list {
                for al in a.lines() {
                    out.push_str(al);
                    out.push('\n');
                }
            }
        }
        out.push_str(l);
        out.push('\n');
    }
    out
}

/// The name of the function a line starts (`pub fn name(`, `pub(crate) fn name<`), if any.
fn fn_name(t: &str) -> Option<String> {
    let rest = t
        .strip_prefix("pub(crate) ")
        .or_else(|| t.strip_prefix("pub "))
        .unwrap_or(t);
    let rest = rest.strip_prefix("unsafe ").unwrap_or(rest);
    let rest = rest.strip_prefix("fn ")?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '#')
        .collect();
    (!name.is_empty()).then_some(name)
}

pub(crate) fn set_attributes(edits: &[(FnSite, ExportArgs)]) -> Result<(), String> {
    for (file, text) in edited_texts(edits)? {
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(())
}

/// The end (past its `]`) of the attribute starting at `start` in `text` (`#[…]`, its string
/// literals skipped).
fn attribute_end(text: &str, start: usize) -> Option<usize> {
    let b = text.as_bytes();
    let (mut depth, mut i, mut in_str) = (0i32, start, false);
    while i < b.len() {
        match (in_str, b[i]) {
            (true, b'\\') => i += 1,
            (true, b'"') => in_str = false,
            (false, b'"') => in_str = true,
            (false, b'[' | b'(') => depth += 1,
            (false, b']' | b')') => {
                depth -= 1;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The files `set_attributes` writes, with their new text: each function's attribute written in
/// place, whole lines above a written function (above it when it has none yet: a function the
/// derived writer just wrote), inline in the invocation for a macro-written one
/// (`#[lean_obj::lean_export(..)] name => …`).
pub(crate) fn edited_texts(
    edits: &[(FnSite, ExportArgs)],
) -> Result<HashMap<PathBuf, String>, String> {
    let mut by_file: BTreeMap<&Path, Vec<&(FnSite, ExportArgs)>> = BTreeMap::new();
    for e in edits {
        by_file.entry(e.0.file.as_path()).or_default().push(e);
    }
    let mut out = HashMap::new();
    for (file, es) in by_file {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        // Each line's byte offset; a (line, column) position's.
        let starts: Vec<usize> = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect();
        let at = |(line, col): (usize, usize)| -> usize {
            let s = starts.get(line - 1).copied().unwrap_or(text.len());
            let l = &text[s..];
            s + l.char_indices().nth(col).map_or(l.len(), |(i, _)| i)
        };
        let line_start = |line: usize| starts.get(line - 1).copied().unwrap_or(text.len());
        // (start, end, replacement), applied from the last.
        let mut spans: Vec<(usize, usize, String)> = Vec::new();
        let mut attr_lines: BTreeMap<(usize, usize), Vec<(&FnSite, &ExportArgs)>> = BTreeMap::new();
        for (f, a) in es {
            let missing = || {
                format!(
                    "{}: {} ({}): its macro writes its name itself: its attribute cannot go in the invocation",
                    file.display(),
                    a.lean,
                    f.rust
                )
            };
            match &f.inline {
                Some(inl) => {
                    let attr = format!("#[lean_obj::lean_export({})]", a.render());
                    let Some((s, e)) = inl.attr else {
                        // A function the derived writer just wrote with a macro (`lean_elim!`)
                        // takes its first attribute before its name in the invocation.
                        let p = inl.at.map(at).ok_or_else(missing)?;
                        spans.push((p, p, format!("{attr} ")));
                        continue;
                    };
                    // The meta's span, widened to the `#[` before it and the `]` after.
                    let (s, e) = (at(s), at(e));
                    let open = text[..s]
                        .trim_end()
                        .strip_suffix('[')
                        .map(|t| t.trim_end())
                        .and_then(|t| t.strip_suffix('#'))
                        .map(str::len);
                    let close = text[e..]
                        .find(|c: char| !c.is_whitespace())
                        .filter(|&i| text[e + i..].starts_with(']'));
                    match (open, close) {
                        (Some(o), Some(c)) => spans.push((o, e + c + 1, attr)),
                        _ => {
                            return Err(format!(
                                "{}: no `#[…]` around {}'s attribute in its macro's invocation",
                                file.display(),
                                a.lean
                            ));
                        }
                    }
                }
                None => match &f.attr {
                    // The function's attributes' lines: several when it carries several (a shared
                    // constant's `_auto_N` names, each its own site), rewritten together below.
                    Some(((l0, l1), _)) => attr_lines.entry((*l0, *l1)).or_default().push((f, a)),
                    // A generated function the derived writer just wrote takes its first
                    // attribute above it.
                    None => {
                        let mut new = a.attribute(&f.indent);
                        if !new.ends_with('\n') {
                            new.push('\n');
                        }
                        let p = line_start(f.line);
                        spans.push((p, p, new));
                    }
                },
            }
        }
        // A function's attribute lines: each edited attribute (found by its Lean name) replaced in
        // place, the others kept as they are.
        for ((l0, l1), edits) in attr_lines {
            let (s, e) = (line_start(l0), line_start(l1 + 1));
            let mut block = text[s..e].to_string();
            for (f, a) in edits {
                // The attribute whose first argument is the Lean name (rustfmt may have wrapped it).
                let open = "#[lean_obj::lean_export(";
                let name = format!("{:?}", f.args().lean);
                let found = block.match_indices(open).map(|(i, _)| i).find(|&i| {
                    let rest = block[i + open.len()..].trim_start();
                    rest.strip_prefix(name.as_str()).is_some_and(|r| {
                        let r = r.trim_start();
                        r.starts_with(')') || r.starts_with(',')
                    })
                });
                let Some(i) = found else {
                    return Err(format!(
                        "{}:{l0}: no attribute of {} to rewrite",
                        file.display(),
                        f.args().lean
                    ));
                };
                let Some(end) = attribute_end(&block, i) else {
                    return Err(format!(
                        "{}:{l0}: {}'s attribute does not close",
                        file.display(),
                        f.args().lean
                    ));
                };
                let new = a.attribute(&f.indent);
                block.replace_range(i..end, new.trim_start());
            }
            spans.push((s, e, block));
        }
        spans.sort_by_key(|s| std::cmp::Reverse((s.0, s.1)));
        let mut t = text.clone();
        for (s, e, r) in spans {
            t.replace_range(s..e, &r);
        }
        out.insert(file.to_path_buf(), t);
    }
    Ok(out)
}

// ---- Checking import! against the IR

/// One `lean_obj::import!` item: where it is, its C symbol, and what it passes (the C arguments,
/// or a `pap`'s arity).
struct ImportSite {
    file: PathBuf,
    line: usize,
    symbol: String,
    passed: Result<Vec<lean_abi::import::Passed>, usize>,
}

fn is_import_macro(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| s.ident == "import")
}

fn is_global_macro(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| s.ident == "global")
}

/// A `lean_obj::global!` invocation's statics (`static X: T = "symbol";`): (line, symbol).
fn global_sites_of(
    tokens: proc_macro2::TokenStream,
    file: &Path,
    out: &mut Vec<(PathBuf, usize, String)>,
) {
    let Ok(f) = syn::parse2::<syn::File>(tokens) else {
        return;
    };
    for item in &f.items {
        if let syn::Item::Static(s) = item
            && let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(sym),
                ..
            }) = &*s.expr
        {
            out.push((file.to_path_buf(), s.ident.span().start().line, sym.value()));
        }
    }
}

fn import_sites_of(
    tokens: proc_macro2::TokenStream,
    file: &Path,
    out: &mut Vec<ImportSite>,
    errors: &mut Vec<String>,
) {
    match syn::parse2::<lean_abi::import::Imports>(tokens) {
        Ok(items) => {
            for item in &items.0 {
                let line = item.sig.ident.span().start().line;
                let passed = match &item.pap {
                    Some(arity) => match arity.base10_parse::<usize>() {
                        Ok(n) => Err(n),
                        Err(e) => {
                            errors.push(format!("{}:{line}: {e}", file.display()));
                            continue;
                        }
                    },
                    None => match lean_abi::import::passed(item) {
                        Ok(p) => Ok(p),
                        Err(e) => {
                            errors.push(format!("{}:{line}: {e}", file.display()));
                            continue;
                        }
                    },
                };
                out.push(ImportSite {
                    file: file.to_path_buf(),
                    line,
                    symbol: item.symbol.value(),
                    passed,
                });
            }
        }
        Err(e) => errors.push(format!(
            "{}:{}: import!: {e}",
            file.display(),
            e.span().start().line
        )),
    }
}

/// Every `import!` item (`out`) and `global!` static (`globals`) of `items`, wherever it sits: at an
/// item, a statement or an expression position, in a function body's nested blocks and closures, in
/// an `impl`'s or a trait's functions, in inline modules, and in a macro of items (`lean_items! {
/// … }`). An import nested in a block was missed once (v4.37's `simpArith` pap in a bare block left
/// by a version macro, with v4.36's arity).
fn walk_imports(
    items: &[syn::Item],
    file: &Path,
    out: &mut Vec<ImportSite>,
    globals: &mut Vec<(PathBuf, usize, String)>,
    errors: &mut Vec<String>,
) {
    struct Imports<'a> {
        file: &'a Path,
        out: &'a mut Vec<ImportSite>,
        globals: &'a mut Vec<(PathBuf, usize, String)>,
        errors: &'a mut Vec<String>,
    }
    impl<'ast> syn::visit::Visit<'ast> for Imports<'_> {
        fn visit_macro(&mut self, m: &'ast syn::Macro) {
            if is_import_macro(&m.path) {
                import_sites_of(m.tokens.clone(), self.file, self.out, self.errors);
            } else if is_global_macro(&m.path) {
                global_sites_of(m.tokens.clone(), self.file, self.globals);
            } else if let Ok(f) = syn::parse2::<syn::File>(m.tokens.clone()) {
                // A macro of items (`lean_items! { … }`).
                syn::visit::visit_file(self, &f);
            }
        }
    }
    let mut v = Imports {
        file,
        out,
        globals,
        errors,
    };
    for item in items {
        syn::visit::Visit::visit_item(&mut v, item);
    }
}

/// spec 016: every `lean_obj::import!` item of the workspace checked against its callee's
/// IR: the C arguments it passes (a parameter `T` owned, `&T` borrowed, a scalar, `_` erased, a
/// handle's slots borrowed unless listed `owned`) against the declaration's parameters (a void
/// one is no C argument): their number, and each one's ownership, so that no import borrows what
/// its callee consumes (a double free) or hands over what it only borrows (a leak). A `pap`'s
/// callee takes `arity` owned objects. Returns how many items were checked (an item whose symbol
/// no Lean module of `env` declares, a runtime C function, is not), the mismatches, and the
/// `l_` symbols an `import!` item or a `global!` static names that no declaration of the IR has
/// (its own, its `___boxed` or `___redArg` form, …): a `pap` left naming the boxed form an export
/// dropped links only through the gate's trap (bug-log #43).
pub(crate) fn check_imports(
    root: &Path,
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
) -> Result<(usize, Vec<String>, Vec<String>), String> {
    use slean_ir::interp::Env as _;
    use slean_ir::types::IrType;
    let mut sites = Vec::new();
    let mut globals = Vec::new();
    let mut errors = Vec::new();
    let mut crates: Vec<PathBuf> = crate::util::read_crate_dirs(&root)
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .collect();
    crates.sort();
    for c in crates {
        for f in source_files(&c.join("src")) {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            if !text.contains("import!") && !text.contains("global!") {
                continue;
            }
            match syn::parse_file(&text) {
                Ok(parsed) => {
                    walk_imports(&parsed.items, &f, &mut sites, &mut globals, &mut errors)
                }
                Err(e) => errors.push(format!("{}: {e}", f.display())),
            }
        }
    }
    let needed: std::collections::HashSet<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
    let mut params: HashMap<String, Vec<(IrType, bool)>> = HashMap::new();
    // Every symbol the IR declares a function or constant under.
    let mut declared: std::collections::HashSet<String> = std::collections::HashSet::new();
    for m in env.module_infos()? {
        let Ok(ir) = crate::abi::calls::module_ir(search, &m.name.to_string()) else {
            continue;
        };
        for d in &ir.decls {
            let s = env
                .export_name(d.name())
                .unwrap_or_else(|| env.symbol_stem(d.name()));
            declared.insert(s.clone());
            if needed.contains(s.as_str()) {
                params.insert(
                    s,
                    d.params()
                        .iter()
                        .map(|p| (p.ty.clone(), p.borrow))
                        .collect(),
                );
            }
        }
    }
    let mut checked = 0;
    for s in &sites {
        let Some(ps) = params.get(&s.symbol) else {
            continue;
        };
        checked += 1;
        let at = format!("{}:{}: import of {}", s.file.display(), s.line, s.symbol);
        errors.extend(
            import_mismatches(&s.passed, ps)
                .into_iter()
                .map(|e| format!("{at}: {e}")),
        );
    }
    let mut undefined: Vec<String> = sites
        .iter()
        .map(|s| {
            (
                &s.file,
                s.line,
                &s.symbol,
                if s.passed.is_err() { "pap" } else { "import!" },
            )
        })
        .chain(globals.iter().map(|(f, l, s)| (f, *l, s, "global!")))
        .filter(|(_, _, s, _)| s.starts_with("l_") && !declared.contains(s.as_str()))
        .map(|(f, l, s, kind)| format!("{}:{l}: {kind} {s}", f.display()))
        .collect();
    undefined.sort();
    Ok((checked, errors, undefined))
}

/// Byte offset of a 1-based `(line, col_chars)` position in `src`.
fn line_col_to_byte(src: &str, line: usize, col: usize) -> Option<usize> {
    let mut cur_line = 1usize;
    let mut line_start = 0usize;
    for (idx, ch) in src.char_indices() {
        if cur_line == line {
            return src[line_start..]
                .char_indices()
                .nth(col)
                .map(|(off, _)| line_start + off)
                .or(Some(src.len()));
        }
        if ch == '\n' {
            cur_line += 1;
            line_start = idx + 1;
        }
    }
    if cur_line == line {
        src[line_start..]
            .char_indices()
            .nth(col)
            .map(|(off, _)| line_start + off)
            .or(Some(src.len()))
    } else {
        None
    }
}

fn find_fn_at_line<'a>(items: &'a [syn::Item], target_line: usize) -> Option<&'a syn::ItemFn> {
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                let vis_line = f.vis.span().start().line;
                let fn_line = f.sig.fn_token.span().start().line;
                let ident_line = f.sig.ident.span().start().line;
                if vis_line == target_line || fn_line == target_line || ident_line == target_line {
                    return Some(f);
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content
                    && let Some(found) = find_fn_at_line(inner, target_line)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

/// Apply pure parameter borrow flips (`x: T` <-> `x: &T`) to Rust functions, preserving body
/// semantics via a leading `let x = x.clone();` / `let x = &x;` binding when the parameter is
/// named.
pub(crate) fn apply_borrow_flips(flips: &[BorrowFlip]) -> Result<usize, String> {
    let mut by_file: BTreeMap<&Path, Vec<&BorrowFlip>> = BTreeMap::new();
    for fl in flips {
        by_file.entry(fl.file.as_path()).or_default().push(fl);
    }
    let mut applied = 0usize;
    for (file, file_flips) in by_file {
        let src = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let parsed = syn::parse_file(&src).map_err(|e| format!("{}: {e}", file.display()))?;
        // Collect `(start_byte, end_byte, replacement)` edits.
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        // Group flips by `fn_line` so multiple params on the same fn insert cleanly after `{`.
        let mut by_fn: BTreeMap<usize, Vec<&BorrowFlip>> = BTreeMap::new();
        for fl in file_flips {
            by_fn.entry(fl.fn_line).or_default().push(fl);
        }
        for (fn_line, fn_flips) in by_fn {
            let Some(item_fn) = find_fn_at_line(&parsed.items, fn_line) else {
                eprintln!(
                    "  [borrow-skip] {}:{fn_line}: could not locate ItemFn",
                    file.display()
                );
                continue;
            };
            let mut body_inserts = Vec::new();
            let mut seen_params: std::collections::HashSet<usize> =
                std::collections::HashSet::new();
            for fl in fn_flips {
                if !seen_params.insert(fl.rust_param_idx) {
                    continue;
                }
                let Some(syn::FnArg::Typed(pt)) = item_fn.sig.inputs.iter().nth(fl.rust_param_idx)
                else {
                    continue;
                };
                let ty_start = pt.ty.span().start();
                let Some(ty_byte) = line_col_to_byte(&src, ty_start.line, ty_start.column) else {
                    continue;
                };
                if fl.want_ref {
                    // Add `&` before the type; strip `mut ` on pat if present.
                    edits.push((ty_byte, ty_byte, "&".to_string()));
                    if let syn::Pat::Ident(pi) = &*pt.pat {
                        let name = pi.ident.to_string();
                        if let Some(mut_tok) = pi.mutability {
                            let ms = mut_tok.span().start();
                            let me = mut_tok.span().end();
                            if let (Some(b0), Some(b1)) = (
                                line_col_to_byte(&src, ms.line, ms.column),
                                line_col_to_byte(&src, me.line, me.column),
                            ) {
                                edits.push((b0, b1, String::new()));
                            }
                            if !name.starts_with('_') {
                                body_inserts.push(format!("let mut {name} = {name}.clone();"));
                            }
                        } else if !name.starts_with('_') {
                            body_inserts.push(format!("let {name} = {name}.clone();"));
                        }
                    }
                    applied += 1;
                } else {
                    // Remove leading `&` on the type.
                    if src[ty_byte..].starts_with('&') {
                        edits.push((ty_byte, ty_byte + 1, String::new()));
                        if let syn::Pat::Ident(pi) = &*pt.pat {
                            let name = pi.ident.to_string();
                            if !name.starts_with('_') {
                                body_inserts.push(format!("let {name} = &{name};"));
                            }
                        }
                        applied += 1;
                    }
                }
            }
            if !body_inserts.is_empty() {
                let brace_end = item_fn.block.brace_token.span.open().end();
                if let Some(b) = line_col_to_byte(&src, brace_end.line, brace_end.column) {
                    let ins = format!("\n        {}", body_inserts.join("\n        "));
                    edits.push((b, b, ins));
                }
            }
        }
        if !edits.is_empty() {
            // Sort descending by start byte so earlier offsets stay valid.
            edits.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
            let mut out = src;
            for (s, e, rep) in edits {
                out.replace_range(s..e, &rep);
            }
            std::fs::write(file, out).map_err(|e| format!("{}: {e}", file.display()))?;
        }
    }
    Ok(applied)
}

/// Synchronize `import!` / `pap` ownership mismatches (`___boxed` on `pap`, dropping ` owned(...)`
/// on borrowed monad slots, and toggling `&` on plain `import!` `fn` parameters).
pub(crate) fn sync_imports(
    root: &Path,
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
) -> Result<usize, String> {
    use slean_ir::interp::Env as _;
    use slean_ir::types::IrType;
    let mut sites = Vec::new();
    let mut globals = Vec::new();
    let mut errors = Vec::new();
    let mut crates: Vec<PathBuf> = crate::util::read_crate_dirs(&root)
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .collect();
    crates.sort();
    for c in crates {
        for f in source_files(&c.join("src")) {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            if !text.contains("import!") {
                continue;
            }
            if let Ok(parsed) = syn::parse_file(&text) {
                walk_imports(&parsed.items, &f, &mut sites, &mut globals, &mut errors);
            }
        }
    }
    let needed: std::collections::HashSet<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
    let mut params: HashMap<String, Vec<(IrType, bool)>> = HashMap::new();
    let mut declared: std::collections::HashSet<String> = std::collections::HashSet::new();
    for m in env.module_infos()? {
        let Ok(ir) = crate::abi::calls::module_ir(search, &m.name.to_string()) else {
            continue;
        };
        for d in &ir.decls {
            let s = env
                .export_name(d.name())
                .unwrap_or_else(|| env.symbol_stem(d.name()));
            declared.insert(s.clone());
            if needed.contains(s.as_str()) {
                params.insert(
                    s,
                    d.params()
                        .iter()
                        .map(|p| (p.ty.clone(), p.borrow))
                        .collect(),
                );
            }
        }
    }

    // Group failing sites by file.
    let mut by_file: BTreeMap<&Path, Vec<(&ImportSite, &Vec<(IrType, bool)>)>> = BTreeMap::new();
    for s in &sites {
        let Some(ps) = params.get(&s.symbol) else {
            continue;
        };
        if !import_mismatches(&s.passed, ps).is_empty() {
            by_file.entry(s.file.as_path()).or_default().push((s, ps));
        }
    }
    let mut total = 0usize;
    for (file, file_sites) in by_file {
        let orig = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let mut lines: Vec<String> = orig.lines().map(str::to_string).collect();
        let trailing_nl = orig.ends_with('\n');
        for (s, ps) in file_sites {
            let c: Vec<&(IrType, bool)> = ps.iter().filter(|(t, _)| *t != IrType::Void).collect();
            let idx = s.line.saturating_sub(1);
            if idx >= lines.len() {
                continue;
            }
            match &s.passed {
                Err(_) => {
                    // `pap`: append `___boxed` if the boxed symbol exists.
                    let boxed_sym = format!("{}___boxed", s.symbol);
                    if declared.contains(&boxed_sym) {
                        let old_q = format!("\"{}\"", s.symbol);
                        let new_q = format!("\"{boxed_sym}\"");
                        for j in idx..(idx + 4).min(lines.len()) {
                            if lines[j].contains(&old_q) {
                                lines[j] = lines[j].replacen(&old_q, &new_q, 1);
                                total += 1;
                                break;
                            }
                        }
                    }
                }
                Ok(passed) if passed.len() == c.len() => {
                    // Check for ` owned(...)` on monad handle across lines idx..idx+5.
                    let mut stmt_end = idx;
                    while stmt_end + 1 < lines.len() && !lines[stmt_end].contains(';') {
                        stmt_end += 1;
                    }
                    let stmt: String = lines[idx..=stmt_end].join("\n");
                    if stmt.contains(" owned(") {
                        // Strip ` owned(...)` from the line that has it.
                        for j in idx..=stmt_end {
                            if let Some(pos) = lines[j].find(" owned(")
                                && let Some(end) = lines[j][pos..].find(')')
                            {
                                lines[j].replace_range(pos..pos + end + 1, "");
                                total += 1;
                                break;
                            }
                        }
                        continue;
                    }
                    // Plain `fn name(a: T, b: U, ...) -> R = "sym";` (no `m..` monad handle):
                    if !stmt.contains("..") && stmt.contains("fn ") {
                        // Find parameter list between first `(` and matching `)`.
                        if let Some(p_open) = stmt.find('(')
                            && let Some(p_close) = find_matching_paren(&stmt, p_open)
                        {
                            let params_str = &stmt[p_open + 1..p_close];
                            let parts = split_top_level_commas(params_str);
                            if parts.len() == passed.len() {
                                let mut new_parts = Vec::with_capacity(parts.len());
                                let mut changed = false;
                                for (i, part) in parts.iter().enumerate() {
                                    let (ir_ty, ir_borrow) = c[i];
                                    let p_kind = &passed[i];
                                    let mut p_str = part.clone();
                                    if !ir_ty.is_scalar()
                                        && *ir_ty != IrType::Erased
                                        && let Some(colon) = p_str.find(':')
                                    {
                                        let ty_part = p_str[colon + 1..].trim_start();
                                        let ws_len = p_str[colon + 1..].len() - ty_part.len();
                                        let ty_pos = colon + 1 + ws_len;
                                        if *ir_borrow
                                            && *p_kind == lean_abi::import::Passed::Owned
                                            && !ty_part.starts_with('&')
                                        {
                                            p_str.insert(ty_pos, '&');
                                            changed = true;
                                        } else if !*ir_borrow
                                            && *p_kind == lean_abi::import::Passed::Borrowed
                                            && ty_part.starts_with('&')
                                        {
                                            p_str.remove(ty_pos);
                                            changed = true;
                                        }
                                    }
                                    new_parts.push(p_str);
                                }
                                if changed {
                                    let mut new_stmt = String::new();
                                    new_stmt.push_str(&stmt[..p_open + 1]);
                                    new_stmt.push_str(&new_parts.join(","));
                                    new_stmt.push_str(&stmt[p_close..]);
                                    let new_lines: Vec<String> =
                                        new_stmt.lines().map(str::to_string).collect();
                                    if new_lines.len() == stmt_end - idx + 1 {
                                        for (off, nl) in new_lines.into_iter().enumerate() {
                                            lines[idx + off] = nl;
                                        }
                                        total += 1;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut out = lines.join("\n");
        if trailing_nl {
            out.push('\n');
        }
        if out != orig {
            std::fs::write(file, out).map_err(|e| format!("{}: {e}", file.display()))?;
        }
    }
    Ok(total)
}

fn find_matching_paren(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, ch) in s[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open + i);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth += 1,
            ')' | '>' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = &s[start..];
    if !tail.trim().is_empty() {
        out.push(tail.to_string());
    }
    out
}

/// What differs between what an import passes (its C arguments, or a `pap`'s arity) and its
/// callee's IR parameters (a void one is no C argument); empty when they agree.
fn import_mismatches(
    passed: &Result<Vec<lean_abi::import::Passed>, usize>,
    params: &[(slean_ir::types::IrType, bool)],
) -> Vec<String> {
    use lean_abi::import::Passed;
    use slean_ir::types::IrType;
    let c: Vec<&(IrType, bool)> = params.iter().filter(|(t, _)| *t != IrType::Void).collect();
    let mut errors = Vec::new();
    match passed {
        Err(arity) => {
            if c.len() != *arity {
                errors.push(format!(
                    "pap of arity {arity}, but it takes {} C arguments",
                    c.len()
                ));
            } else if let Some(i) = c.iter().position(|(t, b)| t.is_scalar() || *b) {
                errors.push(format!(
                    "a pap's callee takes owned objects, but argument {i} is {}",
                    if c[i].0.is_scalar() {
                        "a scalar"
                    } else {
                        "borrowed"
                    }
                ));
            }
        }
        Ok(passed) => {
            if passed.len() != c.len() {
                errors.push(format!(
                    "passes {} C arguments, the IR takes {}",
                    passed.len(),
                    c.len()
                ));
                return errors;
            }
            for (i, (p, (t, borrow))) in passed.iter().zip(c.iter().copied()).enumerate() {
                let ok = match t {
                    IrType::Struct(..) | IrType::Union(..) => true,
                    // An irrelevant argument the callee neither reads nor releases: callers pass
                    // `box(0)`, as `_` or an owned `Obj`.
                    IrType::Erased => *p != Passed::Scalar,
                    // A tagged value (a boxed `_boxed` form's world): `box(0)` passes as `_`.
                    IrType::Tagged if *p == Passed::Erased => true,
                    t if t.is_scalar() => matches!(p, Passed::Scalar | Passed::Owned),
                    _ if *borrow => *p == Passed::Borrowed,
                    _ => *p == Passed::Owned,
                };
                if !ok {
                    let ir = match t {
                        IrType::Erased => "erased".to_string(),
                        t if t.is_scalar() => format!("a scalar ({t:?})"),
                        _ if *borrow => "borrowed (@&)".to_string(),
                        _ => "owned".to_string(),
                    };
                    errors.push(format!("C argument {i} is passed {p:?}, the IR's is {ir}"));
                }
            }
        }
    }
    errors
}

/// `cargo xtask abi-verify [--crate <crate>]..`: abi-gen's module tables with nothing written,
/// failing on any attribute whose ABI is not the IR's or any table that does not say what the IR
/// does.
pub fn verify_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut a = vec!["--verify".to_string()];
    a.extend(args);
    crate::abi_gen::run(a.into_iter())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: the symbols abi-verify checks against the IR's declarations: every `import!`
    /// item's (a `pap` too) and every `global!` static's, inside a module, a function or an item
    /// macro.
    #[test]
    fn imports_and_globals_name_their_symbols() {
        let src = "mod m {\n    lean_obj::import! {\n        fn f(a: Obj) -> Obj = \"l_A_f\";\n        pap fn g() -> Closure = \"l_A_g___boxed\" / 2;\n    }\n    lean_obj::global! {\n        pub static X: lean_obj::Obj = \"l_A_x\";\n    }\n}\nfn h() {\n    lean_obj::global! { static Y: lean_obj::Obj = \"l_A_y\"; }\n}\nlean_items! {\n    lean_obj::global! { static Z: lean_obj::Obj = \"l_A_z\"; }\n}\n";
        let parsed = syn::parse_file(src).unwrap();
        let (mut sites, mut globals, mut errors) = (Vec::new(), Vec::new(), Vec::new());
        walk_imports(
            &parsed.items,
            Path::new("m.rs"),
            &mut sites,
            &mut globals,
            &mut errors,
        );
        assert!(errors.is_empty(), "{errors:?}");
        let imports: Vec<(&str, bool)> = sites
            .iter()
            .map(|s| (s.symbol.as_str(), s.passed.is_err()))
            .collect();
        assert_eq!(imports, [("l_A_f", false), ("l_A_g___boxed", true)]);
        let globals: Vec<(usize, &str)> =
            globals.iter().map(|(_, l, s)| (*l, s.as_str())).collect();
        assert_eq!(globals, [(7, "l_A_x"), (11, "l_A_y"), (14, "l_A_z")]);
    }

    /// spec 016: a closed constant (`lean_obj::lean_const!`, lean-obj's exported macro) in its
    /// module's `lean_consts` is scanned from its expansion: the function it defines, with its
    /// attributes.
    #[test]
    fn compact_constants_are_functions_of_their_crate() {
        let root = std::env::temp_dir().join(format!("lean-scan-cst-{}", std::process::id()));
        let obj = root.join("engines/lean-obj/src");
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&obj).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            obj.join("lib.rs"),
            include_str!("../../engines/lean-obj/src/cst.rs"),
        )
        .unwrap();
        std::fs::write(src.join("lib.rs"), "pub mod m;\n").unwrap();
        std::fs::write(
            src.join("m.rs"),
            "pub mod lean_consts {\n    use lean_obj::cst::boxed;\n    lean_obj::lean_const! { pub c_l_m_x \"M.x\" = { boxed(0) } }\n    lean_obj::lean_const! {\n    /// doc\n    #[lean_obj::lean_export(\"M.y\")]\n    pub(crate) c_l_m_y = { let x_1 = boxed(1); x_1 } }\n}\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let fns: Vec<&str> = c.fns.iter().map(|f| f.rust.as_str()).collect();
        assert_eq!(fns, ["m::lean_consts::c_l_m_x", "m::lean_consts::c_l_m_y"]);
        let leans: Vec<&str> = c.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(leans, ["M.y"]);
        assert!(c.fns.iter().all(|f| f.generated()));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: the scanner reads a function's every `#[lean_export]` (one site each, as a
    /// declaration and its `_redArg` may share a function), a `pub use crate::…::f as g;`
    /// re-export (a declaration ported under another name), a module named after a keyword
    /// (`r#impl`), and an alias's target type.
    #[test]
    fn the_scanner_reads_every_way_a_function_is_named() {
        let root = std::env::temp_dir().join(format!("lean-scan-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "pub mod r#impl;\npub use crate::r#impl::f as g;\n",
        )
        .unwrap();
        std::fs::write(
            src.join("impl.rs"),
            "type Al = AssocList<Obj, Obj>;\n#[lean_obj::lean_export(\"A.f\")]\n#[lean_obj::lean_export(\"A.f._redArg\")]\npub fn f(a: &Al) -> bool { true }\n#[lean_obj::lean_export(\"Float.abs\", symbol = \"fabs\", boxed)]\npub fn abs(x: f64) -> f64 { x.abs() }\npub mod exports {\n    pub use super::{f, abs as fabs};\n}\nmod inner {\n    pub fn h() {}\n}\npub use inner::h;\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let leans: Vec<&str> = c.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(leans, ["A.f", "A.f._redArg", "Float.abs"]);
        assert!(
            c.exports()
                .all(|f| f.rust == "r#impl::f" || f.rust == "r#impl::abs")
        );
        let aliases: Vec<(&str, &str)> = c
            .aliases
            .iter()
            .map(|(a, t, ..)| (a.as_str(), t.as_str()))
            .collect();
        assert_eq!(
            aliases,
            [
                ("r#impl::exports::f", "r#impl::f"),
                ("r#impl::exports::fabs", "r#impl::abs"),
                ("r#impl::h", "r#impl::inner::h"),
                ("g", "r#impl::f")
            ]
        );
        assert!(render_text(&c).contains("\nFloat.abs = r#impl::abs\n"));
        let f = c.exports().next().unwrap();
        assert_eq!((f.rename())("Al"), "AssocList");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a function the crate's own macro writes is scanned from the macro's
    /// expansion, with the attribute its invocation forwards; an inline attribute is rewritten in
    /// place there; a macro that cannot carry one is an error, not a lost port.
    #[test]
    fn a_macro_written_function_takes_its_attribute_in_the_invocation() {
        let root = std::env::temp_dir().join(format!("lean-mbe-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        std::fs::write(
            &lib,
            "macro_rules! infos {\n    ($($(#[$m:meta])* $f:ident => $v:expr),* $(,)?) => {\n        $( $(#[$m])* pub fn $f(t: &Obj) -> Obj { t.clone() } )*\n    };\n}\n\ninfos!(#[lean_obj::lean_export(\"X.a\")] a => 1, b => 2);\n",
        )
        .unwrap();
        let dir = root.join("crates/c");
        let c = scan(&dir).unwrap();
        let names: Vec<&str> = c.fns.iter().map(|f| f.rust.as_str()).collect();
        assert_eq!(names, ["a", "b"]);
        let a = c.exports().next().unwrap();
        assert_eq!((a.rust.as_str(), a.args().lean.as_str()), ("a", "X.a"));
        let edit = ExportArgs {
            lean: "X.a2".into(),
            ..Default::default()
        };
        let texts = edited_texts(&[(a.clone(), edit)]).unwrap();
        assert!(
            texts[&lib].contains("infos!(#[lean_obj::lean_export(\"X.a2\")] a => 1"),
            "{}",
            texts[&lib]
        );
        // A macro that forwards no attribute: its invocation no longer matches.
        std::fs::write(
            &lib,
            "macro_rules! plain {\n    ($($f:ident),*) => { $( pub fn $f(t: Obj) -> Obj { t } )* };\n}\n\nplain!(#[lean_obj::lean_export(\"X.c\")] c);\n",
        )
        .unwrap();
        let e = scan(&dir).err().expect("an unread port");
        assert!(e.contains("`plain!` carries #[lean_export]"), "{e}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    fn site(src: &str) -> FnSite {
        let f: syn::ItemFn = syn::parse_str(src).unwrap();
        FnSite {
            file: PathBuf::from("x.rs"),
            rust: format!("m::{}", f.sig.ident),
            line: 1,
            indent: String::new(),
            sig: f.sig,
            attr: None,
            renames: Default::default(),
            inline: None,
            derived_item: None,
        }
    }

    /// spec 016: a generated function's attribute is derived from abi-gen's port block, expanding
    /// back to it (here an enumeration argument, an `IO` function's world and a `_redArg` form).
    #[test]
    fn an_attribute_from_a_port_block_expands_back_to_it() {
        let block = "    port \"X.f\" = crate::m::f {\n        fn l_X_f(x0: u8 as lean_types::E, x1: &lean_types::Context, x2: lean_types::State, x3: void) -> eio lean_types::Prod<lean_obj::Nat, lean_types::State>;\n        boxed l_X_f___boxed;\n        red_arg l_X_f___redArg(x1 borrowed, x2, void) boxed l_X_f___redArg___boxed;\n    }\n";
        let f = site("fn f(e: E, c: &Context, s: State) -> M<Nat> { todo!() }");
        let base = ExportArgs {
            lean: "X.f".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.render(),
            "\"X.f\", io, boxed, red_arg(x1 borrowed, x2, void), red_arg_boxed, repr(x0 = u8)"
        );
    }

    /// spec 016: an argument or result the function takes as another type than the IR's C one
    /// (`impl Borrow<Name>` for `&Name`, an enumeration's view for its `u16`) gets the block's C type
    /// (`types(x0 = "…", ret = "…")`), so its glue converts as the block's did.
    #[test]
    fn a_converted_argument_takes_the_irs_type() {
        // A monadic function whose `EIO` result is a type alias the expansion cannot see through
        // (`type R = Result<(), Exception>`): the IR's `()` is named.
        let block = "    port \"X.d\" = crate::m::d {\n        fn l_X_d(x0: lean_types::init::prelude::Name, x1: lean_obj::Nat, x2: slot, x3: slot cell, x4: void) -> eio () via lean_types::monad::CoreM<'_>;\n        boxed l_X_d___boxed;\n    }\n";
        let f =
            site("fn d(m: &mut lean_types::monad::CoreM<'_>, a: Name, p: Nat) -> R { todo!() }");
        let base = ExportArgs {
            lean: "X.d".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(a.ret_type.as_deref(), Some("()"), "{}", a.render());
        let block = "    port \"X.k\" = crate::m::k {\n        fn l_X_k(x0: &lean_types::init::prelude::Name, x1: u16) -> u16;\n    }\n";
        let f = site("fn k(n: impl std::borrow::Borrow<Name>, s: State) -> State { todo!() }");
        let base = ExportArgs {
            lean: "X.k".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.types,
            [
                (0, "&lean_types::init::prelude::Name".to_string()),
                (1, "u16".to_string())
            ]
        );
        assert_eq!(a.ret_type.as_deref(), Some("u16"));
        let back: ExportArgs = syn::parse_str(&a.render()).unwrap();
        assert_eq!(back, a);
    }

    /// spec 016: a module declared with `#[path = "…"]` (`#[path = "for_.rs"] pub mod r#for;`)
    /// is scanned under its declared name, not its file's.
    #[test]
    fn a_path_attribute_names_the_module() {
        let root = std::env::temp_dir().join(format!("lean-pathattr-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(src.join("outer")).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "pub mod outer {\n    #[path = \"for_.rs\"]\n    pub mod r#for;\n}\n",
        )
        .unwrap();
        std::fs::write(
            src.join("outer/for_.rs"),
            "#[lean_obj::lean_export(\"A.f\")]\npub fn f(x: Obj) -> Obj { x }\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let rust: Vec<&str> = c.exports().map(|f| f.rust.as_str()).collect();
        assert_eq!(rust, ["outer::r#for::f"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a macro invocation carrying a `#[lean_export]` the scanner cannot read (its
    /// macro unknown or unreadable, its tokens no items) is an error, not a port list silently
    /// short of its ports; a generated `lean_globals.rs` that `#[path]` declares stays unscanned.
    #[test]
    fn an_unreadable_invocation_of_a_port_is_an_error() {
        let root = std::env::temp_dir().join(format!("lean-unread-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(src.join("gen")).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/lean_globals.rs\"]\nmod lean_globals;\nunknown! { #[lean_obj::lean_export(\"A.f\")] f => g }\n",
        )
        .unwrap();
        std::fs::write(
            src.join("gen/lean_globals.rs"),
            "#[lean_obj::lean_export(\"A.g\")]\npub fn g() -> u8 { 0 }\n",
        )
        .unwrap();
        let e = scan(&root.join("crates/c"))
            .err()
            .expect("an unread port is an error");
        assert!(e.contains("`unknown!` carries #[lean_export]"), "{e}");
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/lean_globals.rs\"]\nmod lean_globals;\n",
        )
        .unwrap();
        assert!(scan(&root.join("crates/c")).unwrap().fns.is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an argument a function takes generically (`P0`) gets the block's C type
    /// (`types(x0 = "…")`), so its attribute expands to the IR's block — a borrowed list here.
    #[test]
    fn a_generic_argument_takes_the_irs_type() {
        let block = "    port \"Lean.Syntax.instReprTSyntax.repr\" = crate::m::r {\n        fn l_Lean_Syntax_instReprTSyntax_repr(x0: &lean_types::List<lean_types::init::prelude::Name>, x1: lean_types::init::prelude::TSyntax, x2: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format;\n        boxed l_Lean_Syntax_instReprTSyntax_repr___boxed;\n    }\n";
        let f = site("fn r<P0>(_p0: P0, x: TSyntax, prec: &Nat) -> Format { todo!() }");
        let base = ExportArgs {
            lean: "Lean.Syntax.instReprTSyntax.repr".into(),
            ..Default::default()
        };
        let a = args_from_block(block, &f, &base).unwrap();
        assert_eq!(
            a.types,
            [(
                0,
                "&lean_types::List<lean_types::init::prelude::Name>".to_string()
            )]
        );
        assert_eq!(
            a.render(),
            "\"Lean.Syntax.instReprTSyntax.repr\", boxed, types(x0 = \"&lean_types::List<lean_types::init::prelude::Name>\")"
        );
        let back: ExportArgs = syn::parse_str(&a.render()).unwrap();
        assert_eq!(back, a);
    }

    /// spec 016: an `@[extern]` declaration's attribute (`symbol = "<C symbol>"`) is checked
    /// against abi-gen's `native fn` item, which it replaces, its entries kept by the module; one
    /// without the extern's symbol is an error (positive control), and an item no attribute covers
    /// stays.
    #[test]
    fn an_extern_s_attribute_is_checked_against_its_native_item() {
        let natives = "    native fn fabs(x0: f64) -> f64 = crate::m::abs boxed l_Float_abs___boxed;\n    native fn fabsf(x0: f32) -> f32 = crate::m::absf boxed l_Float32_abs___boxed;\n";
        let attributed = |args: &str| {
            let mut f = site("fn abs(x: f64) -> f64 { x.abs() }");
            f.attr = Some(((1, 1), syn::parse_str::<ExportArgs>(args).unwrap()));
            let mut c = CrateSource::default();
            c.fns.push(f);
            c
        };
        let c = attributed("\"Float.abs\", symbol = \"fabs\", boxed");
        let mut check = Check::default();
        let left = check_natives(natives, &c, &mut check);
        assert!(check.errors.is_empty(), "{:?}", check.errors);
        assert_eq!(left, natives.lines().nth(1).unwrap().to_string() + "\n");
        assert_eq!(check.native_keep, ["fabs", "l_Float_abs___boxed"]);
        let kept = check_items("", &c, "M", &mut check);
        assert_eq!(kept, "    keep [fabs, l_Float_abs___boxed];\n");
        let c = attributed("\"Float.abs\", boxed");
        let mut check = Check::default();
        check_natives(natives, &c, &mut check);
        assert!(
            check.errors.iter().any(|e| e.contains("symbol = \"fabs\"")),
            "{:?}",
            check.errors
        );
    }

    /// spec 004 FR20: a `lean_ports!` table's `unreferenced` mark for a declaration an attribute
    /// ports is stale; a pending attribute or another declaration's mark is not (positive control).
    #[test]
    fn a_mark_beside_an_attribute_is_stale() {
        let mut c = CrateSource::default();
        let mut f = site("fn f(x: Name) -> Name { todo!() }");
        f.attr = Some(((1, 1), syn::parse_str::<ExportArgs>("\"A.f\"").unwrap()));
        let mut g = site("fn g(x: Name) -> Name { todo!() }");
        g.attr = Some((
            (1, 1),
            syn::parse_str::<ExportArgs>("\"A.g\", pending = \"why\"").unwrap(),
        ));
        c.fns.extend([f, g]);
        c.table.unreferenced = ["A.f", "A.g", "A.h"]
            .map(|d| (d.to_string(), "oracle refscan: no reference".to_string()))
            .to_vec();
        let stale = stale_marks(&c);
        assert_eq!(stale.len(), 1, "{stale:?}");
        assert!(stale[0].contains("\"A.f\""), "{stale:?}");
    }

    /// spec 016: an attribute whose function takes an argument borrowed that the IR passes
    /// owned is refused, loudly.
    #[test]
    fn a_borrow_the_ir_does_not_have_is_refused() {
        let block = "    port \"X.g\" = crate::m::g {\n        fn l_X_g(x0: lean_types::Name) -> bool;\n        boxed l_X_g___boxed;\n    }\n";
        let f = site("fn g(n: &Name) -> bool { todo!() }");
        let base = ExportArgs {
            lean: "X.g".into(),
            ..Default::default()
        };
        let e = args_from_block(block, &f, &base).unwrap_err();
        assert!(e.contains("x0: &Name (IR: Name)"), "{e}");
    }

    /// spec 016: in C an object argument is a `lean_object*`: two views of one ownership agree
    /// (an alias, a type argument left out), a borrow and an owned one or an object and a scalar do
    /// not; `()` is `box(0)`, an object.
    #[test]
    fn object_views_of_one_ownership_agree() {
        assert!(param_matches("LeanEnvironment", "Environment"));
        assert!(param_matches("&Trie<Obj>", "&Trie"));
        assert!(param_matches(
            "Expr",
            "impl std :: borrow :: Borrow < Expr >"
        ));
        assert!(!param_matches("&Name", "Name"));
        assert!(!param_matches("usize", "Obj"));
        assert!(!param_matches("u8 as Kind", "Kind"));
        assert_eq!(ret_class("eio ()"), ret_class("eio Obj"));
        // An `EIO` result's value is boxed in the result object, whatever its type (`Lake.Script.run`
        // returns `Boxed<u32>` for the IR's `eio u32`); a plain scalar result is no object.
        assert_eq!(ret_class("eio u32"), ret_class("eio Boxed<u32>"));
        assert_ne!(ret_class("u8"), ret_class("Obj"));
    }

    /// spec 016: an import's ownership is checked against its callee's IR: a borrow of what
    /// the callee consumes (`Expr.numObjs e`, Dec 16: a double free), an owned argument it only
    /// borrows (a leak), a missing argument, and a pap's arity are each reported; `_` and an owned
    /// `box(0)` pass an erased argument, `_` a `_boxed` form's world.
    #[test]
    fn an_imports_ownership_is_the_irs() {
        use lean_abi::import::Passed::*;
        use slean_ir::types::IrType;
        let obj = |borrow| (IrType::Object, borrow);
        // `Lean.Expr.numObjs (e : Expr) : IO Nat`: `(Object, Void)`.
        let num_objs = [obj(false), (IrType::Void, false)];
        assert_eq!(
            import_mismatches(&Ok(vec![Borrowed]), &num_objs),
            ["C argument 0 is passed Borrowed, the IR's is owned"]
        );
        assert!(import_mismatches(&Ok(vec![Owned]), &num_objs).is_empty());
        assert_eq!(
            import_mismatches(&Ok(vec![Owned]), &[obj(true)]),
            ["C argument 0 is passed Owned, the IR's is borrowed (@&)"]
        );
        let boxed = [obj(false), obj(false), (IrType::Tagged, false)];
        assert_eq!(
            import_mismatches(&Ok(vec![Owned, Owned]), &boxed),
            ["passes 2 C arguments, the IR takes 3"]
        );
        assert!(import_mismatches(&Ok(vec![Owned, Owned, Erased]), &boxed).is_empty());
        assert!(
            import_mismatches(
                &Ok(vec![Owned, Erased]),
                &[(IrType::Erased, false), obj(false)]
            )
            .len()
                == 1
        );
        assert!(
            import_mismatches(
                &Ok(vec![Owned, Owned]),
                &[(IrType::Erased, false), obj(false)]
            )
            .is_empty()
        );
        assert_eq!(
            import_mismatches(&Err(3), &[obj(false), obj(false), obj(false), obj(false)]),
            ["pap of arity 3, but it takes 4 C arguments"]
        );
    }

    /// spec 016 FR16: every `import!` of a file is checked, wherever it sits: at the top, in a
    /// function's nested block (where v4.37's `simpArith` pap, with v4.36's arity 14 for the IR's
    /// 15, went unchecked), in a closure, in an `impl`'s function and in a macro of items. Positive
    /// control: the nested pap's wrong arity is reported.
    #[test]
    fn imports_are_checked_wherever_they_sit() {
        use slean_ir::types::IrType;
        let src = r#"
            lean_obj::import! { pap fn top() -> Closure = "l_top" / 1; }
            fn f(d: Obj) -> Closure {
                let _ = &d;
                {
                    lean_obj::import! { pap fn p(d: Obj) -> Closure = "l_nested___boxed" / 14; }
                    p(d)
                }
            }
            fn g() -> Obj {
                let h = || {
                    lean_obj::import! { fn c(x: Obj) -> Obj = "l_in_closure"; }
                    c(Obj::boxed(0))
                };
                h()
            }
            struct S;
            impl S {
                fn m() {
                    lean_obj::import! { fn i(x: &Obj) -> Obj = "l_in_impl"; }
                }
            }
            lean_items! { lean_obj::import! { fn v(x: Obj) -> Obj = "l_in_items"; } }
        "#;
        let parsed = syn::parse_file(src).unwrap();
        let (mut sites, mut errors) = (Vec::new(), Vec::new());
        walk_imports(
            &parsed.items,
            Path::new("f.rs"),
            &mut sites,
            &mut Vec::new(),
            &mut errors,
        );
        assert!(errors.is_empty(), "{errors:?}");
        let symbols: Vec<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
        assert_eq!(
            symbols,
            [
                "l_top",
                "l_nested___boxed",
                "l_in_closure",
                "l_in_impl",
                "l_in_items"
            ]
        );
        let nested = &sites[1];
        assert_eq!(nested.passed, Err(14));
        let params = vec![(IrType::Object, false); 15];
        assert_eq!(
            import_mismatches(&nested.passed, &params),
            ["pap of arity 14, but it takes 15 C arguments"]
        );
    }

    /// spec 016: a crate's table names another crate's attributed function (`export`): it is
    /// this crate's port, read from that function's attribute, and not its own crate's.
    #[test]
    fn an_export_entry_names_another_crates_function() {
        let root = std::env::temp_dir().join(format!("lean-export-{}", std::process::id()));
        let a = root.join("crates/a/src");
        let b = root.join("crates/b/src");
        std::fs::create_dir_all(a.join("m")).unwrap();
        std::fs::create_dir_all(&b).unwrap();
        std::fs::write(
            a.join("lib.rs"),
            "pub mod m;\n#[lean_obj::lean_export(\"A.own\")]\npub fn own(n: Name) -> Name { n }\n",
        )
        .unwrap();
        std::fs::write(
            a.join("m.rs"),
            "#[lean_obj::lean_export(\"X.f\", boxed)]\npub fn f(n: &Name) -> bool { true }\n",
        )
        .unwrap();
        std::fs::write(
            b.join("lib.rs"),
            "lean_obj::lean_ports! {\n    export \"X.f\" = ::a::m::f;\n}\n",
        )
        .unwrap();
        std::fs::write(b.join("module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        let sb = scan(&root.join("crates/b")).unwrap();
        let t = render_text(&sb);
        assert!(t.contains("X.f = ::a::m::f\n"), "{t}");
        let f = sb.exports().find(|f| f.args().lean == "X.f").unwrap();
        assert_eq!(f.args().render(), "\"X.f\", boxed");
        let sa = scan(&root.join("crates/a")).unwrap();
        let own: Vec<&str> = sa.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(own, ["A.own"]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: the functions `#[derive(LakeConfig)]` writes are scanned from the
    /// item's description, attributed under the item's `export` flag (with its options) only.
    #[test]
    fn a_lake_configuration_s_functions_take_the_export_flag() {
        let root = std::env::temp_dir().join(format!("lean-lakecfg-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        let item = |flag: &str| {
            format!(
                "#[derive(lean_derive::LakeConfig)]\n#[lake({flag}config = \"Lake.XConfig\", to_toml(x_1: Name, cfg: Obj, acc: Obj))]\nstruct XConfig {{}}\n"
            )
        };
        let dir = root.join("crates/c");
        std::fs::write(&lib, item("")).unwrap();
        let c = scan(&dir).unwrap();
        assert_eq!(c.fns.len(), 1);
        assert_eq!(c.fns[0].rust, "x_config_to_toml");
        assert!(c.fns[0].attr.is_none());
        let lean = "_private.Lake.CLI.Translate.Toml.0.Lake.XConfig.toToml";
        std::fs::write(&lib, item("export(to_toml(boxed)), ")).unwrap();
        let c = scan(&dir).unwrap();
        let boxed = ExportArgs {
            lean: lean.into(),
            boxed: true,
            ..Default::default()
        };
        assert_eq!(c.exports().next().map(|f| f.args()), Some(&boxed));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an attribute the invocation writes before the function's visibility
    /// (`lean_const! { #[..] pub c "X" = … }`) is read where a matcher's
    /// `$(#[$m:meta])* $vis:vis $name:ident` forwards it.
    #[test]
    fn an_attribute_goes_before_the_invocations_visibility() {
        let root = std::env::temp_dir().join(format!("lean-vis-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "macro_rules! k {\n    ($(#[$m:meta])* $vis:vis $name:ident $lean:literal = $body:expr) => {\n        $(#[$m])* $vis fn $name() -> Obj { $body }\n    };\n}\n\nk! { #[lean_obj::lean_export(\"X.c\")] pub c \"X.c\" = { todo!() } }\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let leans: Vec<(&str, &str)> = c
            .exports()
            .map(|f| (f.rust.as_str(), f.args().lean.as_str()))
            .collect();
        assert_eq!(leans, [("c", "X.c")]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a port list's `derived ::module` line reads as one port line per function that
    /// module's `#[derive(Lean..)]` items define, instantiated with the crate's runtime (an instance
    /// that is the closure over its method stays a generated derived function); a pending line's
    /// entries are pending.
    #[test]
    fn a_derived_line_reads_as_its_modules_derived_exports() {
        let root = std::env::temp_dir().join(format!("lean-derived-{}", std::process::id()));
        let lt = root.join("ports/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let rt = "crate::derive_rt::Rt";
        let text = "Lean.Foo = foo\n# --- derived ---\nderived ::lean_types::lean::message\n";
        // The instance's method, then the enumeration's eliminators: `.elim` per constructor,
        // generic in its minor premise (its motive erased), and `ctorElim`.
        let entries = "Lean.instBEqMessageSeverity.beq = ::lean_types::lean::message::lean_inst_beq_message_severity_beq::<crate::derive_rt::Rt>\nLean.MessageSeverity.information.elim = ::lean_types::lean::message::lean_message_severity_information_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.warning.elim = ::lean_types::lean::message::lean_message_severity_warning_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.error.elim = ::lean_types::lean::message::lean_message_severity_error_elim::<crate::derive_rt::Rt, _>\nLean.MessageSeverity.ctorElim = ::lean_types::lean::message::lean_message_severity_ctor_elim::<crate::derive_rt::Rt, _, _>\n";
        assert_eq!(
            expand_derived(&root, text, rt).unwrap(),
            format!("Lean.Foo = foo\n# --- derived ---\n{entries}")
        );
        let pending = "# pending (why): derived ::lean_types::lean::message\n";
        let pending_entries: String = entries
            .lines()
            .map(|l| format!("# pending (why): {l}\n"))
            .collect();
        assert_eq!(expand_derived(&root, pending, rt).unwrap(), pending_entries);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: a table's `derived ::lean_types::m::{"Lean.T"}` line instantiates the listed
    /// items by their macros where the table sits: their functions are the crate's attributed
    /// ports (in the derived section), the line expands to no port line, its text (the
    /// `in "Lean.M"` tail included) reads and renders back, and an item belongs to one crate's
    /// list.
    #[test]
    fn a_listed_derived_item_is_its_instantiation_s_attributes() {
        let root = std::env::temp_dir().join(format!("lean-derived-list-{}", std::process::id()));
        let lt = root.join("ports/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let c = root.join("crates/c");
        std::fs::create_dir_all(c.join("src")).unwrap();
        std::fs::write(c.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            c.join("src/lib.rs"),
            "lean_obj::lean_ports! {\n    derived ::lean_types::lean::message::{\"Lean.MessageSeverity\"};\n}\n",
        )
        .unwrap();
        let src = scan(&c).unwrap();
        assert_eq!(
            src.table.derived,
            ["::lean_types::lean::message::{\"Lean.MessageSeverity\"}"]
        );
        assert!(src.derived.is_empty());
        let beq = src
            .exports()
            .find(|f| f.args().lean == "Lean.instBEqMessageSeverity.beq")
            .expect("the instance's method, from its instantiation");
        assert_eq!(beq.rust, "lean_inst_beq_message_severity_beq");
        assert_eq!(beq.derived_item.as_deref(), Some("Lean.MessageSeverity"));
        let text = render_text(&src);
        let section = text
            .split_once(crate::abi_gen::DERIVED_SECTION.begin)
            .unwrap()
            .1;
        assert!(
            section
                .contains("Lean.instBEqMessageSeverity.beq = lean_inst_beq_message_severity_beq"),
            "{text}"
        );
        assert!(
            !expand_derived(&root, &text, "crate::derive_rt::Rt")
                .unwrap()
                .contains("::lean_types::lean::message::lean_inst_beq")
        );
        // The Lean module of the listed items' nullary exports (`in "Lean.M"`) round-trips through
        // the table, its text canonical.
        let mut with_module = PortsTable::default();
        parse_table(
            "derived ::lean_types::lean::message::{\"Lean.MessageSeverity\"} in \"Lean.Message\";"
                .parse()
                .unwrap(),
            &mut with_module,
        )
        .unwrap();
        let line = DerivedLine::parse(&with_module.derived[0]);
        assert_eq!(
            line,
            DerivedLine {
                path: "::lean_types::lean::message".into(),
                items: Some(vec!["Lean.MessageSeverity".into()]),
                module: Some("Lean.Message".into()),
            }
        );
        assert_eq!(
            line.render(),
            "::lean_types::lean::message::{\"Lean.MessageSeverity\"} in \"Lean.Message\""
        );
        // A second crate listing the same item.
        let d = root.join("crates/d");
        std::fs::create_dir_all(d.join("src")).unwrap();
        std::fs::write(d.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            d.join("src/lib.rs"),
            std::fs::read_to_string(c.join("src/lib.rs")).unwrap(),
        )
        .unwrap();
        let e = check_derived_unique(&root).unwrap_err();
        assert!(e.contains("\"Lean.MessageSeverity\""), "{e}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016: an attributed crate's port list reads as ports.txt did: hand entries, the
    /// table, then the derived section.
    #[test]
    fn the_port_list_reads_from_attributes() {
        let mut c = CrateSource::default();
        let mut f = site("fn f(x: Name) -> Name { todo!() }");
        f.attr = Some((
            (1, 1),
            ExportArgs {
                lean: "Lean.f".into(),
                pending: Some("why".into()),
                ..Default::default()
            },
        ));
        let mut d = site("fn lean_inst() -> Obj { todo!() }");
        d.rust = "lean_inst".into();
        d.derived_item = Some("Lean.T".into());
        d.attr = Some((
            (1, 1),
            ExportArgs {
                lean: "Lean.inst".into(),
                ..Default::default()
            },
        ));
        c.fns = vec![f, d];
        c.table.modules.push("Lean.M".into());
        let t = render_text(&c);
        let ports = crate::abi::calls::exports::read_ports(&t).unwrap();
        assert_eq!(ports.len(), 3);
        assert!(t.contains("# pending (why): Lean.f = m::f\n"));
        assert!(t.contains("Lean.M = module\n"));
        assert!(t.contains(&format!(
            "{}\nLean.inst = lean_inst\n{}",
            crate::abi_gen::DERIVED_SECTION.begin,
            crate::abi_gen::DERIVED_SECTION.end
        )));
        // The table's `derived` modules head the derived section, as a ports.txt's.
        c.table.derived.push("::lean_types::lean::message".into());
        assert!(render_text(&c).contains(&format!(
            "{}\nderived ::lean_types::lean::message\nLean.inst = lean_inst\n",
            crate::abi_gen::DERIVED_SECTION.begin
        )));
    }

    /// spec 016: the abi module reads an attributed crate's port list through xtask's reader
    /// (its attributes rendered), not through its ports.txt, which it no longer has.
    #[test]
    fn the_generators_read_an_attributed_crates_port_list() {
        let root = std::env::temp_dir().join(format!("lean-plist-{}", std::process::id()));
        let dir = root.join("crates/c");
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("src/module_init.rs"), EMPTY_TABLE_FOR_TEST).unwrap();
        std::fs::write(
            dir.join("src/lib.rs"),
            "#[lean_obj::lean_export(\"Lean.f\")]\npub fn f(x: u8) -> u8 { x }\n",
        )
        .unwrap();
        let text = crate::abi::port_list(&dir).unwrap();
        assert!(text.contains("\nLean.f = f\n"), "{text}");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
