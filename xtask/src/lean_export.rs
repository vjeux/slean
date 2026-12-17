//! spec 016 FR67: crates whose ports are `#[lean_export]` attributes on their Rust functions,
//! with no ports.txt. This module reads such a crate's port list from those attributes and its
//! `lean_obj::lean_ports!` table, in ports.txt's own format ([`ports_text`], which every reader of
//! a crate's ports goes through); checks each attribute against the port block abi-gen derives
//! from the declaration's IR ([`check_items`], run by `abi-gen --exports` and `cargo xtask
//! abi-verify`); keeps the attributes of the generated files (derived instances, generated
//! constants) canonical; and migrates a ports.txt crate to attributes (`cargo xtask
//! migrate-ports-to-macro <crate>`).

use lean_export_abi::{ExportArgs, RedItem, Skeleton};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use syn::spanned::Spanned;

pub const MIGRATE_USAGE: &str = "  migrate-ports-to-macro <crate>
      spec 016 FR67: move every entry of crates/<crate>/ports.txt onto its function as a
      #[lean_export] attribute (checked against the generated port block), the rest into a
      lean_ports! table, and delete the ports.txt; then run abi-gen --exports --crate <crate>.";
pub const VERIFY_USAGE: &str = "  abi-verify [--crate NAME]...
      spec 016 FR70: check every #[lean_export] attribute of the attributed crates against the
      declaration's IR, as abi-gen --exports does (writes nothing).";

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
    /// A function `#[derive(lean_derive::LakeConfig)]` writes (spec 016 FR50, FR51): where its
    /// item's `export` flag goes (line, column just inside `#[lake(`). The derive writes its
    /// attribute under that flag (lean-export-abi `lake_config::exports`).
    pub lake: Option<(usize, usize)>,
    /// A function a listed derived item's instantiation macro writes where the crate's
    /// lean_ports! table lists it (`derived ::lean_types::m::{"Lean.T"}`, spec 016 FR69): the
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
    /// The macro writing it, and the file defining that macro.
    pub writer: Option<MacroDef>,
}

impl FnSite {
    pub fn args(&self) -> &ExportArgs {
        &self.attr.as_ref().expect("an attributed function").1
    }

    /// A function of a generated file (derived instances) or a closed constant (spec 016 FR70: a
    /// module's `lean_consts`).
    pub fn generated(&self) -> bool {
        self.rust.starts_with("derived::") || self.rust.contains("lean_consts::")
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
    /// items export (spec 016 FR69).
    pub derived: Vec<String>,
    /// `native "Float.abs" = crate::path;`: an `@[extern]` declaration whose C entry is a runtime
    /// symbol (`fabs`): abi-gen's `native fn` item, calling the function.
    pub natives: Vec<(String, String)>,
}

/// A crate's functions and port table.
#[derive(Clone, Default)]
pub(crate) struct CrateSource {
    pub fns: Vec<FnSite>,
    pub table: PortsTable,
    /// Its table's `derived` entries (spec 016 FR69): a declaration and the instantiated derive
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

/// Whether `dir` is a ported crate whose ports are attributes: generated exports and no
/// ports.txt.
pub(crate) fn is_attributed(dir: &Path) -> bool {
    !dir.join("ports.txt").exists() && dir.join("src").join("gen").join("exports.rs").exists()
}

/// Whether `dir` is a ported crate (ports.txt, or attributes).
pub(crate) fn has_ports(dir: &Path) -> bool {
    dir.join("ports.txt").exists() || is_attributed(dir)
}

/// `dir`'s port list as written: its ports.txt, or the same text read from its attributes and port
/// table (the writers of a generated section read this).
pub(crate) fn ports_text_raw(dir: &Path) -> std::io::Result<String> {
    let p = dir.join("ports.txt");
    if p.exists() || !is_attributed(dir) {
        return std::fs::read_to_string(p);
    }
    scan(dir)
        .map(|c| render_text(&c))
        .map_err(std::io::Error::other)
}

/// `dir`'s port list, every `derived ::module` line expanded into the port lines of the derived
/// instances that module's `#[derive(Lean..)]` items define (spec 016 FR69): what every reader of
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

/// spec 016 FR69: the port entries of the module `path` (`::lean_types::lean::message`): its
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
        for d in lean_export_abi::derived::exports(item)
            .map_err(|e| format!("{}:{line}: {e}", file.display()))?
        {
            if let lean_export_abi::derived::DerivedKind::Fn { rust, extra } = &d.kind {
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
    let src = root
        .join("crates")
        .join(krate.replace('_', "-"))
        .join("src");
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

/// spec 016 FR69: the functions a `derived ::lean_types::m::{"Lean.T", ..}` line's items'
/// instantiation macros write where the table sits (the crate root): each item's
/// `derived::instantiation` expanded at this crate's runtime, walked as written there. Their
/// `#[lean_export]`s are the crate's ports (abi-verify checks them like any attribute).
fn instantiated_items(
    root: &Path,
    dir: &Path,
    path: &str,
    items: &[String],
    rt: &str,
    overlay: &HashMap<PathBuf, String>,
) -> Result<Vec<FnSite>, String> {
    let file = derived_module_file(root, path)?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let module = path
        .trim_start_matches("::")
        .split_once("::")
        .map_or("", |(_, m)| m);
    let input: proc_macro2::TokenStream = format!("{rt}, {module}")
        .parse()
        .map_err(|e| format!("derived {path}: {e}"))?;
    let lib = dir.join("src/lib.rs");
    let mut out = CrateSource::default();
    let mut found = Vec::new();
    for item in &parsed.items {
        let Some(lean) = lean_export_abi::derived::item_lean_name(item) else {
            continue;
        };
        if !items.contains(&lean) {
            continue;
        }
        let err = |e: String| format!("derived {path}: {lean}'s instantiation: {e}");
        let mac = lean_export_abi::derived::instantiation(item)
            .map_err(|e| err(e.to_string()))?
            .ok_or_else(|| err("the item derives no function".into()))?;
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
            writer: None,
            overlay,
        };
        let before = out.fns.len();
        walk(&f.items, "", &cx, &mut out)?;
        for s in &mut out.fns[before..] {
            s.derived_item = Some(lean.clone());
        }
        found.push(lean);
    }
    if let Some(missing) = items.iter().find(|i| !found.contains(i)) {
        return Err(format!(
            "derived {path}: no #[lean_struct]/#[lean_enum] item \"{missing}\" in {}",
            file.display()
        ));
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
        let (path, items) = derived_parts(path.trim());
        if items.is_some() {
            continue;
        }
        for (lean, rust) in derived_entries(root, path, rt)? {
            out.push_str(&format!("{prefix}{lean} = {rust}\n"));
        }
    }
    Ok(out)
}

/// The modules declared with `#[path = "…"]` (`#[path = "for_.rs"] pub mod r#for;`), by file:
/// the module path its name alone would not give. A `#[path]` outside inline modules is relative
/// to its file's directory; inside one, to a mod-rs file's directory (a non-mod-rs file's with its
/// name as a directory) and the inline modules' names.
fn path_attr_modules(
    src: &Path,
    files: &[PathBuf],
    overlay: &HashMap<PathBuf, String>,
) -> HashMap<PathBuf, String> {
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
        let text = match overlay.get(f) {
            Some(t) => t.clone(),
            None => match std::fs::read_to_string(f) {
                Ok(t) => t,
                Err(_) => continue,
            },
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
/// for the generated exports, which hold no port.
fn module_of(rel: &Path) -> Option<String> {
    let s = rel.to_string_lossy().replace('\\', "/");
    if s == "gen/exports.rs" || s == "gen/lean_globals.rs" || s.starts_with("bin/") {
        return None;
    }
    // The derived instances' files are re-exported at `derived::` (`pub use file::*`).
    if s.starts_with("gen/derived/") {
        return Some("derived".into());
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

/// Whether an item derives `lean_derive::LakeConfig` (spec 016 FR50, FR51).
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

/// Whether a macro of items compiles its body on the default Lean version: a version gate
/// (`slean_version::if_ge_4_35!`, `if_lt_4_37!`, `if_4_36!`) that includes it, or any other
/// macro (`lean_items!`); `if_else_ge_*` (two branches) is not read.
fn on_default_version(path: &syn::Path) -> bool {
    let Some(name) = path.segments.last().map(|s| s.ident.to_string()) else {
        return true;
    };
    let default = slean_version::LeanMinor::ALL
        .iter()
        .find(|m| m.is_default())
        .map_or(0, |m| m.minor());
    let n = |p: &str| name.strip_prefix(p).and_then(|n| n.parse::<usize>().ok());
    if name.starts_with("if_else_") {
        false
    } else if let Some(v) = n("if_ge_4_") {
        default >= v
    } else if let Some(v) = n("if_lt_4_") {
        default < v
    } else if let Some(v) = n("if_4_") {
        default == v
    } else {
        true
    }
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

/// A `derived` line's text: the module's path, and its listed items if any
/// (`::lean_types::m::{"Lean.A", "Lean.B"}`).
pub(crate) fn derived_line(path: &str, items: Option<&[String]>) -> String {
    match items {
        None => path.to_string(),
        Some(items) => {
            let l: Vec<String> = items.iter().map(|i| format!("{i:?}")).collect();
            format!("{path}::{{{}}}", l.join(", "))
        }
    }
}

/// A `derived` line's module path and listed items (`None`: every item).
pub(crate) fn derived_parts(line: &str) -> (&str, Option<Vec<String>>) {
    match line.split_once("::{") {
        Some((path, rest)) => {
            let items = rest
                .trim_end_matches('}')
                .split(',')
                .map(|s| s.trim().trim_matches('"').to_string())
                .filter(|s| !s.is_empty())
                .collect();
            (path, Some(items))
        }
        None => (line, None),
    }
}

fn parse_table(tokens: proc_macro2::TokenStream, t: &mut PortsTable) -> Result<(), String> {
    let parser = |input: syn::parse::ParseStream| -> syn::Result<()> {
        while !input.is_empty() {
            let k: syn::Ident = input.parse()?;
            if k == "derived" {
                // `derived ::lean_types::m;` or `derived ::lean_types::m::{"Lean.T", ..};` (the
                // listed items only, each instantiated by its macro; spec 016 FR69).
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
                t.derived.push(derived_line(
                    &format!("::{}", segs.join("::")),
                    items.as_deref(),
                ));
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
                "native" => {
                    input.parse::<syn::Token![=]>()?;
                    let p: syn::Path = input.parse()?;
                    let path = quote::quote!(#p).to_string().replace(' ', "");
                    let path = path.strip_prefix("crate::").unwrap_or(&path).to_string();
                    t.natives.push((v.value(), path));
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
    let dir = root.join("crates").join(krate.replace('_', "-"));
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
                writer: None,
                overlay: &HashMap::new(),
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
    let Ok(rd) = std::fs::read_dir(root.join("crates")) else {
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
    /// The macro whose expansion the items are (the innermost), and its file.
    writer: Option<MacroDef>,
    /// Edited sources not yet written (`scan_overlay`), read before the files.
    overlay: &'a HashMap<PathBuf, String>,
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
                // edited as written; one the macro writes takes its attribute inline before its
                // name, when the name is the invocation's (the macro's own name takes none).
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
                        writer: cx.writer.clone(),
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
                        lake: None,
                        derived_item: None,
                    });
                }
            }
            // `#[derive(lean_derive::LakeConfig)]` (spec 016 FR50, FR51): the functions the derive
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
                let exported = lean_export_abi::lake_config::exported(&input).map_err(err)?;
                // Just inside `#[lake(`: where the migrator writes `export, `.
                let flag = s
                    .attrs
                    .iter()
                    .find(|a| a.path().is_ident("lake"))
                    .and_then(|a| match &a.meta {
                        syn::Meta::List(l) => Some(l.delimiter.span().open().end()),
                        _ => None,
                    })
                    .map(|p| (p.line, p.column));
                let line = s.span().start().line;
                for e in lean_export_abi::lake_config::exports(&input).map_err(err)? {
                    let lean_export_abi::derived::DerivedKind::Fn { rust, .. } = &e.kind else {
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
                        lake: flag,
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
                } else if let Some(branch) = version_branch(&m.mac) {
                    // `if_else_ge_4_36!({ … } else { … })`: the default version's branch.
                    if let Ok(f) = syn::parse2::<syn::File>(branch) {
                        walk(&f.items, module, cx, out)?;
                    }
                } else if is_version_gate(&m.mac.path) {
                    if on_default_version(&m.mac.path)
                        && let Ok(f) = syn::parse2::<syn::File>(m.mac.tokens.clone())
                    {
                        walk(&f.items, module, cx, out)?;
                    }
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
                            writer: Some(def.clone()),
                            overlay: cx.overlay,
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

/// spec 016 FR67: an invocation whose ports the scanner cannot read is an error, never a port list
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

/// Whether a macro is one of slean-version's gates (`if_ge_4_35!`, `if_lt_4_37!`, `if_4_36!`,
/// `if_else_ge_4_36!`).
fn is_version_gate(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| {
        let n = s.ident.to_string();
        ["if_ge_4_", "if_lt_4_", "if_4_", "if_else_"]
            .iter()
            .any(|p| n.starts_with(p))
    })
}

/// The branch the default version compiles of `if_else_ge_4_N!({ then } else { els })` (also
/// `if_else_lt_4_N!`, `if_else_4_N!`).
fn version_branch(mac: &syn::Macro) -> Option<proc_macro2::TokenStream> {
    let name = mac.path.segments.last()?.ident.to_string();
    let rest = name.strip_prefix("if_else_")?;
    let default = slean_version::LeanMinor::ALL
        .iter()
        .find(|m| m.is_default())
        .map_or(0, |m| m.minor());
    let v = |p: &str| rest.strip_prefix(p).and_then(|n| n.parse::<usize>().ok());
    let then = if let Some(n) = v("ge_4_") {
        default >= n
    } else if let Some(n) = v("lt_4_") {
        default < n
    } else {
        default == v("4_")?
    };
    let toks: Vec<proc_macro2::TokenTree> = mac.tokens.clone().into_iter().collect();
    match toks.as_slice() {
        [
            proc_macro2::TokenTree::Group(a),
            proc_macro2::TokenTree::Ident(e),
            proc_macro2::TokenTree::Group(b),
        ] if e == "else" => Some(if then { a.stream() } else { b.stream() }),
        _ => None,
    }
}

thread_local! {
    /// Every crate's own `macro_rules!`, by crate directory, read once (`macro_named`).
    static CRATE_MACROS: std::cell::RefCell<
        HashMap<PathBuf, std::rc::Rc<Macros>>,
    > = Default::default();
    /// The crates' macros as the overlay of edited sources being scanned has them
    /// (`scan_overlay`, which empties it first).
    static OVERLAY_MACROS: std::cell::RefCell<
        HashMap<PathBuf, std::rc::Rc<Macros>>,
    > = Default::default();
}

/// Starts the span map over (proc-macro2's positions, 4 GiB of parsed text a thread at most), with
/// the macros read before, whose tokens carried the old spans: called where no earlier span's
/// position is asked for again.
fn fresh_spans() {
    CRATE_MACROS.with(|c| c.borrow_mut().clear());
    OVERLAY_MACROS.with(|c| c.borrow_mut().clear());
    proc_macro2::extra::invalidate_current_thread_spans();
}

/// The macros a crate's sources define, by name (`#[macro_export]` ones included).
fn crate_macros(dir: &Path, overlay: &HashMap<PathBuf, String>) -> std::rc::Rc<Macros> {
    let read = || {
        let mut out = HashMap::new();
        for f in default_files(&dir.join("src")) {
            let text = match overlay.get(&f) {
                Some(t) => Some(t.clone()),
                None => std::fs::read_to_string(&f).ok(),
            };
            if let Some(text) = text
                && text.contains("macro_rules!")
                && let Ok(parsed) = syn::parse_file(&text)
            {
                collect_macros(&parsed.items, &f, &mut out);
            }
        }
        std::rc::Rc::new(out)
    };
    // Edited sources not yet written (a migration's) are read afresh, once per `scan_overlay`
    // (re-reading per invocation parsed a large crate's macro files thousands of times, past the
    // span map's 4 GiB of positions).
    if overlay.keys().any(|f| f.starts_with(dir)) {
        return OVERLAY_MACROS.with(|c| {
            c.borrow_mut()
                .entry(dir.to_path_buf())
                .or_insert_with(read)
                .clone()
        });
    }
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
            .or_else(|| crate_macros(own, cx.overlay).get(name).cloned()),
        // `crate::name!`, `crate::a::b::name!`, `super::name!`, `self::name!` (a `pub(crate) use`
        // re-export): the file's or the crate's macro of that name.
        [k, .., name] if matches!(k.as_str(), "crate" | "super" | "self") => cx
            .macros
            .get(name)
            .cloned()
            .or_else(|| crate_macros(own, cx.overlay).get(name).cloned()),
        // `krate::name!`, `krate::a::name!`: a workspace crate's.
        [k, .., name] => {
            let dir = own.parent()?.join(k.replace('_', "-"));
            dir.join("src")
                .is_dir()
                .then(|| crate_macros(&dir, cx.overlay).get(name).cloned())
                .flatten()
        }
        _ => None,
    }
}

/// The source files of a crate that only another Lean version compiles: a module declared inside a
/// version gate that excludes the default version (`slean_version::if_ge_4_37! { pub mod v437; }`),
/// with every file under it (`v437.rs`, `v437/`).
fn gated_out(files: &[PathBuf]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for f in files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        if !text.contains("if_") {
            continue;
        }
        let Ok(parsed) = syn::parse_file(&text) else {
            continue;
        };
        // Where this file's `mod x;` items live.
        let dir = match f.file_name().and_then(|n| n.to_str()) {
            Some("lib.rs" | "main.rs" | "mod.rs") => f.parent().map(Path::to_path_buf),
            _ => Some(f.with_extension("")),
        };
        let Some(dir) = dir else {
            continue;
        };
        for item in &parsed.items {
            let syn::Item::Macro(m) = item else {
                continue;
            };
            if on_default_version(&m.mac.path) {
                continue;
            }
            let Ok(body) = syn::parse2::<syn::File>(m.mac.tokens.clone()) else {
                continue;
            };
            for i in &body.items {
                if let syn::Item::Mod(md) = i
                    && md.content.is_none()
                {
                    out.push(dir.join(format!("{}.rs", md.ident)));
                    out.push(dir.join(md.ident.to_string()));
                }
            }
        }
    }
    out
}

/// A crate's source files the default Lean version compiles, sorted.
fn default_files(src: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    rs_files(src, &mut files);
    let gated = gated_out(&files);
    files.retain(|f| !gated.iter().any(|g| f == g || f.starts_with(g)));
    files
}

/// Every function of crate `dir` (with its `#[lean_export]`, if any) and its port table.
pub(crate) fn scan(dir: &Path) -> Result<CrateSource, String> {
    scan_overlay(dir, &HashMap::new())
}

/// [`scan`], reading a file's text from `overlay` when it holds one (a migration's edits before
/// they are written).
pub(crate) fn scan_overlay(
    dir: &Path,
    overlay: &HashMap<PathBuf, String>,
) -> Result<CrateSource, String> {
    OVERLAY_MACROS.with(|c| c.borrow_mut().clear());
    let src = dir.join("src");
    let files = default_files(&src);
    let path_mods = path_attr_modules(&src, &files, overlay);
    let mut out = CrateSource::default();
    for f in files {
        let rel = f.strip_prefix(&src).unwrap_or(&f);
        // A file `module_of` leaves out (the generated exports, `lean_globals.rs`) stays out
        // when a `#[path]` declares it (`#[path = "gen/exports.rs"] mod exports;`).
        let Some(module) = module_of(rel).map(|m| path_mods.get(&f).cloned().unwrap_or(m)) else {
            continue;
        };
        let text = match overlay.get(&f) {
            Some(t) => t.clone(),
            None => std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?,
        };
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
            writer: None,
            overlay,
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
    for line in out.table.derived.clone() {
        match derived_parts(&line) {
            (path, None) => out.derived.extend(derived_entries(root, path, rt)?),
            (path, Some(items)) => {
                let fns = instantiated_items(root, dir, path, &items, rt, overlay)?;
                out.fns.extend(fns);
            }
        }
    }
    Ok(out)
}

/// spec 016 FR69: a `derived ::module` line stands in one crate's port list only: the module's
/// derived functions' C entries are that crate's ports (two would define them twice).
pub(crate) fn check_derived_unique(root: &Path) -> Result<(), String> {
    let mut seen: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    for e in std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
    {
        let name = e.file_name().to_string_lossy().into_owned();
        let mut lines: Vec<String> = std::fs::read_to_string(e.path().join("ports.txt"))
            .unwrap_or_default()
            .lines()
            .filter_map(|l| {
                l.trim()
                    .strip_prefix("derived ")
                    .map(|p| p.trim().to_string())
            })
            .collect();
        if is_attributed(&e.path())
            && let Ok(src) = scan(&e.path())
        {
            lines.extend(src.table.derived);
        }
        for line in lines {
            // A bare module stands for every item; a listed one for its items (`path "Lean.T"`).
            let (path, items) = derived_parts(&line);
            let keys: Vec<String> = match items {
                None => vec![path.to_string()],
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
            "abi-gen: a module's derived instances belong to one crate (spec 016 FR69):\n  {}",
            errors.join("\n  ")
        ))
    }
}

/// The files (repository-relative) the `derived ::module` lines of every crate's ports.txt read:
/// inputs of the generators that read port lists (spec 016 FR69).
pub(crate) fn derived_inputs(root: &Path) -> Vec<String> {
    let mut out = Vec::new();
    for e in std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
    {
        let Ok(text) = ports_text_raw(&e.path()) else {
            continue;
        };
        for l in text.lines() {
            let Some(path) = l.trim().strip_prefix("derived ::") else {
                continue;
            };
            let segs: Vec<&str> = derived_parts(path.trim())
                .0
                .split("::")
                .map(|s| s.trim_start_matches("r#"))
                .collect();
            if let Some((krate, module)) = segs.split_first() {
                let src = format!(
                    "crates/{}/src/{}",
                    krate.replace('_', "-"),
                    module.join("/")
                );
                for f in [format!("{src}.rs"), format!("{src}/mod.rs")] {
                    if root.join(&f).exists() {
                        out.push(f);
                    }
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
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
        "# Read from this crate's #[lean_export] attributes and lean_ports! table (spec 016 FR67).\n",
    );
    let (mut derived, mut constants) = (String::new(), String::new());
    for f in c.exports() {
        if f.rust.starts_with("derived::") || f.derived_item.is_some() {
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
    for (d, rust) in &c.table.natives {
        s.push_str(&format!("{d} = {rust}\n"));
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

/// Whether an argument's kind matches the IR's (spec 016 FR70): equal, or two object views of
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
    let Some(block) = lean_export_abi::port_block(args, &f.sig, &rust)? else {
        return Ok(None);
    };
    Skeleton::parse(&block.to_string(), &f.rename()).map(Some)
}

/// Whether an attributed function defines a C entry (a function, not a constant's global).
pub(crate) fn is_function_port(f: &FnSite) -> bool {
    matches!(actual_skeleton(f, f.args()), Ok(Some(_)))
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
    if sk.symbol != lean_export_abi::mangle(&a.lean) {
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
            .and_then(lean_export_abi::handle_of_monad)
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
    let raw = lean_export_abi::port_block(&a, &f.sig, &rust)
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

/// The `port` blocks of a module's items (abi-gen's `port_items` text), by their declaration,
/// and its other lines.
fn split_items(items: &str) -> (Vec<(String, String)>, Vec<String>) {
    let (mut blocks, mut other) = (Vec::new(), Vec::new());
    let mut cur: Option<(String, String)> = None;
    for l in items.lines() {
        if let Some((_, b)) = &mut cur {
            b.push_str(l);
            b.push('\n');
            if l == "    }" {
                blocks.push(cur.take().expect("in a block"));
            }
            continue;
        }
        if let Some(rest) = l.strip_prefix("    port \"") {
            let lean = rest.split_once("\" = ").map_or(rest, |(n, _)| n);
            cur = Some((unescape(lean), format!("{l}\n")));
        } else {
            other.push(l.to_string());
        }
    }
    (blocks, other)
}

/// A Rust string literal's content (the port block's `"…"`).
fn unescape(s: &str) -> String {
    syn::parse_str::<syn::LitStr>(&format!("\"{s}\""))
        .map(|l| l.value())
        .unwrap_or_else(|_| s.to_string())
}

/// What `check_items` found: generated functions whose attributes to rewrite, and attributes that
/// do not match the IR.
#[derive(Default)]
pub(crate) struct Check {
    pub fixes: Vec<(FnSite, ExportArgs)>,
    pub errors: Vec<String>,
}

/// spec 016 FR70: an attributed crate's module items (`port` blocks and `global` lines abi-gen
/// derived from the IR): each port block checked against its function's attribute (a generated
/// function's attribute set to it) and replaced by the module's `keep [..];`, the symbols the
/// attributes define; each `global` checked to be a function of no argument. The blocks of its
/// table's `derived` entries stay (their glue is the block's, spec 016 FR69); any other block with
/// no attributed function is an error.
pub(crate) fn check_items(items: &str, src: &CrateSource, check: &mut Check) -> String {
    let by_lean: HashMap<&str, &FnSite> =
        src.exports().map(|f| (f.args().lean.as_str(), f)).collect();
    let by_rust: HashMap<&str, &FnSite> = src.exports().map(|f| (f.rust.as_str(), f)).collect();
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
        if let Some(rest) = l.trim().strip_prefix("global ")
            && let Some((_, path)) = rest.trim_end_matches(';').split_once(" = ")
        {
            let rust = path.trim().strip_prefix("crate::").unwrap_or(path.trim());
            if let Some(f) = by_rust.get(rust) {
                match actual_skeleton(f, f.args()) {
                    Ok(None) => {}
                    Ok(Some(_)) => check.errors.push(format!(
                        "{} ({}): a constant in the IR, but the function takes arguments",
                        f.args().lean,
                        f.rust
                    )),
                    Err(e) => check.errors.push(format!("{}: {e}", f.args().lean)),
                }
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
    if !keep.is_empty() {
        out.push_str(&format!("    keep [{}];\n", keep.join(", ")));
    }
    out
}

/// The re-exports a migration replaced with attributes (`pub use crate::a::f as g;`, named only
/// by the port list): each one-line item whose alias the crate's sources name nowhere else is
/// deleted (no dead code).
fn remove_unused_aliases(
    dir: &Path,
    aliases: &[(String, String, PathBuf, usize)],
) -> Result<(), String> {
    if aliases.is_empty() {
        return Ok(());
    }
    let mut files = Vec::new();
    rs_files(&dir.join("src"), &mut files);
    let texts: Vec<(PathBuf, String)> = files
        .into_iter()
        .filter_map(|f| std::fs::read_to_string(&f).ok().map(|t| (f, t)))
        .collect();
    let mut by_file: BTreeMap<&Path, Vec<usize>> = BTreeMap::new();
    for (alias, _, file, line) in aliases {
        let ident = alias.rsplit("::").next().unwrap_or(alias);
        let named_elsewhere = texts.iter().any(|(f, t)| {
            t.lines().enumerate().any(|(i, l)| {
                (f != file || i + 1 != *line)
                    && l.split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(|w| w == ident)
            })
        });
        let single_line = texts
            .iter()
            .find(|(f, _)| f == file)
            .and_then(|(_, t)| t.lines().nth(line - 1))
            .is_some_and(|l| l.trim_start().starts_with("pub use ") && l.trim_end().ends_with(';'));
        if !named_elsewhere && single_line {
            by_file.entry(file.as_path()).or_default().push(*line);
        }
    }
    for (file, mut lines) in by_file {
        lines.sort_unstable();
        lines.dedup();
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let kept: Vec<&str> = text
            .lines()
            .enumerate()
            .filter(|(i, _)| lines.binary_search(&(i + 1)).is_err())
            .map(|(_, l)| l)
            .collect();
        std::fs::write(file, format!("{}\n", kept.join("\n")))
            .map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(())
}

/// spec 016 FR67: the `lean_ports!` table's text, entries in its order (modules, owned modules,
/// unreferenced declarations, other crates' functions, derived modules).
fn render_table(t: &PortsTable) -> String {
    let mut s = String::from("lean_obj::lean_ports! {\n");
    for m in &t.modules {
        s.push_str(&format!("    module {m:?};\n"));
    }
    for m in &t.owns {
        s.push_str(&format!("    owns {m:?};\n"));
    }
    for (d, why) in &t.unreferenced {
        s.push_str(&format!("    unreferenced {d:?} = {why:?};\n"));
    }
    for (d, path) in &t.exports {
        s.push_str(&format!("    export {d:?} = {path};\n"));
    }
    for path in &t.derived {
        s.push_str(&format!("    derived {path};\n"));
    }
    for (d, path) in &t.natives {
        s.push_str(&format!("    native {d:?} = crate::{path};\n"));
    }
    s.push_str("}\n");
    s
}

/// Rewrites crate `dir`'s `lean_ports!` table (its lib.rs's) through `edit`; a crate with none gets
/// one at the end of its lib.rs.
pub(crate) fn edit_table(dir: &Path, edit: impl FnOnce(&mut PortsTable)) -> Result<(), String> {
    let lib = dir.join("src").join("lib.rs");
    let text = std::fs::read_to_string(&lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", lib.display()))?;
    let mut table = PortsTable::default();
    let mut span = None;
    for item in &parsed.items {
        if let syn::Item::Macro(m) = item
            && m.mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "lean_ports")
        {
            parse_table(m.mac.tokens.clone(), &mut table)
                .map_err(|e| format!("{}: {e}", lib.display()))?;
            span = Some((m.span().start().line, m.span().end().line));
        }
    }
    edit(&mut table);
    let rendered = render_table(&table);
    let out = match span {
        Some((first, last)) => {
            let lines: Vec<&str> = text.lines().collect();
            let mut out = lines[..first - 1].join("\n");
            if first > 1 {
                out.push('\n');
            }
            out.push_str(&rendered);
            for l in &lines[last..] {
                out.push_str(l);
                out.push('\n');
            }
            out
        }
        None => format!(
            "{}\n\n// spec 016 FR67: the lines of this crate's port list that name no function of its own.\n{rendered}",
            text.trim_end()
        ),
    };
    std::fs::write(&lib, out).map_err(|e| format!("{}: {e}", lib.display()))
}

/// Rewrites each function's `#[lean_export]` to its new arguments (inserting one where it has
/// none).
/// spec 016 FR67: a generated file's regeneration (`grammar-gen --emit …`) keeps the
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
    for (file, text) in edited_texts(edits, &[])? {
        std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(())
}

/// A text inserted at a (line, column) of a file (`mbe::forwarding_insertions`).
pub(crate) type Insertion = (PathBuf, (usize, usize), String);

/// The files `set_attributes` would write, with their new text, `extra`'s insertions made too. A
/// written function's attribute takes whole lines above it; a macro-written function's goes
/// inline in the invocation, before its name there (`#[lean_obj::lean_export(..)] name => …`).
pub(crate) fn edited_texts(
    edits: &[(FnSite, ExportArgs)],
    extra: &[Insertion],
) -> Result<HashMap<PathBuf, String>, String> {
    let mut by_file: BTreeMap<&Path, Vec<&(FnSite, ExportArgs)>> = BTreeMap::new();
    for e in edits {
        by_file.entry(e.0.file.as_path()).or_default().push(e);
    }
    for (f, ..) in extra {
        by_file.entry(f.as_path()).or_default();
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
        // Each `#[derive(LakeConfig)]` item's `export(..)` flag: per function it writes, the options
        // the IR's block asks for beyond its declaration (`mk_decl_fields(boxed, red_arg(x2, x3))`).
        let mut lake_flags: BTreeMap<(usize, usize), Vec<String>> = BTreeMap::new();
        for (f, a) in es {
            if let Some(pos) = f.lake {
                if f.attr.is_some() {
                    continue;
                }
                let flags = lake_flags.entry(pos).or_default();
                let kind = ["mk_decl_fields", "to_toml", "decode_toml"]
                    .into_iter()
                    .find(|k| f.rust.ends_with(&format!("_{k}")))
                    .ok_or_else(|| {
                        format!(
                            "{}: {} ({}): not a function #[derive(LakeConfig)] writes",
                            file.display(),
                            a.lean,
                            f.rust
                        )
                    })?;
                let r = a.render();
                let opts = r
                    .strip_prefix(&format!("{:?}", a.lean))
                    .unwrap_or("")
                    .trim_start_matches(", ");
                if !opts.is_empty() {
                    flags.push(format!("{kind}({opts})"));
                }
                continue;
            }
            match &f.inline {
                Some(inl) => {
                    let attr = format!("#[lean_obj::lean_export({})]", a.render());
                    match inl.attr {
                        // The meta's span, widened to the `#[` before it and the `]` after.
                        Some((s, e)) => {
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
                        None => {
                            let Some(p) = inl.at.map(at) else {
                                return Err(format!(
                                    "{}: {} ({}): its macro writes its name itself: its attribute cannot go in the invocation",
                                    file.display(),
                                    a.lean,
                                    f.rust
                                ));
                            };
                            spans.push((p, p, format!("{attr} ")));
                        }
                    }
                }
                None => {
                    let mut new = a.attribute(&f.indent);
                    if !new.ends_with('\n') {
                        new.push('\n');
                    }
                    match &f.attr {
                        Some(((l0, l1), _)) => {
                            spans.push((line_start(*l0), line_start(l1 + 1), new))
                        }
                        None => {
                            let p = line_start(f.line);
                            spans.push((p, p, new));
                        }
                    }
                }
            }
        }
        for (pos, flags) in lake_flags {
            let p = at(pos);
            let flag = if flags.is_empty() {
                "export, ".to_string()
            } else {
                format!("export({}), ", flags.join(", "))
            };
            spans.push((p, p, flag));
        }
        for (f, pos, s) in extra {
            if f.as_path() == file {
                let p = at(*pos);
                spans.push((p, p, s.clone()));
            }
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

/// spec 016 FR67: a generator's section of an attributed crate (the derived instances', the
/// generated constants'), rendered as ports.txt's lines between `begin` and `end`, written as the
/// attributes of the functions it names (just generated, so without one): a function keeps the
/// ABI arguments its attribute had before (`old`), `abi-gen --exports` sets them for new ones.
pub(crate) fn write_section(
    dir: &Path,
    section: &str,
    begin: &str,
    end: &str,
    old: &CrateSource,
) -> Result<(), String> {
    let body = section
        .split_once(begin)
        .map(|(_, r)| r.split_once(end).map_or(r, |(b, _)| b))
        .unwrap_or("");
    // The section's `derived ::module` lines are the crate's lean_ports! table's `derived`
    // entries (spec 016 FR69): the table gets exactly them; the rest are attributes.
    let derived: Vec<String> = body
        .lines()
        .filter_map(|l| l.trim().strip_prefix("derived "))
        .map(|p| p.trim().to_string())
        .collect();
    if let Some(l) = body
        .lines()
        .find(|l| l.trim().starts_with("# pending (") && l.contains("): derived "))
    {
        return Err(format!(
            "{}: `{}`: a module's derived functions cannot be pending",
            dir.display(),
            l.trim()
        ));
    }
    // Only the derived section names them: another generator's section (the generated
    // constants') leaves the table's `derived` entries as they are.
    if begin == crate::abi_gen::DERIVED_SECTION.begin && derived != old.table.derived {
        edit_table(dir, |t| t.derived = derived)?;
    }
    let body: String = body
        .lines()
        .filter(|l| !l.trim().starts_with("derived "))
        .map(|l| format!("{l}\n"))
        .collect();
    let body = body.as_str();
    let ports = lean_abi_gen::calls::exports::read_ports(body)?;
    let reasons: HashMap<String, String> = body
        .lines()
        .filter_map(|l| {
            let rest = l.trim().strip_prefix("# pending (")?;
            let (why, entry) = rest.split_once("): ")?;
            let lean = entry.rsplit_once(" = ")?.0.trim().to_string();
            Some((lean, why.to_string()))
        })
        .collect();
    let previous: HashMap<&str, &ExportArgs> =
        old.exports().map(|f| (f.rust.as_str(), f.args())).collect();
    let now = scan(dir)?;
    let sites: HashMap<&str, &FnSite> = now.fns.iter().map(|f| (f.rust.as_str(), f)).collect();
    let mut edits = Vec::new();
    for p in ports {
        let Some(f) = sites.get(p.rust.as_str()) else {
            return Err(format!(
                "{}: {} names no generated function {}",
                dir.display(),
                p.lean,
                p.rust
            ));
        };
        let mut a = previous
            .get(p.rust.as_str())
            .map(|a| (*a).clone())
            .unwrap_or_default();
        a.lean = p.lean.clone();
        a.via = p.via.clone();
        a.ir = p.ir;
        a.pending = if p.pending {
            Some(
                reasons
                    .get(&p.lean)
                    .cloned()
                    .unwrap_or_else(|| "generated".into()),
            )
        } else {
            None
        };
        edits.push(((*f).clone(), a));
    }
    set_attributes(&edits)
}

// ---- Checking import! against the IR

/// One `lean_obj::import!` item: where it is, its C symbol, and what it passes (the C arguments,
/// or a `pap`'s arity).
struct ImportSite {
    file: PathBuf,
    line: usize,
    symbol: String,
    passed: Result<Vec<lean_export_abi::import::Passed>, usize>,
}

fn is_import_macro(path: &syn::Path) -> bool {
    path.segments.last().is_some_and(|s| s.ident == "import")
}

fn import_sites_of(
    tokens: proc_macro2::TokenStream,
    file: &Path,
    out: &mut Vec<ImportSite>,
    errors: &mut Vec<String>,
) {
    match syn::parse2::<lean_export_abi::import::Imports>(tokens) {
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
                    None => match lean_export_abi::import::passed(item) {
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

fn walk_imports(
    items: &[syn::Item],
    file: &Path,
    out: &mut Vec<ImportSite>,
    errors: &mut Vec<String>,
) {
    for item in items {
        match item {
            syn::Item::Macro(m) if is_import_macro(&m.mac.path) => {
                import_sites_of(m.mac.tokens.clone(), file, out, errors)
            }
            syn::Item::Macro(m) => {
                // A macro of items (`if_ge_4_35! { … }`), when the default version compiles it.
                if on_default_version(&m.mac.path)
                    && let Ok(f) = syn::parse2::<syn::File>(m.mac.tokens.clone())
                {
                    walk_imports(&f.items, file, out, errors);
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    walk_imports(items, file, out, errors);
                }
            }
            syn::Item::Fn(f) => {
                for s in &f.block.stmts {
                    match s {
                        syn::Stmt::Item(i) => {
                            walk_imports(std::slice::from_ref(i), file, out, errors)
                        }
                        syn::Stmt::Macro(m) if is_import_macro(&m.mac.path) => {
                            import_sites_of(m.mac.tokens.clone(), file, out, errors)
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

/// spec 016 FR70: every `lean_obj::import!` item of the workspace checked against its callee's
/// IR: the C arguments it passes (a parameter `T` owned, `&T` borrowed, a scalar, `_` erased, a
/// handle's slots borrowed unless listed `owned`) against the declaration's parameters (a void
/// one is no C argument): their number, and each one's ownership, so that no import borrows what
/// its callee consumes (a double free) or hands over what it only borrows (a leak). A `pap`'s
/// callee takes `arity` owned objects. Returns how many items were checked (an item whose symbol
/// no Lean module of `env` declares, a runtime C function, is not) and the mismatches.
pub(crate) fn check_imports(
    root: &Path,
    env: &slean_ir::fileenv::FileEnv,
    search: &[PathBuf],
) -> Result<(usize, Vec<String>), String> {
    use slean_ir::interp::Env as _;
    use slean_ir::types::IrType;
    let mut sites = Vec::new();
    let mut errors = Vec::new();
    let mut crates: Vec<PathBuf> = std::fs::read_dir(root.join("crates"))
        .map_err(|e| e.to_string())?
        .flatten()
        .map(|e| e.path())
        .collect();
    crates.sort();
    for c in crates {
        for f in default_files(&c.join("src")) {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            if !text.contains("import!") {
                continue;
            }
            match syn::parse_file(&text) {
                Ok(parsed) => walk_imports(&parsed.items, &f, &mut sites, &mut errors),
                Err(e) => errors.push(format!("{}: {e}", f.display())),
            }
        }
    }
    let needed: std::collections::HashSet<&str> = sites.iter().map(|s| s.symbol.as_str()).collect();
    let mut params: HashMap<String, Vec<(IrType, bool)>> = HashMap::new();
    for m in env.module_infos()? {
        let Ok(ir) = lean_abi_gen::calls::module_ir(search, &m.name.to_string()) else {
            continue;
        };
        for d in &ir.decls {
            let s = env
                .export_name(d.name())
                .unwrap_or_else(|| env.symbol_stem(d.name()));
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
    Ok((checked, errors))
}

/// What differs between what an import passes (its C arguments, or a `pap`'s arity) and its
/// callee's IR parameters (a void one is no C argument); empty when they agree.
fn import_mismatches(
    passed: &Result<Vec<lean_export_abi::import::Passed>, usize>,
    params: &[(slean_ir::types::IrType, bool)],
) -> Vec<String> {
    use lean_export_abi::import::Passed;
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

// ---- migrate-ports-to-macro

/// `cargo xtask migrate-ports-to-macro <crate>`.
pub fn migrate_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let krate = args.next().ok_or(MIGRATE_USAGE)?;
    let dir = PathBuf::from("crates").join(&krate);
    migrate(&dir)
}

/// The `port` blocks of a crate's generated exports, by declaration, and its `global` lines, by
/// Rust path.
/// A crate's generated exports' items: its port blocks by declaration, its globals' functions
/// (path → symbol), and the functions of its `native fn` items (an `@[extern]` declaration whose
/// C entry is a runtime symbol, `fabs`).
type ExportsItems = (
    HashMap<String, String>,
    HashMap<String, String>,
    std::collections::HashSet<String>,
);

fn exports_items(dir: &Path) -> Result<ExportsItems, String> {
    let p = dir.join("src").join("gen").join("exports.rs");
    let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
    let (blocks, other) = split_items(&text);
    let globals = other
        .iter()
        .filter_map(|l| {
            let rest = l.trim().strip_prefix("global ")?;
            let (sym, path) = rest.trim_end_matches(';').split_once(" = ")?;
            let sym = sym.split(':').next()?.trim().to_string();
            let path = path.trim();
            Some((
                path.strip_prefix("crate::").unwrap_or(path).to_string(),
                sym,
            ))
        })
        .collect();
    let natives = other
        .iter()
        .filter_map(|l| {
            let rest = l.trim().strip_prefix("native fn ")?;
            let (_, path) = rest.trim_end_matches(';').rsplit_once(" = ")?;
            let path = path.split_whitespace().next()?;
            Some(path.strip_prefix("crate::").unwrap_or(path).to_string())
        })
        .collect();
    Ok((blocks.into_iter().collect(), globals, natives))
}

/// spec 016 FR67: moves every entry of `dir`'s ports.txt onto its function as a `#[lean_export]`
/// (each checked to expand to the port block abi-gen generated from the IR), its module, owned
/// and unreferenced lines into a `lean_obj::lean_ports!` table in `src/lib.rs`, and deletes the
/// ports.txt; `abi-gen --exports` then drops the crate's port blocks.
pub(crate) fn migrate(dir: &Path) -> Result<(), String> {
    // What the generators parsed before (the whole workspace's sources) is not needed again.
    fresh_spans();
    let ports_path = dir.join("ports.txt");
    let text = std::fs::read_to_string(&ports_path)
        .map_err(|e| format!("{}: {e}", ports_path.display()))?;
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    // Every entry's port block, FR62's unreferenced internal ones included (an attributed
    // function is exported).
    crate::abi_gen::run(
        ["--exports", "--crate", name.as_str(), "--keep-internal"]
            .into_iter()
            .map(String::from),
    )?;
    let (blocks, globals, natives) = exports_items(dir)?;
    let root = dir.parent().and_then(Path::parent).unwrap_or(Path::new(""));
    let src = scan(dir)?;
    let sites: HashMap<&str, &FnSite> = src.fns.iter().map(|f| (f.rust.as_str(), f)).collect();
    let mut table = src.table.clone();
    let mut edits = Vec::new();
    let mut errors = Vec::new();
    let mut used_aliases: Vec<(String, String, PathBuf, usize)> = Vec::new();
    for raw in text.lines() {
        let l = raw.trim();
        if l.is_empty() {
            continue;
        }
        if let Some(m) = l.strip_prefix("# owns:") {
            table.owns.push(m.trim().to_string());
            continue;
        }
        if let Some(rest) = l.strip_prefix("# unreferenced (")
            && let Some((why, decl)) = rest.split_once("): ")
        {
            table
                .unreferenced
                .push((decl.trim().to_string(), why.to_string()));
            continue;
        }
        // `derived ::lean_types::m`: a module's derived instances (spec 016 FR69), the table's
        // (once: a ports.txt may name one in its hand part and its derived section both).
        if let Some(path) = l.strip_prefix("derived ") {
            let path = path.trim().to_string();
            if !table.derived.contains(&path) {
                table.derived.push(path);
            }
            continue;
        }
        let (pending, entry) = match l.strip_prefix("# pending (") {
            Some(rest) => match rest.split_once("): ") {
                Some((why, e)) => (Some(why.to_string()), e),
                None => continue,
            },
            None if l.starts_with('#') => continue,
            None => (None, l),
        };
        let p = match lean_abi_gen::calls::exports::read_ports(entry) {
            Ok(mut v) if v.len() == 1 => v.remove(0),
            _ => {
                errors.push(format!("ports.txt: `{l}` is not an entry"));
                continue;
            }
        };
        if lean_abi_gen::calls::exports::is_module_only(&p) && pending.is_none() {
            table.modules.push(p.lean.clone());
            continue;
        }
        // `(unchecked)` and `(value-only)`, check mode's flags, went with it (PLAN Phase 1 #4).
        // An absolute path is another crate's function: its attribute goes there, this crate's
        // table names it (`export`).
        let foreign = p.rust.starts_with("::");
        let site = if foreign {
            match foreign_fn(root, &p.rust) {
                Ok(s) => s,
                Err(e) => {
                    errors.push(format!("{}: {e}", p.lean));
                    continue;
                }
            }
        } else {
            match sites.get(p.rust.as_str()) {
                Some(s) => (*s).clone(),
                // A re-export (`pub use crate::a::f as g;`): another attribute on `f`, its own C
                // entry; the re-export goes once nothing else names it.
                None => match src
                    .aliases
                    .iter()
                    .find(|(a, ..)| *a == p.rust)
                    .and_then(|al| sites.get(al.1.as_str()).map(|s| (al, s)))
                {
                    Some((al, s)) => {
                        used_aliases.push(al.clone());
                        let mut s = (*s).clone();
                        s.attr = None;
                        s
                    }
                    None => {
                        // A function under a re-exported module (`pub use crate::parser::safe::
                        // tactic_doc as parser_tactic_doc;`): `parser_tactic_doc::f` is
                        // `parser::safe::tactic_doc::f` (the module's re-export stays).
                        let target = src
                            .aliases
                            .iter()
                            .filter(|(a, ..)| p.rust.starts_with(&format!("{a}::")))
                            .max_by_key(|(a, ..)| a.len())
                            .map(|(a, t, ..)| format!("{t}{}", &p.rust[a.len()..]));
                        match target.as_deref().and_then(|t| sites.get(t)) {
                            Some(s) => (*s).clone(),
                            None => {
                                errors.push(format!(
                                    "{}: no function {} in {}",
                                    p.lean,
                                    p.rust,
                                    dir.display()
                                ));
                                continue;
                            }
                        }
                    }
                },
            }
        };
        let f = &site;
        if f.attr.is_some() {
            errors.push(format!(
                "{}: {} already has a #[lean_export]",
                p.lean, p.rust
            ));
            continue;
        }
        let base = ExportArgs {
            lean: p.lean.clone(),
            via: p.via.clone(),
            ir: p.ir,
            pending: pending.clone(),
            ..Default::default()
        };
        let args = if let Some(block) = blocks.get(&p.lean) {
            match args_from_block(block, f, &base) {
                Ok(a) => a,
                Err(e) => {
                    errors.push(e);
                    continue;
                }
            }
        } else if globals.contains_key(&p.rust) {
            match actual_skeleton(f, &base) {
                Ok(None) => base,
                Ok(Some(_)) => {
                    errors.push(format!(
                        "{} ({}): a constant in the IR, but the function takes arguments",
                        p.lean, p.rust
                    ));
                    continue;
                }
                Err(e) => {
                    errors.push(format!("{}: {e}", p.lean));
                    continue;
                }
            }
        } else if natives.contains(&p.rust) {
            // An `@[extern]` declaration whose C entry is a runtime symbol: abi-gen keeps its
            // `native fn` item; the table names it.
            table.natives.push((p.lean.clone(), p.rust.clone()));
            continue;
        } else {
            errors.push(format!(
                "{} ({}): abi-gen generated no port block or global for it",
                p.lean, p.rust
            ));
            continue;
        };
        if foreign {
            table.exports.push((p.lean.clone(), p.rust.clone()));
        }
        edits.push((site, args));
    }
    // A macro-written function's attribute goes in its invocation, and its macro forwards it to
    // the function: a macro that does not yet is taught to (`$(#[$x_lean:meta])*` before the
    // name's binding, `$(#[$x_lean])*` before its `fn`, `mbe::forwarding_insertions`). The edited
    // sources are read back before anything is written.
    let mut forwarding: Vec<Insertion> = Vec::new();
    let mut taught = std::collections::HashSet::new();
    for (f, _) in &edits {
        if let Some(Inline {
            writer: Some((m, file)),
            ..
        }) = &f.inline
            && taught.insert((file.clone(), std::rc::Rc::as_ptr(m) as usize))
        {
            for (at, s) in crate::mbe::forwarding_insertions(m) {
                forwarding.push((file.clone(), at, s));
            }
        }
    }
    // One macro reached twice (from its own file and from the crate's other files: two parses of
    // one definition) is taught once.
    forwarding.sort();
    forwarding.dedup();
    let texts = edited_texts(&edits, &forwarding)?;
    if edits
        .iter()
        .any(|(f, _)| f.inline.is_some() || f.lake.is_some())
    {
        // The positions computed so far are numbers by now: the span map starts over (a large
        // crate's scans would otherwise fill its 4 GiB of positions).
        fresh_spans();
        let after = scan_overlay(dir, &texts)?;
        let got: HashMap<(&str, &str), &ExportArgs> = after
            .exports()
            .map(|f| ((f.rust.as_str(), f.args().lean.as_str()), f.args()))
            .collect();
        for (f, a) in &edits {
            match got.get(&(f.rust.as_str(), a.lean.as_str())) {
                // The derive's attribute carries what the flag says: the block's options.
                Some(g) if f.lake.is_some() && *g != a => errors.push(format!(
                    "{} ({}, {}:{}): its #[derive(LakeConfig)] writes `{}`, the IR's block needs `{}`",
                    a.lean,
                    f.rust,
                    f.file.display(),
                    f.line,
                    g.render(),
                    a.render()
                )),
                Some(_) => {}
                None if f.lake.is_some() => errors.push(format!(
                    "{} ({}, {}:{}): its #[derive(LakeConfig)] exports the function under another declaration (lean-export-abi `lake_config::exports`)",
                    a.lean,
                    f.rust,
                    f.file.display(),
                    f.line
                )),
                None if f.inline.is_some() => errors.push(format!(
                    "{} ({}, {}:{}): its macro does not forward the attribute to the function, and cannot be taught to (its name is no `$x:ident` binding)",
                    a.lean,
                    f.rust,
                    f.file.display(),
                    f.line
                )),
                None => {}
            }
        }
    }
    if !errors.is_empty() {
        return Err(format!(
            "migrate-ports-to-macro: {} entr{} cannot move (nothing written):\n  {}",
            errors.len(),
            if errors.len() == 1 { "y" } else { "ies" },
            errors.join("\n  ")
        ));
    }
    for (file, text) in &texts {
        std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    // The macros just taught to forward are read afresh by the scans that follow (the exports
    // written below), not from before the edits.
    CRATE_MACROS.with(|c| c.borrow_mut().clear());
    remove_unused_aliases(dir, &used_aliases)?;
    // The `derived` lines in the order abi-gen's derived writer gives them (by module path), so
    // its next section writes the table unchanged.
    table.derived.sort();
    table.derived.dedup();
    let table_empty = |t: &PortsTable| {
        t.modules.is_empty()
            && t.owns.is_empty()
            && t.unreferenced.is_empty()
            && t.exports.is_empty()
            && t.derived.is_empty()
            && t.natives.is_empty()
    };
    if !table_empty(&table) {
        edit_table(dir, |t| *t = table)?;
    }
    std::fs::remove_file(&ports_path).map_err(|e| format!("{}: {e}", ports_path.display()))?;
    eprintln!(
        "migrate-ports-to-macro: {}: {} #[lean_export] attributes, ports.txt deleted",
        dir.display(),
        edits.len(),
    );
    // The module tables without the port blocks, every attribute checked against the IR.
    crate::abi_gen::run(
        ["--exports", "--crate", name.as_str()]
            .into_iter()
            .map(String::from),
    )
}

/// `cargo xtask abi-verify [--crate <crate>]..`: abi-gen's exports pass with nothing written,
/// failing on any attribute whose ABI is not the IR's.
pub fn verify_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut a = vec![
        "--exports".to_string(),
        "--verify".to_string(),
        "--force".to_string(),
    ];
    a.extend(args);
    crate::abi_gen::run(a.into_iter())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR70: a closed constant (`lean_obj::lean_const!`, lean-obj's exported macro) in its
    /// module's `lean_consts` is scanned from its expansion: the function it defines, with its
    /// attributes.
    #[test]
    fn compact_constants_are_functions_of_their_crate() {
        let root = std::env::temp_dir().join(format!("lean-scan-cst-{}", std::process::id()));
        let obj = root.join("crates/lean-obj/src");
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&obj).unwrap();
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(
            obj.join("lib.rs"),
            include_str!("../../crates/lean-obj/src/cst.rs"),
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

    /// spec 016 FR67: the scanner reads a function's every `#[lean_export]` (one site each, as a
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
            "pub mod r#impl;\npub use crate::r#impl::f as g;\nlean_obj::lean_ports! {\n    native \"Float.abs\" = crate::r#impl::abs;\n}\n",
        )
        .unwrap();
        std::fs::write(
            src.join("impl.rs"),
            "type Al = AssocList<Obj, Obj>;\n#[lean_obj::lean_export(\"A.f\")]\n#[lean_obj::lean_export(\"A.f._redArg\")]\npub fn f(a: &Al) -> bool { true }\npub fn abs(x: f64) -> f64 { x.abs() }\npub mod exports {\n    pub use super::{f, abs as fabs};\n}\nmod inner {\n    pub fn h() {}\n}\npub use inner::h;\n",
        )
        .unwrap();
        let c = scan(&root.join("crates/c")).unwrap();
        let leans: Vec<&str> = c.exports().map(|f| f.args().lean.as_str()).collect();
        assert_eq!(leans, ["A.f", "A.f._redArg"]);
        assert!(c.exports().all(|f| f.rust == "r#impl::f"));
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
        assert_eq!(
            c.table.natives,
            [("Float.abs".to_string(), "r#impl::abs".to_string())]
        );
        assert!(render_text(&c).contains("\nFloat.abs = r#impl::abs\n"));
        assert!(
            render_table(&c.table).contains("    native \"Float.abs\" = crate::r#impl::abs;\n")
        );
        let f = c.exports().next().unwrap();
        assert_eq!((f.rename())("Al"), "AssocList");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR67: a function the crate's own macro writes is scanned from the macro's
    /// expansion; its attribute is written inline in the invocation, before its name, and read
    /// back when the macro forwards it — not when it does not.
    #[test]
    fn a_macro_written_function_takes_its_attribute_in_the_invocation() {
        let root = std::env::temp_dir().join(format!("lean-mbe-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        std::fs::write(
            &lib,
            "macro_rules! infos {\n    ($($(#[$m:meta])* $f:ident => $v:expr),* $(,)?) => {\n        $( $(#[$m])* pub fn $f(t: &Obj) -> Obj { t.clone() } )*\n    };\n}\n\ninfos!(a => 1, b => 2);\n\nmacro_rules! plain {\n    ($($f:ident),*) => { $( pub fn $f(t: Obj) -> Obj { t } )* };\n}\n\nplain!(c);\n",
        )
        .unwrap();
        let dir = root.join("crates/c");
        let c = scan(&dir).unwrap();
        let names: Vec<&str> = c.fns.iter().map(|f| f.rust.as_str()).collect();
        assert_eq!(names, ["a", "b", "c"]);
        assert_eq!(c.fns[0].inline.as_ref().map(|i| i.at), Some(Some((7, 7))));
        let edit = |f: &FnSite, lean: &str| {
            (
                f.clone(),
                ExportArgs {
                    lean: lean.into(),
                    ..Default::default()
                },
            )
        };
        let edits = [edit(&c.fns[0], "X.a"), edit(&c.fns[2], "X.c")];
        let texts = edited_texts(&edits, &[]).unwrap();
        assert!(
            texts[&lib].contains("infos!(#[lean_obj::lean_export(\"X.a\")] a => 1, b => 2);"),
            "{}",
            texts[&lib]
        );
        // `plain!` forwards no attribute: its invocation no longer matches, and the read-back says
        // so rather than lose `c`'s port.
        let e = scan_overlay(&dir, &texts).err().expect("an unread port");
        assert!(e.contains("`plain!` carries #[lean_export]"), "{e}");
        // Taught to forward (`mbe::forwarding_insertions`), `plain!` passes `c`'s attribute on.
        let w = c.fns[2].inline.as_ref().unwrap().writer.clone().unwrap();
        let fwd: Vec<Insertion> = crate::mbe::forwarding_insertions(&w.0)
            .into_iter()
            .map(|(at, s)| (w.1.clone(), at, s))
            .collect();
        let taught = edited_texts(&edits, &fwd).unwrap();
        assert!(
            taught[&lib].contains("($($(#[$f_lean:meta])* $f:ident),*)"),
            "{}",
            taught[&lib]
        );
        let after = scan_overlay(&dir, &taught).unwrap();
        let leans: Vec<(&str, &str)> = after
            .exports()
            .map(|f| (f.rust.as_str(), f.args().lean.as_str()))
            .collect();
        assert_eq!(leans, [("a", "X.a"), ("c", "X.c")]);
        // An inline attribute is replaced in place.
        std::fs::write(&lib, &taught[&lib]).unwrap();
        let c = scan(&dir).unwrap();
        let a = c.exports().next().unwrap();
        let texts = edited_texts(&[edit(a, "X.a2")], &[]).unwrap();
        assert!(texts[&lib].contains("infos!(#[lean_obj::lean_export(\"X.a2\")] a => 1"));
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
            lake: None,
            derived_item: None,
        }
    }

    /// spec 016 FR67: the migrator derives an attribute from abi-gen's port block that expands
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

    /// spec 016 FR67: an argument or result the function takes as another type than the IR's C one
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

    /// spec 016 FR67: a module declared with `#[path = "…"]` (`#[path = "for_.rs"] pub mod r#for;`)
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

    /// spec 016 FR67: a macro invocation carrying a `#[lean_export]` the scanner cannot read (its
    /// macro unknown or unreadable, its tokens no items) is an error, not a port list silently
    /// short of its ports; a generated exports file `#[path]` declares stays unscanned.
    #[test]
    fn an_unreadable_invocation_of_a_port_is_an_error() {
        let root = std::env::temp_dir().join(format!("lean-unread-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(src.join("gen")).unwrap();
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/exports.rs\"]\nmod exports;\nunknown! { #[lean_obj::lean_export(\"A.f\")] f => g }\n",
        )
        .unwrap();
        std::fs::write(
            src.join("gen/exports.rs"),
            "lean_obj::export! { keep [l_lean_export_x]; }\n",
        )
        .unwrap();
        let e = scan(&root.join("crates/c"))
            .err()
            .expect("an unread port is an error");
        assert!(e.contains("`unknown!` carries #[lean_export]"), "{e}");
        std::fs::write(
            src.join("lib.rs"),
            "#[path = \"gen/exports.rs\"]\nmod exports;\n",
        )
        .unwrap();
        assert!(scan(&root.join("crates/c")).unwrap().fns.is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR67: an argument a function takes generically (`P0`) gets the block's C type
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

    /// spec 016 FR70: an attribute whose function takes an argument borrowed that the IR passes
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

    /// spec 016 FR70: in C an object argument is a `lean_object*`: two views of one ownership agree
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

    /// spec 016 FR70: an import's ownership is checked against its callee's IR: a borrow of what
    /// the callee consumes (`Expr.numObjs e`, Dec 16: a double free), an owned argument it only
    /// borrows (a leak), a missing argument, and a pap's arity are each reported; `_` and an owned
    /// `box(0)` pass an erased argument, `_` a `_boxed` form's world.
    #[test]
    fn an_imports_ownership_is_the_irs() {
        use lean_export_abi::import::Passed::*;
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

    /// spec 016 FR67: a crate's table names another crate's attributed function (`export`): it is
    /// this crate's port, read from that function's attribute, and not its own crate's.
    #[test]
    fn an_export_entry_names_another_crates_function() {
        let root = std::env::temp_dir().join(format!("lean-export-{}", std::process::id()));
        let a = root.join("crates/a/src");
        let b = root.join("crates/b/src");
        std::fs::create_dir_all(a.join("m")).unwrap();
        std::fs::create_dir_all(b.join("gen")).unwrap();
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
        std::fs::write(b.join("gen/exports.rs"), "").unwrap();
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

    /// spec 016 FR50, FR51, FR67: the functions `#[derive(LakeConfig)]` writes are scanned from the
    /// item's description; migrating one writes the item's `export` flag, under which the derive
    /// writes their attributes, read back before anything is written.
    #[test]
    fn a_lake_configuration_s_functions_take_the_export_flag() {
        let root = std::env::temp_dir().join(format!("lean-lakecfg-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        std::fs::write(
            &lib,
            "#[derive(lean_derive::LakeConfig)]\n#[lake(config = \"Lake.XConfig\", to_toml(x_1: Name, cfg: Obj, acc: Obj))]\nstruct XConfig {}\n",
        )
        .unwrap();
        let dir = root.join("crates/c");
        let c = scan(&dir).unwrap();
        assert_eq!(c.fns.len(), 1);
        let f = &c.fns[0];
        assert_eq!(f.rust, "x_config_to_toml");
        assert!(f.attr.is_none());
        assert_eq!(f.lake, Some((2, 7)));
        let lean = "_private.Lake.CLI.Translate.Toml.0.Lake.XConfig.toToml";
        let edits = [(
            f.clone(),
            ExportArgs {
                lean: lean.into(),
                ..Default::default()
            },
        )];
        let texts = edited_texts(&edits, &[]).unwrap();
        assert!(
            texts[&lib].contains("#[lake(export, config = \"Lake.XConfig\""),
            "{}",
            texts[&lib]
        );
        let after = scan_overlay(&dir, &texts).unwrap();
        let leans: Vec<(&str, &str)> = after
            .exports()
            .map(|f| (f.rust.as_str(), f.args().lean.as_str()))
            .collect();
        assert_eq!(leans, [("x_config_to_toml", lean)]);
        // Options the IR's block asks for go in the flag, per function (`export(to_toml(boxed))`),
        // and the derive's attribute carries them.
        let boxed_args = ExportArgs {
            lean: lean.into(),
            boxed: true,
            ..Default::default()
        };
        let boxed = [(f.clone(), boxed_args.clone())];
        let texts = edited_texts(&boxed, &[]).unwrap();
        assert!(
            texts[&lib].contains("#[lake(export(to_toml(boxed)), config = \"Lake.XConfig\""),
            "{}",
            texts[&lib]
        );
        let after = scan_overlay(&dir, &texts).unwrap();
        assert_eq!(after.exports().next().map(|f| f.args()), Some(&boxed_args));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR67: when the invocation writes the function's visibility before its name
    /// (`lean_const! { pub c "X" = … }`), the attribute goes before the visibility, where a
    /// matcher's `$(#[$m:meta])* $vis:vis $name:ident` reads it.
    #[test]
    fn an_attribute_goes_before_the_invocations_visibility() {
        let root = std::env::temp_dir().join(format!("lean-vis-{}", std::process::id()));
        let src = root.join("crates/c/src");
        std::fs::create_dir_all(&src).unwrap();
        let lib = src.join("lib.rs");
        std::fs::write(
            &lib,
            "macro_rules! k {\n    ($(#[$m:meta])* $vis:vis $name:ident $lean:literal = $body:expr) => {\n        $(#[$m])* $vis fn $name() -> Obj { $body }\n    };\n}\n\nk! { pub c \"X.c\" = { todo!() } }\n",
        )
        .unwrap();
        let dir = root.join("crates/c");
        let c = scan(&dir).unwrap();
        assert_eq!(c.fns[0].inline.as_ref().map(|i| i.at), Some(Some((7, 5))));
        let edits = [(
            c.fns[0].clone(),
            ExportArgs {
                lean: "X.c".into(),
                ..Default::default()
            },
        )];
        let texts = edited_texts(&edits, &[]).unwrap();
        assert!(
            texts[&lib]
                .contains("k! { #[lean_obj::lean_export(\"X.c\")] pub c \"X.c\" = { todo!() } }"),
            "{}",
            texts[&lib]
        );
        let after = scan_overlay(&dir, &texts).unwrap();
        let leans: Vec<(&str, &str)> = after
            .exports()
            .map(|f| (f.rust.as_str(), f.args().lean.as_str()))
            .collect();
        assert_eq!(leans, [("c", "X.c")]);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR69: a port list's `derived ::module` line reads as one port line per function that
    /// module's `#[derive(Lean..)]` items define, instantiated with the crate's runtime (an instance
    /// that is the closure over its method stays a generated derived function); a pending line's
    /// entries are pending.
    #[test]
    fn a_derived_line_reads_as_its_modules_derived_exports() {
        let root = std::env::temp_dir().join(format!("lean-derived-{}", std::process::id()));
        let lt = root.join("crates/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let rt = "crate::derive_rt::Rt";
        let text = "Lean.Foo = foo\n# --- derived ---\nderived ::lean_types::lean::message\n";
        // The instance's method, then the enumeration's eliminators (stage 3b: `.elim` per
        // constructor, generic in its motive and minor premise, and `ctorElim`).
        let entries = "Lean.instBEqMessageSeverity.beq = ::lean_types::lean::message::lean_inst_beq_message_severity_beq::<crate::derive_rt::Rt>\nLean.MessageSeverity.information.elim = ::lean_types::lean::message::lean_message_severity_information_elim::<crate::derive_rt::Rt, _, _>\nLean.MessageSeverity.warning.elim = ::lean_types::lean::message::lean_message_severity_warning_elim::<crate::derive_rt::Rt, _, _>\nLean.MessageSeverity.error.elim = ::lean_types::lean::message::lean_message_severity_error_elim::<crate::derive_rt::Rt, _, _>\nLean.MessageSeverity.ctorElim = ::lean_types::lean::message::lean_message_severity_ctor_elim::<crate::derive_rt::Rt, _, _, _>\n";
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

    /// spec 016 FR69: a table's `derived ::lean_types::m::{"Lean.T"}` line instantiates the listed
    /// items by their macros where the table sits: their functions are the crate's attributed
    /// ports (in the derived section), the line expands to no port line, the table round-trips it,
    /// and an item belongs to one crate's list.
    #[test]
    fn a_listed_derived_item_is_its_instantiation_s_attributes() {
        let root = std::env::temp_dir().join(format!("lean-derived-list-{}", std::process::id()));
        let lt = root.join("crates/lean-types/src/lean");
        std::fs::create_dir_all(&lt).unwrap();
        std::fs::write(
            lt.join("message.rs"),
            "#[lean_obj::lean_enum(\"Lean.MessageSeverity\")]\n#[derive(LeanBEq)]\npub enum MessageSeverity { Information, Warning, Error }\n",
        )
        .unwrap();
        let c = root.join("crates/c");
        std::fs::create_dir_all(c.join("src/gen")).unwrap();
        std::fs::write(c.join("src/gen/exports.rs"), "").unwrap();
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
        let back = render_table(&src.table);
        let mut again = PortsTable::default();
        parse_table(
            back.split_once('{')
                .unwrap()
                .1
                .rsplit_once('}')
                .unwrap()
                .0
                .parse()
                .unwrap(),
            &mut again,
        )
        .unwrap();
        assert_eq!(again.derived, src.table.derived);
        // A second crate listing the same item.
        let d = root.join("crates/d");
        std::fs::create_dir_all(d.join("src/gen")).unwrap();
        std::fs::write(d.join("src/gen/exports.rs"), "").unwrap();
        std::fs::write(
            d.join("src/lib.rs"),
            std::fs::read_to_string(c.join("src/lib.rs")).unwrap(),
        )
        .unwrap();
        let e = check_derived_unique(&root).unwrap_err();
        assert!(e.contains("\"Lean.MessageSeverity\""), "{e}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR67: an attributed crate's port list reads as ports.txt did: hand entries, the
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
        d.rust = "derived::lean_inst".into();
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
        let ports = lean_abi_gen::calls::exports::read_ports(&t).unwrap();
        assert_eq!(ports.len(), 3);
        assert!(t.contains("# pending (why): Lean.f = m::f\n"));
        assert!(t.contains("Lean.M = module\n"));
        assert!(t.contains(&format!(
            "{}\nLean.inst = derived::lean_inst\n{}",
            crate::abi_gen::DERIVED_SECTION.begin,
            crate::abi_gen::DERIVED_SECTION.end
        )));
        // The table's `derived` modules head the derived section, as a ports.txt's.
        c.table.derived.push("::lean_types::lean::message".into());
        assert!(render_text(&c).contains(&format!(
            "{}\nderived ::lean_types::lean::message\nLean.inst = derived::lean_inst\n",
            crate::abi_gen::DERIVED_SECTION.begin
        )));
    }

    /// spec 016 FR67: lean-abi-gen reads an attributed crate's port list through xtask's reader
    /// (its attributes rendered), not through its ports.txt, which it no longer has.
    #[test]
    fn the_generators_read_an_attributed_crates_port_list() {
        let root = std::env::temp_dir().join(format!("lean-plist-{}", std::process::id()));
        let dir = root.join("crates/c");
        std::fs::create_dir_all(dir.join("src/gen")).unwrap();
        std::fs::write(dir.join("src/gen/exports.rs"), "").unwrap();
        std::fs::write(
            dir.join("src/lib.rs"),
            "#[lean_obj::lean_export(\"Lean.f\")]\npub fn f(x: u8) -> u8 { x }\n",
        )
        .unwrap();
        lean_abi_gen::set_port_list_reader(|d| ports_text_raw(d).ok());
        let text = lean_abi_gen::port_list(&dir).unwrap();
        assert!(text.contains("\nLean.f = f\n"), "{text}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 016 FR69: an attributed crate's derived section, as abi-gen's derived writer renders
    /// it, gives its `derived ::module` lines to the crate's lean_ports! table (created when it has
    /// none), another generator's section (the constants') leaves them, and a stale one leaves it.
    #[test]
    fn a_derived_line_goes_to_the_table() {
        let root = std::env::temp_dir().join(format!("lean-dsec-{}", std::process::id()));
        let dir = root.join("crates/c");
        std::fs::create_dir_all(dir.join("src/gen")).unwrap();
        std::fs::create_dir_all(root.join("crates/lean-types/src/lean")).unwrap();
        std::fs::write(root.join("crates/lean-types/src/lean/message.rs"), "").unwrap();
        std::fs::write(dir.join("src/gen/exports.rs"), "").unwrap();
        std::fs::write(dir.join("src/lib.rs"), "pub fn f() {}\n").unwrap();
        let sec = &crate::abi_gen::DERIVED_SECTION;
        let section = |lines: &str| format!("{}\n{lines}{}\n", sec.begin, sec.end);
        let old = scan(&dir).unwrap();
        write_section(
            &dir,
            &section("derived ::lean_types::lean::message\n"),
            sec.begin,
            sec.end,
            &old,
        )
        .unwrap();
        let lib = std::fs::read_to_string(dir.join("src/lib.rs")).unwrap();
        assert!(
            lib.contains("lean_obj::lean_ports! {\n    derived ::lean_types::lean::message;\n}\n"),
            "{lib}"
        );
        let old = scan(&dir).unwrap();
        assert_eq!(old.table.derived, ["::lean_types::lean::message"]);
        // The constants' section names no derived module, and keeps the table's.
        let constants = format!(
            "{}\n{}\n",
            crate::abi_gen::CONSTANTS_BEGIN,
            crate::abi_gen::CONSTANTS_END
        );
        write_section(
            &dir,
            &constants,
            crate::abi_gen::CONSTANTS_BEGIN,
            crate::abi_gen::CONSTANTS_END,
            &old,
        )
        .unwrap();
        let old = scan(&dir).unwrap();
        assert_eq!(old.table.derived, ["::lean_types::lean::message"]);
        write_section(&dir, &section(""), sec.begin, sec.end, &old).unwrap();
        assert!(scan(&dir).unwrap().table.derived.is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
