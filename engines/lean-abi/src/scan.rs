//! spec 016 FR6: a crate's `#[lean_export]` functions and its `lean_obj::lean_ports!` table, read from its sources ([`scan`]):
//! every function at any module depth, those included that a `macro_rules!` writes ([`crate::mbe`]), a derived instance's and a
//! `LakeConfig`'s. xtask checks them against the IR (`cargo xtask abi-verify`), and `slean-lean-capi`'s build script writes slean-lean's
//! C entries from them (FR8).

use crate::{ExportArgs, mbe};
use quote::ToTokens as _;
use rayon::prelude::*;
use slean_base::sync::Mutex;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use syn::spanned::Spanned;

/// The stack of a thread that reads a module's compiled code or a crate's sources, which is done by recursion over what's in them: 1,800 calls deep over
/// the cases of one function of Lean's. Only what's used of it costs anything.
pub const DEEP: usize = 256 << 20;

/// `f`, in which rayon's work is done by threads with a deep stack ([`DEEP`]): its own have 2 MiB, and one that needs more ends the process without a word.
/// (Dec 27: `abi-verify` read its modules by rayon's, which was enough in an optimized build alone.)
pub fn deep<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    static POOL: std::sync::OnceLock<rayon::ThreadPool> = std::sync::OnceLock::new();
    let pool = || rayon::ThreadPoolBuilder::new().stack_size(DEEP).build();
    POOL.get_or_init(|| pool().expect("threads")).install(f)
}

/// One function of a crate, as its source declares it.
#[derive(Clone)]
pub struct FnSite {
    pub file: PathBuf,
    /// The function's path from the crate root (`basic::dump_name`, `derived::f`).
    pub rust: String,
    /// The line its `fn` (or visibility) starts on, 1-based, and that line's indentation.
    pub line: usize,
    pub indent: String,
    /// Its signature as Rust writes it ([`FnSite::sig`]): what the parser makes stays on its thread, and the files are read side by side.
    pub signature: String,
    /// Its `#[lean_export]`: the attribute's first and last lines and arguments.
    pub attr: Option<((usize, usize), ExportArgs)>,
    /// The file's `use … as …` renames and `type … = …;` aliases (name → original name).
    pub renames: Arc<HashMap<String, String>>,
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
pub struct Inline {
    /// The function's name in the invocation: its line (1-based) and column; `None` when the
    /// macro writes the name itself (no attribute can go before it in the invocation).
    pub at: Option<(usize, usize)>,
    /// Its `#[lean_export]`'s first and last positions (line, column), if it has one.
    pub attr: Option<((usize, usize), (usize, usize))>,
}

impl FnSite {
    pub fn sig(&self) -> syn::Signature {
        syn::parse_str(&self.signature).expect("a signature that was one")
    }

    pub fn args(&self) -> &ExportArgs {
        &self.attr.as_ref().expect("an attributed function").1
    }

    /// A closed constant (spec 016: a module's `lean_consts`).
    pub fn generated(&self) -> bool {
        self.rust.contains("lean_consts::")
    }

    /// How the file calls a type: its name there to the type's own.
    pub fn rename(&self) -> impl Fn(&str) -> String + '_ {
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
pub struct PortsTable {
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
pub struct CrateSource {
    pub fns: Vec<FnSite>,
    pub table: PortsTable,
    /// Its table's `derived` entries (spec 016): a declaration and the instantiated derive
    /// function its port block calls.
    pub derived: Vec<(String, String)>,
    /// Its `pub use crate::a::f as g;` re-exports: the alias's path (`m::g`), the function's
    /// (`a::f`), and where the item is (file, line).
    pub aliases: Vec<(String, String, PathBuf, usize)>,
    /// The source directories that all this was read from: the crate's, and those of the crates whose macros and items it uses.
    pub read: std::collections::BTreeSet<PathBuf>,
}

impl CrateSource {
    /// The attributed functions.
    pub fn exports(&self) -> impl Iterator<Item = &FnSite> {
        self.fns.iter().filter(|f| f.attr.is_some())
    }
}

/// The repository root of crate `dir` (`crates/<name>`).
pub fn root_of(dir: &Path) -> PathBuf {
    dir.parent()
        .and_then(Path::parent)
        .unwrap_or(Path::new(""))
        .to_path_buf()
}

/// The derived-instance runtime crate `dir`'s ports instantiate a derive's functions with
/// (`R: JsonRt + ReprRt`): its own for slean-init (which cannot name slean-lean), slean-lean's
/// (`data::derive_rt`) for slean-lean and the others, as their generated derived functions use.
pub fn runtime_of(dir: &Path) -> &'static str {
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
pub fn derived_entries(root: &Path, path: &str, rt: &str) -> Result<Vec<(String, String)>, String> {
    let file = derived_module_file(root, path)?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut out = Vec::new();
    for item in &parsed.items {
        let line = item.span().start().line;
        for d in
            crate::derived::exports(item).map_err(|e| format!("{}:{line}: {e}", file.display()))?
        {
            if let crate::derived::DerivedKind::Fn { rust, extra } = &d.kind {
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
    let src = crate::roots::crate_dir(&root, krate.replace('_', "-")).join("src");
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
        let Some(lean) = crate::derived::item_lean_name(item) else {
            continue;
        };
        if !items.contains(&lean) {
            continue;
        }
        let err = |e: String| format!("derived {path}: {lean}'s instantiation: {e}");
        let mac = crate::derived::instantiation(item)
            .map_err(|e| err(e.to_string()))?
            .ok_or_else(|| err("the item derives no function".into()))?;
        let mac: syn::ItemMacro = syn::parse2(mac).map_err(|e| err(e.to_string()))?;
        let m = mbe::parse_macro_rules(mac.mac.tokens).map_err(err)?;
        let expanded =
            mbe::expand(&m, &input).ok_or_else(|| err(format!("no rule matches `{input}`")))?;
        let f: syn::File = syn::parse2(expanded).map_err(|e| err(e.to_string()))?;
        let cx = WalkCtx {
            file: &lib,
            lines: &[],
            renames: &Arc::new(HashMap::new()),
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
pub fn expand_derived(root: &Path, text: &str, rt: &str) -> Result<String, String> {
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
pub struct DerivedLine {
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

/// Reads a `lean_ports!` table's lines into `t`.
pub fn parse_table(tokens: proc_macro2::TokenStream, t: &mut PortsTable) -> Result<(), String> {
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
    let dir = crate::roots::crate_dir(&root, krate.replace('_', "-"));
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
                renames: &Arc::new(renames),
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
    let Ok(rd) = crate::roots::read_crate_dirs(&root) else {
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
    renames: &'a Arc<HashMap<String, String>>,
    macros: &'a Macros,
    depth: usize,
    /// The outermost invocation being expanded: its first and last positions (line, column).
    invocation: Option<((usize, usize), (usize, usize))>,
}

/// The `macro_rules!` a file defines (at any module depth), by name.
/// A macro definition: the macro, and the file defining it.
type MacroDef = (std::rc::Rc<mbe::Macro>, PathBuf);
/// Macro definitions by name.
type Macros = HashMap<String, MacroDef>;

fn collect_macros(items: &[syn::Item], file: &Path, out: &mut Macros) {
    for item in items {
        match item {
            syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
                if let Some(id) = &m.ident
                    && let Ok(def) = mbe::parse_macro_rules(m.mac.tokens.clone())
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
        // (a function's body, a method, a block in a `const`: places where nobody looks for one)
        if let Some(hidden) = export_inside(item) {
            let line = hidden.start().line;
            return Err(format!(
                "{}:{line}: #[lean_export] goes on a function of a module: here its entries would go unwritten",
                file.display()
            ));
        }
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
                        signature: f.sig.to_token_stream().to_string(),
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
                let exported = crate::lake_config::exported(&input).map_err(err)?;
                let line = s.span().start().line;
                for e in crate::lake_config::exports(&input).map_err(err)? {
                    let crate::derived::DerivedKind::Fn { rust, .. } = &e.kind else {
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
                        signature: e.sig.to_token_stream().to_string(),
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
                        .then(|| mbe::expand(&def.0, &m.mac.tokens))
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

/// Where in `item` a `#[lean_export]` stands that [`walk`] doesn't come to: anywhere but on a function itself, in a module's items or in a
/// macro's invocation, which it reads.
fn export_inside(item: &syn::Item) -> Option<proc_macro2::Span> {
    let tokens = match item {
        syn::Item::Fn(f) => f.block.to_token_stream(),
        syn::Item::Mod(_) | syn::Item::Macro(_) => return None,
        item => item.to_token_stream(),
    };
    first_export(tokens)
}

/// The first `lean_export` of an attribute in `tokens`, at any depth.
fn first_export(tokens: proc_macro2::TokenStream) -> Option<proc_macro2::Span> {
    use proc_macro2::{Delimiter, TokenTree};
    let mut attribute = false;
    for t in tokens {
        match t {
            TokenTree::Punct(p) => attribute = p.as_char() == '#',
            TokenTree::Group(g) => {
                let named = |t: TokenTree| match t {
                    TokenTree::Ident(i) if i == "lean_export" => Some(i.span()),
                    _ => None,
                };
                let is_one = attribute && g.delimiter() == Delimiter::Bracket;
                let here = is_one.then(|| g.stream().into_iter().find_map(named));
                if let Some(at) = here.flatten().or_else(|| first_export(g.stream())) {
                    return Some(at);
                }
                attribute = false;
            }
            _ => attribute = false,
        }
    }
    None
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

/// Where a crate's `macro_rules!` are defined (`#[macro_export]` ones included), by name: the last file in the crate's order that has one.
type MacroFiles = Arc<HashMap<String, PathBuf>>;

/// [`MacroFiles`] of each crate asked for, by its directory: the names, which every thread may read. What's parsed is a thread's own.
static CRATE_MACROS: Mutex<Option<HashMap<PathBuf, Arc<OnceLock<MacroFiles>>>>> = Mutex::new(None);

thread_local! {
    /// The macros of each file that this thread took one from.
    static MACROS_OF_FILE: std::cell::RefCell<HashMap<PathBuf, std::rc::Rc<Macros>>> = Default::default();
}

/// The macros that `file` defines, by name.
fn macros_in(file: &Path) -> Macros {
    let mut out = HashMap::new();
    if let Ok(text) = std::fs::read_to_string(file)
        && text.contains("macro_rules!")
        && let Ok(parsed) = syn::parse_file(&text)
    {
        collect_macros(&parsed.items, file, &mut out);
    }
    out
}

/// The macro `name` of the crate at `dir`.
fn crate_macro(dir: &Path, name: &str) -> Option<MacroDef> {
    let of_crate = {
        let mut crates = CRATE_MACROS.lock().unwrap_or_else(|e| e.into_inner());
        let of_crate = crates.get_or_insert_default().entry(dir.to_path_buf());
        of_crate.or_default().clone()
    };
    let files = of_crate.get_or_init(|| {
        let files = sources(&dir.join("src"));
        let names = |f: &PathBuf| macros_in(f).into_keys().collect::<Vec<_>>();
        let named: Vec<Vec<String>> = files.iter().map(names).collect();
        let of = named.into_iter().zip(files);
        Arc::new(
            of.flat_map(|(names, f)| names.into_iter().map(move |n| (n, f.clone())))
                .collect(),
        )
    });
    let file = files.get(name)?;
    MACROS_OF_FILE.with(|m| {
        let of_file = m.borrow().get(file).cloned();
        let of_file = of_file.unwrap_or_else(|| {
            let read = std::rc::Rc::new(macros_in(file));
            m.borrow_mut().insert(file.clone(), read.clone());
            read
        });
        of_file.get(name).cloned()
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
            .or_else(|| crate_macro(own, name)),
        // `crate::name!`, `crate::a::b::name!`, `super::name!`, `self::name!` (a `pub use`
        // re-export): the file's or the crate's macro of that name.
        [k, .., name] if matches!(k.as_str(), "crate" | "super" | "self") => cx
            .macros
            .get(name)
            .cloned()
            .or_else(|| crate_macro(own, name)),
        // `krate::name!`, `krate::a::name!`: a workspace crate's.
        [k, .., name] => {
            // Under crates/, engines/ or ports/: the repository root is two levels up.
            let dir = crate::roots::crate_dir(own.parent()?.parent()?, k.replace('_', "-"));
            dir.join("src")
                .is_dir()
                .then(|| crate_macro(&dir, name))
                .flatten()
        }
        _ => None,
    }
}

/// A crate's source files, sorted.
pub fn sources(src: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    rs_files(src, &mut files);
    files
}

/// spec 016: the source files of the crates under `root` that nothing compiles: no file of their crate names them. Such a file is dead code,
/// and its ports are read like any other's: a merge brought one to a version's branch that ported what a file of that version's did, too.
pub fn not_compiled(root: &Path) -> Vec<PathBuf> {
    let crates = crate::roots::read_crate_dirs(root).into_iter().flatten();
    let mut files: Vec<PathBuf> = (crates.flatten())
        .flat_map(|dir| not_compiled_in(&dir.path().join("src")))
        .collect();
    files.sort();
    files
}

/// Those of the crate whose sources are at `src`. (Cargo itself takes `lib.rs`, `main.rs`, what is in `bin/`, and what `Cargo.toml` names.)
fn not_compiled_in(src: &Path) -> Vec<PathBuf> {
    let mut files = sources(src);
    let by_cargo = src.with_file_name("Cargo.toml");
    let texts = files.iter().chain([&by_cargo]);
    let texts = texts.filter_map(|f| std::fs::read_to_string(f).ok());
    let named: std::collections::HashSet<String> =
        texts.flat_map(|text| names_a_file(&text)).collect();
    files.retain(|f| {
        let own = match f.file_name().and_then(|n| n.to_str()) {
            Some("lib.rs" | "main.rs" | "mod.rs") if f.parent() == Some(src) => return false,
            Some("mod.rs") => f.parent().and_then(Path::file_name),
            _ => f.file_stem(),
        };
        let own = own.map(|n| n.to_string_lossy().into_owned());
        !f.starts_with(src.join("bin")) && own.is_some_and(|own| !named.contains(&own))
    });
    files
}

/// The names of the files that `text`, one of a crate's, may have compiled with it: each `mod name;`, wherever it stands, and each text that
/// ends in `.rs`, which is what a `#[path]`, an `include!` or a program's `path` names.
fn names_a_file(text: &str) -> Vec<String> {
    let words: Vec<&str> = text.split_whitespace().collect();
    let module = |w: &[&str]| match w {
        ["mod", name] => name
            .strip_suffix(';')
            .map(|n| n.trim_start_matches("r#").to_string()),
        _ => None,
    };
    let mut names: Vec<String> = words.windows(2).filter_map(module).collect();
    for (end, _) in text.match_indices(".rs\"") {
        let path = text[..end].rsplit('"').next().unwrap_or_default();
        let name = Path::new(path).file_name();
        names.extend(name.map(|n| n.to_string_lossy().into_owned()));
    }
    names
}

/// Every function of crate `dir` (with its `#[lean_export]`, if any) and its port table.
pub fn scan(dir: &Path) -> Result<CrateSource, String> {
    let src = dir.join("src");
    let files = sources(&src);
    let path_mods = path_attr_modules(&src, &files);
    // One file after the other in the crate's order, whichever is read first.
    let read = |f: &PathBuf| -> Result<Option<CrateSource>, String> {
        let rel = f.strip_prefix(&src).unwrap_or(f);
        // A file `module_of` leaves out (`lean_globals.rs`) stays out when a `#[path]` declares
        // it (`#[path = "gen/lean_globals.rs"] mod lean_globals;`).
        let Some(module) = module_of(rel).map(|m| path_mods.get(f).cloned().unwrap_or(m)) else {
            return Ok(None);
        };
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", f.display()))?;
        let mut renames = HashMap::new();
        collect_renames(&parsed.items, &mut renames);
        let mut macros = HashMap::new();
        collect_macros(&parsed.items, f, &mut macros);
        let lines: Vec<&str> = text.lines().collect();
        let cx = WalkCtx {
            file: f,
            lines: &lines,
            renames: &Arc::new(renames),
            macros: &macros,
            depth: 0,
            invocation: None,
        };
        let mut out = CrateSource::default();
        walk(&parsed.items, &module, &cx, &mut out)?;
        Ok(Some(out))
    };
    let all: Vec<Result<Option<CrateSource>, String>> =
        deep(|| files.par_iter().map(read).collect());
    let mut out = CrateSource::default();
    for of in all {
        let Some(of) = of? else { continue };
        out.fns.extend(of.fns);
        out.aliases.extend(of.aliases);
        out.table.modules.extend(of.table.modules);
        out.table.owns.extend(of.table.owns);
        out.table.unreferenced.extend(of.table.unreferenced);
        out.table.exports.extend(of.table.exports);
        out.table.derived.extend(of.table.derived);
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
        out.read.extend(
            derived_module_file(root, &line.path)?
                .parent()
                .map(PathBuf::from),
        );
    }
    out.read.insert(src);
    let of_macros = CRATE_MACROS.lock().unwrap_or_else(|e| e.into_inner());
    let of_macros = of_macros.iter().flat_map(HashMap::keys);
    out.read.extend(of_macros.map(|dir| dir.join("src")));
    Ok(out)
}
