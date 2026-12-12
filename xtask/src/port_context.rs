//! `cargo xtask port-context --module M`: what a porter of the Lean module M looks up, in one file
//! (PORTING.md "Before you port a module"). For each declaration with compiled code, in source
//! order: its Lean source; the export signature `abi-gen --exports` generates for a ports.txt entry;
//! each function its compiled code calls, resolved to the crate that ports it, the lean-calls
//! function with its typed signature, or an `import!` line with its C signature (specializations
//! flagged); and the lean-types API of the types in its signature.

use crate::lean_patches::{c_symbol, defined_symbols, for_each_ir, rust_ty, signature};
use lean_abi_gen::types::TypeDb;
use slean_ir::types::{Decl, IrType};
use slean_term::{ExprId, ExprView, Terms};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  port-context --module <Lean.Module> [--write] [--crate <dir>] [--lean <dir>]
      One file for the porter of a module (PORTING.md): for each declaration with compiled code,
      in source order, its Lean source, the export signature a ports.txt entry generates, every
      function its compiled code calls (the porting crate's Rust path, else the lean-calls
      function and its typed signature, else an `import!` line with its C signature;
      specializations flagged), and the lean-types API of the types in its signature. Prints it,
      or with --write puts it in <crate>/port-context/<Module>.md (the crate porting the module,
      slean-lake for Lake, or --crate). --lean: the Lean checkout and build (target/lean4).
";

/// What a compiled declaration's name says it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A declaration of the source (a `where`/`let rec` helper included).
    User,
    /// A specialization of a generic function at a caller (`f._at_.g.spec_N`).
    Spec,
    /// Compiler-made code of the declaration: a lambda, closed term, boxed or reduced-arity form,
    /// matcher or proof.
    Aux,
}

/// A name without its `_private.<Module>.0.` prefix.
pub fn display_name(name: &str) -> &str {
    match name.strip_prefix("_private.") {
        Some(rest) => rest.split_once(".0.").map_or(name, |(_, n)| n),
        None => name,
    }
}

/// The kind of a compiled declaration, by its name's components.
pub fn kind(name: &str) -> Kind {
    let n = display_name(name);
    if n.contains("._at_.") {
        return Kind::Spec;
    }
    let numbered = |c: &str, p: &str| {
        c.strip_prefix(p)
            .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
    };
    let aux = n.split('.').any(|c| {
        (c.starts_with('_') && c != "_root_")
            || numbered(c, "spec_")
            || numbered(c, "match_")
            || numbered(c, "proof_")
            || numbered(c, "eq_")
    });
    if aux { Kind::Aux } else { Kind::User }
}

/// A top-level declaration of a Lean source file: its full name (namespaces applied), first and
/// last line (1-based), and text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    pub name: String,
    pub start: usize,
    pub end: usize,
    pub text: String,
    /// The declaration keyword (`def`, `theorem`, `structure`, …).
    pub kind: &'static str,
}

const DECL_KEYWORDS: &[&str] = &[
    "def",
    "theorem",
    "abbrev",
    "instance",
    "structure",
    "inductive",
    "class",
    "opaque",
    "axiom",
    "lemma",
];
const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "public",
    "noncomputable",
    "partial",
    "unsafe",
    "nonrec",
    "meta",
    "scoped",
];

/// The declaration keyword and name a line declares, if it starts a declaration (after
/// attributes and modifiers): `None` for the name of an anonymous `instance`.
fn decl_start(line: &str) -> Option<(&'static str, Option<String>)> {
    let mut rest = line.trim_start();
    // Attributes on the same line: `@[inline] def …`.
    while let Some(r) = rest.strip_prefix("@[") {
        let close = r.find(']')?;
        rest = r[close + 1..].trim_start();
    }
    loop {
        let word = rest.split_whitespace().next()?;
        if MODIFIERS.contains(&word) {
            rest = rest[word.len()..].trim_start();
            continue;
        }
        let kw = DECL_KEYWORDS.iter().find(|k| **k == word)?;
        rest = rest[word.len()..].trim_start();
        // `instance (priority := low) foo : …`
        if *kw == "instance" {
            while rest.starts_with('(') {
                let close = rest.find(')')?;
                rest = rest[close + 1..].trim_start();
            }
        }
        let name: String = rest
            .chars()
            .take_while(|c| !c.is_whitespace() && !"(:[{".contains(*c))
            .collect();
        let name = name.trim_end_matches(".{u}").to_string();
        let anonymous = name.is_empty() || name.starts_with(':') || name == "where";
        return Some((kw, if anonymous { None } else { Some(name) }));
    }
}

/// The declarations of a Lean source file, in order. A declaration starts at a column-0 line that
/// declares (its docstring and attribute lines above included) and ends before the next one or a
/// column-0 command (`namespace`, `end`, `section`, `open`, `variable`, `set_option`, …).
pub fn chunks(text: &str) -> Vec<Chunk> {
    let lines: Vec<&str> = text.lines().collect();
    let mut ns: Vec<(String, bool)> = vec![]; // (namespace components, is a namespace)
    let current = |ns: &[(String, bool)]| -> String {
        ns.iter()
            .filter(|(n, is_ns)| *is_ns && !n.is_empty())
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>()
            .join(".")
    };
    let is_command = |l: &str| {
        let w = l.split_whitespace().next().unwrap_or("");
        matches!(
            w,
            "namespace"
                | "end"
                | "section"
                | "open"
                | "variable"
                | "set_option"
                | "universe"
                | "mutual"
                | "attribute"
                | "export"
                | "deriving"
                | "initialize"
                | "builtin_initialize"
                | "macro"
                | "macro_rules"
                | "syntax"
                | "elab"
                | "elab_rules"
                | "declare_syntax_cat"
                | "register_builtin_option"
                | "register_option"
                | "#eval"
                | "#check"
                | "module"
                | "import"
                | "prelude"
                | "public"
                | "@[expose]"
        ) && decl_start(l).is_none()
    };
    let mut out: Vec<Chunk> = vec![];
    let mut open: Option<(String, usize, &'static str)> = None; // name, start index, keyword
    let mut pending_doc: Option<usize> = None; // first line of a docstring/attribute block above
    let mut in_comment = 0usize;
    let close =
        |out: &mut Vec<Chunk>, open: &mut Option<(String, usize, &'static str)>, end: usize| {
            if let Some((name, start, kind)) = open.take() {
                let mut e = end;
                while e > start && lines[e - 1].trim().is_empty() {
                    e -= 1;
                }
                out.push(Chunk {
                    name,
                    kind,
                    start: start + 1,
                    end: e,
                    text: lines[start..e].join("\n"),
                });
            }
        };
    for (i, line) in lines.iter().enumerate() {
        // Block comments that are not docstrings (`/- … -/`) are skipped as text.
        let col0 = !line.starts_with(' ') && !line.starts_with('\t') && !line.is_empty();
        if in_comment > 0 {
            in_comment += line.matches("/-").count();
            in_comment = in_comment.saturating_sub(line.matches("-/").count());
            continue;
        }
        if col0 && line.starts_with("/--") {
            // A docstring: it belongs to the declaration below.
            if open.is_some() {
                close(&mut out, &mut open, i);
            }
            pending_doc.get_or_insert(i);
            if !line.contains("-/") {
                in_comment = 1;
            }
            continue;
        }
        if col0 && (line.starts_with("/-!") || line.starts_with("/-")) {
            close(&mut out, &mut open, i);
            pending_doc = None;
            if !line.contains("-/") {
                in_comment = 1;
            }
            continue;
        }
        if !col0 {
            continue;
        }
        if line.starts_with("@[") && decl_start(line).is_none() {
            // An attribute line above a declaration.
            if open.is_some() {
                close(&mut out, &mut open, i);
            }
            pending_doc.get_or_insert(i);
            continue;
        }
        if let Some((kw, name)) = decl_start(line) {
            close(&mut out, &mut open, i);
            let start = pending_doc.take().unwrap_or(i);
            let prefix = current(&ns);
            let name = match name {
                Some(n) => match n.strip_prefix("_root_.") {
                    Some(abs) => abs.to_string(),
                    None if prefix.is_empty() => n,
                    None => format!("{prefix}.{n}"),
                },
                None => format!("{prefix}.<instance at line {}>", i + 1),
            };
            open = Some((name, start, kw));
            continue;
        }
        if is_command(line) {
            close(&mut out, &mut open, i);
            pending_doc = None;
            let mut w = line.split_whitespace();
            match (w.next(), w.next()) {
                (Some("namespace"), Some(n)) => {
                    for part in n.split('.') {
                        ns.push((part.to_string(), true));
                    }
                }
                (Some("section"), _) | (Some("mutual"), _) => ns.push((String::new(), false)),
                (Some("end"), Some(n)) => {
                    for _ in n.split('.') {
                        ns.pop();
                    }
                }
                (Some("end"), None) => {
                    ns.pop();
                }
                _ => {}
            }
        }
    }
    close(&mut out, &mut open, lines.len());
    out
}

/// The chunk a compiled declaration belongs to: its own, or the closest enclosing one (a `where`
/// helper `f.go` belongs to `f`).
fn chunk_of<'a>(chunks: &'a [Chunk], name: &str) -> Option<&'a Chunk> {
    let mut n = display_name(name).to_string();
    loop {
        if let Some(c) = chunks.iter().find(|c| c.name == n) {
            return Some(c);
        }
        let (p, _) = n.rsplit_once('.')?;
        n = p.to_string();
    }
}

/// A ported declaration: the crate, the Rust path, whether it is switched on.
struct Ported {
    krate: String,
    path: String,
    on: bool,
}

/// Every crate's ports.txt entries, switched on or pending.
fn ported_index(root: &Path) -> BTreeMap<String, Ported> {
    let mut out = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("ports.txt")) else {
            continue;
        };
        let krate = d.file_name().to_string_lossy().replace('-', "_");
        for line in text.lines() {
            let (on, l) = match line.split_once("# pending (batch off until the landing gate): ") {
                Some((_, l)) => (false, l),
                None if line.trim_start().starts_with('#') => continue,
                None => (true, line),
            };
            let Some((lean, rust)) = l.split_once('=') else {
                continue;
            };
            let rust = rust.split_whitespace().next().unwrap_or("").to_string();
            out.insert(
                lean.trim().to_string(),
                Ported {
                    krate: krate.clone(),
                    path: rust,
                    on,
                },
            );
        }
    }
    out
}

/// lean-calls' functions by C symbol: the Rust path and the `pub fn` line.
fn calls_index(root: &Path) -> BTreeMap<String, (String, String)> {
    let src = root.join("crates/lean-calls/src");
    let mut files = vec![];
    crate::util::walk(&src, &mut files);
    let mut out = BTreeMap::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = f.strip_prefix(&src).unwrap_or(f).with_extension("");
        let module: Vec<String> = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .filter(|c| c != "lib" && c != "mod")
            .collect();
        let module = if module.is_empty() {
            "lean_calls".to_string()
        } else {
            format!("lean_calls::{}", module.join("::"))
        };
        for line in text.lines() {
            let l = line.trim();
            let Some(rest) = l.strip_prefix("pub fn ") else {
                continue;
            };
            let Some((_, sym)) = l.rsplit_once("= \"") else {
                continue;
            };
            let sym = sym.trim_end_matches("\";").to_string();
            let name: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let sig = l.rsplit_once(" = \"").map_or(l, |(s, _)| s).to_string();
            out.entry(sym).or_insert((format!("{module}::{name}"), sig));
        }
    }
    out
}

/// The `import!` line for a compiled declaration: its C symbol and C-level parameters.
fn import_line(d: &Decl) -> String {
    let params: Vec<String> = d
        .params()
        .iter()
        .filter(|p| p.ty != IrType::Void)
        .enumerate()
        .map(|(i, p)| {
            let b = if p.borrow { " /* @& */" } else { "" };
            format!("a{i}: {}{b}", rust_ty(&p.ty))
        })
        .collect();
    format!(
        "fn {}({}) -> {}; // {}",
        c_symbol(d),
        params.join(", "),
        rust_ty(d.result_type()),
        signature(d)
    )
}

/// The functions a declaration's compiled code calls, through its own lambdas, closed terms and
/// boxed or reduced-arity forms (which are part of its code): the callees outside them, in
/// order of first call.
fn callees(decl: &Decl, local: &BTreeMap<String, &Decl>) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<&Decl> = vec![decl];
    let mut visited: BTreeSet<String> = BTreeSet::new();
    while let Some(d) = todo.pop() {
        if !visited.insert(d.name().to_string()) {
            continue;
        }
        let Decl::Fdecl { body, .. } = d else {
            continue;
        };
        let mut v = vec![];
        body.callees(&mut v);
        for c in v {
            let s = c.to_string();
            if let Some(ld) = local.get(&s)
                && kind(&s) == Kind::Aux
            {
                todo.push(ld);
                continue;
            }
            if seen.insert(s.clone()) {
                out.push(s);
            }
        }
    }
    out
}

/// Whether a callee stores a closure it is given in state that compaction serializes (an
/// environment extension's or attribute's descriptor: `registerPersistentEnvExtension`,
/// `registerBuiltinAttribute`, `registerParametricAttribute`, ...): a Rust closure
/// (`Closure::from_fn`) there breaks incremental snapshots ("external objects cannot be
/// compacted", tests/compile/incr_*; elab-do, Dec 10); pass exported Rust functions wrapped in
/// `import!` paps instead.
fn stored_closure_note(name: &str) -> Option<&'static str> {
    let last = name
        .rsplit('.')
        .find(|p| !p.starts_with('_'))
        .unwrap_or(name);
    let stores = last.starts_with("register")
        && (last.contains("Extension") || last.contains("Attribute"))
        || last.starts_with("mk") && last.contains("Extension") && last.contains("Descr");
    stores.then_some(
        "stores its closure arguments in a descriptor that compaction serializes: a Rust closure (Closure::from_fn) there breaks incremental snapshots (\"external objects cannot be compacted\"); pass exported Rust functions wrapped in import! paps",
    )
}

/// Whether a callee runs a closure it is given on another thread (a task combinator:
/// `IO.asTask`, `BaseIO.mapTask`, `Task.spawn`, `TacticM.par`, `wrapAsync`, ...): a Rust closure
/// handed to it must wrap the Lean objects it captures in `lean_obj::Shared`, or concurrent
/// reference counting frees them (tactic-meta, Dec 10: `try?` freed its `Try.Config`).
fn task_note(name: &str) -> Option<&'static str> {
    // The declaration's own last component, past aux ones (`TacticM.par._redArg`).
    let last = name
        .rsplit('.')
        .find(|p| !p.starts_with('_'))
        .unwrap_or(name);
    let task = matches!(
        last,
        "asTask"
            | "mapTask"
            | "bindTask"
            | "mapTasks"
            | "par"
            | "par'"
            | "parIter"
            | "parFirst"
            | "parIterGreedy"
    ) || (name.starts_with("Task.") && matches!(last, "spawn" | "map" | "bind"))
        || name.contains("wrapAsync");
    task.then_some(
        "task combinator: a Rust closure handed to it runs on another thread, so wrap the Lean objects it captures in `lean_obj::Shared` (else concurrent refcounting frees them)",
    )
}

/// The IO convention of a declaration's result and closure parameters (4.36's IR: a `BaseIO`
/// function or closure returns its value directly, with no `EST.Out` cell; only `IO`/`EIO` return
/// `EST.Out`, so reading a `BaseIO` result as `EST.Out` misreads one-field values).
fn io_note(tdb: &TypeDb, name: &str) -> Option<String> {
    let rec = tdb.record(name)?;
    let t = tdb.db.terms();
    // The head constant of a type's final codomain.
    let head = |mut e: ExprId| -> Option<String> {
        loop {
            match t.expr_view(e) {
                ExprView::Pi(_, _, b, _) => e = b,
                ExprView::App(f, _) => e = f,
                ExprView::MData(_, x) => e = x,
                ExprView::Const(n, _) => return Some(tdb.name(n)),
                _ => return None,
            }
        }
    };
    let conv = |h: &str| match h {
        "BaseIO" => Some("BaseIO: returns its value directly, no EST.Out"),
        "IO" | "EIO" => Some("IO/EIO: returns EST.Out"),
        _ => None,
    };
    let mut notes = vec![];
    let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
    while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
        if matches!(t.expr_view(dom), ExprView::Pi(..))
            && let Some(c) = head(dom).as_deref().and_then(conv)
        {
            notes.push(format!("closure parameter `{}` is {c}", tdb.name(b)));
        }
        e = body;
    }
    if let Some(c) = head(e).as_deref().and_then(conv) {
        notes.insert(0, c.to_string());
    }
    if notes.is_empty() {
        None
    } else {
        Some(notes.join("; "))
    }
}

/// The inductive types a declaration's Lean type mentions, outside the basic ones every porter
/// knows.
fn types_of(tdb: &TypeDb, name: &str) -> Vec<String> {
    const BASIC: &[&str] = &[
        "Nat",
        "Int",
        "Bool",
        "String",
        "Char",
        "Unit",
        "PUnit",
        "Array",
        "List",
        "Option",
        "Prod",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "Float",
        "Float32",
        "ByteArray",
        "Substring",
        "Except",
        "EStateM",
        "EStateM.Result",
        "IO.RealWorld",
        "Lean.Name",
        "Lean.Syntax",
        "Eq",
        "HEq",
        "Decidable",
    ];
    let Some(rec) = tdb.record(name) else {
        return vec![];
    };
    let t = tdb.db.terms();
    let mut out = BTreeSet::new();
    let mut todo = vec![ExprId(tdb.db.consts()[rec as usize].ty)];
    let mut steps = 0;
    while let Some(e) = todo.pop() {
        steps += 1;
        if steps > 20_000 {
            break;
        }
        match t.expr_view(e) {
            ExprView::Const(n, _) => {
                let n = tdb.name(n);
                if !BASIC.contains(&n.as_str()) && tdb.inductive(&n).is_some() {
                    out.insert(n);
                }
            }
            ExprView::App(f, a) => {
                todo.push(f);
                todo.push(a);
            }
            ExprView::Pi(_, d, b, _) | ExprView::Lam(_, d, b, _) => {
                todo.push(d);
                todo.push(b);
            }
            ExprView::Let(_, ty, v, b, _) => {
                todo.push(ty);
                todo.push(v);
                todo.push(b);
            }
            ExprView::MData(_, e) | ExprView::Proj(_, _, e) => todo.push(e),
            _ => {}
        }
    }
    out.into_iter().collect()
}

/// A type's lean-types API: its Rust path and, per constructor, the tag, layout and fields.
fn type_api(tdb: &TypeDb, name: &str) -> String {
    let mut s = String::new();
    let Some(ind) = tdb.inductive(name) else {
        return s;
    };
    let _ = writeln!(
        s,
        "- `{name}` → `{}` ({} params)",
        tdb.view_path(name).map_or_else(
            || "no lean-types view".into(),
            |p| format!("lean_types::{p}")
        ),
        ind.num_params
    );
    let t = tdb.db.terms();
    for c in &ind.ctors {
        let layout = tdb.layouts.get(c);
        let _ = writeln!(
            s,
            "  - `{c}`: {}",
            layout.map_or("no layout (erased or a scalar)".to_string(), |l| format!(
                "tag {}, {} objs, {} usize, {} scalar bytes",
                l.cidx, l.num_objs, l.num_usize, l.scalar_size
            ))
        );
        let Some(rec) = tdb.record(c) else { continue };
        let mut e = ExprId(tdb.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        while let ExprView::Pi(b, dom, body, _) = t.expr_view(e) {
            if k >= ind.num_params {
                let fi = (k - ind.num_params) as usize;
                let place = match layout.and_then(|l| l.fields.get(fi)) {
                    Some(lean_abi_gen::types::Field::Object { idx, .. }) => format!("object {idx}"),
                    Some(lean_abi_gen::types::Field::USize { idx }) => format!("usize {idx}"),
                    Some(lean_abi_gen::types::Field::Scalar { size, offset, .. }) => {
                        format!("{size}-byte scalar at byte {offset}")
                    }
                    Some(lean_abi_gen::types::Field::Erased | lean_abi_gen::types::Field::Void) => {
                        "erased".into()
                    }
                    Some(f) => format!("{f:?}"),
                    None => "?".into(),
                };
                let _ = writeln!(
                    s,
                    "    - `{}`: `{}` ({place})",
                    tdb.name(b),
                    tdb.rust_type(dom, k, ind.num_params).rust()
                );
            }
            k += 1;
            e = body;
        }
    }
    s
}

/// The Lean source file of a module in the checkout at `lean`.
fn source_file(lean: &Path, module: &str) -> Option<PathBuf> {
    let rel: PathBuf = module.split('.').collect();
    let rel = rel.with_extension("lean");
    [
        lean.join("src").join(&rel),
        lean.join("src/lake").join(&rel),
    ]
    .into_iter()
    .find(|p| p.exists())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let value = |f: &str| {
        args.iter()
            .position(|a| a == f)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    let module = value("--module").ok_or_else(|| format!("--module is required\n{USAGE}"))?;
    let root = crate::util::repo_root();
    let lean = value("--lean").map_or_else(|| root.join("target/lean4"), PathBuf::from);
    let lib = lean.join("build/release/stage1/lib/lean");
    let text = generate(&root, &lean, &lib, &module)?;
    if args.iter().any(|a| a == "--write") {
        let ported = ported_index(&root);
        let krate = match value("--crate") {
            Some(c) => root.join(c),
            None => {
                // The crate already porting a declaration of the module, else slean-lake for Lake.
                let ir = lean_abi_gen::calls::module_ir(&[lib.clone()], &module)?;
                let names: BTreeSet<String> =
                    ir.decls.iter().map(|d| d.name().to_string()).collect();
                match ported.iter().find(|(n, _)| names.contains(*n)) {
                    Some((_, p)) => root.join("crates").join(p.krate.replace('_', "-")),
                    None if module.starts_with("Lake") => root.join("crates/slean-lake"),
                    None => {
                        return Err(format!(
                            "no crate ports a declaration of {module} yet: name it with --crate crates/<name>"
                        ));
                    }
                }
            }
        };
        let path = krate.join("port-context").join(format!("{module}.md"));
        std::fs::create_dir_all(path.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::write(&path, &text).map_err(|e| format!("{}: {e}", path.display()))?;
        println!("port-context: {}", path.display());
    } else {
        print!("{text}");
    }
    Ok(())
}

/// The port context of `module`.
pub fn generate(root: &Path, lean: &Path, lib: &Path, module: &str) -> Result<String, String> {
    let search = vec![lib.to_path_buf()];
    let mut tdb = TypeDb::load(lib)?;
    let _ = tdb.emit_views(&|m: &str| !m.starts_with("Lake"));
    let env = slean_ir::fileenv::FileEnv::open_modules(
        &["Init", "Std", "Lean", "Lake", "LakeMain"].map(slean_ir::name::Name::from_dotted),
        &search,
    )?;
    let mut st = slean_term::Local::new(tdb.db.terms());
    let ir = lean_abi_gen::calls::module_ir(&search, module)?;
    let local: BTreeMap<String, &Decl> =
        ir.decls.iter().map(|d| (d.name().to_string(), d)).collect();
    let ported = ported_index(root);
    let calls = calls_index(root);
    // The symbols the Lean libraries define: an extern without one is a lean.h inline.
    let defined = defined_symbols(lib);
    let src = source_file(lean, module);
    let source_text = src
        .as_ref()
        .and_then(|p| std::fs::read_to_string(p).ok())
        .unwrap_or_default();
    let chunks = chunks(&source_text);
    // The user declarations, in source order (those without a chunk last, by name).
    let mut users: Vec<&Decl> = ir
        .decls
        .iter()
        .filter(|d| kind(&d.name().to_string()) == Kind::User)
        .collect();
    let pos = |d: &&Decl| chunk_of(&chunks, &d.name().to_string()).map_or(usize::MAX, |c| c.start);
    users.sort_by_key(|d| (pos(d), d.name().to_string()));
    // The callees' compiled declarations, for `import!` lines (one pass over every module's IR).
    let per_decl: Vec<(String, Vec<String>)> = users
        .iter()
        .map(|d| (d.name().to_string(), callees(d, &local)))
        .collect();
    let wanted: BTreeSet<String> = per_decl
        .iter()
        .flat_map(|(_, cs)| cs.iter().cloned())
        .filter(|c| !local.contains_key(c))
        .collect();
    let external: BTreeMap<String, String> = for_each_ir(lib, 16, |decls| {
        decls
            .iter()
            .filter(|d| wanted.contains(&d.name().to_string()))
            .map(|d| (d.name().to_string(), import_line(d)))
            .collect::<Vec<_>>()
    })?
    .into_iter()
    .flatten()
    .collect();
    let symbol_of = |name: &str| -> Option<String> {
        local.get(name).map(|d| c_symbol(d)).or_else(|| {
            external
                .get(name)
                .and_then(|l| l.strip_prefix("fn "))
                .and_then(|l| l.split('(').next())
                .map(String::from)
        })
    };
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# Port context: {module}\n\nGenerated by `cargo xtask port-context --module {module}` (regenerate after main moves). Source: `{}`. {} declarations with compiled code ({} compiled declarations in all, the rest lambdas, closed terms, boxed forms and specializations). For each: its source, the export signature of a ports.txt entry, what its compiled code calls, and the types of its signature (API at the end).\n",
        src.as_ref()
            .and_then(|p| p.strip_prefix(lean).ok())
            .map_or("not found".into(), |p| p.display().to_string()),
        users.len(),
        ir.decls.len()
    );
    let mut all_types: BTreeSet<String> = BTreeSet::new();
    let mut shown_chunks: BTreeSet<String> = BTreeSet::new();
    for (d, (_, cs)) in users.iter().zip(&per_decl) {
        let name = d.name().to_string();
        let status = match ported.get(&name) {
            Some(p) => format!(
                "ported: `{}::{}` ({})",
                p.krate,
                p.path,
                if p.on { "on" } else { "pending" }
            ),
            None => "not ported".into(),
        };
        let _ = writeln!(out, "## `{name}`\n\n{status}\n");
        match chunk_of(&chunks, &name) {
            Some(c) if shown_chunks.insert(c.name.clone()) => {
                let _ = writeln!(
                    out,
                    "Lines {}–{}:\n\n```lean\n{}\n```\n",
                    c.start, c.end, c.text
                );
            }
            Some(c) => {
                let _ = writeln!(
                    out,
                    "Source: in `{}` (lines {}–{}), above.\n",
                    c.name, c.start, c.end
                );
            }
            None => {
                let _ = writeln!(
                    out,
                    "Source: none found (generated, or an anonymous instance).\n"
                );
            }
        }
        // The entry a ports.txt line would generate.
        let port = lean_abi_gen::calls::exports::Port {
            lean: name.clone(),
            rust: "your::path".into(),
            unchecked: false,
            value_only: false,
            via: None,
            ir: false,
            pending: false,
        };
        match lean_abi_gen::calls::exports::port_items(
            &tdb,
            &env,
            &mut st,
            module,
            &ir.decls,
            &[port],
        ) {
            Ok(pi) => {
                let sig: Vec<&str> = pi
                    .code
                    .lines()
                    .chain(pi.natives.lines())
                    .map(str::trim)
                    .filter(|l| l.starts_with("fn ") || l.starts_with("global "))
                    .collect();
                let _ = writeln!(
                    out,
                    "Export (the Rust function implements this signature):\n\n```rust\n{}\n```\n",
                    sig.join("\n")
                );
            }
            Err(e) => {
                let _ = writeln!(out, "Export: not portable as an entry: {e}\n");
            }
        }
        if cs.is_empty() {
            let _ = writeln!(out, "Calls: nothing.\n");
        } else {
            let _ = writeln!(out, "Calls:\n");
            for c in cs {
                let shown = display_name(c);
                let line = if let Some(p) = ported.get(c) {
                    format!(
                        "ported: `{}::{}`{}",
                        p.krate,
                        p.path,
                        if p.on {
                            ""
                        } else {
                            " (pending: its original runs)"
                        }
                    )
                } else if let Some((path, sig)) = symbol_of(c).and_then(|s| calls.get(&s)) {
                    format!("`{path}` — `{sig}`")
                } else if kind(c) == Kind::Spec {
                    let generic = shown.split("._at_.").next().unwrap_or(shown);
                    let imp = local
                        .get(c)
                        .map(|d| import_line(d))
                        .unwrap_or_else(|| external.get(c).cloned().unwrap_or_default());
                    format!("specialization of `{generic}` (this module's): `import!` `{imp}`")
                } else if let Some(d) = local.get(c) {
                    format!("this module's: `import!` `{}`", import_line(d))
                } else if let Some(l) = external.get(c) {
                    let sym = l
                        .strip_prefix("fn ")
                        .and_then(|l| l.split('(').next())
                        .unwrap_or_default();
                    if l.contains("// extern") && !defined.is_empty() && !defined.contains(sym) {
                        format!(
                            "`{sym}` is a lean.h inline (no symbol to import): use lean-obj's API for it"
                        )
                    } else {
                        format!("`import!` `{l}`")
                    }
                } else {
                    "no compiled declaration found".into()
                };
                let mut notes: Vec<String> = io_note(&tdb, shown)
                    .or_else(|| io_note(&tdb, c))
                    .into_iter()
                    .collect();
                if let Some(t) = task_note(shown) {
                    notes.push(t.to_string());
                }
                if let Some(t) = stored_closure_note(shown) {
                    notes.push(t.to_string());
                }
                let io = if notes.is_empty() {
                    String::new()
                } else {
                    format!(" ({})", notes.join("; "))
                };
                let _ = writeln!(out, "- `{shown}` → {line}{io}");
            }
            let _ = writeln!(out);
        }
        let types = types_of(&tdb, display_name(&name));
        let types = if types.is_empty() {
            types_of(&tdb, &name)
        } else {
            types
        };
        if !types.is_empty() {
            let _ = writeln!(
                out,
                "Types: {}\n",
                types
                    .iter()
                    .map(|t| format!("`{t}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            all_types.extend(types);
        }
    }
    if !all_types.is_empty() {
        let _ = writeln!(out, "## Types (lean-types API)\n");
        for t in &all_types {
            out.push_str(&type_api(&tdb, t));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR25: task combinators are flagged (a Rust closure handed to one must wrap its
    /// spec 040 FR25: callees that store a closure argument in a descriptor compaction
    /// serializes are flagged (a Rust closure there breaks incremental snapshots).
    #[test]
    fn closure_storing_callees_are_flagged() {
        for n in [
            "Lean.registerPersistentEnvExtensionUnsafe",
            "Lean.registerSimplePersistentEnvExtension",
            "Lean.registerBuiltinAttribute",
            "Lean.registerParametricAttribute._redArg",
            "Lean.registerEnumAttributes",
        ] {
            assert!(stored_closure_note(n).is_some(), "{n}");
        }
        for n in [
            "Lean.registerTraceClass",
            "Lean.Elab.Term.elabTerm",
            "Lean.registerInternalExceptionId",
        ] {
            assert!(stored_closure_note(n).is_none(), "{n}");
        }
    }

    /// captured Lean objects in `lean_obj::Shared`), aux forms included; other callees are not.
    #[test]
    fn task_combinators_are_flagged() {
        for n in [
            "IO.asTask",
            "BaseIO.mapTask",
            "EIO.bindTask",
            "Task.spawn",
            "Lean.Elab.Tactic.TacticM.par._redArg",
            "Lean.Elab.Tactic.TacticM.parFirst",
            "Lean.Core.wrapAsyncAsSnapshot",
        ] {
            assert!(task_note(n).is_some(), "{n}");
        }
        for n in [
            "Lean.Elab.Term.elabTerm",
            "Lean.Parser.parenthesizer",
            "List.map",
        ] {
            assert!(task_note(n).is_none(), "{n}");
        }
    }

    /// spec 040 FR25: a compiled declaration's kind comes from its name; private declarations match
    /// their source names.
    #[test]
    fn compiled_names_are_classified() {
        assert_eq!(kind("Lake.loadTomlConfig"), Kind::User);
        assert_eq!(
            kind("_private.Lake.Load.Toml.0.Lake.decodeTargetDecls.go"),
            Kind::User
        );
        assert_eq!(
            display_name("_private.Lake.Load.Toml.0.Lake.decodeTargetDecls"),
            "Lake.decodeTargetDecls"
        );
        assert_eq!(
            kind("Lake.Toml.decodeArray._at_.Lake.loadTomlConfig.spec_2"),
            Kind::Spec
        );
        assert_eq!(kind("Lake.Backend.decodeToml._closed_2"), Kind::Aux);
        assert_eq!(kind("Lake.Glob.decodeToml._boxed"), Kind::Aux);
        assert_eq!(kind("Lake.decodeFieldCore._redArg"), Kind::Aux);
        assert_eq!(kind("Lake.foo._lam_3"), Kind::Aux);
        assert_eq!(kind("Lake.foo.match_1"), Kind::Aux);
    }

    /// spec 040 FR25: declarations are cut at column-0 declaration lines, with their docstring and
    /// attributes, under their namespaces; `where` helpers belong to their declaration.
    #[test]
    fn source_declarations_are_cut_with_their_namespaces() {
        let src = "module\n\nnamespace Lake\n\n/-- Doc. -/\n@[inline] public def foo (x : Nat) : Nat :=\n  go x\nwhere\n  go y := y\n\nprivate partial def Bar.baz : Nat := 1\n\ninstance : Inhabited Nat := ⟨0⟩\n\nend Lake\n\ndef _root_.top : Nat := 2\n";
        let cs = chunks(src);
        let names: Vec<&str> = cs.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "Lake.foo",
                "Lake.Bar.baz",
                "Lake.<instance at line 13>",
                "top"
            ]
        );
        assert_eq!((cs[0].start, cs[0].end), (5, 9));
        assert!(cs[0].text.starts_with("/-- Doc. -/"));
        assert_eq!(
            chunk_of(&cs, "Lake.foo.go").map(|c| c.name.as_str()),
            Some("Lake.foo")
        );
        assert_eq!(
            chunk_of(&cs, "_private.Lake.Load.Toml.0.Lake.Bar.baz").map(|c| c.start),
            Some(11)
        );
    }
}
