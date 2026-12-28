//! `cargo xtask dead-code`: the items rustc's `dead_code` lint finds in a crate's hand-written
//! sources, listed or deleted (spec 006 FR11: a migration is done only when the code it replaced
//! is gone).
//!
//! An item counts as dead only when every compilation of its file reports it: the crate's library
//! and its tests (`--all-targets`), under each `--features` set given (one per supported Lean
//! version, say). Items inside macro invocations (`import!`, `export!`, ...) and generated sources
//! (`src/gen/`) are never touched: their generators own them. `--fix` deletes the dead items, with
//! their doc comments and attributes, and repeats until no more turn up, then runs `cargo fmt`.

use crate::util::repo_root;
use proc_macro2::LineColumn;
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use syn::spanned::Spanned;

pub const USAGE: &str = "  dead-code --crate NAME [--features LIST]... [--fix] [--rounds N]
      Lists the items rustc's dead_code lint reports in crate NAME's hand-written sources (not
      src/gen/, not inside macro invocations), where every compilation agrees: its library and
      its tests, under each --features set given (default: the crate's default features only).
      With --fix, deletes them (doc comments and attributes included) and repeats until no more
      turn up (at most N rounds, default 50), then runs cargo fmt.
  dead-code --crate NAME --exports-under DIR... [--keep FILE] [--keep-symbols FILE]... [--drop]
      Lists the #[lean_export] attributes of crate NAME's files under each DIR (relative to the
      crate's src/) that only compiled Lean code could reach: no Rust names the declaration's C
      symbol or one of its forms (`_boxed`, `_redArg`, `_lam`, ...), in any crate or test or in
      the crate's module initializer table, no Rust string names the declaration elsewhere
      (by-name lookups), and it has no `@[export]` symbol of its own; the declarations FILE lists
      (one per line: references Mathlib's compiled code makes, say) are kept, and so are those
      whose C symbol or one of its forms is the first word of a line of a --keep-symbols FILE (an
      export census: the exports compiled code called in a run, one `symbol count` per line).
      With --drop, removes those attributes (then `dead-code --fix` deletes what only they kept
      alive).
  dead-code --crate NAME --narrow-under DIR... [--features LIST]... [--fix]
      Turns `pub` into `pub(crate)` on the functions, constants, statics, structs, enums,
      unions, type aliases, traits and modules (free, in inline modules, and inherent methods)
      of crate NAME's files under each DIR whose name no other
      crate, test, bench or build script mentions and no `pub use` of the crate re-exports:
      rustc's dead_code lint then reports the ones nothing in the crate uses. With --fix,
      deletes those as above, then turns the narrowed items still used back into `pub`: the
      deletions are all that changes.
";

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut krate = None;
    let mut features: Vec<Option<String>> = Vec::new();
    let mut fix = false;
    let mut rounds = 50usize;
    let mut exports_under: Vec<String> = Vec::new();
    let mut narrow_under: Vec<String> = Vec::new();
    let mut keep: Option<String> = None;
    let mut keep_symbols: Vec<String> = Vec::new();
    let mut drop = false;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--crate" => krate = args.next(),
            "--exports-under" => exports_under.push(args.next().ok_or("--exports-under: a dir")?),
            "--narrow-under" => narrow_under.push(args.next().ok_or("--narrow-under: a dir")?),
            "--keep" => keep = Some(args.next().ok_or("--keep: a file")?),
            "--keep-symbols" => keep_symbols.push(args.next().ok_or("--keep-symbols: a file")?),
            "--drop" => drop = true,
            "--features" => features.push(Some(args.next().ok_or("--features: a list")?)),
            "--fix" => fix = true,
            "--rounds" => {
                rounds = args
                    .next()
                    .ok_or("--rounds: a number")?
                    .parse()
                    .map_err(|e| format!("--rounds: {e}"))?
            }
            other => return Err(format!("dead-code: unknown argument {other}\n{USAGE}")),
        }
    }
    let krate = krate.ok_or_else(|| format!("dead-code: --crate is required\n{USAGE}"))?;
    if !exports_under.is_empty() {
        return compiled_only_exports(&krate, &exports_under, keep.as_deref(), &keep_symbols, drop);
    }
    let narrowed = if narrow_under.is_empty() {
        None
    } else {
        let narrowed = narrow_pub(&krate, &narrow_under)?;
        if !fix {
            return Ok(());
        }
        Some(narrowed)
    };
    if features.is_empty() {
        features.push(None);
    }
    let root = repo_root();
    let src = crate::util::crate_dir(&root, &krate).join("src");
    if !src.is_dir() {
        return Err(format!("dead-code: {} is not a directory", src.display()));
    }
    let mut total = 0usize;
    for round in 1..=rounds {
        let mut dead = dead_items(&root, &krate, &src, &features)?;
        // rustc does not report what `import!`/`global!` declare (their glue allows dead code):
        // a declared name that occurs nowhere else in the crate is dead too.
        for (file, at) in unused_macro_imports(&src)? {
            dead.entry(file).or_default().extend(at);
        }
        if dead.is_empty() {
            let unused = if fix {
                remove_unused_imports(&root, &krate, &src, &features)?
            } else {
                0
            };
            eprintln!("dead-code: round {round}: nothing dead ({unused} unused import(s) removed)");
            if unused == 0 {
                break;
            }
            continue;
        }
        let count: usize = dead.values().map(BTreeSet::len).sum();
        if !fix {
            for (file, at) in &dead {
                for (l, c) in at {
                    println!("{}:{l}:{c}", file.display());
                }
            }
            eprintln!("dead-code: {count} dead item(s) in {} file(s)", dead.len());
            return Ok(());
        }
        let mut originals: BTreeMap<PathBuf, String> = BTreeMap::new();
        for f in dead.keys() {
            let t = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
            originals.insert(f.clone(), t);
        }
        // A dead item that code left in place still names (a macro invocation's body, a `use`)
        // stays: each try deletes from the original sources, and the names the check then misses
        // are protected in the next. A test that names a deleted item goes with it (the item was
        // dead outside tests: its tests test nothing slean runs).
        let mut protected: BTreeSet<String> = BTreeSet::new();
        let mut test_lines: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
        let (removed, kept, tests) = loop {
            for (file, text) in &originals {
                std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
            }
            let mut removed = 0usize;
            let mut kept = 0usize;
            for (file, at) in &dead {
                let (r, k) = delete_items(file, at, &protected)?;
                removed += r;
                kept += k;
            }
            let mut tests = 0usize;
            for (file, lines) in &test_lines {
                tests += delete_test_items(file, lines)?;
            }
            let (missing, locs, errors) = missing_names(&root, &krate, &features)?;
            if errors.is_empty() {
                break (removed, kept, tests);
            }
            let before = (
                protected.len(),
                test_lines.values().map(BTreeSet::len).sum::<usize>(),
            );
            // A scoped name that comes back did not help (the name is defined elsewhere, a glob
            // import's module): it is protected in every module.
            for n in missing {
                if protected.contains(&n)
                    && let Some((bare, _)) = n.split_once('@')
                {
                    protected.insert(bare.to_string());
                } else {
                    protected.insert(n);
                }
            }
            for (file, lines) in locs {
                if !originals.contains_key(&file) {
                    let t = std::fs::read_to_string(&file)
                        .map_err(|e| format!("{}: {e}", file.display()))?;
                    originals.insert(file.clone(), t);
                }
                test_lines.entry(file).or_default().extend(lines);
            }
            let after = (
                protected.len(),
                test_lines.values().map(BTreeSet::len).sum::<usize>(),
            );
            eprintln!(
                "dead-code: round {round}: {removed} deleted, {tests} test item(s) with them, but the check fails: {} name(s) protected, {} test line(s)",
                after.0, after.1
            );
            if after == before {
                for (file, text) in &originals {
                    std::fs::write(file, text).map_err(|e| format!("{}: {e}", file.display()))?;
                }
                return Err(format!(
                    "dead-code: round {round}: the crate does not check after the deletions, and no further name to protect (sources restored); its errors:\n{}",
                    errors
                        .iter()
                        .take(20)
                        .cloned()
                        .collect::<Vec<_>>()
                        .join("\n")
                ));
            }
        };
        total += removed;
        eprintln!(
            "dead-code: round {round}: {count} reported, {removed} deleted ({tests} test item(s) with them), {kept} left (protected, in a macro invocation, or not an item)"
        );
        // The imports only the deleted items used. (`cargo fix` leaves them: the crate declares its
        // modules inside a macro call, and rustfix skips every span of a macro expansion.)
        let unused = remove_unused_imports(&root, &krate, &src, &features)?;
        eprintln!("dead-code: round {round}: {unused} unused import(s) removed");
        if removed == 0 && unused == 0 {
            break;
        }
    }
    if fix {
        let modules = prune_empty_modules(&src)?;
        eprintln!("dead-code: {modules} module(s) left empty deleted");
        if let Some(narrowed) = &narrowed {
            let widened = widen_survivors(narrowed)?;
            eprintln!("dead-code: {widened} narrowed item(s) still used are pub again");
        }
        let st = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
            .args(["fmt", "-p", &krate])
            .current_dir(&root)
            .status()
            .map_err(|e| format!("cargo fmt: {e}"))?;
        if !st.success() {
            return Err("dead-code: cargo fmt failed".into());
        }
        eprintln!("dead-code: {total} item(s) deleted in all");
    }
    Ok(())
}

/// `dead-code --exports-under`: the `#[lean_export]` attributes under `dirs` that only compiled
/// Lean code can reach (spec 006 FR11: such a port serves no Rust caller; compiled code runs
/// Lean's own code for a declaration slean does not port), listed, or removed with `drop`.
fn compiled_only_exports(
    krate: &str,
    dirs: &[String],
    keep: Option<&str>,
    keep_symbols: &[String],
    drop: bool,
) -> Result<(), String> {
    let root = repo_root();
    let crate_dir = crate::util::crate_dir(&root, krate);
    let src = crate_dir.join("src");
    let under: Vec<PathBuf> = dirs.iter().map(|d| src.join(d)).collect();
    let keep: BTreeSet<String> = match keep {
        Some(f) => std::fs::read_to_string(f)
            .map_err(|e| format!("{f}: {e}"))?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect(),
        None => BTreeSet::new(),
    };
    // The C symbols a census saw compiled code call (`symbol count` lines).
    let mut called: BTreeSet<String> = BTreeSet::new();
    for f in keep_symbols {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        called.extend(
            text.lines()
                .filter_map(|l| l.split_whitespace().next())
                .map(String::from),
        );
    }
    let source = crate::lean_export::scan(&crate_dir)?;
    // The C symbols Rust names, tests included, the crate's module initializer table (the globals
    // its exported init steps set, spec 016) and every string literal's occurrences.
    let mut symbols = crate::glue_symbols::rust_referenced_symbols(&root);
    if let Ok(table) = std::fs::read_to_string(src.join("module_init.rs")) {
        for word in table.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            if word.starts_with("l_") {
                symbols.insert(word.to_string());
            }
        }
    }
    let mut quoted: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut files = Vec::new();
    crate::util::walk_crates(&root, &mut files);
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|x| x == "rs"))
    {
        let text = std::fs::read_to_string(f).unwrap_or_default();
        crate::glue_symbols::symbols_named_in(&text, &mut symbols);
        for line in text.lines() {
            let mut parts = line.split('"');
            parts.next();
            while let Some(lit) = parts.next() {
                *quoted.entry(lit.to_string()).or_default() += 1;
                parts.next();
            }
        }
    }
    // `sym` itself or one of its forms (`sym_boxed`, `sym___redArg`, `sym___lam__0`, ...).
    let in_set = |set: &BTreeSet<String>, sym: &str| {
        set.range(sym.to_string()..)
            .take_while(|s| s.starts_with(sym))
            .any(|s| s.len() == sym.len() || s.as_bytes()[sym.len()] == b'_')
    };
    let named = |sym: &str| in_set(&symbols, sym);
    let mut found: BTreeMap<PathBuf, Vec<(usize, usize, String)>> = BTreeMap::new();
    for f in source.exports() {
        if !under.iter().any(|d| f.file.starts_with(d))
            || f.inline.is_some()
            || f.derived_item.is_some()
            || f.generated()
        {
            continue;
        }
        let ((first, last), args) = f.attr.as_ref().expect("an attributed function");
        // An `@[export c_name]` declaration's symbol is what an `@[extern]` declaration's
        // compiled callers link against (spec 006 FR15): it stays.
        if args.symbol.is_some() {
            continue;
        }
        let sym = lean_abi::mangle(&args.lean);
        if keep.contains(&args.lean)
            || named(&sym)
            || in_set(&called, &sym)
            || quoted.get(&args.lean).copied().unwrap_or(0) > 1
        {
            continue;
        }
        found
            .entry(f.file.clone())
            .or_default()
            .push((*first, *last, args.lean.clone()));
    }
    let count: usize = found.values().map(Vec::len).sum();
    for (file, at) in &found {
        for (first, _, lean) in at {
            println!("{lean}\t{}:{first}", file.display());
        }
    }
    eprintln!(
        "dead-code: {count} attribute(s) in {} file(s) only compiled Lean code reaches",
        found.len()
    );
    if drop {
        for (file, at) in &found {
            let text =
                std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
            let gone: BTreeSet<usize> = at.iter().flat_map(|(a, b, _)| *a..=*b).collect();
            let kept: Vec<&str> = text
                .lines()
                .enumerate()
                .filter(|(i, _)| !gone.contains(&(i + 1)))
                .map(|(_, l)| l)
                .collect();
            let mut out = kept.join("\n");
            if text.ends_with('\n') {
                out.push('\n');
            }
            std::fs::write(file, out).map_err(|e| format!("{}: {e}", file.display()))?;
        }
        eprintln!("dead-code: {count} attribute(s) removed");
    }
    Ok(())
}

/// `--narrow-under`: `pub` → `pub(crate)` on the items of the crate's files under `dirs`
/// ([`each_narrowable_kind`]: functions, constants, statics, types, traits and modules) that
/// nothing past the crate names: no other crate's sources, no test, bench or build script of this crate, no
/// `pub use` of this crate (a re-export reaches past it). A `pub` item of a library is reachable
/// from outside as far as rustc knows, so its `dead_code` lint never reports one; narrowed, an item
/// nothing in the crate uses is reported, and `--fix` deletes it, then makes the narrowed items
/// still used `pub` again ([`widen_survivors`], by the names this returns per file). Names are
/// matched as words, so a common name stays `pub` wherever it appears; `extern` functions and
/// items under an attribute macro other than `#[lean_export]` stay as they are (a builtin
/// registrar is a symbol the module initializer table names, which rustc does not see), and
/// `src/gen/` belongs to its generators.
fn narrow_pub(krate: &str, dirs: &[String]) -> Result<BTreeMap<PathBuf, BTreeSet<String>>, String> {
    let root = repo_root();
    let src = crate::util::crate_dir(&root, krate).join("src");
    let under: Vec<PathBuf> = dirs.iter().map(|d| src.join(d)).collect();
    let words = |text: &str, out: &mut BTreeSet<String>| {
        for w in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            if !w.is_empty() {
                out.insert(w.to_string());
            }
        }
    };
    let mut files = Vec::new();
    crate::util::walk_crates(&root, &mut files);
    let mut outside: BTreeSet<String> = BTreeSet::new();
    for f in crate::lean_export::scan(&crate::util::crate_dir(&root, krate))?.exports() {
        named_by_c_entries(f, &mut |text| words(text, &mut outside));
    }
    let mut ours: Vec<(PathBuf, String, syn::File)> = Vec::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|x| x == "rs"))
    {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        if !f.starts_with(&src) {
            words(&text, &mut outside);
            continue;
        }
        let Ok(file) = syn::parse_file(&text) else {
            // A file syn cannot read is left alone, and what it names stays reachable.
            words(&text, &mut outside);
            continue;
        };
        reexported(&file.items, &mut outside);
        if under.iter().any(|d| f.starts_with(d)) && !f.starts_with(src.join("gen")) {
            ours.push((f.clone(), text, file));
        }
    }
    let mut narrowed: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    let mut count = 0usize;
    for (path, text, file) in &ours {
        let at = narrowable(&file.items, &outside);
        if at.is_empty() {
            continue;
        }
        let starts = line_starts(text);
        let mut offsets: Vec<usize> = at
            .iter()
            .map(|(lc, _)| offset(text, &starts, *lc))
            .collect();
        offsets.sort_unstable();
        let mut out = String::with_capacity(text.len() + 8 * offsets.len());
        let mut last = 0;
        for o in offsets {
            if text.get(o..o + 3) != Some("pub") {
                return Err(format!("{}: no `pub` at byte {o}", path.display()));
            }
            out.push_str(&text[last..o]);
            out.push_str("pub(crate)");
            last = o + 3;
            count += 1;
        }
        out.push_str(&text[last..]);
        std::fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))?;
        narrowed.insert(path.clone(), at.into_iter().map(|(_, n)| n).collect());
    }
    eprintln!(
        "dead-code: narrowed {count} item(s) in {} file(s) to pub(crate)",
        narrowed.len()
    );
    Ok(narrowed)
}

/// What the C entries of the exported function `f` name, which can stand in another crate (`slean-lean-capi`, spec 016 FR19): the function, the
/// modules that it's in and what its signature says.
fn named_by_c_entries(f: &crate::lean_export::FnSite, named: &mut impl FnMut(&str)) {
    named(&f.rust);
    named(&quote::ToTokens::to_token_stream(&f.sig).to_string());
    // (the file's aliases of types, by which the signature can call one)
    f.renames.values().for_each(|of| named(of));
}

/// The names `pub use` items among `items` re-export (inline modules included).
fn reexported(items: &[syn::Item], out: &mut BTreeSet<String>) {
    fn tree(t: &syn::UseTree, out: &mut BTreeSet<String>) {
        match t {
            syn::UseTree::Path(p) => tree(&p.tree, out),
            syn::UseTree::Name(n) => {
                out.insert(n.ident.to_string());
            }
            syn::UseTree::Rename(r) => {
                out.insert(r.ident.to_string());
            }
            syn::UseTree::Group(g) => g.items.iter().for_each(|t| tree(t, out)),
            // A glob re-exports each name at its own visibility: a narrowed one is not re-exported
            // past the crate, which another crate's use of it (a word of its sources) prevents.
            syn::UseTree::Glob(_) => {}
        }
    }
    for item in items {
        match item {
            syn::Item::Use(u) if matches!(u.vis, syn::Visibility::Public(_)) => tree(&u.tree, out),
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    reexported(items, out);
                }
            }
            _ => {}
        }
    }
}

/// Each item among `items` that narrowing considers: functions (not `extern` ones), constants,
/// statics, structs, enums, unions, type aliases, traits and modules, free or in an inline module,
/// and inherent methods: `f(visibility, name, attributes)`. A module narrowed hides every item in
/// it from past the crate, so the lint sees them all, whatever their own visibility.
fn each_narrowable_kind<'a>(
    items: &'a [syn::Item],
    f: &mut impl FnMut(&'a syn::Visibility, &'a syn::Ident, &'a [syn::Attribute]),
) {
    for item in items {
        match item {
            syn::Item::Fn(x) if x.sig.abi.is_none() => f(&x.vis, &x.sig.ident, &x.attrs),
            syn::Item::Const(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Static(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Struct(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Enum(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Union(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Type(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Trait(x) => f(&x.vis, &x.ident, &x.attrs),
            syn::Item::Mod(m) => {
                f(&m.vis, &m.ident, &m.attrs);
                if let Some((_, items)) = &m.content {
                    each_narrowable_kind(items, f);
                }
            }
            syn::Item::Impl(i) if i.trait_.is_none() => {
                for ii in &i.items {
                    if let syn::ImplItem::Fn(x) = ii
                        && x.sig.abi.is_none()
                    {
                        f(&x.vis, &x.sig.ident, &x.attrs);
                    }
                }
            }
            _ => {}
        }
    }
}

/// The narrowable items among `items` ([`narrow_pub`]): where each one's `pub` starts, and its
/// name. A name the file also gives an item that is not plain `pub` is left alone, so that
/// [`widen_survivors`] knows by name alone which items it narrowed.
fn narrowable(items: &[syn::Item], outside: &BTreeSet<String>) -> Vec<(LineColumn, String)> {
    // An attribute macro may make the item an entry its generated code names by symbol
    // (`#[lean_obj::builtin_registrar]`'s module-initializer step): rustc does not see that use,
    // so only items whose attributes are inert, or `#[lean_export]` (whose generated wrapper calls
    // the item), narrow.
    let inert = |a: &syn::Attribute| {
        let segs: Vec<String> = a
            .path()
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect();
        matches!(
            segs.iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .as_slice(),
            ["doc" | "allow" | "expect" | "warn" | "deny" | "forbid" | "inline" | "cold"]
                | ["must_use" | "cfg" | "cfg_attr" | "track_caller" | "deprecated"]
                | ["derive" | "repr" | "non_exhaustive"]
                | ["rustfmt" | "clippy", _]
                | ["lean_obj", "lean_export"]
        )
    };
    let mut restricted: BTreeSet<String> = BTreeSet::new();
    each_narrowable_kind(items, &mut |vis, ident, _| {
        if !matches!(vis, syn::Visibility::Public(_)) {
            restricted.insert(ident.to_string());
        }
    });
    let mut at = Vec::new();
    each_narrowable_kind(items, &mut |vis, ident, attrs| {
        let name = ident.to_string();
        if let syn::Visibility::Public(p) = vis
            && !outside.contains(&name)
            && !restricted.contains(&name)
            && attrs.iter().all(inert)
        {
            at.push((p.span.start(), name));
        }
    });
    at
}

/// `--narrow-under`'s undo for what `--fix` kept: each item [`narrow_pub`] narrowed that is still
/// there is `pub` again, so that the deletions are all that changes. How many.
fn widen_survivors(narrowed: &BTreeMap<PathBuf, BTreeSet<String>>) -> Result<usize, String> {
    let mut widened = 0usize;
    for (path, names) in narrowed {
        let Ok(text) = std::fs::read_to_string(path) else {
            continue;
        };
        let file = syn::parse_file(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut spans: Vec<(LineColumn, LineColumn)> = Vec::new();
        each_narrowable_kind(&file.items, &mut |vis, ident, _| {
            if let syn::Visibility::Restricted(r) = vis
                && r.in_token.is_none()
                && r.path.is_ident("crate")
                && names.contains(&ident.to_string())
            {
                spans.push((r.pub_token.span.start(), r.paren_token.span.close().end()));
            }
        });
        if spans.is_empty() {
            continue;
        }
        let starts = line_starts(&text);
        let mut ranges: Vec<(usize, usize)> = spans
            .iter()
            .map(|&(a, b)| (offset(&text, &starts, a), offset(&text, &starts, b)))
            .collect();
        ranges.sort_unstable();
        let mut out = String::with_capacity(text.len());
        let mut last = 0;
        for (a, b) in ranges {
            out.push_str(&text[last..a]);
            out.push_str("pub");
            last = b;
            widened += 1;
        }
        out.push_str(&text[last..]);
        std::fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(widened)
}

/// The dead items every compilation of their file reports: file → (line, column) of each item's
/// name, as rustc places the `dead_code` warning (1-based line, 1-based column in characters).
fn dead_items(
    root: &Path,
    krate: &str,
    src: &Path,
    features: &[Option<String>],
) -> Result<BTreeMap<PathBuf, BTreeSet<(usize, usize)>>, String> {
    // (file, line, column) → in how many of the compilations that compiled the file it was dead.
    let mut dead: BTreeMap<(PathBuf, usize, usize), usize> = BTreeMap::new();
    // file → how many compilations compiled it (gave it any diagnostic or none: counted by unit).
    let mut units_per_file: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    for f in features {
        let mut cmd = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
        cmd.args([
            "check",
            "-p",
            krate,
            "--all-targets",
            "--message-format=json",
        ])
        .current_dir(root);
        if let Some(f) = f {
            cmd.args(["--features", f]);
        }
        let out = cmd.output().map_err(|e| format!("cargo check: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "dead-code: cargo check -p {krate} ({}) failed:\n{}",
                f.as_deref().unwrap_or("default features"),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
                continue;
            };
            if v["reason"] != "compiler-message" || v["package_id"].as_str().is_none() {
                continue;
            }
            let Some(name) = v["target"]["name"].as_str() else {
                continue;
            };
            let test = v["profile"]["test"].as_bool().unwrap_or(false);
            if test {
                // Liveness is the library's: what only tests use is dead (its tests go with it).
                continue;
            }
            let unit = format!("{}|{name}|{test}", f.as_deref().unwrap_or("default"));
            let msg = &v["message"];
            let Some(spans) = msg["spans"].as_array() else {
                continue;
            };
            for s in spans {
                let Some(file) = s["file_name"].as_str() else {
                    continue;
                };
                let path = root.join(file);
                if !path.starts_with(src) || path.starts_with(src.join("gen")) {
                    continue;
                }
                units_per_file
                    .entry(path.clone())
                    .or_default()
                    .insert(unit.clone());
                let code = msg["code"]["code"].as_str().unwrap_or("");
                if !matches!(code, "dead_code" | "unused_macros") || s["is_primary"] != true {
                    continue;
                }
                let (Some(l), Some(c)) = (s["line_start"].as_u64(), s["column_start"].as_u64())
                else {
                    continue;
                };
                *dead.entry((path, l as usize, c as usize)).or_default() += 1;
            }
        }
    }
    // A file with warnings in some units only: dead where every unit that warned about the file
    // reported the item (units that compiled the file without any diagnostic cannot be told apart
    // from units that did not compile it, so the count is against the warning units).
    let mut out: BTreeMap<PathBuf, BTreeSet<(usize, usize)>> = BTreeMap::new();
    for ((file, l, c), n) in dead {
        let units = units_per_file.get(&file).map_or(0, BTreeSet::len);
        if n >= units {
            out.entry(file).or_default().insert((l, c));
        }
    }
    Ok(out)
}

/// The names `import!`/`global!` invocations declare (`fn NAME(…)`, `static NAME: …`) that occur
/// nowhere else in the crate's sources, generated ones included: file → (line, column) of each.
fn unused_macro_imports(src: &Path) -> Result<BTreeMap<PathBuf, BTreeSet<(usize, usize)>>, String> {
    fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                rs_files(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    rs_files(src, &mut files);
    let mut words: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut texts = Vec::new();
    for f in &files {
        let t = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        for w in t.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
            if !w.is_empty() {
                *words.entry(w.to_string()).or_default() += 1;
            }
        }
        texts.push((f.clone(), t));
    }
    let mut out: BTreeMap<PathBuf, BTreeSet<(usize, usize)>> = BTreeMap::new();
    for (f, t) in texts {
        if f.starts_with(src.join("gen")) {
            continue;
        }
        let Ok(parsed) = syn::parse_file(&t) else {
            continue;
        };
        fn walk(
            items: &[syn::Item],
            f: &Path,
            words: &std::collections::HashMap<String, usize>,
            out: &mut BTreeMap<PathBuf, BTreeSet<(usize, usize)>>,
        ) {
            use proc_macro2::TokenTree;
            for item in items {
                match item {
                    syn::Item::Mod(m) => {
                        if let Some((_, inner)) = &m.content {
                            walk(inner, f, words, out);
                        }
                    }
                    syn::Item::Macro(m) => {
                        let last = m.mac.path.segments.last().map(|s| s.ident.to_string());
                        if !matches!(last.as_deref(), Some("import" | "global")) {
                            continue;
                        }
                        let toks: Vec<TokenTree> = m.mac.tokens.clone().into_iter().collect();
                        for w in toks.windows(2) {
                            if let (TokenTree::Ident(k), TokenTree::Ident(n)) = (&w[0], &w[1])
                                && matches!(k.to_string().as_str(), "fn" | "static")
                                && words.get(&n.to_string()).copied().unwrap_or(0) <= 1
                            {
                                let s = n.span().start();
                                out.entry(f.to_path_buf())
                                    .or_default()
                                    .insert((s.line, s.column + 1));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        walk(&parsed.items, &f, &words, &mut out);
    }
    Ok(out)
}

/// Deletes the modules left without an item (comments and inner attributes only), with their
/// `mod` declarations (a line `[pub[(crate)]] mod NAME;` and the doc comments above it, in
/// `lib.rs`, `mod.rs` or `<dir>.rs`, macro-wrapped declarations included), until none is left:
/// the number deleted.
fn prune_empty_modules(src: &Path) -> Result<usize, String> {
    let mut deleted = 0;
    loop {
        let mut files = Vec::new();
        fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
            for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() {
                    rs_files(&p, out);
                } else if p.extension().is_some_and(|x| x == "rs") {
                    out.push(p);
                }
            }
        }
        rs_files(src, &mut files);
        let mut changed = false;
        for f in files {
            if f.starts_with(src.join("gen")) || f == src.join("lib.rs") {
                continue;
            }
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            let Ok(parsed) = syn::parse_file(&text) else {
                continue;
            };
            if !parsed.items.is_empty() {
                continue;
            }
            let name = module_of(&f);
            let dir = if f.file_name().is_some_and(|n| n == "mod.rs") {
                f.parent().and_then(Path::parent)
            } else {
                f.parent()
            };
            let Some(dir) = dir else { continue };
            let parents = [
                dir.join("mod.rs"),
                dir.join("lib.rs"),
                dir.with_extension("rs"),
            ];
            let mut declared = false;
            for p in parents.iter().filter(|p| p.is_file() && **p != f) {
                let t = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
                let lines: Vec<&str> = t.lines().collect();
                let decl = |l: &str| {
                    let l = l.trim();
                    let l = l
                        .strip_prefix("pub(crate) ")
                        .or_else(|| l.strip_prefix("pub "))
                        .unwrap_or(l);
                    l == format!("mod {name};")
                };
                let Some(i) = lines.iter().position(|l| decl(l)) else {
                    continue;
                };
                // The declaration's doc comments and attributes go with it.
                let mut start = i;
                while start > 0 {
                    let prev = lines[start - 1].trim();
                    if prev.starts_with("///") || prev.starts_with("#[") {
                        start -= 1;
                    } else {
                        break;
                    }
                }
                let mut out: Vec<&str> = lines[..start].to_vec();
                out.extend_from_slice(&lines[i + 1..]);
                let mut s = out.join("\n");
                if t.ends_with('\n') {
                    s.push('\n');
                }
                std::fs::write(p, s).map_err(|e| format!("{}: {e}", p.display()))?;
                declared = true;
                break;
            }
            if declared {
                std::fs::remove_file(&f).map_err(|e| format!("{}: {e}", f.display()))?;
                if f.file_name().is_some_and(|n| n == "mod.rs")
                    && let Some(d) = f.parent()
                {
                    let _ = std::fs::remove_dir(d);
                }
                deleted += 1;
                changed = true;
            }
        }
        if !changed {
            return Ok(deleted);
        }
    }
}

/// Removes the imports rustc reports unused in every compilation of the crate's hand-written
/// sources (library and tests, each feature set): each unused name leaves its `use` tree, and a
/// `use` left empty goes. (rustc offers no suggestion here: the crate declares its modules inside
/// a macro call, and every span of a macro expansion goes without one.) The number of names
/// removed.
fn remove_unused_imports(
    root: &Path,
    krate: &str,
    src: &Path,
    features: &[Option<String>],
) -> Result<usize, String> {
    // (file, line, column) → in how many compilations the name was reported unused.
    let mut unused: BTreeMap<(PathBuf, usize, usize), usize> = BTreeMap::new();
    let mut units: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    for f in features {
        let mut cmd = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
        cmd.args([
            "check",
            "-p",
            krate,
            "--all-targets",
            "--message-format=json",
        ])
        .current_dir(root);
        if let Some(f) = f {
            cmd.args(["--features", f]);
        }
        let out = cmd.output().map_err(|e| format!("cargo check: {e}"))?;
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
                continue;
            };
            if v["reason"] != "compiler-message" {
                continue;
            }
            let unit = format!(
                "{}|{}|{}",
                f.as_deref().unwrap_or("default"),
                v["target"]["name"].as_str().unwrap_or(""),
                v["profile"]["test"].as_bool().unwrap_or(false)
            );
            let msg = &v["message"];
            for s in msg["spans"].as_array().into_iter().flatten() {
                let Some(file) = s["file_name"].as_str() else {
                    continue;
                };
                let path = root.join(file);
                if !path.starts_with(src) || path.starts_with(src.join("gen")) {
                    continue;
                }
                units.entry(path.clone()).or_default().insert(unit.clone());
                if msg["code"]["code"] != "unused_imports" || s["is_primary"] != true {
                    continue;
                }
                let (Some(l), Some(c)) = (s["line_start"].as_u64(), s["column_start"].as_u64())
                else {
                    continue;
                };
                *unused.entry((path, l as usize, c as usize)).or_default() += 1;
            }
        }
    }
    let mut by_file: BTreeMap<PathBuf, BTreeSet<(usize, usize)>> = BTreeMap::new();
    for ((file, l, c), n) in unused {
        if n >= units.get(&file).map_or(0, BTreeSet::len) {
            by_file.entry(file).or_default().insert((l, c));
        }
    }
    let mut count = 0;
    for (file, at) in by_file {
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        let starts = line_starts(&text);
        // (byte range, replacement): a whole `use` (empty replacement) or its tree.
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        let mut uses: Vec<&syn::ItemUse> = Vec::new();
        fn gather<'a>(items: &'a [syn::Item], out: &mut Vec<&'a syn::ItemUse>) {
            for item in items {
                match item {
                    syn::Item::Use(u) => out.push(u),
                    syn::Item::Mod(m) => {
                        if let Some((_, inner)) = &m.content {
                            gather(inner, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        gather(&parsed.items, &mut uses);
        for u in uses {
            let mut removed = 0;
            let kept = prune_use_tree(&u.tree, &at, &mut removed);
            if removed == 0 {
                continue;
            }
            count += removed;
            match kept {
                None => {
                    let (a, b) = span_of(u.span(), &u.attrs);
                    let (mut s, mut e) = (offset(&text, &starts, a), offset(&text, &starts, b));
                    let line_start = text[..s].rfind('\n').map_or(0, |i| i + 1);
                    if text[line_start..s].trim().is_empty() {
                        s = line_start;
                    }
                    let rest = &text[e..];
                    let nl = rest.find('\n').map_or(rest.len(), |i| i + 1);
                    if rest[..nl].trim().is_empty() {
                        e += nl;
                    }
                    edits.push((s, e, String::new()));
                }
                Some(tree) => {
                    let s = offset(&text, &starts, u.tree.span().start());
                    let e = offset(&text, &starts, u.tree.span().end());
                    edits.push((s, e, tree));
                }
            }
        }
        edits.sort();
        let mut out = text.clone();
        let mut last = usize::MAX;
        for (s, e, r) in edits.into_iter().rev() {
            if e > last {
                continue;
            }
            out.replace_range(s..e, &r);
            last = s;
        }
        std::fs::write(&file, out).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(count)
}

/// `tree` without the names at `at` (rustc's unused-import positions), written out (`a::{b, c}`),
/// or `None` when nothing is left; `removed` counts the names taken out.
fn prune_use_tree(
    tree: &syn::UseTree,
    at: &BTreeSet<(usize, usize)>,
    removed: &mut usize,
) -> Option<String> {
    let pos = |i: &syn::Ident| (i.span().start().line, i.span().start().column + 1);
    let hit = |i: &syn::Ident, removed: &mut usize| {
        let h = at.contains(&pos(i));
        if h {
            *removed += 1;
        }
        h
    };
    match tree {
        syn::UseTree::Path(p) => {
            // A whole path reported (`unused import: a::b::C`) is reported at its first segment.
            if hit(&p.ident, removed) {
                return None;
            }
            prune_use_tree(&p.tree, at, removed).map(|t| format!("{}::{t}", p.ident))
        }
        syn::UseTree::Name(n) => (!hit(&n.ident, removed)).then(|| n.ident.to_string()),
        syn::UseTree::Rename(r) => (!hit(&r.ident, removed) && !hit(&r.rename, removed))
            .then(|| format!("{} as {}", r.ident, r.rename)),
        syn::UseTree::Glob(_) => Some("*".to_string()),
        syn::UseTree::Group(g) => {
            let kept: Vec<String> = g
                .items
                .iter()
                .filter_map(|t| prune_use_tree(t, at, removed))
                .collect();
            match kept.len() {
                0 => None,
                1 if !kept[0].contains("::") && !matches!(kept[0].as_str(), "self" | "*") => {
                    Some(kept[0].clone())
                }
                _ => Some(format!("{{{}}}", kept.join(", "))),
            }
        }
    }
}

/// The names the crate's check cannot resolve (`cannot find`, `unresolved import`, `no function
/// or associated item named`): every backticked name in those errors, a path's last segment; the
/// errors inside test code instead give their lines (file → lines), whose test items go; and every
/// error, rendered.
#[allow(clippy::type_complexity)]
fn missing_names(
    root: &Path,
    krate: &str,
    features: &[Option<String>],
) -> Result<
    (
        BTreeSet<String>,
        BTreeMap<PathBuf, BTreeSet<String>>,
        Vec<String>,
    ),
    String,
> {
    const CODES: [&str; 10] = [
        "E0405", "E0412", "E0422", "E0423", "E0425", "E0432", "E0433", "E0531", "E0574", "E0599",
    ];
    let mut names = BTreeSet::new();
    let mut test_locs: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    let mut errors = Vec::new();
    let crate_dir = crate::util::crate_dir(root, krate);
    let cited = spec_cited_names(root);
    // The crate under each feature set, then, once those check, the whole workspace: an item the
    // crate's own compilations never use may be another crate's (lean-types' extern wrappers,
    // slean-init's), which rustc's lint for this crate cannot see.
    let mut checks: Vec<Vec<String>> = features
        .iter()
        .map(|f| {
            let mut a: Vec<String> = ["check", "-p", krate, "--all-targets"]
                .iter()
                .map(|s| s.to_string())
                .collect();
            if let Some(f) = f {
                a.extend(["--features".to_string(), f.clone()]);
            }
            a
        })
        .collect();
    checks.push(
        ["check", "--workspace", "--all-targets"]
            .iter()
            .map(|s| s.to_string())
            .collect(),
    );
    for (i, check) in checks.iter().enumerate() {
        if i + 1 == checks.len() && !errors.is_empty() {
            break;
        }
        let mut cmd = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
        cmd.args(check)
            .arg("--message-format=json")
            .current_dir(root);
        let out = cmd.output().map_err(|e| format!("cargo check: {e}"))?;
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
                continue;
            };
            let msg = &v["message"];
            if v["reason"] != "compiler-message" || msg["level"] != "error" {
                continue;
            }
            errors.push(msg["rendered"].as_str().unwrap_or("").to_string());
            // An error inside test code: that test item goes (whatever the error).
            let primary = msg["spans"]
                .as_array()
                .into_iter()
                .flatten()
                .find(|s| s["is_primary"] == true);
            if let Some(s) = primary
                && let (Some(file), Some(line)) =
                    (s["file_name"].as_str(), s["line_start"].as_u64())
            {
                let path = root.join(file);
                if is_test_code(&path, line as usize)
                    && let Some(head) = item_head_at(&path, line as usize)
                    && test_item_goes(&head, path.starts_with(&crate_dir), &cited)
                {
                    test_locs.entry(path).or_default().insert(head);
                    continue;
                }
            }
            let code = msg["code"]["code"].as_str().unwrap_or("");
            // Any other error (a macro call left with entries its rules do not take, …): the
            // deletions in the item around its line are undone (`#head@file`, the item's head
            // line, which the next try finds in the original source).
            let keep_line = primary.and_then(|s| {
                let path = root.join(s["file_name"].as_str()?);
                let head = item_head_at(&path, s["line_start"].as_u64()? as usize)?;
                Some(format!("#{head}@{}", path.display()))
            });
            // (Harmless for a live item, which nothing deletes: only a macro call loses entries.)
            names.extend(keep_line);
            if !CODES.contains(&code) {
                continue;
            }
            // Where the missing name was defined, when the error says: "… in module `m`", "… in
            // this scope" (the error's own file), or an import's path (`crate::a::m::X`). Such a
            // name is protected in that module only (`X@m`); a scoped protection that did not
            // help comes back here and is widened to every module by the caller.
            let text = msg["message"].as_str().unwrap_or("");
            let ticked: Vec<&str> = text.split('`').skip(1).step_by(2).collect();
            let err_file = primary
                .and_then(|s| s["file_name"].as_str())
                .map(|f| module_of(&root.join(f)));
            let scoped = if let Some(i) = text.find(" in module `") {
                let m = text[i + 12..].split('`').next().unwrap_or("");
                ticked
                    .first()
                    .map(|n| vec![format!("{n}@{}", m.rsplit("::").next().unwrap_or(m))])
            } else if text.contains(" in this scope") {
                match (ticked.first(), &err_file) {
                    (Some(n), Some(m)) => Some(vec![format!("{n}@{m}")]),
                    _ => None,
                }
            } else if code == "E0432" {
                let paths: Vec<String> = ticked
                    .iter()
                    .filter_map(|p| {
                        let segs: Vec<&str> = p.split("::").collect();
                        match segs.as_slice() {
                            [.., m, n] if !matches!(*m, "crate" | "super" | "self") => {
                                Some(format!("{n}@{m}"))
                            }
                            _ => None,
                        }
                    })
                    .collect();
                (!paths.is_empty() && paths.len() == ticked.len()).then_some(paths)
            } else {
                None
            };
            if let Some(s) = scoped {
                names.extend(s);
                continue;
            }
            let mut texts = vec![msg["message"].as_str().unwrap_or("").to_string()];
            for s in msg["spans"].as_array().into_iter().flatten() {
                if let Some(l) = s["label"].as_str() {
                    texts.push(l.to_string());
                }
                // The highlighted source itself (a method call's name: "`&T` is not an iterator").
                if s["is_primary"] == true
                    && let Some(t) = s["text"].as_array().and_then(|t| t.first())
                    && let (Some(line), Some(a), Some(b)) = (
                        t["text"].as_str(),
                        t["highlight_start"].as_u64(),
                        t["highlight_end"].as_u64(),
                    )
                {
                    let chars: Vec<char> = line.chars().collect();
                    let (a, b) = (a as usize - 1, (b as usize - 1).min(chars.len()));
                    if a < b {
                        texts.push(format!("`{}`", chars[a..b].iter().collect::<String>()));
                    }
                }
            }
            for t in texts {
                for (i, part) in t.split('`').enumerate() {
                    if i % 2 == 1 {
                        let last = part.rsplit("::").next().unwrap_or(part);
                        let last = last.split('<').next().unwrap_or(last).trim();
                        if !last.is_empty() {
                            names.insert(last.to_string());
                        }
                    }
                }
            }
        }
    }
    Ok((names, test_locs, errors))
}

/// The names the specs cite in backticks (their tests, spec 006 FR4): a test one cites protects
/// what it tests, and stays.
fn spec_cited_names(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("specs")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("spec.md")) else {
            continue;
        };
        for (i, part) in text.split('`').enumerate() {
            if i % 2 == 1 {
                out.insert(part.rsplit("::").next().unwrap_or(part).to_string());
            }
        }
    }
    out
}

/// Whether a test item that names a deleted item goes with it: only a test of the crate being
/// cleaned (another crate's tests are that crate's), and none a spec cites (`head` is the item's
/// head line, `fn name(…`).
fn test_item_goes(head: &str, in_crate: bool, cited: &BTreeSet<String>) -> bool {
    let name = head
        .split("fn ")
        .nth(1)
        .and_then(|r| r.split(['(', '<', ' ']).next())
        .unwrap_or("");
    in_crate && !cited.contains(name)
}

/// The module a source file is: its stem, or its directory's name for a `mod.rs`.
fn module_of(file: &Path) -> String {
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if stem == "mod" || stem == "lib" {
        file.parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string()
    } else {
        stem.to_string()
    }
}

/// The names protected in `file`: every unscoped name, and those scoped to its module.
fn protected_in(file: &Path, protected: &BTreeSet<String>) -> BTreeSet<String> {
    let m = module_of(file);
    protected
        .iter()
        .filter_map(|p| match p.split_once('@') {
            None => Some(p.clone()),
            Some((n, pm)) if pm == m => Some(n.to_string()),
            Some(_) => None,
        })
        .collect()
}

/// Whether `line` of `file` is test code: an integration test (a `tests/` file), or inside a
/// `#[cfg(test)]` module.
fn is_test_code(file: &Path, line: usize) -> bool {
    if file.components().any(|c| c.as_os_str() == "tests") {
        return true;
    }
    let Ok(text) = std::fs::read_to_string(file) else {
        return false;
    };
    let Ok(parsed) = syn::parse_file(&text) else {
        return false;
    };
    fn walk(items: &[syn::Item], line: usize) -> bool {
        items.iter().any(|item| match item {
            syn::Item::Mod(m) => {
                let (s, e) = (m.span().start().line, m.span().end().line);
                if line < s || line > e {
                    return false;
                }
                if is_cfg_test(&m.attrs) {
                    return true;
                }
                m.content
                    .as_ref()
                    .is_some_and(|(_, inner)| walk(inner, line))
            }
            _ => false,
        })
    }
    walk(&parsed.items, line)
}

fn is_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg") && {
            let t = a.meta.to_token_stream().to_string();
            t.contains("test")
        }
    })
}

/// Deletes from `file` the test items holding one of `lines`: in a `#[cfg(test)]` module (or
/// anywhere in a `tests/` file), the innermost item around each line. The number deleted.
fn delete_test_items(file: &Path, heads: &BTreeSet<String>) -> Result<usize, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut ranges: Vec<(LineColumn, LineColumn)> = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    fn walk(
        items: &[syn::Item],
        heads: &BTreeSet<String>,
        lines: &[&str],
        in_test: bool,
        ranges: &mut Vec<(LineColumn, LineColumn)>,
    ) {
        for item in items {
            if let syn::Item::Mod(m) = item
                && let Some((_, inner)) = &m.content
            {
                walk(
                    inner,
                    heads,
                    lines,
                    in_test || is_cfg_test(&m.attrs),
                    ranges,
                );
                continue;
            }
            let head = lines.get(head_line(item) - 1).map(|l| l.trim());
            if in_test && head.is_some_and(|h| heads.contains(h)) {
                ranges.push(span_of(item.span(), item_attrs(item)));
            }
        }
    }
    let in_test = file.components().any(|c| c.as_os_str() == "tests");
    walk(&parsed.items, heads, &lines, in_test, &mut ranges);
    let n = ranges.len();
    if n > 0 {
        let out = delete_ranges(&text, &ranges);
        std::fs::write(file, out).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    Ok(n)
}

/// The head of the innermost item of `file` around `line`: the trimmed text of the line where
/// its name (or a macro call's path) is.
fn item_head_at(file: &Path, line: usize) -> Option<String> {
    let text = std::fs::read_to_string(file).ok()?;
    let parsed = syn::parse_file(&text).ok()?;
    fn walk(items: &[syn::Item], line: usize) -> Option<usize> {
        for item in items {
            let (s, e) = (item.span().start().line, item.span().end().line);
            if line < s || line > e {
                continue;
            }
            if let syn::Item::Mod(m) = item
                && let Some((_, inner)) = &m.content
                && let Some(h) = walk(inner, line)
            {
                return Some(h);
            }
            return Some(head_line(item));
        }
        None
    }
    let h = walk(&parsed.items, line)?;
    text.lines().nth(h - 1).map(|l| l.trim().to_string())
}

/// The line of an item's name, or of a macro call's path (past its doc comments and attributes).
fn head_line(item: &syn::Item) -> usize {
    match item {
        syn::Item::Macro(m) => m.mac.path.span().start().line,
        syn::Item::Fn(f) => f.sig.ident.span().start().line,
        syn::Item::Struct(s) => s.ident.span().start().line,
        syn::Item::Enum(e) => e.ident.span().start().line,
        syn::Item::Const(c) => c.ident.span().start().line,
        syn::Item::Static(s) => s.ident.span().start().line,
        syn::Item::Impl(i) => i.impl_token.span.start().line,
        other => other.span().start().line,
    }
}

/// Deletes from `file` the items whose name sits at one of `at` (rustc's dead_code positions),
/// except those named in `protected`: (deleted, left).
fn delete_items(
    file: &Path,
    at: &BTreeSet<(usize, usize)>,
    protected: &BTreeSet<String>,
) -> Result<(usize, usize), String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut ranges: Vec<(LineColumn, LineColumn)> = Vec::new();
    let mut found = BTreeSet::new();
    // The items whose deletions broke the check in a way no name explains: left whole.
    let suffix = format!("@{}", file.display());
    let keep: BTreeSet<String> = protected
        .iter()
        .filter_map(|p| p.strip_prefix('#')?.strip_suffix(suffix.as_str()))
        .map(str::to_string)
        .collect();
    let lines: Vec<&str> = text.lines().collect();
    let items: Vec<syn::Item> = parsed
        .items
        .into_iter()
        .filter(|item| {
            let h = head_line(item);
            !lines.get(h - 1).is_some_and(|l| keep.contains(l.trim()))
        })
        .collect();
    let protected = &protected_in(file, protected);
    collect(&items, at, protected, &mut ranges, &mut found);
    if ranges.is_empty() {
        return Ok((0, at.len()));
    }
    let out = delete_ranges(&text, &ranges);
    std::fs::write(file, out).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok((found.len(), at.len() - found.len()))
}

/// `text` without `ranges` (items' spans), each with the whitespace around it on its lines.
fn delete_ranges(text: &str, ranges: &[(LineColumn, LineColumn)]) -> String {
    let starts = line_starts(text);
    let mut byte_ranges: Vec<(usize, usize)> = ranges
        .iter()
        .map(|(a, b)| {
            let s = offset(text, &starts, *a);
            let mut e = offset(text, &starts, *b);
            // The rest of the item's last line, when only whitespace.
            let rest = &text[e..];
            let nl = rest.find('\n').map_or(rest.len(), |i| i + 1);
            if rest[..nl].trim().is_empty() {
                e += nl;
            }
            // From the start of the item's first line, when only whitespace precedes it.
            let line_start = text[..s].rfind('\n').map_or(0, |i| i + 1);
            let s = if text[line_start..s].trim().is_empty() {
                line_start
            } else {
                s
            };
            (s, e)
        })
        .collect();
    byte_ranges.sort();
    let mut out = String::with_capacity(text.len());
    let mut pos = 0usize;
    // Where a deletion leaves two blank lines meeting, one goes (rustfmt's one blank line between
    // items; the crate's macro-declared modules are out of `cargo fmt`'s reach).
    let push = |out: &mut String, mut chunk: &str, after_cut: bool| {
        if after_cut {
            while out.ends_with("\n\n") && chunk.starts_with('\n') {
                chunk = &chunk[1..];
            }
            while (out.is_empty() || out.ends_with("{\n")) && chunk.starts_with('\n') {
                chunk = &chunk[1..];
            }
            // The block's last item went: no blank line before its closing brace.
            if chunk.trim_start_matches(' ').starts_with('}') {
                while out.ends_with("\n\n") {
                    out.pop();
                }
            }
        }
        out.push_str(chunk);
    };
    let mut cut = false;
    for (s, e) in byte_ranges {
        if s < pos {
            // Nested in a range already deleted.
            pos = pos.max(e);
            continue;
        }
        push(&mut out, &text[pos..s], cut);
        pos = e;
        cut = true;
    }
    push(&mut out, &text[pos..], cut);
    out
}

/// The items (with their attributes) whose name is at one of `at`, in `items` and the modules
/// and `impl` blocks inside them.
fn collect(
    items: &[syn::Item],
    at: &BTreeSet<(usize, usize)>,
    protected: &BTreeSet<String>,
    ranges: &mut Vec<(LineColumn, LineColumn)>,
    found: &mut BTreeSet<(usize, usize)>,
) {
    let pos = |i: &syn::Ident| {
        let s = i.span().start();
        (s.line, s.column + 1)
    };
    // The types (and traits) deleted here take their `impl` blocks with them.
    let dead_types: BTreeSet<String> = items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Struct(s) => Some(&s.ident),
            syn::Item::Enum(e) => Some(&e.ident),
            syn::Item::Type(t) => Some(&t.ident),
            syn::Item::Union(u) => Some(&u.ident),
            syn::Item::Trait(t) => Some(&t.ident),
            _ => None,
        })
        .filter(|id| !protected.contains(&id.to_string()) && at.contains(&pos(id)))
        .map(|id| id.to_string())
        .collect();
    let last_segment = |ty: &syn::Type| match ty {
        syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    };
    for item in items {
        if let syn::Item::Impl(imp) = item {
            let self_dead = last_segment(&imp.self_ty).is_some_and(|n| dead_types.contains(&n));
            let trait_dead = imp.trait_.as_ref().is_some_and(|(p, _)| {
                p.segments
                    .last()
                    .is_some_and(|s| dead_types.contains(&s.ident.to_string()))
            });
            if self_dead || trait_dead {
                ranges.push(span_of(item.span(), &imp.attrs));
                continue;
            }
        }
        let ident = match item {
            syn::Item::Fn(f) => Some(&f.sig.ident),
            syn::Item::Struct(s) => Some(&s.ident),
            syn::Item::Enum(e) => Some(&e.ident),
            syn::Item::Const(c) => Some(&c.ident),
            syn::Item::Static(s) => Some(&s.ident),
            syn::Item::Type(t) => Some(&t.ident),
            syn::Item::Union(u) => Some(&u.ident),
            syn::Item::Trait(t) => Some(&t.ident),
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    collect(inner, at, protected, ranges, found);
                }
                None
            }
            syn::Item::Impl(imp) => {
                for ii in &imp.items {
                    let id = match ii {
                        syn::ImplItem::Fn(f) => Some(&f.sig.ident),
                        syn::ImplItem::Const(c) => Some(&c.ident),
                        syn::ImplItem::Type(t) => Some(&t.ident),
                        _ => None,
                    };
                    if let Some(id) = id
                        && !protected.contains(&id.to_string())
                        && at.contains(&pos(id))
                    {
                        found.insert(pos(id));
                        ranges.push(span_of(ii.span(), ii_attrs(ii)));
                    }
                }
                None
            }
            syn::Item::Macro(m) => {
                // A `macro_rules!` definition nothing calls any more.
                if let Some(id) = &m.ident
                    && !protected.contains(&id.to_string())
                    && at.contains(&pos(id))
                {
                    found.insert(pos(id));
                    ranges.push(span_of(item.span(), &m.attrs));
                } else {
                    macro_entries(m, at, protected, ranges, found);
                }
                None
            }
            _ => None,
        };
        if let Some(id) = ident
            && !protected.contains(&id.to_string())
            && at.contains(&pos(id))
        {
            found.insert(pos(id));
            ranges.push(span_of(item.span(), item_attrs(item)));
        }
    }
}

/// An item-level macro invocation (`import! { … }`, `facets! { … }`, a local `macro_rules!`'s
/// call) whose body is a list of `;`-separated entries, each defining what its names name: the
/// entries holding a dead position go (all of them: the whole invocation), unless one of their
/// names is protected.
fn macro_entries(
    m: &syn::ItemMacro,
    at: &BTreeSet<(usize, usize)>,
    protected: &BTreeSet<String>,
    ranges: &mut Vec<(LineColumn, LineColumn)>,
    found: &mut BTreeSet<(usize, usize)>,
) {
    use proc_macro2::TokenTree;
    // The entries: top-level token runs ended by `;` (the last one may have none).
    let mut entries: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for t in m.mac.tokens.clone() {
        let end = matches!(&t, TokenTree::Punct(p) if p.as_char() == ';');
        entries.last_mut().expect("an entry").push(t);
        if end {
            entries.push(Vec::new());
        }
    }
    entries.retain(|e| !e.is_empty());
    if entries.is_empty() {
        return;
    }
    // An entry listing `name => VALUE` pairs and nothing else (`facet_infos!(…; a => A, b => B)`)
    // is one entry per pair, each with the comma after it (the last pair takes the comma before
    // it instead).
    let pair = |c: &[TokenTree]| {
        let c = match c.last() {
            Some(TokenTree::Punct(p)) if p.as_char() == ',' => &c[..c.len() - 1],
            _ => c,
        };
        matches!(c, [TokenTree::Ident(_), TokenTree::Punct(a), TokenTree::Punct(b), TokenTree::Ident(_)]
            if a.as_char() == '=' && b.as_char() == '>')
    };
    let arrow = |e: &[TokenTree]| {
        let body = match e.last() {
            Some(TokenTree::Punct(p)) if p.as_char() == ';' => &e[..e.len() - 1],
            _ => e,
        };
        !body.is_empty()
            && body
                .split_inclusive(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ','))
                .all(pair)
    };
    let mut split: Vec<Vec<TokenTree>> = Vec::new();
    for e in entries {
        if !arrow(&e) {
            split.push(e);
            continue;
        }
        let mut chunks: Vec<Vec<TokenTree>> = vec![Vec::new()];
        for t in e {
            let comma = matches!(&t, TokenTree::Punct(p) if p.as_char() == ',');
            chunks.last_mut().expect("a chunk").push(t);
            if comma {
                chunks.push(Vec::new());
            }
        }
        chunks.retain(|c| !c.is_empty());
        // A `;` ending the last pair stays with the invocation, not the pair.
        if let Some(last) = chunks.last_mut()
            && matches!(last.last(), Some(TokenTree::Punct(p)) if p.as_char() == ';')
        {
            last.pop();
        }
        split.extend(chunks);
    }
    let entries = split;
    fn idents(ts: &[TokenTree], out: &mut Vec<proc_macro2::Ident>) {
        for t in ts {
            match t {
                TokenTree::Ident(i) => out.push(i.clone()),
                TokenTree::Group(g) => idents(&g.stream().into_iter().collect::<Vec<_>>(), out),
                _ => {}
            }
        }
    }
    let mut dead_entries = Vec::new();
    let mut matched = Vec::new();
    for (ix, e) in entries.iter().enumerate() {
        let mut ids = Vec::new();
        idents(e, &mut ids);
        let hits: Vec<&proc_macro2::Ident> = ids
            .iter()
            .filter(|i| at.contains(&(i.span().start().line, i.span().start().column + 1)))
            .collect();
        // Which of its names the entry defines is for its macro to say, and it can define several (`kinds!`): one that's protected keeps it.
        if hits.is_empty() || ids.iter().any(|n| protected.contains(&n.to_string())) {
            continue;
        }
        dead_entries.push(ix);
        matched.extend(
            hits.iter()
                .map(|i| (i.span().start().line, i.span().start().column + 1)),
        );
    }
    if dead_entries.is_empty() {
        return;
    }
    found.extend(matched);
    if dead_entries.len() == entries.len() {
        ranges.push(span_of(m.span(), &m.attrs));
        return;
    }
    for &ix in &dead_entries {
        let e = &entries[ix];
        let comma =
            |c: &[TokenTree]| matches!(c.last(), Some(TokenTree::Punct(p)) if p.as_char() == ',');
        let mut start = e.first().expect("an entry").span().start();
        let end = e.last().expect("an entry").span().end();
        // A last pair (no comma after it) takes the comma of the nearest pair before it that stays.
        if !comma(e)
            && let Some(prev) = (0..ix).rev().find(|j| !dead_entries.contains(j))
            && comma(&entries[prev])
            && let Some(c) = entries[prev].last()
        {
            start = c.span().start();
        }
        ranges.push((start, end));
    }
}

fn item_attrs(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Fn(f) => &f.attrs,
        syn::Item::Struct(s) => &s.attrs,
        syn::Item::Enum(e) => &e.attrs,
        syn::Item::Const(c) => &c.attrs,
        syn::Item::Static(s) => &s.attrs,
        syn::Item::Type(t) => &t.attrs,
        syn::Item::Union(u) => &u.attrs,
        syn::Item::Trait(t) => &t.attrs,
        _ => &[],
    }
}

fn ii_attrs(ii: &syn::ImplItem) -> &[syn::Attribute] {
    match ii {
        syn::ImplItem::Fn(f) => &f.attrs,
        syn::ImplItem::Const(c) => &c.attrs,
        syn::ImplItem::Type(t) => &t.attrs,
        _ => &[],
    }
}

/// An item's whole range: from its first attribute (doc comments are attributes) to its end.
fn span_of(item: proc_macro2::Span, attrs: &[syn::Attribute]) -> (LineColumn, LineColumn) {
    let start = attrs
        .iter()
        .map(|a| a.span().start())
        .chain(std::iter::once(item.start()))
        .min_by_key(|lc| (lc.line, lc.column))
        .expect("an item's own start");
    (start, item.end())
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

/// The byte offset of `lc` (1-based line, 0-based column in characters).
fn offset(text: &str, starts: &[usize], lc: LineColumn) -> usize {
    let line = starts.get(lc.line - 1).copied().unwrap_or(text.len());
    let rest = &text[line..];
    rest.char_indices()
        .nth(lc.column)
        .map_or(text.len().min(line + rest.len()), |(i, _)| line + i)
}

#[cfg(test)]
mod tests {
    /// spec 006 FR11, spec 016 FR19: an exported function's C entries can stand in another crate, so it stays `pub`, and so do its module
    /// and the types in its signature; one that a macro makes, too.
    #[test]
    fn what_a_c_entry_names_stays_public() {
        let dir = std::env::temp_dir().join(format!("dead-code-c-entry-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[package]\nname = \"x\"\n").unwrap();
        let inner = "pub struct Kept;
#[lean_obj::lean_export(\"A.f\")]
pub fn f(x: Kept) -> u8 { 0 }
";
        let made = "macro_rules! made {
    ($($(#[$m:meta])* $f:ident;)*) => { $( $(#[$m])* pub fn $f() -> u8 { 0 } )* };
}
made!(#[lean_obj::lean_export(\"A.g\")] g;);
";
        std::fs::write(dir.join("src/lib.rs"), "pub mod inner;\npub mod made;\n").unwrap();
        std::fs::write(dir.join("src/inner.rs"), inner).unwrap();
        std::fs::write(dir.join("src/made.rs"), made).unwrap();
        let mut named = String::new();
        let source = crate::lean_export::scan(&dir).unwrap();
        for f in source.exports() {
            super::named_by_c_entries(f, &mut |text| named.extend([text, " "]));
        }
        std::fs::remove_dir_all(&dir).unwrap();
        for what in ["inner", "f", "Kept", "made", "g"] {
            let mut words = named.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
            assert!(words.any(|w| w == what), "{what}: {named}");
        }
    }

    /// spec 006 FR11: `--narrow-under` narrows the types, traits and modules nothing past the
    /// crate names as it does functions (derives and `repr` being inert), not an item another
    /// crate names, one whose name the file also gives an item not plain `pub`, or one under an
    /// attribute that may make it an entry (`#[path]` here); what `--fix` keeps gets `pub` back.
    #[test]
    fn narrowing_takes_types_traits_and_modules_too() {
        use std::collections::{BTreeMap, BTreeSet};
        use std::path::PathBuf;
        let text = "pub fn f() {}\npub struct S;\n#[derive(Debug, Clone)]\npub enum E { A }\npub type T = u8;\npub trait Tr {}\npub mod m;\npub mod inline {\n    pub fn g() {}\n}\n#[path = \"x.rs\"]\npub mod p;\npub fn named_outside() {}\npub fn both() {}\nmod both {}\nimpl S {\n    pub fn method(&self) {}\n}\n";
        let file = syn::parse_file(text).unwrap();
        let outside: BTreeSet<String> = ["named_outside".to_string()].into_iter().collect();
        let names: BTreeSet<String> = super::narrowable(&file.items, &outside)
            .into_iter()
            .map(|(_, n)| n)
            .collect();
        let want: BTreeSet<String> = ["f", "S", "E", "T", "Tr", "m", "inline", "g", "method"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(names, want);
        // What `--fix` keeps gets its `pub` back, and nothing else changes.
        let dir = std::env::temp_dir().join(format!("dead-code-narrow-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("lib.rs");
        let narrowed = text
            .replace("pub struct", "pub(crate) struct")
            .replace("pub mod m;", "pub(crate) mod m;")
            .replace("pub mod inline", "pub(crate) mod inline");
        std::fs::write(&path, &narrowed).unwrap();
        let map: BTreeMap<PathBuf, BTreeSet<String>> = [(path.clone(), want)].into_iter().collect();
        assert_eq!(super::widen_survivors(&map).unwrap(), 3);
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR11: an item named at a reported position is deleted with its doc comment and
    /// attributes; methods go from their `impl`; a position in no item and no macro entry is left.
    #[test]
    fn dead_items_go_with_their_doc_comments() {
        let dir = std::env::temp_dir().join(format!("dead-code-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("lib.rs");
        let text = "/// Kept.\npub fn kept() {}\n\n/// Dead.\n#[inline]\nfn dead() {}\n\nstruct S;\n\nimpl S {\n    /// A dead method.\n    fn gone(&self) {}\n    fn stays(&self) {}\n}\n\nsome_macro! { fn inside() {} }\n";
        std::fs::write(&file, text).unwrap();
        // `dead` (line 6, column 4), `gone` (line 12, column 8), `inside` (line 16, column 18), and
        // a position naming nothing (line 1, column 1).
        let at = [(6, 4), (12, 8), (16, 18), (1, 1)].into_iter().collect();
        let (deleted, left) = super::delete_items(&file, &at, &Default::default()).unwrap();
        assert_eq!((deleted, left), (3, 1));
        let out = std::fs::read_to_string(&file).unwrap();
        assert!(
            !out.contains("fn dead") && !out.contains("/// Dead."),
            "{out}"
        );
        assert!(
            !out.contains("fn gone") && !out.contains("A dead method"),
            "{out}"
        );
        assert!(out.contains("fn kept") && out.contains("fn stays") && !out.contains("fn inside"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR11: an entry of a macro that defines two functions, one of them dead, stays once the other one's name is protected.
    #[test]
    fn an_entry_with_a_protected_name_stays() {
        let dir = std::env::temp_dir().join(format!("dead-code-protected-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("lib.rs");
        let text =
            "kinds! {\n    A: T, a_at a_obj, a_of lean_a;\n    B: U, b_at b_obj, b_of lean_b;\n}\n";
        std::fs::write(&file, text).unwrap();
        // `a_of` (line 2, column 23) and `b_of` (line 3, column 23)
        let at = [(2, 23), (3, 23)].into_iter().collect();
        let protected = ["b_at".to_string()].into_iter().collect();
        let (deleted, left) = super::delete_items(&file, &at, &protected).unwrap();
        let out = std::fs::read_to_string(&file).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!((deleted, left), (1, 1));
        assert!(
            !out.contains("a_at") && out.contains("b_at b_obj, b_of lean_b"),
            "{out}"
        );
    }

    /// spec 006 FR11: in an item-level macro invocation of `;`-separated entries, the entries
    /// holding a dead name go, and the whole invocation when every entry does.
    #[test]
    fn dead_macro_entries_go() {
        let dir = std::env::temp_dir().join(format!("dead-code-m-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("lib.rs");
        let text = "import! {\n    /// Live.\n    fn live(a: Obj) -> Obj = \"l_live\";\n    /// Dead.\n    fn dead(a: Obj) -> Obj = \"l_dead\";\n}\n\nimport! {\n    fn gone() -> Obj = \"l_gone\";\n}\n";
        std::fs::write(&file, text).unwrap();
        // `dead` (line 5, column 8), `gone` (line 9, column 8).
        let at = [(5, 8), (9, 8)].into_iter().collect();
        let (deleted, left) = super::delete_items(&file, &at, &Default::default()).unwrap();
        assert_eq!((deleted, left), (2, 0));
        let out = std::fs::read_to_string(&file).unwrap();
        assert!(
            out.contains("fn live") && out.contains("/// Live."),
            "{out}"
        );
        assert!(
            !out.contains("fn dead") && !out.contains("/// Dead."),
            "{out}"
        );
        assert!(
            !out.contains("gone") && out.matches("import!").count() == 1,
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR11: in a list of `name => value` pairs, the dead pairs go with their commas
    /// (the last pair with the comma before it).
    #[test]
    fn dead_pairs_go_with_their_commas() {
        let dir = std::env::temp_dir().join(format!("dead-code-p-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("lib.rs");
        let text = "infos!(key, KEY;\n    a => A, b => B,\n    c => C);\n";
        std::fs::write(&file, text).unwrap();
        // `b` (line 2, column 13), `c` (line 3, column 5).
        let at = [(2, 13), (3, 5)].into_iter().collect();
        let (deleted, left) = super::delete_items(&file, &at, &Default::default()).unwrap();
        assert_eq!((deleted, left), (2, 0));
        let out = std::fs::read_to_string(&file).unwrap();
        assert_eq!(
            out.replace([' ', '\n'], ""),
            "infos!(key,KEY;a=>A);",
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR11: an unused name leaves its `use` tree, and a tree left empty goes.
    #[test]
    fn unused_names_leave_their_use_trees() {
        let file: syn::File = syn::parse_str("use a::{B, C};\nuse d::e::F;\n").unwrap();
        let trees: Vec<&syn::UseTree> = file
            .items
            .iter()
            .filter_map(|i| match i {
                syn::Item::Use(u) => Some(&u.tree),
                _ => None,
            })
            .collect();
        // `B` (line 1, column 9); `d::e::F` reported whole, at `d` (line 2, column 5).
        let at = [(1, 9), (2, 5)].into_iter().collect();
        let mut removed = 0;
        assert_eq!(
            super::prune_use_tree(trees[0], &at, &mut removed).as_deref(),
            Some("a::C")
        );
        assert_eq!(super::prune_use_tree(trees[1], &at, &mut removed), None);
        assert_eq!(removed, 2);
    }

    /// spec 006 FR11: a module left without an item goes, with its `mod` declaration and the doc
    /// comments above it.
    #[test]
    fn empty_modules_go_with_their_declarations() {
        let dir = std::env::temp_dir().join(format!("dead-code-e-{}", std::process::id()));
        let src = dir.join("src");
        std::fs::create_dir_all(src.join("a")).unwrap();
        std::fs::write(src.join("lib.rs"), "pub mod a;\n").unwrap();
        std::fs::write(
            src.join("a/mod.rs"),
            "/// Kept.\npub mod kept;\n/// Empty.\npub(crate) mod empty;\n",
        )
        .unwrap();
        std::fs::write(src.join("a/kept.rs"), "pub fn f() {}\n").unwrap();
        std::fs::write(
            src.join("a/empty.rs"),
            "//! Nothing left.\n#![forbid(unsafe_code)]\n",
        )
        .unwrap();
        assert_eq!(super::prune_empty_modules(&src).unwrap(), 1);
        assert!(!src.join("a/empty.rs").exists() && src.join("a/kept.rs").exists());
        let m = std::fs::read_to_string(src.join("a/mod.rs")).unwrap();
        assert_eq!(m, "/// Kept.\npub mod kept;\n");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 006 FR11: a test that no longer compiles once its subject is deleted goes too: the
    /// innermost item of a `#[cfg(test)]` module around the error's line, nothing outside it.
    #[test]
    fn a_test_of_deleted_code_goes_with_it() {
        let dir = std::env::temp_dir().join(format!("dead-code-t-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("lib.rs");
        let text = "pub fn live() {}\n\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn of_live() {\n        super::live();\n    }\n\n    /// Of a deleted function.\n    #[test]\n    fn of_gone() {\n        super::gone();\n    }\n}\n";
        std::fs::write(&file, text).unwrap();
        assert!(super::is_test_code(&file, 13) && !super::is_test_code(&file, 1));
        let heads = [13, 1].map(|l| super::item_head_at(&file, l).unwrap());
        assert_eq!(heads[0], "fn of_gone() {");
        let n = super::delete_test_items(&file, &heads.into_iter().collect()).unwrap();
        assert_eq!(n, 1);
        let out = std::fs::read_to_string(&file).unwrap();
        assert!(
            !out.contains("of_gone") && !out.contains("Of a deleted"),
            "{out}"
        );
        assert!(
            out.contains("fn of_live") && out.contains("pub fn live"),
            "{out}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
    /// spec 006 FR11: a test that names a deleted item goes with it only in the crate being cleaned,
    /// and never when a spec cites it: there the item it tests stays (`MachineLanes::held`, read only
    /// by spec 031 FR104's `concurrent_builds_share_the_machines_lanes`).
    #[test]
    fn a_test_a_spec_cites_or_of_another_crate_stays() {
        let cited: std::collections::BTreeSet<String> =
            ["concurrent_builds_share_the_machines_lanes".to_string()]
                .into_iter()
                .collect();
        assert!(!super::test_item_goes(
            "fn concurrent_builds_share_the_machines_lanes() {",
            true,
            &cited
        ));
        assert!(super::test_item_goes(
            "fn tests_only_the_dead_one() {",
            true,
            &cited
        ));
        assert!(!super::test_item_goes(
            "fn tests_only_the_dead_one() {",
            false,
            &cited
        ));
    }
}
