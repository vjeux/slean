//! `cargo xtask import-drift`: the Rust imports of Lean's compiled functions whose C signature
//! changed between two Lean builds (spec 036 FR2). A crate imports compiled Lean code by symbol
//! (`lean_obj::import!`'s `fn … = "sym"` and `pap fn … = "sym" / N`, `global!` statics). When a
//! release renumbers a declaration's lambdas or changes its parameters, the same symbol names
//! another function: a pap of v4.36's arity then builds a closure the v4.37 function misreads,
//! which no compile error shows (`realizeConst._lam_6`: v4.36's two-parameter `allRealizations`
//! update, v4.37's five-parameter `checked` bind). This lists every imported symbol the target
//! build lacks, whose parameter types differ from the base build's, or whose pap arity is not the
//! target's parameter count, from the C each build compiled (the declarations `LEAN_EXPORT`s).

use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  import-drift [--lean-version V] [--base-c DIR] [--target-c DIR] [--crate C]
      Every symbol the crates import from Lean's compiled code (`lean_obj::import!`'s
      `fn … = \"sym\"` and `pap fn … = \"sym\" / N`, `global!` statics), checked against the C
      of two Lean versions (default 4.36 and --lean-version's, default 4.37: every package's C as
      their releases' `lean --c` generates it, into target/import-drift/<minor>): symbols the
      target lacks, symbols whose parameter types changed, and paps whose arity is not the
      target's parameter count. Only symbols the base build defines are checked. --crate keeps
      one crate. Exits non-zero when it finds any.
";

/// A C declaration: its parameter types, or `None` for a global (`LEAN_EXPORT lean_object* l_x;`).
type Sig = Option<Vec<String>>;

/// The `LEAN_EXPORT` declarations of every `.c` file under `dir`.
fn c_signatures(dir: &Path) -> Result<HashMap<String, Sig>, String> {
    let mut files = Vec::new();
    collect(dir, "c", &mut files);
    if files.is_empty() {
        return Err(format!("no C files under {}", dir.display()));
    }
    let per_file: Vec<Vec<(String, Sig)>> = files
        .par_iter()
        .map(|f| {
            let text = std::fs::read_to_string(f).unwrap_or_default();
            text.lines().filter_map(parse_decl).collect()
        })
        .collect();
    let mut out = HashMap::new();
    for decls in per_file {
        for (name, sig) in decls {
            out.entry(name).or_insert(sig);
        }
    }
    Ok(out)
}

/// `LEAN_EXPORT <ret> <name>(<types>);` or `LEAN_EXPORT <ret> <name>;` (definitions, ending in
/// `{`, repeat a declaration and are skipped).
fn parse_decl(line: &str) -> Option<(String, Sig)> {
    let rest = line.strip_prefix("LEAN_EXPORT ")?.trim_end();
    let rest = rest.strip_suffix(';')?;
    match rest.find('(') {
        Some(open) => {
            let name = last_ident(&rest[..open])?;
            let params = rest[open + 1..].strip_suffix(')')?;
            let types = if params.trim().is_empty() {
                Vec::new()
            } else {
                params
                    .split(',')
                    .map(|p| p.split_whitespace().collect::<Vec<_>>().join(" "))
                    .collect()
            };
            Some((name, Some(types)))
        }
        None => Some((last_ident(rest)?, None)),
    }
}

fn last_ident(s: &str) -> Option<String> {
    let t = s.trim_end().rsplit([' ', '*']).next()?;
    (!t.is_empty()).then(|| t.to_owned())
}

fn collect(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            collect(&p, ext, out);
        } else if p.extension().is_some_and(|x| x == ext) {
            out.push(p);
        }
    }
}

/// One import of a compiled symbol in a crate's sources.
#[derive(Debug)]
struct Import {
    file: PathBuf,
    line: usize,
    symbol: String,
    /// `pap fn`'s arity.
    pap: Option<usize>,
    /// The `slean_version` gates around it: `(true, m)` for `if_ge_4_m!` (or the first block of
    /// `if_else_ge_4_m!`), `(false, m)` for `if_lt_4_m!` (or its `else` block).
    gates: Vec<(bool, u32)>,
}

/// The `= "sym"` (`= "sym" / N` for a pap) imports of `text`: a string literal right after `=`,
/// ending its item, in an item that declares a `fn` or a `static`.
fn imports_of(file: &Path, text: &str) -> Vec<Import> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while let Some(off) = text[i..].find('"') {
        let quote = i + off;
        let start = quote + 1;
        // Every quote is tried as an opening one (string and char literals are not tracked): an
        // import is `= "sym"` with nothing but `/ N` before its `;`.
        i = start;
        let Some(len) = text[start..].find('"') else {
            break;
        };
        // The literal follows `=` (and any whitespace, a line break included).
        let before = text[..quote].trim_end();
        if !before.ends_with('=') {
            continue;
        }
        let at = before.len() - 1;
        let symbol = &text[start..start + len];
        let ok = !symbol.is_empty()
            && symbol
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && (symbol.starts_with("l_") || symbol.starts_with("lean_"));
        if !ok {
            continue;
        }
        let mut j = start + len + 1;
        let skip_ws = |j: &mut usize| {
            while *j < bytes.len() && bytes[*j].is_ascii_whitespace() {
                *j += 1;
            }
        };
        skip_ws(&mut j);
        let mut pap_arity = None;
        if j < bytes.len() && bytes[j] == b'/' {
            j += 1;
            skip_ws(&mut j);
            let digits = text[j..].bytes().take_while(u8::is_ascii_digit).count();
            pap_arity = text[j..j + digits].parse().ok();
            j += digits;
            skip_ws(&mut j);
        }
        if j >= bytes.len() || bytes[j] != b';' {
            continue;
        }
        // The item: back to the previous `;`, `{` or `}`.
        let item_start = text[..at].rfind([';', '{', '}']).map_or(0, |p| p + 1);
        let item = &text[item_start..at];
        let is_pap = item.contains("pap fn");
        if !(item.contains("fn ") || item.contains("static ")) {
            continue;
        }
        out.push(Import {
            file: file.to_path_buf(),
            line: text[..quote].matches('\n').count() + 1,
            symbol: symbol.to_owned(),
            pap: if is_pap { pap_arity } else { None },
            gates: gates_at(text, at),
        });
    }
    out
}

/// The `slean_version` gates enclosing byte `pos` of `text`, innermost first: each unmatched `{`
/// before it, walking back, that opens an `if_ge_4_m!`/`if_lt_4_m!` block, or the first or `else`
/// block of an `if_else_ge_4_m!(…)`.
fn gates_at(text: &str, pos: usize) -> Vec<(bool, u32)> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut i = pos;
    while i > 0 {
        i -= 1;
        match b[i] {
            b'}' => depth += 1,
            b'{' if depth > 0 => depth -= 1,
            b'{' => {
                let before = text[..i].trim_end();
                let before = before.strip_suffix('(').unwrap_or(before).trim_end();
                if let Some(g) = gate_macro(before) {
                    out.push(g);
                } else if let Some(rest) = before.strip_suffix("else") {
                    // `if_else_ge_4_m!({ … } else { … })`: the first block's `{` is before the
                    // `}` that ends it.
                    let rest = rest.trim_end();
                    if let Some(close) = rest.strip_suffix('}').map(str::len) {
                        if let Some(open) = matching_open(b, close) {
                            let head = text[..open].trim_end();
                            let head = head.strip_suffix('(').unwrap_or(head).trim_end();
                            if let Some((true, m)) =
                                gate_macro(head).filter(|_| head.contains("if_else_ge_4_"))
                            {
                                out.push((false, m));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// The gate a macro name ending `s` opens: `if_ge_4_m!` and `if_else_ge_4_m!` → `(true, m)`,
/// `if_lt_4_m!` → `(false, m)`.
fn gate_macro(s: &str) -> Option<(bool, u32)> {
    let s = s.strip_suffix('!')?;
    let tail_start = s.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))? + 1;
    let word = &s[tail_start..];
    let (ge, minor) = if let Some(m) = word
        .strip_prefix("if_else_ge_4_")
        .or_else(|| word.strip_prefix("if_ge_4_"))
    {
        (true, m)
    } else {
        (false, word.strip_prefix("if_lt_4_")?)
    };
    Some((ge, minor.parse().ok()?))
}

/// The `{` matching the `}` at byte `close`.
fn matching_open(b: &[u8], close: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = close;
    loop {
        match b[i] {
            b'}' => depth += 1,
            b'{' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i = i.checked_sub(1)?;
    }
}

/// The `slean_version` gates in force at the start of each line of `text` (one forward pass: each
/// `{` that opens an `if_ge_4_m!`/`if_lt_4_m!` block, or the first or `else` block of an
/// `if_else_ge_4_m!(…)`, pushes its gate until its `}`).
pub(crate) fn line_gates(text: &str) -> Vec<Vec<(bool, u32)>> {
    let b = text.as_bytes();
    let mut stack: Vec<Option<(bool, u32)>> = Vec::new();
    let mut out = vec![Vec::new()];
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        // comments, string and char literals hold no braces of the code
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                } else if b[i] == b'\n' {
                    out.push(stack.iter().flatten().copied().collect());
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        if c == b'\'' {
            // `'x'` or `'\\x'` (a lifetime `'a` has no closing quote right after)
            let end = if b.get(i + 1) == Some(&b'\\') {
                i + 3
            } else {
                i + 2
            };
            if b.get(end) == Some(&b'\'') {
                i = end + 1;
                continue;
            }
        }
        match c {
            b'{' => {
                let before = text[..i].trim_end();
                let before = before.strip_suffix('(').unwrap_or(before).trim_end();
                let gate = gate_macro(before).or_else(|| {
                    let rest = before.strip_suffix("else")?.trim_end();
                    let close = rest.strip_suffix('}').map(str::len)?;
                    let open = matching_open(b, close)?;
                    let head = text[..open].trim_end();
                    let head = head.strip_suffix('(').unwrap_or(head).trim_end();
                    match gate_macro(head).filter(|_| head.contains("if_else_ge_4_")) {
                        Some((true, m)) => Some((false, m)),
                        _ => None,
                    }
                });
                stack.push(gate);
            }
            b'}' => {
                stack.pop();
            }
            b'\n' => out.push(stack.iter().flatten().copied().collect()),
            _ => {}
        }
        i += 1;
    }
    out
}

/// The symbols slean's generated glue for a version defines (`target/lean-abi/4.<minor>/`'s
/// `exports`, `derived` and `constants`: `fn sym(`, `boxed sym;`, `global sym`).
fn slean_exports(dir: &Path) -> std::collections::HashSet<String> {
    let mut files = Vec::new();
    for sub in ["exports", "derived", "constants"] {
        collect(&dir.join(sub), "rs", &mut files);
    }
    let mut out = std::collections::HashSet::new();
    for f in files {
        let text = std::fs::read_to_string(&f).unwrap_or_default();
        for line in text.lines() {
            let t = line.trim_start();
            let rest = ["fn ", "boxed ", "global "]
                .iter()
                .find_map(|p| t.strip_prefix(p));
            if let Some(rest) = rest {
                let sym: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if sym.starts_with("l_") {
                    out.insert(sym);
                }
            }
        }
    }
    out
}

/// The exported ports' `fn sym(x0: T0, …)` lines of a version's generated glue
/// (`target/lean-abi/4.<minor>/exports/<crate>.rs`), with their argument counts (a `void` world
/// token, which the C function does not take, left out).
fn export_arities(dir: &Path) -> Vec<(String, String, usize, PathBuf)> {
    let mut files = Vec::new();
    collect(&dir.join("exports"), "rs", &mut files);
    let mut out = Vec::new();
    for f in files {
        let krate = f
            .file_stem()
            .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
        let text = std::fs::read_to_string(&f).unwrap_or_default();
        for line in text.lines() {
            let Some(rest) = line.trim_start().strip_prefix("fn ") else {
                continue;
            };
            let Some(open) = rest.find('(') else {
                continue;
            };
            let sym = &rest[..open];
            if !sym.starts_with("l_") {
                continue;
            }
            // The parameter list, up to its matching `)` (types nest `<…>` and `(…)`).
            let (mut depth, mut end) = (0i32, None);
            for (i, c) in rest[open..].char_indices() {
                match c {
                    '(' | '<' | '[' => depth += 1,
                    ')' | '>' | ']' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(open + i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let Some(end) = end else {
                continue;
            };
            let params = &rest[open + 1..end];
            let mut n = 0;
            let mut depth = 0i32;
            let mut cur = String::new();
            let mut count = |p: &str| {
                let ty = p.split_once(':').map_or(p, |(_, t)| t).trim();
                if !p.trim().is_empty() && ty != "void" {
                    n += 1;
                }
            };
            for c in params.chars() {
                match c {
                    '(' | '<' | '[' => depth += 1,
                    ')' | '>' | ']' => depth -= 1,
                    ',' if depth == 0 => {
                        count(&cur);
                        cur.clear();
                        continue;
                    }
                    _ => {}
                }
                cur.push(c);
            }
            count(&cur);
            out.push((krate.clone(), sym.to_owned(), n, f.clone()));
        }
    }
    out
}

/// The C symbol of the declaration a lambda belongs to: `f___lam__N` → `f`, and for a hygienic
/// name `f___lam__N_00___x40_M_h…` → `f_00___x40_M_h…`.
fn lambda_parent(sym: &str) -> Option<String> {
    let i = sym.rfind("___lam__")?;
    let rest = &sym[i + "___lam__".len()..];
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 {
        return None;
    }
    Some(format!("{}{}", &sym[..i], &rest[digits..]))
}

/// The signature of the function a `…___boxed` wrapper wraps, when the build has it.
fn unboxed<'a>(sigs: &'a HashMap<String, Sig>, symbol: &str) -> Option<&'a Sig> {
    sigs.get(symbol.strip_suffix("___boxed")?)
}

/// Whether code under `gates` is compiled for Lean 4.`minor`.
/// The `slean_version` gates around the `mod` declarations that bring `file` into its crate, from
/// its own up to the crate root (`src/a/b.rs` is `mod b;` in `src/a.rs` or `src/a/mod.rs`,
/// `src/a.rs` is `mod a;` in `src/lib.rs` or `src/main.rs`): a module left out of a version's
/// build (`if_lt_4_37! { pub mod grind; }`) imports nothing there. A module declared through a
/// `#[path]` is not followed.
pub(crate) fn module_gates(file: &Path, src: &Path) -> Vec<(bool, u32)> {
    let mut gates = Vec::new();
    let mut cur = file.to_path_buf();
    loop {
        let Ok(rel) = cur.strip_prefix(src) else {
            break;
        };
        let stem = cur.file_stem().map(|s| s.to_string_lossy().into_owned());
        let Some(stem) = stem else { break };
        let dir = cur.parent().map(Path::to_path_buf).unwrap_or_default();
        if rel.components().count() == 1 && (stem == "lib" || stem == "main") {
            break;
        }
        // The module's name and the files that may declare it.
        let (name, parents) = if stem == "mod" {
            let Some(name) = dir.file_name().map(|s| s.to_string_lossy().into_owned()) else {
                break;
            };
            let up = dir.parent().map(Path::to_path_buf).unwrap_or_default();
            (name, parent_files(&up, src))
        } else {
            (stem, parent_files(&dir, src))
        };
        let Some((parent, text)) = parents
            .into_iter()
            .find_map(|p| std::fs::read_to_string(&p).ok().map(|t| (p, t)))
        else {
            break;
        };
        if let Some(pos) = mod_decl(&text, &name) {
            gates.extend(gates_at(&text, pos));
        }
        cur = parent;
    }
    gates
}

/// The files that may declare the modules of directory `dir`: `src/lib.rs` and `src/main.rs` for
/// `src` itself, else `dir.rs` and `dir/mod.rs`.
fn parent_files(dir: &Path, src: &Path) -> Vec<PathBuf> {
    if dir == src {
        vec![src.join("lib.rs"), src.join("main.rs")]
    } else {
        vec![dir.with_extension("rs"), dir.join("mod.rs")]
    }
}

/// The byte position of `mod name;` in `text` (`pub mod`, `pub(crate) mod` …), if any.
fn mod_decl(text: &str, name: &str) -> Option<usize> {
    let mut from = 0;
    while let Some(off) = text[from..].find("mod ") {
        let at = from + off;
        from = at + 4;
        let word_start = at == 0
            || !text.as_bytes()[at - 1].is_ascii_alphanumeric() && text.as_bytes()[at - 1] != b'_';
        if !word_start {
            continue;
        }
        let rest = text[at + 4..].trim_start();
        if let Some(after) = rest.strip_prefix(name)
            && after.trim_start().starts_with(';')
        {
            return Some(at);
        }
    }
    None
}

pub(crate) fn compiled_for(gates: &[(bool, u32)], minor: u32) -> bool {
    gates
        .iter()
        .all(|&(ge, m)| if ge { minor >= m } else { minor < m })
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (mut minor, mut base_c, mut target_c, mut krate) = (37u32, None, None, None);
    while let Some(a) = args.next() {
        let mut val = |what: &str| args.next().ok_or_else(|| format!("{a}: missing {what}"));
        match a.as_str() {
            "--lean-version" => {
                let v = val("version")?;
                minor = v
                    .split('.')
                    .nth(1)
                    .and_then(|m| m.parse().ok())
                    .ok_or_else(|| format!("--lean-version {v}: expected 4.N"))?;
            }
            "--base-c" => base_c = Some(PathBuf::from(val("directory")?)),
            "--target-c" => target_c = Some(PathBuf::from(val("directory")?)),
            "--crate" => krate = Some(val("crate")?),
            _ => return Err(format!("import-drift: unknown argument {a}\n{USAGE}")),
        }
    }
    // spec 004 FR30: each version's C, as its release's `lean --c` generates it for every package
    // (there is no Lean build; cached by source, so a rerun generates nothing new).
    let generated = |m: slean_version::LeanMinor| -> Result<PathBuf, String> {
        let stock = crate::stdlib::official_toolchain_for(m).ok_or_else(|| {
            format!(
                "no Lean v{} release (elan): install it, or pass --base-c/--target-c",
                m.default_version_str()
            )
        })?;
        let out = root.join("target/import-drift").join(m.minor_str());
        let jobs = std::thread::available_parallelism().map_or(4, |n| n.get());
        crate::stock_lean::generate_c(&stock, &out, jobs, crate::stdlib::PACKAGES)?;
        Ok(out)
    };
    let base_c = match base_c {
        Some(d) => d,
        None => generated(slean_version::LeanMinor::V4_36)?,
    };
    let target_c = match target_c {
        Some(d) => d,
        None => generated(slean_version::LeanMinor::parse(&format!("4.{minor}"))?)?,
    };
    let (base, target) = (c_signatures(&base_c)?, c_signatures(&target_c)?);
    let exported = slean_exports(&root.join(format!("target/lean-abi/4.{minor}")));
    let mut sources = Vec::new();
    let crates = std::fs::read_dir(root.join("crates")).map_err(|e| e.to_string())?;
    for d in crates.flatten() {
        let name = d.file_name().to_string_lossy().into_owned();
        // lean-calls is generated whole, for each version from its own IR.
        if krate.as_ref().is_some_and(|k| *k != name) || name == "lean-calls" {
            continue;
        }
        collect(&d.path().join("src"), "rs", &mut sources);
    }
    // `src/gen/` holds the default version's generated glue; another version compiles its own
    // (target/lean-abi/<minor>/), regenerated from that version's IR.
    sources.retain(|p| !p.components().any(|c| c.as_os_str() == "gen"));
    let imports: Vec<Import> = sources
        .par_iter()
        .flat_map_iter(|f| {
            let text = std::fs::read_to_string(f).unwrap_or_default();
            let mut imports = imports_of(f, &text);
            // the gates of the `mod` declarations bringing the file in
            let krate = f
                .strip_prefix(root.join("crates"))
                .ok()
                .and_then(|r| r.components().next())
                .map(|c| root.join("crates").join(c.as_os_str()).join("src"));
            if let Some(src) = krate
                && !imports.is_empty()
            {
                let outer = module_gates(f, &src);
                for imp in &mut imports {
                    imp.gates.extend(outer.iter().copied());
                }
            }
            imports
        })
        .collect();
    let mut findings: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut checked = 0usize;
    let base_minor = 36;
    for imp in &imports {
        // A symbol slean's own glue defines on the target (an exported port, a generated
        // constant) is the Rust function, whatever Lean's build compiled under that name.
        if !compiled_for(&imp.gates, minor) || exported.contains(&imp.symbol) {
            continue;
        }
        // An import the base build does not compile (behind `if_ge_4_37!`) is held to the
        // target alone.
        let b = if compiled_for(&imp.gates, base_minor) {
            match base.get(&imp.symbol) {
                Some(b) => Some(b),
                None => continue,
            }
        } else if target.contains_key(&imp.symbol) {
            None
        } else {
            continue;
        };
        checked += 1;
        let at = format!(
            "{}:{}",
            imp.file.strip_prefix(&root).unwrap_or(&imp.file).display(),
            imp.line
        );
        // A boxed wrapper is compared with its own signature and with the function it wraps':
        // its own only says how many arguments it takes (`lean_object**` past 16), the wrapped
        // one their types (without an `IO` function's world token, which the wrapper takes).
        let show = |s: Option<&Sig>| match s {
            Some(Some(p)) => p.join(", "),
            Some(None) => "global".into(),
            None => "-".into(),
        };
        let finding = match target.get(&imp.symbol) {
            None => Some(format!("{at}: `{}` is gone", imp.symbol)),
            Some(t) => {
                let (bu, tu) = (unboxed(&base, &imp.symbol), unboxed(&target, &imp.symbol));
                if b.is_some_and(|b| b != t) || (b.is_some() && bu != tu) {
                    let (from, to) = if b.is_some_and(|b| b != t) {
                        (show(b), show(Some(t)))
                    } else {
                        (show(bu), show(tu))
                    };
                    Some(format!(
                        "{at}: `{}` changed: ({from}) -> ({to})",
                        imp.symbol
                    ))
                } else if b.is_some() {
                    // Unchanged since the base build, which the import was written against.
                    None
                } else {
                    // An import of the target alone: a closure's arity is the wrapper's argument
                    // count, or past 16 the wrapped function's (one more with a world token).
                    let arity_ok = |n: usize| match t {
                        Some(p) if p.len() == 1 && p[0] == "lean_object**" => tu
                            .and_then(|u| u.as_ref())
                            .is_none_or(|u| n == u.len() || n == u.len() + 1),
                        Some(p) => n == p.len(),
                        None => true,
                    };
                    match imp.pap {
                        Some(n) if !arity_ok(n) => Some(format!(
                            "{at}: `{}` pap of arity {n}, the function takes ({})",
                            imp.symbol,
                            show(Some(t))
                        )),
                        _ => None,
                    }
                }
            }
        };
        if let Some(f) = finding {
            let krate = imp
                .file
                .strip_prefix(root.join("crates"))
                .ok()
                .and_then(|p| p.iter().next())
                .map_or_else(String::new, |c| c.to_string_lossy().into_owned());
            findings.entry(krate).or_default().push(f);
        }
    }
    // The other direction: a port slean exports on the target under a name Lean's build also
    // compiles, with another argument count. Lean's compiled callers of that name (an initFn that
    // still runs, a parent that is held) would call the Rust function with the target's layout.
    for (krate_of, sym, n, file) in export_arities(&root.join(format!("target/lean-abi/4.{minor}")))
    {
        if krate.as_ref().is_some_and(|k| *k != krate_of) {
            continue;
        }
        let krate = krate_of;
        let Some(Some(params)) = target.get(&sym) else {
            continue;
        };
        // A lambda whose parent slean also exports: Lean's only compiled caller of the lambda is
        // that parent, which the Rust one replaces, and the Rust parent builds the Rust lambda.
        if lambda_parent(&sym).is_some_and(|p| exported.contains(&p)) {
            continue;
        }
        if params.len() != n && !(params.len() == 1 && params[0] == "lean_object**") {
            findings.entry(krate).or_default().push(format!(
                "{}: export `{sym}` takes {n} arguments, v4.{minor}'s compiled function {}",
                file.strip_prefix(&root).unwrap_or(&file).display(),
                params.len()
            ));
        }
    }
    let total: usize = findings.values().map(Vec::len).sum();
    for (krate, fs) in &findings {
        println!("{krate} ({}):", fs.len());
        for f in fs {
            println!("  {f}");
        }
    }
    println!(
        "import-drift: {checked} imports of compiled Lean symbols checked against {}: {total} changed",
        target_c.display()
    );
    if total > 0 {
        Err(format!(
            "import-drift: {total} imports to redo for v4.{minor}"
        ))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR2: declarations, definitions and globals of the C Lean emits.
    #[test]
    fn c_declarations_are_parsed() {
        assert_eq!(
            parse_decl(
                "LEAN_EXPORT lean_object* l_f___lam__6(lean_object*, uint8_t, lean_object*);"
            ),
            Some((
                "l_f___lam__6".into(),
                Some(vec![
                    "lean_object*".into(),
                    "uint8_t".into(),
                    "lean_object*".into()
                ])
            ))
        );
        assert_eq!(
            parse_decl("LEAN_EXPORT lean_object* l_g;"),
            Some(("l_g".into(), None))
        );
        assert_eq!(parse_decl("LEAN_EXPORT uint8_t l_h(lean_object* x){"), None);
        assert_eq!(
            parse_decl("LEAN_EXPORT lean_object* l_u(void);"),
            Some(("l_u".into(), Some(vec!["void".into()])))
        );
    }

    /// spec 036 FR2: imports of `lean_obj::import!` (fn, multi-line pap) and `global!`.
    #[test]
    fn imports_are_found() {
        let text = "lean_obj::import! {\n    pap fn p(a: Obj,\n        b: Obj) -> Closure =\n        \"l_f___lam__6___boxed\" / 6;\n    fn g(x: &Obj) -> Obj = \"l_g\";\n}\nlean_obj::global! {\n    pub static S: Obj = \"l_s\";\n}\nconst X: &str = \"l_not_an_import\" ;\nlet y = \"l_z\";\n";
        let found = imports_of(Path::new("x.rs"), text);
        let got: Vec<(&str, Option<usize>, usize)> = found
            .iter()
            .map(|i| (i.symbol.as_str(), i.pap, i.line))
            .collect();
        assert_eq!(
            got,
            vec![
                ("l_f___lam__6___boxed", Some(6), 4),
                ("l_g", None, 5),
                ("l_s", None, 8)
            ]
        );
    }
}

#[cfg(test)]
mod gate_tests {
    use super::*;

    /// spec 036 FR2: an import's `slean_version` gates, `if_else` blocks included.
    #[test]
    fn gates_are_found() {
        let text = "fn a() {}\nslean_version::if_ge_4_37! {\n    lean_obj::import! {\n        fn x() -> Obj = \"l_x\";\n    }\n}\nslean_version::if_lt_4_37! {\n    lean_obj::import! { fn y() -> Obj = \"l_y\"; }\n}\nfn f() {\n    let v = slean_version::if_else_ge_4_37!({\n        1\n    } else {\n        lean_obj::import! { fn z() -> Obj = \"l_z\"; }\n    });\n}\nlean_obj::import! { fn w() -> Obj = \"l_w\"; }\n";
        let found = imports_of(Path::new("x.rs"), text);
        let got: Vec<(&str, Vec<(bool, u32)>)> = found
            .iter()
            .map(|i| (i.symbol.as_str(), i.gates.clone()))
            .collect();
        assert_eq!(
            got,
            vec![
                ("l_x", vec![(true, 37)]),
                ("l_y", vec![(false, 37)]),
                ("l_z", vec![(false, 37)]),
                ("l_w", vec![]),
            ]
        );
        assert!(compiled_for(&[(true, 37)], 37) && !compiled_for(&[(true, 37)], 36));
        assert!(compiled_for(&[(false, 37)], 36) && !compiled_for(&[(false, 37)], 37));
    }
}

#[cfg(test)]
mod parent_tests {
    use super::*;

    /// spec 036 FR2: a lambda's parent symbol, hygienic names included.
    #[test]
    fn lambda_parents() {
        assert_eq!(
            lambda_parent("l_Lean_mkLabelExt___lam__0").as_deref(),
            Some("l_Lean_mkLabelExt")
        );
        assert_eq!(
            lambda_parent("l___private_M_0__Lean_initFn___lam__2_00___x40_M_33____hygCtx___hyg_2_")
                .as_deref(),
            Some("l___private_M_0__Lean_initFn_00___x40_M_33____hygCtx___hyg_2_")
        );
        assert_eq!(
            lambda_parent("l_Lean_f___redArg___lam__1").as_deref(),
            Some("l_Lean_f___redArg")
        );
        assert_eq!(lambda_parent("l_Lean_f"), None);
    }
}

#[cfg(test)]
mod module_gate_tests {
    use super::*;

    /// spec 036 FR2: a module left out of a version's build (`if_lt_4_37! { pub mod held; }`)
    /// gates every file under it, nested modules and `mod.rs` layouts included.
    #[test]
    fn module_gates_are_found() {
        let dir = std::env::temp_dir().join(format!("import-drift-mods-{}", std::process::id()));
        let src = dir.join("src");
        let write = |p: &str, t: &str| {
            let p = src.join(p);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, t).unwrap();
        };
        write(
            "lib.rs",
            "slean_version::if_lt_4_37! {\n    pub mod held;\n}\npub mod kept;\nslean_version::if_ge_4_37! { mod newer; }\n",
        );
        write("held/mod.rs", "pub mod inner;\n");
        write("held/inner.rs", "");
        write("kept.rs", "pub(crate) mod deep;\n");
        write("kept/deep.rs", "");
        write("newer.rs", "");
        assert_eq!(
            module_gates(&src.join("held/inner.rs"), &src),
            vec![(false, 37)]
        );
        assert_eq!(
            module_gates(&src.join("held/mod.rs"), &src),
            vec![(false, 37)]
        );
        assert_eq!(module_gates(&src.join("kept/deep.rs"), &src), vec![]);
        assert_eq!(module_gates(&src.join("newer.rs"), &src), vec![(true, 37)]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[cfg(test)]
mod line_gate_tests {
    use super::*;

    /// spec 036 FR2: the gates in force on each line, in one forward pass that skips braces in
    /// comments, strings and char literals.
    #[test]
    fn line_gates_follow_blocks() {
        let text = "fn a() {}\nslean_version::if_lt_4_37! {\n    fn held() { let s = \"{\"; let c = '{'; } // {\n}\nfn b<'a>(x: &'a str) {\n    let v = slean_version::if_else_ge_4_37!({\n        new()\n    } else {\n        old()\n    });\n}\n";
        let g = line_gates(text);
        assert_eq!(g[0], vec![]);
        assert_eq!(g[2], vec![(false, 37)], "inside if_lt_4_37");
        assert_eq!(g[3], vec![(false, 37)], "its closing line starts inside");
        assert_eq!(
            g[4],
            vec![],
            "braces in strings, chars and comments are skipped"
        );
        assert_eq!(g[6], vec![(true, 37)], "the first block of if_else_ge_4_37");
        assert_eq!(g[8], vec![(false, 37)], "its else block");
        assert_eq!(g[10], vec![]);
    }
}
