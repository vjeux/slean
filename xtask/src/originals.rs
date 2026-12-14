//! `cargo xtask originals`: the compiled Lean originals the Rust port still reaches at run time,
//! per owner (the coordinator, Dec 10: forwarders resolve originals with dlsym, so a link never
//! sees them; for the all-Rust end state they must reach 0, alongside `remaining`). Counted from
//! the generated `export!` blocks and the hand-written lookups.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

pub const USAGE: &str = "  originals [--root DIR]
      The compiled Lean originals the Rust port still reaches at run time, per owner: the
      `forward [...]` entries of the generated export! blocks (functions a swapped module forwards
      to its original), the swapped modules without `init_steps` (their initializer runs the
      original's), the globals, aliases and scalar globals copied from an original, and the
      hand-written lookups (`original::<F>(\"sym\")`, `original_addr`, `original_global`). All of
      them must reach 0 for the all-Rust binary. --root: the checkout to count (default this one).
      --forwards: column (a)'s entries, one per line (owner, module, symbol), to plan an owner's
      remaining ports module by module.
";

/// One owner's counts.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Counts {
    /// Forwards whose declaration is unported.
    pub forwards: usize,
    /// Forwards of aux symbols (`___boxed`, `_redArg`, `_lam_N`, `_closed_N`, `_spec_N`,
    /// `match_N`) of declarations already ported, and forwards of declarations recorded
    /// unreferenced (spec 040 FR33).
    pub aux_forwards: usize,
    pub initializers: usize,
    pub globals: usize,
    pub lookups: usize,
}

impl Counts {
    fn total(&self) -> usize {
        self.forwards + self.aux_forwards + self.initializers + self.globals + self.lookups
    }
}

/// The counts of one generated exports file, per Lean module.
pub fn count_exports(
    text: &str,
    ported: &std::collections::BTreeSet<String>,
) -> BTreeMap<String, Counts> {
    let mut out: BTreeMap<String, Counts> = BTreeMap::new();
    let mut module: Option<String> = None;
    let mut init_steps = false;
    // The open list section (`forward`, or a list of globals) and its text so far.
    let mut section: Option<(&str, String)> = None;
    // The functions the file's port entries define, and per module the `globals` names and
    // the globals an init step writes with a defined (ported) initFn: those are Rust storage
    // filled by Rust, not copied from an original (spec 040 FR28; IR, Dec 11: ~58 of kernel
    // perf's counted as (d) in modules fully on init steps).
    let defined: std::collections::HashSet<&str> = text
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("fn "))
        .filter_map(|r| r.split_once('(').map(|(n, _)| n.trim()))
        .collect();
    let mut module_globals: Vec<String> = vec![];
    let mut init_written: std::collections::HashSet<String> = Default::default();
    for line in text.lines() {
        let t = line.trim();
        for part in t.split("init ").skip(1) {
            if let Some((f, rest)) = part.split_once("->") {
                let g: String = rest
                    .trim_start()
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if defined.contains(f.trim()) && !g.is_empty() {
                    init_written.insert(g);
                }
            }
        }
        if let Some((kind, buf)) = &mut section {
            buf.push_str(t);
            buf.push('\n');
            if t.ends_with("];") {
                let c = out.entry(module.clone().unwrap_or_default()).or_default();
                if *kind == "forward" {
                    for l in buf.lines().filter(|l| l.contains('(') && l.contains("->")) {
                        if is_aux_of_ported(l, ported) {
                            c.aux_forwards += 1;
                        } else {
                            c.forwards += 1;
                        }
                    }
                } else if *kind == "globals" {
                    module_globals.extend(list_names(buf));
                } else {
                    c.globals += list_len(buf);
                }
                section = None;
            }
            continue;
        }
        if let Some(rest) = t.strip_prefix("module ") {
            module = rest
                .split_once('"')
                .and_then(|(_, r)| r.split_once('"'))
                .map(|(m, _)| m.to_string());
            init_steps = false;
            out.entry(module.clone().unwrap_or_default()).or_default();
            continue;
        }
        if t.starts_with("init_steps ") {
            init_steps = true;
        }
        for kind in ["forward", "aliases", "globals", "scalar_globals"] {
            if let Some(rest) = t
                .strip_prefix(kind)
                .and_then(|r| r.trim_start().strip_prefix('['))
            {
                let buf = format!("{rest}\n");
                if rest.trim_end().ends_with("];") {
                    let c = out.entry(module.clone().unwrap_or_default()).or_default();
                    if kind == "forward" {
                        c.forwards += usize::from(rest.contains('(') && rest.contains("->"));
                    } else if kind == "globals" {
                        module_globals.extend(list_names(&buf));
                    } else {
                        c.globals += list_len(&buf);
                    }
                } else {
                    section = Some((kind, buf));
                }
            }
        }
        // The block's end: a module without `init_steps` runs its original's initializer.
        if line == "}" {
            if let Some(m) = module.as_ref() {
                let copied = module_globals
                    .iter()
                    .filter(|g| !init_written.contains(*g))
                    .count();
                out.entry(m.clone()).or_default().globals += copied;
            }
            module_globals.clear();
            init_written.clear();
            if let Some(m) = module.take()
                && !init_steps
            {
                out.entry(m).or_default().initializers += 1;
            }
        }
    }
    out
}

/// Whether a forward entry line (`l_x(O) -> O; // Lean.X.y._redArg def ...`) is an aux symbol
/// (`___boxed`, `_redArg`, `_lam_N`, `_closed_N`, `_spec_N`, `match_N`, ...) of a declaration
/// in `ported`.
fn is_aux_of_ported(line: &str, ported: &std::collections::BTreeSet<String>) -> bool {
    let Some((_, comment)) = line.split_once("// ") else {
        return false;
    };
    let mut words = comment.split_whitespace();
    let Some(decl) = words.next() else {
        return false;
    };
    // The declaration itself counts too: one in `ported` with a forward of its own is recorded
    // unreferenced (spec 040 FR33: done, its forward dead), not unported (kernel perf, Dec 11:
    // ~190 marked bases stayed in column (a)).
    let _boxed = words.next() == Some("(boxed)");
    ported.contains(base_decl(decl))
}

/// The declaration an aux name belongs to: the components before the first aux one (one
/// starting with `_`, past a leading `_private` prefix, or `match_N`/`proof_N`).
pub(crate) fn base_decl(name: &str) -> &str {
    let parts: Vec<&str> = name.split('.').collect();
    // A private name (`_private.Lean.M.0.Lean.f`) keeps its prefix up to the `0`.
    let start = if parts.first() == Some(&"_private") {
        parts.iter().position(|p| *p == "0").map_or(1, |i| i + 1)
    } else {
        0
    };
    let aux = parts.iter().enumerate().skip(start + 1).find(|(_, p)| {
        p.starts_with('_')
            || ["match_", "proof_", "eq_"].iter().any(|k| {
                p.strip_prefix(k)
                    .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
            })
    });
    match aux {
        Some((i, _)) => {
            let len: usize = parts[..i].iter().map(|p| p.len() + 1).sum::<usize>() - 1;
            &name[..len]
        }
        None => name,
    }
}

/// The entries of a `[a, b, c];` list's text (the part after `[`).
fn list_names(buf: &str) -> Vec<String> {
    let inner = buf.split("];").next().unwrap_or("");
    inner
        .split(',')
        .map(|e| e.trim().to_string())
        .filter(|e| !e.is_empty())
        .collect()
}

fn list_len(buf: &str) -> usize {
    let inner = buf.split("];").next().unwrap_or("");
    inner.split(',').filter(|e| !e.trim().is_empty()).count()
}

/// Every forwarder of the export! blocks in `text`: (module, symbol) of their `forward [...]`
/// entries, aux forms (`___boxed`, `_redArg`, …) included, in order.
pub fn forward_symbols_of(text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut module = String::new();
    let mut open = false;
    for line in text.lines() {
        let t = line.trim();
        if let Some(m) = t
            .strip_prefix("module ")
            .and_then(|r| r.split_once('"'))
            .and_then(|(_, r)| r.split_once('"'))
        {
            module = m.0.to_string();
            continue;
        }
        if let Some(rest) = t.strip_prefix("forward [") {
            open = !rest.trim_end().ends_with("];");
            continue;
        }
        if !open {
            continue;
        }
        if t.starts_with("];") || t == "]" {
            open = false;
            continue;
        }
        if t.contains("->")
            && let Some((sym, _)) = t.split_once('(')
        {
            out.push((module.clone(), sym.trim().to_string()));
        }
        if t.ends_with("];") {
            open = false;
        }
    }
    out
}

/// spec 040 FR43: the forwarders the crates' generated export! blocks define
/// ([`forward_symbols_of`] over each crate's sources) whose module's compiled original the link
/// lacks (`kept(module)` false: the all-Rust link keeps only Init's and Std's). Such a
/// forwarder can only reach a missing original, so link-check's all-Rust relink makes them local
/// (its version script): the interpreter then finds none of them by dlsym and runs the
/// declarations' IR, as the final binary would.
pub fn forward_symbols(
    root: &Path,
    kept: impl Fn(&str) -> bool,
) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let mut files = vec![];
        crate::util::walk(&d.path().join("src"), &mut files);
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            if let Ok(text) = std::fs::read_to_string(f)
                && text.contains("forward [")
            {
                out.extend(
                    forward_symbols_of(&text)
                        .into_iter()
                        .filter(|(m, _)| !kept(m))
                        .map(|(_, s)| s),
                );
            }
        }
    }
    out
}

/// The (a) forwards of each export! block (a declaration unported, not an aux symbol of a ported
/// one): (module, symbol).
pub fn unported_forwards(
    text: &str,
    ported: &std::collections::BTreeSet<String>,
) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut module = String::new();
    let mut open = false;
    for line in text.lines() {
        let t = line.trim();
        if let Some(m) = t
            .strip_prefix("module ")
            .and_then(|r| r.split_once('"'))
            .and_then(|(_, r)| r.split_once('"'))
        {
            module = m.0.to_string();
            continue;
        }
        if t.starts_with("forward [") {
            open = !t.ends_with("];");
            continue;
        }
        if open {
            if t.starts_with("];") || t == "]" {
                open = false;
                continue;
            }
            if t.contains('(') && t.contains("->") && !is_aux_of_ported(t, ported) {
                let sym = t.split('(').next().unwrap_or_default().trim();
                out.push((module.clone(), sym.to_string()));
            }
            if t.ends_with("];") {
                open = false;
            }
        }
    }
    out
}

/// The constants each export! block's `init_steps` computes with the interpreter (spec 016 FR22):
/// a `constant` step that is neither a `global` port of the block nor boxed natively from a
/// literal. (module, symbol) pairs. Each such module pays the interpreter at startup (kernel,
/// Dec 10: about 0.6 s a module).
pub fn interpreted_constants(text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut module = String::new();
    let mut globals: std::collections::BTreeSet<String> = Default::default();
    let mut steps: Vec<String> = vec![];
    let flush = |module: &str,
                 globals: &std::collections::BTreeSet<String>,
                 steps: &mut Vec<String>,
                 out: &mut Vec<(String, String)>| {
        for s in steps.drain(..) {
            let Some(rest) = s.trim().strip_prefix("constant ") else {
                continue;
            };
            let sym = rest.split_whitespace().next().unwrap_or_default();
            if !globals.contains(sym) && !rest.contains(" boxed") {
                out.push((module.to_string(), sym.to_string()));
            }
        }
    };
    for line in text.lines() {
        let t = line.trim();
        if let Some(m) = t
            .strip_prefix("module ")
            .and_then(|r| r.split_once('"'))
            .and_then(|(_, r)| r.split_once('"'))
        {
            flush(&module, &globals, &mut steps, &mut out);
            module = m.0.to_string();
            globals.clear();
            continue;
        }
        if let Some(rest) = t.strip_prefix("global ") {
            // `global sym = path;` or a scalar constant's `global sym: u8 = path;` (spec 016 FR36).
            if let Some(sym) = rest.split(|c: char| c.is_whitespace() || c == ':').next() {
                globals.insert(sym.to_string());
            }
            continue;
        }
        if t.starts_with("init_steps ")
            && let Some((_, list)) = t.split_once('[')
        {
            let list = list.trim_end_matches(';').trim_end_matches(']');
            let mut cur = String::new();
            for piece in list.split(", ") {
                if (piece.starts_with("constant ") || piece.starts_with("init ")) && !cur.is_empty()
                {
                    steps.push(std::mem::take(&mut cur));
                }
                if !cur.is_empty() {
                    cur.push_str(", ");
                }
                cur.push_str(piece);
            }
            if !cur.is_empty() {
                steps.push(cur);
            }
        }
    }
    flush(&module, &globals, &mut steps, &mut out);
    out
}

/// The globals each export! block copies or aliases from its original (`aliases`, `globals`,
/// `scalar_globals` entries): (module, kind, symbol), for `originals --globals`.
pub fn copied_globals(text: &str) -> Vec<(String, &'static str, String)> {
    let mut out = vec![];
    let mut module = String::new();
    let mut open: Option<(&'static str, String)> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some((kind, buf)) = &mut open {
            buf.push_str(t);
            buf.push(' ');
            if t.ends_with("];") {
                let kind = *kind;
                for e in buf.split("];").next().unwrap_or("").split(',') {
                    let sym = e.split(':').next().unwrap_or("").trim();
                    if !sym.is_empty() {
                        out.push((module.clone(), kind, sym.to_string()));
                    }
                }
                open = None;
            }
            continue;
        }
        if let Some(m) = t
            .strip_prefix("module ")
            .and_then(|r| r.split_once('"'))
            .and_then(|(_, r)| r.split_once('"'))
        {
            module = m.0.to_string();
            continue;
        }
        for kind in ["aliases", "globals", "scalar_globals"] {
            if let Some(rest) = t
                .strip_prefix(kind)
                .and_then(|r| r.trim_start().strip_prefix('['))
            {
                let mut buf = String::from(rest);
                buf.push(' ');
                if rest.trim_end().ends_with("];") {
                    for e in buf.split("];").next().unwrap_or("").split(',') {
                        let sym = e.split(':').next().unwrap_or("").trim();
                        if !sym.is_empty() {
                            out.push((module.clone(), kind, sym.to_string()));
                        }
                    }
                } else {
                    open = Some((kind, buf));
                }
            }
        }
    }
    out
}

/// The hand-written lookups of originals in a Rust source: `original::<F>("sym")`,
/// `original_addr("sym")`, `original_global("sym")`, `original_global_value::<T>("sym")`.
pub fn count_lookups(text: &str) -> usize {
    let mut n = 0;
    for f in [
        "original",
        "original_addr",
        "original_global",
        "original_global_value",
    ] {
        let mut rest = text;
        while let Some(i) = rest.find(f) {
            let before = &rest[..i];
            let after = &rest[i + f.len()..];
            rest = after;
            if before.ends_with(|c: char| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let after = match after.strip_prefix("::<") {
                Some(a) => a.split_once('>').map_or("", |(_, r)| r),
                None => after,
            };
            if after.starts_with("(\"") {
                n += 1;
            }
        }
    }
    n
}

/// The counts per owner in the checkout at `root`.
pub fn originals(root: &Path) -> BTreeMap<String, Counts> {
    let mut out: BTreeMap<String, Counts> = BTreeMap::new();
    let (ported, _) = crate::remaining::port_entries(root);
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let name = d.file_name().to_string_lossy().to_string();
        // The machinery itself (the lookups' definitions and the macros) is no port.
        if matches!(
            name.as_str(),
            "slean-leanobj" | "lean-obj-macros" | "lean-obj" | "lean-abi-gen"
        ) {
            continue;
        }
        let mut files = vec![];
        crate::util::walk(&d.path().join("src"), &mut files);
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            if f.components().any(|c| c.as_os_str() == "gen") {
                if text.contains("export! {") {
                    for (m, c) in count_exports(&text, &ported) {
                        let o = out
                            .entry(crate::porting::owner(&m).to_string())
                            .or_default();
                        o.forwards += c.forwards;
                        o.aux_forwards += c.aux_forwards;
                        o.initializers += c.initializers;
                        o.globals += c.globals;
                    }
                }
                continue;
            }
            let n = count_lookups(&text);
            if n > 0 {
                let owner = crate::remaining::ported_modules_of(&text)
                    .first()
                    .map_or_else(
                        || format!("({name})"),
                        |m| crate::porting::owner(m).to_string(),
                    );
                out.entry(owner).or_default().lookups += n;
            }
        }
    }
    out
}

/// The table of [`originals`]' result.
pub fn table(counts: &BTreeMap<String, Counts>, head: &str) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "Compiled originals still reached at run time at {head} (all must reach 0 for the all-Rust binary):\n\n| owner | (a) forwards, declaration unported | (b) aux forwards of ported declarations | (c) original initializers | (d) globals/aliases | hand-written lookups | total |\n|---|--:|--:|--:|--:|--:|--:|"
    );
    let mut rows: Vec<(&String, &Counts)> = counts.iter().filter(|(_, c)| c.total() > 0).collect();
    rows.sort_by_key(|(_, c)| std::cmp::Reverse(c.total()));
    let mut t = Counts::default();
    for (o, c) in rows {
        let _ = writeln!(
            s,
            "| {o} | {} | {} | {} | {} | {} | {} |",
            c.forwards,
            c.aux_forwards,
            c.initializers,
            c.globals,
            c.lookups,
            c.total()
        );
        t.forwards += c.forwards;
        t.aux_forwards += c.aux_forwards;
        t.initializers += c.initializers;
        t.globals += c.globals;
        t.lookups += c.lookups;
    }
    let _ = writeln!(
        s,
        "| **all** | {} | {} | {} | {} | {} | **{}** |",
        t.forwards,
        t.aux_forwards,
        t.initializers,
        t.globals,
        t.lookups,
        t.total()
    );
    s
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = args
        .iter()
        .position(|a| a == "--root")
        .and_then(|i| args.get(i + 1))
        .map_or_else(crate::util::repo_root, std::path::PathBuf::from);
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    // --reached FILE: which (a) forwards a discovery run (`link-check --discover`'s discovery.tsv:
    // symbol, tests, owner) reached. A link's cross-references cannot tell: lean-calls' generated
    // wrappers reference nearly every compiled symbol, and the binary exports every forward for
    // the interpreter.
    if let Some(file) = args
        .iter()
        .position(|a| a == "--reached")
        .and_then(|i| args.get(i + 1))
    {
        let dir = file;
        // The tests reaching each symbol (its `___boxed` wrapper counts for it).
        let mut tests: BTreeMap<String, usize> = BTreeMap::new();
        for l in std::fs::read_to_string(file)
            .map_err(|e| format!("{file}: {e}"))?
            .lines()
        {
            let mut f = l.split('\t');
            let (Some(s), Some(n)) = (f.next(), f.next()) else {
                continue;
            };
            let e = tests
                .entry(s.trim_end_matches("___boxed").to_string())
                .or_default();
            *e = (*e).max(n.trim().parse().unwrap_or(0));
        }
        let referenced: std::collections::BTreeSet<String> = tests.keys().cloned().collect();
        let list = args.iter().any(|a| a == "--list");
        let mut rows: Vec<(String, String, String, usize)> = vec![];
        let (ported, _) = crate::remaining::port_entries(&root);
        let mut per: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) {
                    for (m, s) in unported_forwards(&t, &ported) {
                        let owner = crate::porting::owner(&m).to_string();
                        if let Some(n) = tests.get(&s) {
                            rows.push((owner.clone(), m.clone(), s.clone(), *n));
                        }
                        let e = per.entry(owner).or_default();
                        e.0 += 1;
                        e.1 += usize::from(!referenced.contains(&s));
                    }
                }
            }
        }
        if list {
            // --list: the reached ones, owner by owner, most tests first.
            rows.sort_by(|a, b| a.0.cmp(&b.0).then(b.3.cmp(&a.3)).then(a.2.cmp(&b.2)));
            for (o, m, s, n) in rows {
                println!("{o}\t{m}\t{s}\t{n}");
            }
            return Ok(());
        }
        let (all, dead) = per.values().fold((0, 0), |(a, d), (x, y)| (a + x, d + y));
        println!(
            "(a) forwards the discovery run ({dir}) did not reach: {dead} of {all}\n\n| owner | (a) forwards | not reached in the sampled tests |\n|---|--:|--:|"
        );
        let mut rows: Vec<_> = per.iter().collect();
        rows.sort_by_key(|(_, (a, _))| std::cmp::Reverse(*a));
        for (o, (a, d)) in rows {
            println!("| {o} | {a} | {d} |");
        }
        return Ok(());
    }
    // --init-interp: the modules whose init_steps compute constants with the interpreter.
    // `--lean-version M` reads that minor's generated exports (target/lean-abi/<minor>/exports, as
    // `xtask slean --lean-version M` links them) instead of the default minor's src/gen ones.
    if args.iter().any(|a| a == "--init-interp") {
        let minor = args
            .iter()
            .position(|a| a == "--lean-version")
            .and_then(|i| args.get(i + 1))
            .map(|v| slean_version::LeanMinor::parse(v))
            .transpose()?
            .filter(|m| !m.is_default());
        let mut per: BTreeMap<(String, String), (usize, Vec<String>)> = BTreeMap::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                let path = match minor {
                    Some(m) => root
                        .join("target/lean-abi")
                        .join(m.minor_str())
                        .join("exports")
                        .join(format!("{}.rs", d.file_name().to_string_lossy())),
                    None => d.path().join("src/gen/exports.rs"),
                };
                if let Ok(t) = std::fs::read_to_string(path) {
                    for (m, s) in interpreted_constants(&t) {
                        let e = per
                            .entry((crate::porting::owner(&m).to_string(), m))
                            .or_default();
                        e.0 += 1;
                        e.1.push(s);
                    }
                }
            }
        }
        let total: usize = per.values().map(|v| v.0).sum();
        println!(
            "Modules whose init! computes constants with the interpreter at {head} (spec 016 FR22; ~0.6 s each at startup): {} modules, {total} constants\n\n| owner | module | interpreted constants | symbols |\n|---|---|--:|---|",
            per.len()
        );
        let mut rows: Vec<_> = per.into_iter().collect();
        rows.sort_by(|a, b| a.0.0.cmp(&b.0.0).then(b.1.0.cmp(&a.1.0)));
        for ((o, m), (n, syms)) in rows {
            println!("| {o} | {m} | {n} | {} |", syms.join(", "));
        }
        return Ok(());
    }
    // --closures: every `Closure::from_fn` / `from_monadic_fn` call site of the ported crates, per
    // owner, marked `captures` when its closure is a `move` closure (it captures values: a use-
    // after-free when the closure crosses threads before elab-do's tier-1 fix, Dec 10).
    if args.iter().any(|a| a == "--closures") {
        let mut rows: Vec<(String, String, bool, String)> = vec![];
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                let name = d.file_name().to_string_lossy().to_string();
                if matches!(
                    name.as_str(),
                    "lean-obj" | "lean-obj-macros" | "slean-leanobj"
                ) {
                    continue;
                }
                let mut files = vec![];
                crate::util::walk(&d.path().join("src"), &mut files);
                for f in files
                    .iter()
                    .filter(|f| f.extension().is_some_and(|e| e == "rs"))
                    .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
                {
                    let Ok(text) = std::fs::read_to_string(f) else {
                        continue;
                    };
                    let owner = crate::remaining::ported_modules_of(&text)
                        .first()
                        .map_or_else(
                            || format!("({name})"),
                            |m| crate::porting::owner(m).to_string(),
                        );
                    let lines: Vec<&str> = text.lines().collect();
                    for (i, l) in lines.iter().enumerate() {
                        // `Closure::from_monadic_fn::<Family>(…)` is the common form (turbofish).
                        let Some(p) = [
                            "Closure::from_fn(",
                            "Closure::from_fn::<",
                            "Closure::from_monadic_fn(",
                            "Closure::from_monadic_fn::<",
                        ]
                        .iter()
                        .find_map(|pat| l.find(pat)) else {
                            continue;
                        };
                        // The closure literal: on this line after the call, or on the next.
                        let after =
                            format!("{} {}", &l[p..], lines.get(i + 1).copied().unwrap_or(""));
                        let captures = after.contains("move |") || after.contains("move ||");
                        let rel = f.strip_prefix(&root).unwrap_or(f).display().to_string();
                        rows.push((
                            owner.clone(),
                            format!("{rel}:{}", i + 1),
                            captures,
                            l.trim().chars().take(100).collect(),
                        ));
                    }
                }
            }
        }
        rows.sort();
        for (o, at, c, src) in rows {
            println!(
                "{o}\t{at}\t{}\t{src}",
                if c { "captures" } else { "no-move" }
            );
        }
        return Ok(());
    }
    // --forwards: every forward of an unported declaration, per owner (owner, module, symbol):
    // column (a)'s entries, for planning an owner's remaining ports module by module.
    if args.iter().any(|a| a == "--forwards") {
        let (ported, _) = crate::remaining::port_entries(&root);
        // A forward is `held` when its declaration has Rust code that is off (a `# pending`,
        // `# compiled` or `# draft` entry; the finish line switches it on) and `no-rust` otherwise
        // (the coordinator, Dec 12: the finish line's real porting work).
        let held = held_declarations(&root);
        let mut rows = vec![];
        let mut counts: BTreeMap<String, [usize; 2]> = BTreeMap::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) {
                    for (m, s, decl) in unported_forward_declarations(&t, &ported) {
                        let owner = crate::porting::owner(&m).to_string();
                        let is_held =
                            held.contains(&decl) || held.contains(base_declaration(&decl));
                        counts.entry(owner.clone()).or_default()[usize::from(!is_held)] += 1;
                        let state = if is_held { "held" } else { "no-rust" };
                        rows.push(format!("{owner}\t{m}\t{s}\t{state}\t{decl}"));
                    }
                }
            }
        }
        rows.sort();
        for r in rows {
            println!("{r}");
        }
        let (h, n) = counts
            .values()
            .fold((0, 0), |a, c| (a.0 + c[0], a.1 + c[1]));
        println!(
            "# (a) forwards: {}; held (Rust written, off) {h}; no Rust code {n}",
            h + n
        );
        for (o, c) in &counts {
            println!("# {o}: held {}, no Rust code {}", c[0], c[1]);
        }
        return Ok(());
    }
    // --globals: every global copied from an original, per owner (owner, module, kind, symbol).
    if args.iter().any(|a| a == "--globals") {
        let mut rows = vec![];
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) {
                    for (m, k, s) in copied_globals(&t) {
                        rows.push(format!("{}\t{m}\t{k}\t{s}", crate::porting::owner(&m)));
                    }
                }
            }
        }
        rows.sort();
        for r in rows {
            println!("{r}");
        }
        return Ok(());
    }
    print!("{}", table(&originals(&root), &head));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR43: every `forward [...]` entry of an export! block is a forwarder (aux forms
    /// included, one-line empty sections skipped), listed with its block's module; the
    /// forwarders of modules whose original the link keeps (Init, Std) are not hidden.
    #[test]
    fn forwarders_of_modules_without_originals_are_listed() {
        let text = "lean_obj::export! {\n    module a = \"Lake.Config.Glob\";\n    forward [\n        l_a(O) -> O; // Lake.a def\n        l_a___boxed(O) -> O; // Lake.a (boxed)\n    ];\n    aliases [];\n}\nlean_obj::export! {\n    module b = \"Std.Data.X\";\n    forward [\n        l_b(u8) -> u8; // Std.b\n    ];\n}\nlean_obj::export! {\n    module c = \"Lean.Y\";\n    forward [\n    ];\n    globals [l_g];\n}\n";
        let all = forward_symbols_of(text);
        assert_eq!(
            all,
            vec![
                ("Lake.Config.Glob".to_string(), "l_a".to_string()),
                ("Lake.Config.Glob".to_string(), "l_a___boxed".to_string()),
                ("Std.Data.X".to_string(), "l_b".to_string()),
            ]
        );
        let kept = |m: &str| m.starts_with("Init.") || m.starts_with("Std.");
        let hidden: Vec<&str> = all
            .iter()
            .filter(|(m, _)| !kept(m))
            .map(|(_, s)| s.as_str())
            .collect();
        assert_eq!(hidden, ["l_a", "l_a___boxed"]);
    }

    /// spec 040 FR28: an export! block's forwards, copied globals and (without init_steps) its
    /// spec 040 FR28: an export! block's forwards (split into unported declarations and aux
    /// symbols of ported ones), copied globals and (without init_steps) its original's
    /// spec 016 FR22: an init_steps constant that is neither a global port nor boxed natively is
    /// computed by the interpreter.
    #[test]
    fn interpreted_init_constants_are_listed() {
        let text = "export! {\n    module m = \"A.B\";\n    init_steps runtime [constant l_x \"A.B.x\", constant l_y \"A.B.y\", constant l_z \"A.B.z\" boxed (u8, 3), init l_i];\n    global l_x = crate::x;\n}\n";
        assert_eq!(
            interpreted_constants(text),
            vec![("A.B".to_string(), "l_y".to_string())]
        );
    }

    /// initializer count; a hand-written lookup of an original counts.
    #[test]
    fn originals_reached_at_run_time_are_counted() {
        let text = "lean_obj::export! {\n    module lean_a = \"Lean.A\";\n    initializers r, m, i;\n    forward [\n        l_f(O) -> O; // Lean.f def (Object) : Object\n        l_g___redArg(O, O) -> O; // Lean.g._redArg def (Object, Object) : Object\n        l_g___boxed(O, O) -> O; // Lean.g (boxed)\n        l_h___lam__0(O) -> O; // Lean.h._lam_0 def (Object) : Object\n    ];\n    aliases [l_x, l_y];\n    globals [];\n    scalar_globals [\n        l_s: u8,\n    ];\n}\n\nlean_obj::export! {\n    module lean_b = \"Lean.B\";\n    init_steps runtime [constant l_c \"c\"];\n    forward [];\n    aliases [];\n    globals [l_z];\n    scalar_globals [];\n}\n";
        let ported: std::collections::BTreeSet<String> = ["Lean.g".to_string()].into();
        let c = count_exports(text, &ported);
        assert_eq!(
            c["Lean.A"],
            Counts {
                forwards: 2,
                aux_forwards: 2,
                initializers: 1,
                globals: 3,
                lookups: 0
            },
            "Lean.f and Lean.h._lam_0 (h unported) are unported; Lean.g's _redArg and boxed are aux"
        );
        assert_eq!(
            c["Lean.B"],
            Counts {
                forwards: 0,
                aux_forwards: 0,
                initializers: 0,
                globals: 1,
                lookups: 0
            }
        );
        assert_eq!(base_decl("Lean.Elab.f._redArg"), "Lean.Elab.f");
        assert_eq!(base_decl("Lean.f.match_3"), "Lean.f");
        assert_eq!(base_decl("Lean.f._at_.Lean.g._spec_2"), "Lean.f");
        assert_eq!(
            base_decl("_private.Lean.M.0.Lean.f._lam_1"),
            "_private.Lean.M.0.Lean.f"
        );
        assert_eq!(base_decl("Lean.f"), "Lean.f");
        let src = "let f = unsafe { port::original::<F>(\"l_Lean_addDecl\") };\nlet a = original_addr(\"l_x\");\nfn my_original(x: u8) {}\n";
        assert_eq!(count_lookups(src), 2);
    }
}

#[cfg(test)]
mod marked_tests {
    /// spec 040 FR33: a forward of a declaration recorded unreferenced (in the ported set) is a
    /// dead forward, column (b), not an unported one (positive control: an unlisted declaration's
    /// forward stays in (a)).
    #[test]
    fn forwards_of_unreferenced_declarations_are_not_unported() {
        let text = "export! {\nmodule \"Lean.M\" {\n    forward [\n        fn l_Lean_M_f(x: u8) -> u8, // Lean.M.f\n        fn l_Lean_M_g(x: u8) -> u8, // Lean.M.g\n    ];\n    init_steps [];\n}\n}\n";
        let ported: std::collections::BTreeSet<String> = ["Lean.M.f".to_string()].into();
        let c = &super::count_exports(text, &ported)["Lean.M"];
        assert_eq!((c.forwards, c.aux_forwards), (1, 1), "{c:?}");
    }
}

#[cfg(test)]
mod init_written_tests {
    /// spec 040 FR28: a global an init step writes with a ported initFn is Rust storage filled by
    /// Rust, not copied from an original (positive control: the same step with an unported
    /// initFn leaves it counted).
    #[test]
    fn globals_written_by_ported_init_steps_are_not_copied() {
        let ported_fn = "export! {\n    module m = \"Lean.M\";\n    port \"Lean.M.initFn\" = crate::m::init_fn {\n        fn l_Lean_M_initFn(w: u8) -> u8;\n    }\n    globals [l_Lean_M_a, l_Lean_M_b];\n    init_steps runtime [init l_Lean_M_initFn -> l_Lean_M_a] meta [];\n}\n";
        let none = std::collections::BTreeSet::new();
        assert_eq!(super::count_exports(ported_fn, &none)["Lean.M"].globals, 1);
        let unported = ported_fn.replace("fn l_Lean_M_initFn(w: u8) -> u8;", "");
        assert_eq!(super::count_exports(&unported, &none)["Lean.M"].globals, 2);
    }
}

/// Like `unported_forwards`, with each forward's declaration (its line's `// <declaration>`
/// comment; the symbol when there is none).
pub fn unported_forward_declarations(
    text: &str,
    ported: &std::collections::BTreeSet<String>,
) -> Vec<(String, String, String)> {
    let mut out = vec![];
    let mut module = String::new();
    let mut open = false;
    for line in text.lines() {
        let t = line.trim();
        if let Some(m) = t
            .strip_prefix("module ")
            .and_then(|r| r.split_once('"'))
            .and_then(|(_, r)| r.split_once('"'))
        {
            module = m.0.to_string();
            continue;
        }
        if t.starts_with("forward [") {
            open = !t.ends_with("];");
            continue;
        }
        if open {
            if t.starts_with("];") || t == "]" {
                open = false;
                continue;
            }
            if t.contains('(') && t.contains("->") && !is_aux_of_ported(t, ported) {
                let sym = t.split('(').next().unwrap_or_default().trim().to_string();
                let decl = t
                    .split_once("// ")
                    .and_then(|(_, c)| c.split_whitespace().next())
                    .map_or_else(|| sym.clone(), str::to_string);
                out.push((module.clone(), sym, decl));
            }
            if t.ends_with("];") {
                open = false;
            }
        }
    }
    out
}

/// A declaration without its compiler-made trailing components (`_redArg`, `_boxed`, `_lam_N`,
/// `_closed_N`, `match_N`, `_spec_N`, …): the declaration a port entry names.
pub fn base_declaration(d: &str) -> &str {
    let mut end = d.len();
    while let Some(i) = d[..end].rfind('.') {
        let last = &d[i + 1..end];
        let numbered = |p: &str| {
            last.strip_prefix(p)
                .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
        };
        if last.starts_with('_') || numbered("match_") || numbered("proof_") {
            end = i;
        } else {
            break;
        }
    }
    &d[..end]
}

/// The declarations whose Rust code is off: named by a `# pending (…)`, `# compiled (…)` or
/// `# draft (…)` entry of a crate's ports.txt.
fn held_declarations(root: &Path) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(t) = std::fs::read_to_string(d.path().join("ports.txt")) else {
            continue;
        };
        for l in t.lines() {
            if !(l.starts_with("# pending")
                || l.starts_with("# compiled")
                || l.starts_with("# draft"))
            {
                continue;
            }
            if let Some((_, e)) = l.split_once("): ")
                && let Some((name, _)) = e.split_once(" = ")
            {
                out.insert(name.trim().to_string());
            }
        }
    }
    out
}

/// The entries of one ports.txt that a `# pending (…)`, `# compiled (…)` or `# draft (…)` line
/// holds word for word while an active line of the same file switches the same entry on (a merge's
/// line union can bring such a copy back; tools reading held entries would count the port as off).
/// A held line naming another Rust function for the declaration (an alternative draft) is not one.
#[cfg(test)]
fn held_copies_of_active_entries(text: &str) -> Vec<String> {
    let mut active = std::collections::BTreeSet::new();
    let mut held = Vec::new();
    for l in text.lines() {
        if l.starts_with("# pending") || l.starts_with("# compiled") || l.starts_with("# draft") {
            if let Some((_, e)) = l.split_once("): ")
                && e.contains(" = ")
            {
                held.push(e.trim().to_string());
            }
        } else if !l.starts_with('#') && l.contains(" = ") {
            active.insert(l.trim().to_string());
        }
    }
    held.into_iter().filter(|e| active.contains(e)).collect()
}

#[cfg(test)]
mod held_copy_tests {
    /// spec 040 FR28: no crate's ports.txt holds (pending, compiled or draft) an entry, word for
    /// word, that the same file switches on; perf-ports' `--all-held` listed five such copies
    /// (Dec 12). A held alternative for a declaration (another Rust function) is allowed.
    #[test]
    fn no_ports_txt_holds_a_declaration_it_switches_on() {
        let sample = "Lean.A = a::f\n# pending (why): Lean.A = a::f\n# pending (why): Lean.B = a::g\nLean.C = gen::c\n# draft (why): Lean.C = hand::c\n";
        assert_eq!(
            super::held_copies_of_active_entries(sample),
            ["Lean.A = a::f"]
        );
        let crates = crate::util::repo_root().join("crates");
        let mut bad = Vec::new();
        for d in std::fs::read_dir(&crates).unwrap().flatten() {
            if let Ok(t) = std::fs::read_to_string(d.path().join("ports.txt")) {
                for n in super::held_copies_of_active_entries(&t) {
                    bad.push(format!("{}: {n}", d.file_name().to_string_lossy()));
                }
            }
        }
        assert!(bad.is_empty(), "held copies of active entries: {bad:?}");
    }
}

#[cfg(test)]
mod forward_state_tests {
    /// spec 040 FR28: a forward's declaration comes from its line's comment, and its base
    /// declaration drops the compiler's trailing components (positive control: a declaration
    /// whose last component is ordinary stays whole).
    #[test]
    fn forwards_name_their_base_declarations() {
        let text = "export! {\n    module m = \"Lean.M\";\n    forward [\n        l_Lean_M_f___redArg(O) -> O; // Lean.M.f._redArg def\n        l_Lean_M_g(O) -> O; // Lean.M.g def\n    ];\n}\n";
        let none = std::collections::BTreeSet::new();
        let f = super::unported_forward_declarations(text, &none);
        assert_eq!(f[0].2, "Lean.M.f._redArg");
        assert_eq!(super::base_declaration(&f[0].2), "Lean.M.f");
        assert_eq!(super::base_declaration("Lean.M.g"), "Lean.M.g");
        assert_eq!(
            super::base_declaration("Lean.M.h.match_3._lam_2"),
            "Lean.M.h"
        );
    }
}
