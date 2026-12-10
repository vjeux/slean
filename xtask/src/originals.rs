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
";

/// One owner's counts.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Counts {
    pub forwards: usize,
    pub initializers: usize,
    pub globals: usize,
    pub lookups: usize,
}

impl Counts {
    fn total(&self) -> usize {
        self.forwards + self.initializers + self.globals + self.lookups
    }
}

/// The counts of one generated exports file, per Lean module.
pub fn count_exports(text: &str) -> BTreeMap<String, Counts> {
    let mut out: BTreeMap<String, Counts> = BTreeMap::new();
    let mut module: Option<String> = None;
    let mut init_steps = false;
    // The open list section (`forward`, or a list of globals) and its text so far.
    let mut section: Option<(&str, String)> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some((kind, buf)) = &mut section {
            buf.push_str(t);
            buf.push('\n');
            if t.ends_with("];") {
                let c = out.entry(module.clone().unwrap_or_default()).or_default();
                if *kind == "forward" {
                    c.forwards += buf
                        .lines()
                        .filter(|l| l.contains('(') && l.contains("->"))
                        .count();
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
            if let Some(m) = module.take()
                && !init_steps
            {
                out.entry(m).or_default().initializers += 1;
            }
        }
    }
    out
}

/// The entries of a `[a, b, c];` list's text (the part after `[`).
fn list_len(buf: &str) -> usize {
    let inner = buf.split("];").next().unwrap_or("");
    inner.split(',').filter(|e| !e.trim().is_empty()).count()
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
                    for (m, c) in count_exports(&text) {
                        let o = out
                            .entry(crate::porting::owner(&m).to_string())
                            .or_default();
                        o.forwards += c.forwards;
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
        "Compiled originals still reached at run time at {head} (all must reach 0 for the all-Rust binary):\n\n| owner | forwards | original initializers | globals/aliases | hand-written lookups | total |\n|---|--:|--:|--:|--:|--:|"
    );
    let mut rows: Vec<(&String, &Counts)> = counts.iter().filter(|(_, c)| c.total() > 0).collect();
    rows.sort_by_key(|(_, c)| std::cmp::Reverse(c.total()));
    let mut t = Counts::default();
    for (o, c) in rows {
        let _ = writeln!(
            s,
            "| {o} | {} | {} | {} | {} | {} |",
            c.forwards,
            c.initializers,
            c.globals,
            c.lookups,
            c.total()
        );
        t.forwards += c.forwards;
        t.initializers += c.initializers;
        t.globals += c.globals;
        t.lookups += c.lookups;
    }
    let _ = writeln!(
        s,
        "| **all** | {} | {} | {} | {} | **{}** |",
        t.forwards,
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
    print!("{}", table(&originals(&root), &head));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR28: an export! block's forwards, copied globals and (without init_steps) its
    /// original's initializer count; a hand-written lookup of an original counts.
    #[test]
    fn originals_reached_at_run_time_are_counted() {
        let text = "lean_obj::export! {\n    module lean_a = \"Lean.A\";\n    initializers r, m, i;\n    forward [\n        l_f(O) -> O; // f\n        l_g(O, O) -> O; // g\n    ];\n    aliases [l_x, l_y];\n    globals [];\n    scalar_globals [\n        l_s: u8,\n    ];\n}\n\nlean_obj::export! {\n    module lean_b = \"Lean.B\";\n    init_steps runtime [constant l_c \"c\"];\n    forward [];\n    aliases [];\n    globals [l_z];\n    scalar_globals [];\n}\n";
        let c = count_exports(text);
        assert_eq!(
            c["Lean.A"],
            Counts {
                forwards: 2,
                initializers: 1,
                globals: 3,
                lookups: 0
            }
        );
        assert_eq!(
            c["Lean.B"],
            Counts {
                forwards: 0,
                initializers: 0,
                globals: 1,
                lookups: 0
            }
        );
        let src = "let f = unsafe { port::original::<F>(\"l_Lean_addDecl\") };\nlet a = original_addr(\"l_x\");\nfn my_original(x: u8) {}\n";
        assert_eq!(count_lookups(src), 2);
    }
}
