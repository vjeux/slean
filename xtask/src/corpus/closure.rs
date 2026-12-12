//! `cargo xtask corpus closure` (spec 041): the import closures of a code base's modules within
//! its own sources, to choose the module slices of the mega tier: a slice target should build a
//! closure of tens to a few hundred modules, not the whole code base.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

/// The imports of a Lean file's header (`import M`, `public import M`, `meta import M`,
/// `import all M`, …), up to the first line that is none of them, a comment, `module` or
/// `prelude`.
pub fn header_imports(text: &str) -> Vec<String> {
    let mut out = vec![];
    let mut in_block = 0usize;
    for line in text.lines() {
        let mut l = line.trim();
        // Block comments (`/- … -/`, doc comments included), possibly nested.
        loop {
            if in_block > 0 {
                match (l.find("/-"), l.find("-/")) {
                    (Some(o), Some(c)) if o < c => {
                        in_block += 1;
                        l = &l[o + 2..];
                    }
                    (_, Some(c)) => {
                        in_block -= 1;
                        l = l[c + 2..].trim();
                    }
                    _ => {
                        l = "";
                        break;
                    }
                }
            } else if let Some(rest) = l.strip_prefix("/-") {
                in_block = 1;
                l = rest;
            } else {
                break;
            }
        }
        if l.is_empty() || l.starts_with("--") || l == "module" || l == "prelude" {
            continue;
        }
        let words: Vec<&str> = l.split_whitespace().collect();
        let Some(i) = words.iter().position(|w| *w == "import") else {
            break;
        };
        if !words[..i]
            .iter()
            .all(|w| matches!(*w, "public" | "meta" | "private"))
        {
            break;
        }
        let rest: Vec<&str> = words[i + 1..]
            .iter()
            .copied()
            .take_while(|w| !w.starts_with("--"))
            .filter(|w| *w != "all")
            .collect();
        out.extend(rest.iter().map(|w| w.to_string()));
    }
    out
}

/// The modules of the source roots (`dir`, its `.lean` files named by their paths), with their
/// imports.
pub fn modules(roots: &[PathBuf]) -> Result<BTreeMap<String, Vec<String>>, String> {
    let mut out = BTreeMap::new();
    for root in roots {
        let mut files = vec![];
        crate::util::walk(root, &mut files);
        for f in files {
            if f.extension().is_none_or(|e| e != "lean")
                || f.components().any(|c| c.as_os_str() == ".lake")
            {
                continue;
            }
            let rel = f.strip_prefix(root).unwrap_or(&f).with_extension("");
            let name = rel.to_string_lossy().replace('/', ".");
            let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            out.entry(name).or_insert_with(|| header_imports(&text));
        }
    }
    Ok(out)
}

/// The transitive imports of `m` among `mods` (itself included).
pub fn closure(mods: &BTreeMap<String, Vec<String>>, m: &str) -> BTreeSet<String> {
    closure_upto(mods, m, usize::MAX)
}

/// [`closure`], stopped once it holds more than `limit` modules (a closure too large to list
/// need not be walked whole: on a code base of 200k modules that is what keeps listing fast).
pub fn closure_upto(
    mods: &BTreeMap<String, Vec<String>>,
    m: &str,
    limit: usize,
) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![m.to_string()];
    while let Some(x) = stack.pop() {
        if !mods.contains_key(&x) || !seen.insert(x.clone()) {
            continue;
        }
        if seen.len() > limit {
            break;
        }
        stack.extend(mods[&x].iter().cloned());
    }
    seen
}

/// `corpus closure <dir>... [--module M]... [--prefix P --min N --max N]`.
pub fn run(
    roots: &[PathBuf],
    modules_wanted: &[String],
    prefix: Option<&str>,
    min: usize,
    max: usize,
) -> Result<(), String> {
    let mods = modules(roots)?;
    eprintln!(
        "corpus closure: {} modules under {} root(s)",
        mods.len(),
        roots.len()
    );
    if !modules_wanted.is_empty() {
        let mut all = BTreeSet::new();
        for m in modules_wanted {
            let c = closure(&mods, m);
            println!("{m}\t{}", c.len());
            all.extend(c);
        }
        println!("(together)\t{}", all.len());
        return Ok(());
    }
    let mut rows: Vec<(usize, &String)> = mods
        .keys()
        .filter(|m| prefix.is_none_or(|p| m.starts_with(p)))
        .map(|m| (closure_upto(&mods, m, max).len(), m))
        .filter(|(n, _)| (min..=max).contains(n))
        .collect();
    rows.sort();
    for (n, m) in rows {
        println!("{n}\t{m}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041: slices are chosen by import closures read from headers as Lean reads them.
    #[test]
    fn closures_follow_header_imports() {
        let h = "/-! doc\n  /- nested -/ still doc -/\nmodule\n\npublic import A.B -- why\nimport all C\nmeta import D E\n\ndef x := 1\nimport Z\n";
        assert_eq!(header_imports(h), ["A.B", "C", "D", "E"]);
        assert_eq!(
            header_imports("prelude\nimport Init.Core\nopen Foo\nimport X"),
            ["Init.Core"]
        );
        let mut m = BTreeMap::new();
        m.insert(
            "A".to_string(),
            vec!["B".to_string(), "Mathlib.X".to_string()],
        );
        m.insert("B".to_string(), vec!["C".to_string()]);
        m.insert("C".to_string(), vec!["A".to_string()]);
        m.insert("D".to_string(), vec![]);
        assert_eq!(closure(&m, "A").len(), 3);
        assert_eq!(closure(&m, "D").len(), 1);
    }
}
