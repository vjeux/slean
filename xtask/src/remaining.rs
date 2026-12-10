//! `cargo xtask remaining`: the Lean code left to port, per owner (PORTING.md's owners): the code
//! lines of modules no crate ports yet, and of the declarations still compiled inside modules that
//! are ported in part (a declaration counts as ported when an active ports.txt entry names it; a
//! derived instance has no source of its own and is not counted).

use crate::port_context::{chunks, display_name};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

pub const USAGE: &str = "  remaining [--lean-src DIR]
      The Lean code left to port, per owner: code lines of modules with no active ports.txt
      entry, and of the declarations without one in modules that have some (derived instances
      have no source and are not counted). One table; --lean-src defaults to target/lean4/src.
";

/// One owner's remaining work.
#[derive(Default, Debug, Clone)]
pub struct Left {
    pub modules: usize,
    pub module_lines: usize,
    pub decls: usize,
    pub decl_lines: usize,
    pub ported_lines: usize,
}

/// The declarations active ports.txt entries name, across every crate (source names: private
/// prefixes dropped).
pub fn active_ports(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("ports.txt")) else {
            continue;
        };
        for l in text.lines().map(str::trim) {
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            if let Some((lean, _)) = l.split_once('=') {
                out.insert(display_name(lean.trim()).to_string());
            }
        }
    }
    out
}

/// The code lines (lines with a token that is not a doc comment) of a source text.
fn code_lines(text: &str) -> BTreeSet<usize> {
    crate::lean_scan::tokenize(text)
        .into_iter()
        .filter(|t| !matches!(t.tok, crate::lean_scan::Tok::Doc(_)))
        .map(|t| t.line)
        .collect()
}

/// The remaining work per owner, from the sources under `src` and the active entries.
pub fn remaining(src: &Path, active: &BTreeSet<String>) -> Result<BTreeMap<String, Left>, String> {
    let mut out: BTreeMap<String, Left> = BTreeMap::new();
    for m in crate::porting::collect(src)? {
        // Init and Std, and the modules PORTING.md keeps in Lean, stay Lean.
        if ["Init", "Std"]
            .iter()
            .any(|r| m.name == *r || m.name.starts_with(&format!("{r}.")))
            || crate::porting::owner(&m.name) == "stays Lean"
        {
            continue;
        }
        let text =
            std::fs::read_to_string(src.join(&m.rel)).map_err(|e| format!("{}: {e}", m.rel))?;
        let code = code_lines(&text);
        // Declarations without compiled code (theorems, structures, inductives, classes,
        // axioms) need no port.
        let cs: Vec<_> = chunks(&text)
            .into_iter()
            .filter(|c| {
                !matches!(
                    c.kind,
                    "theorem" | "lemma" | "structure" | "inductive" | "class" | "axiom"
                )
            })
            .collect();
        let lines_of = |c: &crate::port_context::Chunk| code.range(c.start..=c.end).count();
        let ported: Vec<bool> = cs.iter().map(|c| active.contains(&c.name)).collect();
        let left = out
            .entry(crate::porting::owner(&m.name).to_string())
            .or_default();
        if !ported.iter().any(|p| *p) {
            left.modules += 1;
            left.module_lines += cs.iter().map(|c| lines_of(c)).sum::<usize>();
            continue;
        }
        for (c, p) in cs.iter().zip(&ported) {
            if *p {
                left.ported_lines += lines_of(c);
            } else {
                left.decls += 1;
                left.decl_lines += lines_of(c);
            }
        }
    }
    Ok(out)
}

/// The table of [`remaining`]'s result.
pub fn table(left: &BTreeMap<String, Left>, head: &str) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "Remaining Lean code to port at {head} (code lines; Init and Std stay Lean):\n\n| owner | unported modules | their lines | unported decls in partly ported modules | their lines | left | ported (partly ported modules) |\n|---|--:|--:|--:|--:|--:|--:|"
    );
    let mut rows: Vec<(&String, &Left)> = left.iter().collect();
    rows.sort_by_key(|(_, l)| std::cmp::Reverse(l.module_lines + l.decl_lines));
    let mut t = Left::default();
    for (o, l) in rows {
        let _ = writeln!(
            s,
            "| {o} | {} | {} | {} | {} | {} | {} |",
            l.modules,
            l.module_lines,
            l.decls,
            l.decl_lines,
            l.module_lines + l.decl_lines,
            l.ported_lines
        );
        t.modules += l.modules;
        t.module_lines += l.module_lines;
        t.decls += l.decls;
        t.decl_lines += l.decl_lines;
        t.ported_lines += l.ported_lines;
    }
    let _ = writeln!(
        s,
        "| **all** | {} | {} | {} | {} | **{}** | {} |",
        t.modules,
        t.module_lines,
        t.decls,
        t.decl_lines,
        t.module_lines + t.decl_lines,
        t.ported_lines
    );
    s
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    let root = crate::util::repo_root();
    let src = args
        .iter()
        .position(|a| a == "--lean-src")
        .and_then(|i| args.get(i + 1))
        .map_or_else(|| root.join("target/lean4/src"), std::path::PathBuf::from);
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let left = remaining(&src, &active_ports(&root))?;
    print!("{}", table(&left, &head));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR26: a module with no active entry counts whole; in a module ported in part,
    /// each declaration without an entry counts its own code lines.
    #[test]
    fn remaining_work_counts_modules_and_declarations() {
        let dir = std::env::temp_dir().join(format!("slean-remaining-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("Lean")).unwrap();
        std::fs::create_dir_all(dir.join("lake/Lake")).unwrap();
        // The roots and drivers the module scan expects (Init and Std are left out of the count).
        for f in [
            "Init.lean",
            "Std.lean",
            "lake/Lake.lean",
            "LeanExport.lean",
            "lake/LakeMain.lean",
            "LeanChecker.lean",
            "Leanc.lean",
            "LeanIR.lean",
        ] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        std::fs::write(dir.join("Lean.lean"), "import Lean.A\nimport Lean.B\n").unwrap();
        std::fs::write(
            dir.join("Lean/A.lean"),
            "namespace Lean\n\ndef f (x : Nat) : Nat :=\n  x + 1\n\ndef g : Nat := 2\n\nend Lean\n",
        )
        .unwrap();
        std::fs::write(dir.join("Lean/B.lean"), "def h : Nat := 3\n").unwrap();
        let active: BTreeSet<String> = ["Lean.f".to_string()].into_iter().collect();
        let left = remaining(&dir, &active).unwrap();
        let all: Left = left.values().fold(Left::default(), |mut t, l| {
            t.modules += l.modules;
            t.module_lines += l.module_lines;
            t.decls += l.decls;
            t.decl_lines += l.decl_lines;
            t.ported_lines += l.ported_lines;
            t
        });
        // Lean.lean and Lean/B.lean are unported modules; in Lean/A.lean, g is left (1 line)
        // and f is ported (2 lines).
        assert_eq!((all.decls, all.decl_lines, all.ported_lines), (1, 1, 2));
        assert!(all.modules >= 2, "{all:?}");
    }
}
