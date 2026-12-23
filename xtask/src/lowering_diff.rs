//! `cargo xtask lowering-diff`: whether two builds of slean-ir make the same code of Lean's library
//! (spec 046 FR8), for a change of a pass that is meant to change none.
//!
//! Both lower every module on the four paths there are (`slean-ir lower`): a library, an executable, and just in time
//! on both tiers. The objects have to be equal byte for byte, and so does each function's IR before it is lowered (spec
//! 048 FR1) and its code as the code generator gets it, which is all that the last two paths leave behind.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use crate::rt::{run_capture, toolchain_dir};
use crate::util::{Args, repo_root};

pub const USAGE: &str = "  lowering-diff --before <slean-ir> [--after <slean-ir>] [ROOT...]
      For a change of slean's compiler that is meant to change no code (spec 046 FR8): lowers the modules of
      Lean's library under each ROOT (default Init, Std, Lean, Lake) with two builds of slean-ir, as a library,
      as an executable and just in time on both tiers, and fails on any object that is not the same byte for
      byte and any function whose IR or code isn't. --after is target/gate/slean-ir by default
      (`cargo build --profile gate -p slean-ir`).
";

/// The longest that one build may take for one root on one path.
const LIMIT: Duration = Duration::from_secs(1800);

/// What one build made of the modules under a root on one path.
#[derive(Default, Debug)]
struct Made {
    /// Each module's object, by its file name.
    objects: BTreeMap<String, Vec<u8>>,
    /// The lines of each function's IR and of its code, sorted: threads write them in any order.
    ir: Vec<String>,
    /// What it says of the modules that it can't lower, sorted: a few of `Lean`'s need a file that the toolchain
    /// doesn't have. All others are lowered.
    refused: Vec<String>,
}

fn lower(slean_ir: &Path, path: &str, root: &str, dir: &Path) -> Result<Made, String> {
    let (objects, dump) = (dir.join("objects"), dir.join("ir"));
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(&objects).map_err(|e| io(&objects, e))?;
    let mut cmd = Command::new(slean_ir);
    cmd.args(["lower", path, root])
        .arg(&objects)
        .env("LEAN_SYSROOT", toolchain_dir()?)
        .env("SLEAN_LOG", format!("ir-dump={0},code={0}", dump.display()));
    let (code, out) = run_capture(cmd, &dir.join("log"), LIMIT, false)?;
    let mut made = Made::default();
    match code {
        0 => {}
        1 => made.refused = sorted(&out),
        _ => {
            return Err(format!(
                "{}: lower {path} {root} ended with {code}:\n{out}",
                slean_ir.display()
            ));
        }
    }
    for e in std::fs::read_dir(&objects).map_err(|e| io(&objects, e))? {
        let p = e.map_err(|e| io(&objects, e))?.path();
        let name = p.file_name().unwrap_or_default().to_string_lossy();
        let bytes = std::fs::read(&p).map_err(|e| io(&p, e))?;
        made.objects.insert(name.into_owned(), bytes);
    }
    let ir = std::fs::read_to_string(&dump).map_err(|e| io(&dump, e))?;
    made.ir = sorted(&ir);
    Ok(made)
}

fn sorted(lines: &str) -> Vec<String> {
    let mut out: Vec<String> = lines.lines().map(str::to_string).collect();
    out.sort_unstable();
    out
}

/// What differs between two builds' `Made`: a line for each object, each function and what is refused; an error
/// if there is nothing to compare.
fn differences(before: &Made, after: &Made, objects: bool) -> Result<Vec<String>, String> {
    if before.ir.is_empty() || objects && before.objects.is_empty() {
        return Err("nothing was lowered, so nothing is compared".into());
    }
    let mut out = Vec::new();
    for name in before.objects.keys().chain(after.objects.keys()) {
        if before.objects.get(name) != after.objects.get(name) {
            out.push(format!("the object {name}"));
        }
    }
    out.dedup();
    if before.refused != after.refused {
        out.push(format!(
            "what is refused: {:?}, after {:?}",
            before.refused, after.refused
        ));
    }
    // Each function's line, counted: a file can hold the same line twice.
    let mut lines: BTreeMap<&str, i64> = BTreeMap::new();
    for l in &before.ir {
        *lines.entry(l).or_default() += 1;
    }
    for l in &after.ir {
        *lines.entry(l).or_default() -= 1;
    }
    for (l, n) in lines {
        if n != 0 {
            let whose = if n > 0 { "before" } else { "after" };
            let start: String = l.chars().take(120).collect();
            out.push(format!("a function's IR or code, only {whose}: {start}"));
        }
    }
    Ok(out)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["before", "after"])?;
    args.check(&["before", "after"])?;
    let before = PathBuf::from(args.value("before").ok_or(USAGE)?);
    let after = args.value("after").map_or_else(
        || repo_root().join("target").join("gate").join("slean-ir"),
        PathBuf::from,
    );
    let roots: Vec<&str> = match args.positional.as_slice() {
        [] => vec!["Init", "Std", "Lean", "Lake"],
        roots => roots.iter().map(String::as_str).collect(),
    };
    let dir = std::env::temp_dir().join(format!("slean-lowering-diff-{}", std::process::id()));
    let mut all = Vec::new();
    for root in roots {
        for path in ["lib", "exe", "jit", "quick"] {
            let a = lower(&before, path, root, &dir.join("before"))?;
            let b = lower(&after, path, root, &dir.join("after"))?;
            let found = differences(&a, &b, matches!(path, "lib" | "exe"))
                .map_err(|e| format!("lowering-diff: {root}, {path}: {e}"))?;
            println!(
                "lowering-diff: {root}, {path}: {} objects and {} functions, {} refused by both, {} different",
                a.objects.len(),
                a.ir.iter().filter(|l| l.starts_with("fn ")).count(),
                a.refused.len(),
                found.len()
            );
            all.extend(found.into_iter().map(|d| format!("{root}, {path}: {d}")));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    if all.is_empty() {
        return Ok(());
    }
    let shown = all.iter().take(20).map(|d| format!("\n  {d}"));
    Err(format!(
        "lowering-diff: {} differences:{}",
        all.len(),
        shown.collect::<String>()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn made(objects: &[(&str, &[u8])], ir: &[&str]) -> Made {
        let object = |(n, b): &(&str, &[u8])| (n.to_string(), b.to_vec());
        Made {
            objects: objects.iter().map(object).collect(),
            ir: ir.iter().map(|l| l.to_string()).collect(),
            refused: vec![],
        }
    }

    /// spec 046 FR8: an object of other bytes, one that is missing, a function of other IR, one lowered once more and
    /// another module refused are each a difference, and two builds that lowered nothing are not found equal.
    #[test]
    fn every_way_code_can_differ_is_a_difference() {
        let a = made(&[("A.o", b"1"), ("B.o", b"2")], &["f x", "g y", "g y"]);
        assert_eq!(differences(&a, &a, true), Ok(vec![]));
        let b = made(&[("A.o", b"1"), ("C.o", b"2")], &["f z", "g y"]);
        let found = differences(&a, &b, true).unwrap();
        let expected = [
            "the object B.o",
            "the object C.o",
            "a function's IR or code, only before: f x",
            "a function's IR or code, only after: f z",
            "a function's IR or code, only before: g y",
        ];
        assert_eq!(found, expected);
        assert_eq!(
            differences(
                &a,
                &made(&[("A.o", b"3"), ("B.o", b"2")], &["f x", "g y", "g y"]),
                true
            ),
            Ok(vec!["the object A.o".to_string()])
        );
        let mut c = made(&[("A.o", b"1"), ("B.o", b"2")], &["f x", "g y", "g y"]);
        c.refused = vec!["M: why".into()];
        assert_eq!(differences(&a, &c, true).unwrap().len(), 1);
        assert_eq!(differences(&c, &c, true), Ok(vec![]));
        assert!(differences(&made(&[], &["f x"]), &made(&[], &["f x"]), true).is_err());
        assert!(differences(&Made::default(), &Made::default(), false).is_err());
    }
}
