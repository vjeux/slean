//! `cargo xtask compiler-diff`: the compiler's output bar (spec 023 FR69). Compiles Lean modules
//! of the reference toolchain's sources with the reference `lean` and with slean, from the same
//! sources and the same dependency `.olean` files, and compares every file the two runs write
//! (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.c`) byte for byte, but for a
//! theorem's proof (spec 001 DEC-7) and what the numbers of free variables decide (DEC-9).

use crate::util::{self, Args};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  compiler-diff [--slean <lean>] [--reference <lean>] [--module M]... [--file F.lean]... [--sample N] [--jobs N] [--out DIR]
      The compiler's output bar (spec 023 FR69): compiles Lean modules with the reference `lean`
      (default: elan's v4.37.0, the branch's release) and with slean (default target/slean-toolchain/bin/lean), each
      with the reference's lib/lean as LEAN_PATH, and compares every file the two runs write
      (.olean, .olean.server, .olean.private, .ilean, .ir, .ir.sig, .c) byte for byte; of files that
      differ, it names those that are the same module (spec 001 DEC-7) or the same code (DEC-9,
      as the oracle compares them), which are no differences. --module
      names a module of the reference toolchain's sources (src/lean) and --file a Lean file
      (compiled as a module of its own directory); both repeatable. With neither: a deterministic
      sample of N (default 40) modules spread over Init, Std and Lean, some of the compiler's own
      modules, and the regression inputs in ports/slean-lean/tests/compiler/diff. Fails on any
      difference or failed compile.
";

/// Compiler modules always in the default sample: the code generator compiling itself.
const ALWAYS: &[&str] = &[
    "Lean.Compiler.LCNF.Basic",
    "Lean.Compiler.LCNF.Simp.Main",
    "Lean.Compiler.LCNF.ToLCNF",
    "Lean.Compiler.IR.EmitC",
];

/// Regression inputs, compiled on every default run: each holds a case a port once got wrong.
const CORPUS: &str = "ports/slean-lean/tests/compiler/diff";

/// The `.lean` files of `dir`, sorted.
fn corpus_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    out.sort();
    Ok(out)
}

/// The modules of the toolchain's sources under `src` (Init, Std and Lean), sorted.
fn source_modules(src: &Path) -> Result<Vec<String>, String> {
    fn walk(dir: &Path, src: &Path, out: &mut Vec<String>) -> Result<(), String> {
        let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for e in entries {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                walk(&p, src, out)?;
            } else if p.extension().is_some_and(|x| x == "lean") {
                let rel = p.strip_prefix(src).map_err(|e| e.to_string())?;
                out.push(rel.with_extension("").to_string_lossy().replace('/', "."));
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    for top in ["Init", "Std", "Lean"] {
        walk(&src.join(top), src, &mut out)?;
    }
    out.sort();
    Ok(out)
}

/// `n` modules spread evenly over `all` (every `all.len() / n`-th), then `ALWAYS`.
fn sample(all: &[String], n: usize) -> Vec<String> {
    let step = (all.len() / n.max(1)).max(1);
    let mut out: Vec<String> = all.iter().step_by(step).take(n).cloned().collect();
    for m in ALWAYS {
        if !out.iter().any(|x| x == m) && all.iter().any(|x| x == m) {
            out.push(m.to_string());
        }
    }
    out
}

/// Compiles `file` (module `module` under the root `src`) with `lean` into `dir`; the
/// compiler's stderr on failure.
fn compile(
    lean: &Path,
    src: &Path,
    lib: &Path,
    module: &str,
    file: &Path,
    dir: &Path,
) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let output = Command::new(lean)
        .env("LEAN_PATH", lib)
        .arg("-R")
        .arg(src)
        .arg("-o")
        .arg(dir.join(format!("{module}.olean")))
        .arg("-i")
        .arg(dir.join(format!("{module}.ilean")))
        .arg("-c")
        .arg(dir.join(format!("{module}.c")))
        .arg(file)
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{} {module}: {}\n{}",
            lean.display(),
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// Whether the C and the IR of `module` in the two directories are the same code: spec 001 DEC-9, as
/// the oracle compares a module's (its `.c` and `.ir` may differ only where its IR does, by the
/// renumbering of free variables alone). Else why not.
fn same_code(reference: &Path, slean: &Path, module: &str) -> Result<(), String> {
    let ir = |dir: &Path| {
        let file = |ext: &str| dir.join(format!("{module}.{ext}"));
        slean_oracle::modules::module_ir(&|n| file(n).is_file(), &|n| Some(file(n)))
            .unwrap_or_else(|| Err(format!("{}: no IR", dir.display())))
    };
    slean_oracle::modules::ir_renumbered(ir(reference), ir(slean))
}

/// The files each run wrote for `module`, by name: the differences between the two runs, and the
/// files that differ only in theorem proofs (spec 001 DEC-7) or by the renumbering of free
/// variables (DEC-9), which are no differences.
fn compare(
    reference: &Path,
    slean: &Path,
    module: &str,
) -> Result<(Vec<String>, Vec<String>), String> {
    let names = |dir: &Path| -> Result<std::collections::BTreeSet<String>, String> {
        Ok(std::fs::read_dir(dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect())
    };
    let (a, b) = (names(reference)?, names(slean)?);
    let mut diffs = Vec::new();
    for n in a.union(&b) {
        match (a.contains(n), b.contains(n)) {
            (true, false) => diffs.push(format!("{n}: written by the reference only")),
            (false, true) => diffs.push(format!("{n}: written by slean only")),
            _ => {
                let x = std::fs::read(reference.join(n)).map_err(|e| e.to_string())?;
                let y = std::fs::read(slean.join(n)).map_err(|e| e.to_string())?;
                if x != y {
                    let at = x
                        .iter()
                        .zip(&y)
                        .position(|(p, q)| p != q)
                        .unwrap_or(x.len().min(y.len()));
                    diffs.push(format!(
                        "{n}: {} vs {} bytes, first difference at byte {at}",
                        x.len(),
                        y.len()
                    ));
                }
            }
        }
    }
    let mut notes = Vec::new();
    // spec 001 DEC-9: C and IR that differ only by the renumbering of free variables.
    let code = |line: &String| {
        let file = line.split(':').next().unwrap_or("");
        ["c", "ir"].iter().any(|x| file == format!("{module}.{x}"))
    };
    if diffs.iter().any(code) {
        match same_code(reference, slean, module) {
            Ok(()) => {
                diffs.retain(|l| !code(l));
                notes.push(format!(
                    "{module}.c: the same code but for the numbers of free variables (spec 001 DEC-9)"
                ));
            }
            Err(e) => diffs.push(format!("{module}: its IR against the reference's: {e}")),
        }
    }
    // spec 001 DEC-7: a module whose files differ only in theorem proofs is the same module.
    let module_of = |line: &String| {
        let file = line.split(':').next().unwrap_or("").to_string();
        [".olean.server", ".olean.private", ".olean"]
            .iter()
            .find_map(|ext| file.strip_suffix(ext).map(|m| format!("{m}.olean")))
    };
    let oleans: std::collections::BTreeSet<String> = diffs.iter().filter_map(module_of).collect();
    for olean in oleans {
        let open = |dir: &Path| slean_olean::image::Image::open_module(&dir.join(&olean));
        let (Ok(x), Ok(y)) = (open(reference), open(slean)) else {
            continue;
        };
        match slean_olean::equiv::equivalent_with(&x, &y, &slean_oracle::olean_store::ir_same) {
            Ok(e) => {
                diffs.retain(|l| module_of(l).as_deref() != Some(olean.as_str()));
                notes.push(format!(
                    "{olean}: the same module but for the proofs of {} theorem(s) (spec 001 DEC-7), {} with fewer axioms",
                    e.proofs_differ.len(),
                    e.fewer_axioms.len()
                ));
            }
            Err(e) => diffs.push(format!("{olean}: {e}")),
        }
    }
    Ok((diffs, notes))
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = [
        "slean",
        "reference",
        "module",
        "file",
        "sample",
        "jobs",
        "out",
    ];
    let args = Args::parse(args, &flags)?;
    args.check(&flags)?;
    let root = util::repo_root();
    let toolchain = match args.value("reference") {
        Some(r) => PathBuf::from(r)
            .parent()
            .and_then(Path::parent)
            .map(Path::to_path_buf)
            .ok_or_else(|| format!("--reference {r}: not <toolchain>/bin/lean"))?,
        None => crate::stdlib::official_toolchain().ok_or_else(|| {
            format!(
                "no reference toolchain: install elan's Lean {} or pass --reference",
                slean_base::lean_release::TAG
            )
        })?,
    };
    let reference = toolchain.join("bin/lean");
    let slean = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain/bin/lean"));
    let src = toolchain.join("src/lean");
    let lib = toolchain.join("lib/lean");
    let named: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "module")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let mut files: Vec<PathBuf> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "file")
        .filter_map(|(_, v)| v.as_ref().map(PathBuf::from))
        .collect();
    let modules = if named.is_empty() && files.is_empty() {
        let n = args
            .value("sample")
            .and_then(|n| n.parse().ok())
            .unwrap_or(40);
        files.extend(corpus_files(&root.join(CORPUS))?);
        sample(&source_modules(&src)?, n)
    } else {
        named
    };
    // (name, root, file): the toolchain's modules under `src`, then each file as a module of its
    // own directory.
    let mut items: Vec<(String, PathBuf, PathBuf)> = modules
        .iter()
        .map(|m| {
            let file = src.join(m.replace('.', "/")).with_extension("lean");
            (m.clone(), src.clone(), file)
        })
        .collect();
    for f in files {
        let stem = f
            .file_stem()
            .ok_or_else(|| format!("{}: not a .lean file", f.display()))?
            .to_string_lossy()
            .into_owned();
        let dir = f
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."));
        items.push((stem, dir, f));
    }
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/compiler-diff"));
    let _ = std::fs::remove_dir_all(&out);
    let jobs = util::jobs(&args);
    eprintln!(
        "compiler-diff: {} modules, {} vs {}, {jobs} jobs",
        items.len(),
        reference.display(),
        slean.display()
    );
    let results = util::par_map(
        &items,
        jobs,
        |(m, root, file)| -> Result<(Vec<String>, Vec<String>), String> {
            let (a, b) = (out.join("reference").join(m), out.join("slean").join(m));
            compile(&reference, root, &lib, m, file, &a)?;
            compile(&slean, root, &lib, m, file, &b)?;
            compare(&a, &b, m)
        },
    );
    let (mut same, mut failed) = (0, 0);
    let (mut differ, mut proofs, mut numbers) = (0, 0, 0);
    for ((m, _, _), r) in items.iter().zip(results) {
        if let Ok((_, notes)) = &r {
            for line in notes {
                println!("{m}: {line}");
            }
            let noted = |what: &str| usize::from(notes.iter().any(|n| n.contains(what)));
            proofs += noted("(spec 001 DEC-7)");
            numbers += noted("(spec 001 DEC-9)");
        }
        match r.map(|(d, _)| d) {
            Ok(d) if d.is_empty() => same += 1,
            Ok(d) => {
                differ += 1;
                for line in d {
                    println!("{m}: {line}");
                }
            }
            Err(e) => {
                failed += 1;
                println!("{m}: failed: {e}");
            }
        }
    }
    println!(
        "compiler-diff: {} modules, {same} the reference's, {differ} differ, {failed} failed ({proofs} with other proofs of theorems, {numbers} with other numbers of free variables)",
        items.len()
    );
    if differ + failed > 0 {
        return Err(format!("compiler-diff: {differ} differ, {failed} failed"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::sample;

    /// spec 023 FR69: the default corpus spreads over the sources and keeps the compiler's own
    /// modules.
    #[test]
    fn sample_spreads_and_keeps_the_compiler() {
        let all: Vec<String> = (0..100)
            .map(|i| format!("Init.M{i:03}"))
            .chain(["Lean.Compiler.LCNF.Basic".to_string()])
            .collect();
        let s = sample(&all, 10);
        assert_eq!(s.len(), 11);
        assert_eq!(s[1], "Init.M010");
        assert!(s.iter().any(|m| m == "Lean.Compiler.LCNF.Basic"));
    }
}
