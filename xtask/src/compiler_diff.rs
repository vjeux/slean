//! `cargo xtask compiler-diff`: the compiler's output bar (spec 023 FR69). Compiles Lean modules
//! of the reference toolchain's sources with the reference `lean` and with slean, from the same
//! sources and each with the library of its own toolchain (which `cargo xtask oracle library` compares), and compares every file
//! the two runs write
//! (`.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.c`) byte for byte, but for a
//! theorem's proof (spec 001 DEC-7) and what the numbers of free variables decide (DEC-9). Where
//! the reference writes another module than it ships in its `lib/lean`, the shipped one counts, too.

use crate::util::{self, Args};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  compiler-diff [--slean <lean>] [--reference <lean>] [--module M]... [--file F.lean]... [--sample N] [--jobs N] [--out DIR]
      The compiler's output bar (spec 023 FR69): compiles Lean modules with the reference `lean`
      (default: stock Lean) and with slean (default target/slean-toolchain/bin/lean), each
      with its own toolchain's library, and compares every file the two runs write
      (.olean, .olean.server, .olean.private, .ilean, .ir, .ir.sig, .c) byte for byte; of files that
      differ, it names those that are the same module (spec 001 DEC-7) or the same code (DEC-9,
      as the oracle compares them), which are no differences. A module that differs from what
      the reference writes, but is the one it ships in lib/lean, is right, too, and named. --module
      names a module of the reference toolchain's sources (src/lean, and src/lean/lake) and --file a Lean file
      (compiled as a module of its own directory); both repeatable. With neither: a deterministic
      sample of N (default 40) modules spread over all of these (Init, Std, Lean, Lake and the programs), some of the
      compiler's own modules, and the regression inputs in ports/slean-lean/tests/compiler/diff. Fails on any
      failed compile and any difference but those that the oracle's data/differences.txt has (`compiler-diff <module>  # <section> | ...`),
      and on one of these that isn't there any more.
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

/// Where the module `module` of the toolchain has its source, below its sources `src`: Lake's have a directory of their own.
fn root_of(src: &Path, module: &str) -> PathBuf {
    match module.split('.').next() {
        Some("Lake" | "LakeMain") => src.join("lake"),
        _ => src.to_path_buf(),
    }
}

/// The modules of the toolchain's sources under `src`, sorted: Init, Std and Lean, Lake's, and the programs'.
pub(crate) fn source_modules(src: &Path) -> Result<Vec<String>, String> {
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
    let (mut out, lake) = (Vec::new(), src.join("lake"));
    walk(src, src, &mut out)?;
    walk(&lake, &lake, &mut out)?;
    // (Lake's were found twice, the first time by a name that isn't theirs)
    out.retain(|m| !m.starts_with("lake."));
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
fn compile(lean: &Path, src: &Path, module: &str, file: &Path, dir: &Path) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let output = users_command(lean)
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
/// renumbering of free variables alone), and the C only in the functions whose IR differs. Else why not.
fn same_code(reference: &Path, slean: &Path, module: &str) -> Result<(), String> {
    let file = |dir: &Path, ext: &str| dir.join(format!("{module}.{ext}"));
    let ir = |dir: &Path| {
        slean_oracle::modules::module_ir(&|n| file(dir, n).is_file(), &|n| Some(file(dir, n)))
            .unwrap_or_else(|| Err(format!("{}: no IR", dir.display())))
    };
    let c = |dir: &Path| {
        let file = file(dir, "c");
        std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))
    };
    let (x, y) = (ir(reference)?, ir(slean)?);
    slean_oracle::modules::ir_renumbered(&x, &y)
        .map_err(|e| format!("its IR against the reference's: {e}"))?;
    slean_oracle::c_equiv::equivalent(&c(reference)?, &c(slean)?, &x, &y)
        .map_err(|e| format!("its C against the reference's: {e}"))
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
            Err(e) => diffs.push(format!("{module}: {e}")),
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

/// spec 040 FR88: the section of DIFFERENCES.md for the module `module`, whose files differ by `diffs`, where the oracle's
/// `data/differences.txt` has it with all that's said of them there but their sizes, in this order, with ` & ` between two. Any other
/// difference of such a module is new.
fn known(list: &str, module: &str, diffs: &[String]) -> Option<String> {
    let entries = slean_oracle::deferred::parse(list);
    let entry = entries.get(&("compiler-diff".to_string(), module.to_string()))?;
    let (section, what) = entry.split_once(" | ")?;
    let of_sizes = |line: &&String| line.contains(" bytes, first difference at byte ");
    let said = diffs.iter().filter(|l| !of_sizes(l)).map(String::as_str);
    said.eq(what.split(" & ")).then(|| section.to_string())
}

/// What a note says of a module that is right by the shipped one.
const AS_SHIPPED: &str = "(spec 023 FR69)";

/// What is shipped of a module of the toolchain's library, by extension: all but its C.
const SHIPPED: [&str; 6] = [
    "olean",
    "olean.server",
    "olean.private",
    "ilean",
    "ir",
    "ir.sig",
];

/// Whether slean's files for `module` are those that the reference ships in `lib`, as [`compare`] compares them; `dir` is where
/// these are put under the names it goes by.
///
/// The reference's library was built by its stage 0, and where that takes something otherwise than the finished compiler does, the
/// reference writes another module now than it ships: of v4.33 to v4.35's `Lean.Elab.App`, which gives an attribute the name of a
/// constant that is no syntax kind (`stage0_kind` in slean's parser). What it ships is what everybody imports. The C isn't shipped:
/// it's written from the IR, which is.
fn is_as_shipped(lib: &Path, slean: &Path, module: &str, dir: &Path) -> Result<bool, String> {
    let shipped = lib.join(module.replace('.', "/"));
    let copy = |from: PathBuf, ext: &str| {
        let to = dir.join(format!("{module}.{ext}"));
        std::fs::copy(&from, to).map_err(|e| format!("{}: {e}", from.display()))
    };
    if !shipped.with_extension(SHIPPED[0]).is_file() {
        return Ok(false);
    }
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for ext in SHIPPED {
        let from = shipped.with_extension(ext);
        if from.is_file() {
            copy(from, ext)?;
        }
    }
    copy(slean.join(format!("{module}.c")), "c")?;
    let (diffs, _) = compare(dir, slean, module)?;
    Ok(diffs.is_empty())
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
    let reference = util::stock_program(args.value("reference"), "lean")?;
    let toolchain = reference.parent().and_then(Path::parent);
    let toolchain = toolchain.ok_or("--reference: a toolchain's bin/lean")?;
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
            let root = root_of(&src, m);
            let file = root.join(m.replace('.', "/")).with_extension("lean");
            (m.clone(), root, file)
        })
        .collect();
    let of_the_toolchain = items.len();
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
    // (2,424 modules, 176 at once: 24 GiB, before Lake's were among them)
    let jobs = util::jobs(&args, 256 * slean_oracle::room::MIB);
    eprintln!(
        "compiler-diff: {} modules, {} vs {}, {jobs} jobs",
        items.len(),
        reference.display(),
        slean.display()
    );
    let numbered: Vec<_> = items.iter().enumerate().collect();
    let results = util::par_map(
        &numbered,
        jobs,
        |(n, (m, root, file))| -> Result<(Vec<String>, Vec<String>), String> {
            let (a, b) = (out.join("reference").join(m), out.join("slean").join(m));
            compile(&reference, root, m, file, &a)?;
            compile(&slean, root, m, file, &b)?;
            let (diffs, mut notes) = compare(&a, &b, m)?;
            let shipped = out.join("shipped").join(m);
            let is_shipped = *n < of_the_toolchain;
            if diffs.is_empty() || !is_shipped || !is_as_shipped(&lib, &b, m, &shipped)? {
                return Ok((diffs, notes));
            }
            notes.push(format!(
                "the module that the reference ships, which it writes otherwise itself {AS_SHIPPED}"
            ));
            Ok((vec![], notes))
        },
    );
    let (mut same, mut failed) = (0, 0);
    let (mut differ, mut proofs, mut numbers, mut shipped) = (0, 0, 0, 0);
    let mut listed = 0;
    let list = slean_oracle::differences::LIST;
    let is_listed = |m: &str| {
        let entries = slean_oracle::deferred::parse(list);
        entries.contains_key(&("compiler-diff".to_string(), m.to_string()))
    };
    for ((m, _, _), r) in items.iter().zip(results) {
        if let Ok((_, notes)) = &r {
            for line in notes {
                println!("{m}: {line}");
            }
            let noted = |what: &str| usize::from(notes.iter().any(|n| n.contains(what)));
            proofs += noted("(spec 001 DEC-7)");
            numbers += noted("(spec 001 DEC-9)");
            shipped += noted(AS_SHIPPED);
        }
        match r.map(|(d, _)| d) {
            Ok(d) if d.is_empty() && is_listed(m) => {
                differ += 1;
                println!(
                    "{m}: listed in data/differences.txt, and it's the reference's: take it out of the list"
                );
            }
            Ok(d) if d.is_empty() => same += 1,
            Ok(d) if let Some(section) = known(list, m, &d) => {
                listed += 1;
                println!("{m}: other files, as DIFFERENCES.md says ({section})");
            }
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
        "compiler-diff: {} modules, {same} the reference's, {listed} other ones as DIFFERENCES.md says, {differ} differ, {failed} failed ({proofs} with other proofs of theorems, {numbers} with other numbers of free variables, {shipped} as shipped and not as written again)",
        items.len()
    );
    if differ + failed > 0 {
        return Err(format!("compiler-diff: {differ} differ, {failed} failed"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{SHIPPED, is_as_shipped, known, sample};

    /// spec 040 FR88: a module whose files differ as its entry says is known, whatever sizes they have; one with another difference, or
    /// with one more, isn't, nor one that no entry names.
    #[test]
    fn a_module_with_other_code_is_known_by_all_that_differs() {
        let list = "compiler-diff M  # A section | M: other code: f & M.olean: the entries of X\n";
        let of = |module: &str, lines: &[&str]| {
            let lines: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
            known(list, module, &lines)
        };
        let (size, code) = (
            "M.c: 5 vs 6 bytes, first difference at byte 2",
            "M: other code: f",
        );
        let entries = "M.olean: the entries of X";
        assert_eq!(
            of("M", &[size, code, entries]).as_deref(),
            Some("A section")
        );
        for (module, lines) in [
            ("N", &[size, code, entries][..]),
            ("M", &[size, code]),
            ("M", &[size, "M: other code: f, g", entries]),
            ("M", &[code, entries, "M.ilean: written by slean only"]),
            ("M", &[size]),
        ] {
            assert_eq!(of(module, lines), None, "{module}: {lines:?}");
        }
    }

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

    /// spec 023 FR69: a module is as shipped if each of the shipped files is slean's, whatever its C says; one that is another, one
    /// that slean doesn't write, and a module that isn't shipped are not.
    #[test]
    fn a_module_is_as_shipped_by_every_file_of_it() {
        let dir =
            std::env::temp_dir().join(format!("compiler-diff-shipped-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (lib, slean, of) = (dir.join("lib"), dir.join("slean"), dir.join("of"));
        let write = |file: std::path::PathBuf, text: &str| {
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        };
        for ext in SHIPPED {
            write(lib.join("Lean/Elab/App").with_extension(ext), ext);
            write(slean.join(format!("Lean.Elab.App.{ext}")), ext);
        }
        write(slean.join("Lean.Elab.App.c"), "its C");
        let shipped = |module: &str| is_as_shipped(&lib, &slean, module, &of).unwrap();
        assert!(shipped("Lean.Elab.App"));
        assert!(!shipped("Lean.Elab.Other"));
        for ext in SHIPPED {
            let file = slean.join(format!("Lean.Elab.App.{ext}"));
            write(file.clone(), "another");
            assert!(!shipped("Lean.Elab.App"), "{ext}");
            std::fs::remove_file(&file).unwrap();
            assert!(!shipped("Lean.Elab.App"), "without {ext}");
            write(file, ext);
        }
        assert!(shipped("Lean.Elab.App"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
