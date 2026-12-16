//! `cargo xtask bootstrap` (spec 002 FR31): whether slean bootstraps with no stage0. slean is
//! built by cargo with no compiled Lean code of any kind (spec 002 FR28-FR30: neither C nor `.ir`
//! of Lean, Lake, Init or Std); it builds Lean's library from raw sources in a toolchain holding
//! no module file; and a second clean build reproduces every module. Each step either runs or
//! names the piece it is missing, and the command fails unless every step ran.

use crate::util::{self, Args};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  bootstrap [--out DIR] [--library-src DIR] [--lean-version V] [--jobs N] | --compare A B
      spec 002 FR31: the stage0-free bootstrap end to end, naming each missing piece: (1) slean
      built by cargo (`xtask slean`) and linked with no compiled Lean code (C or `.ir`) of Lean,
      Lake, Init or Std: `xtask link-check --init-std` must leave no symbol unresolved (else the
      count, by owner, of what Rust still reaches in compiled Lean: target/link-check/unresolved.tsv);
      (2) that slean builds Lean's library (Init, Std, Lean, Lake) from raw sources
      (--library-src, default the version's pinned sources) in a copy of its toolchain whose
      lib/lean holds no .olean, .slean or .ir file; (3) a second clean build, in another such copy,
      reproduces every module: each module's .slean the same, or the same module but for theorem
      proofs (spec 001 DEC-7, slean_olean::equiv). Works in DIR (default target/bootstrap); fails
      unless every step ran. --compare A B compares two builds' lib/lean only.
";

/// A step's outcome, for the report.
#[derive(Debug, PartialEq)]
enum Step {
    Ran(String),
    Missing(String),
    Failed(String),
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &["out", "library-src", "lean-version", "jobs", "compare"],
    )?;
    args.check(&["out", "library-src", "lean-version", "jobs", "compare"])?;
    // --compare A B: only step 3's comparison, of two library builds' lib/lean.
    if let Some(a) = args.value("compare") {
        let b = args
            .positional
            .first()
            .cloned()
            .ok_or("bootstrap: --compare A B names two directories")?;
        let c = compare_libraries(Path::new(a), Path::new(&b))?;
        eprintln!("bootstrap: {}", c.describe());
        return if c.differ.is_empty() && c.only_first.is_empty() && c.only_second.is_empty() {
            Ok(())
        } else {
            Err("bootstrap: the libraries differ".into())
        };
    }
    let root = util::repo_root();
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/bootstrap"));
    let minor = match args.value("lean-version") {
        Some(v) => slean_version::LeanMinor::parse(v)?,
        None => slean_version::LeanMinor::V4_36,
    };
    let src = match args.value("library-src") {
        Some(d) => PathBuf::from(d),
        None => crate::lean_src::ensure(minor)?.join("src"),
    };
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let jobs = util::jobs(&args).to_string();
    let mut steps: Vec<(&str, Step)> = vec![];

    // (1) slean, built by cargo, and whether it is pure Rust.
    if let Err(e) = run_xtask(&root, &["slean", "--jobs", &jobs], &out.join("slean.log")) {
        steps.push(("slean", Step::Failed(e)));
        return report(&steps);
    }
    steps.push(("pure Rust", pure_rust(&root, &out, &jobs)?));
    let tc = root.join("target/slean-toolchain");

    // (2) The library from raw sources, in a copy of the toolchain with no module file.
    let first = out.join("library-1");
    let tc1 = out.join("toolchain");
    let removed = empty_toolchain(&tc, &tc1)?;
    eprintln!(
        "bootstrap: {} copied without its {removed} module files",
        tc1.display()
    );
    let library = match crate::library_src::build_and_install(&tc1, &src, &first, &[]) {
        Ok(b) => {
            steps.push((
                "library",
                Step::Ran(format!(
                    "{} modules from {} in {:.0} s",
                    b.modules,
                    src.display(),
                    b.seconds
                )),
            ));
            true
        }
        Err(e) => {
            steps.push(("library", Step::Failed(e)));
            false
        }
    };

    // (3) A second clean build reproduces every module.
    if library {
        let second = out.join("library-2");
        let tc2 = out.join("toolchain-2");
        empty_toolchain(&tc, &tc2)?;
        match crate::library_src::build_and_install(&tc2, &src, &second, &[]) {
            Ok(_) => {
                let c = compare_libraries(
                    &first.join("build/lib/lean"),
                    &second.join("build/lib/lean"),
                )?;
                for m in &c.differ {
                    eprintln!("bootstrap: {m} differs");
                }
                steps.push((
                    "reproduced",
                    if c.differ.is_empty() && c.only_first.is_empty() && c.only_second.is_empty() {
                        Step::Ran(c.describe())
                    } else {
                        Step::Failed(c.describe())
                    },
                ));
            }
            Err(e) => steps.push(("reproduced", Step::Failed(e))),
        }
    }
    report(&steps)
}

/// Prints each step's outcome; fails unless every step ran.
fn report(steps: &[(&str, Step)]) -> Result<(), String> {
    let mut ok = true;
    for (name, step) in steps {
        match step {
            Step::Ran(s) => eprintln!("bootstrap: {name}: ran: {s}"),
            Step::Missing(s) => {
                ok = false;
                eprintln!("bootstrap: {name}: missing: {s}")
            }
            Step::Failed(s) => {
                ok = false;
                eprintln!("bootstrap: {name}: failed: {s}")
            }
        }
    }
    if ok {
        eprintln!("bootstrap: slean bootstraps with no stage0");
        Ok(())
    } else {
        Err("bootstrap: not stage0-free yet (the steps above name what is missing)".into())
    }
}

/// Runs `xtask <args>` in the repository, its output in `log`.
fn run_xtask(root: &Path, args: &[&str], log: &Path) -> Result<(), String> {
    let xtask = std::env::current_exe().map_err(|e| format!("xtask: {e}"))?;
    let file = std::fs::File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let status = std::process::Command::new(&xtask)
        .args(args)
        .current_dir(root)
        .stdout(file.try_clone().map_err(|e| e.to_string())?)
        .stderr(file)
        .status()
        .map_err(|e| format!("xtask {}: {e}", args[0]))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!(
            "`xtask {}` ({status}; {})",
            args.join(" "),
            log.display()
        ))
    }
}

/// Step 1's verdict: `xtask link-check --init-std` relinks slean with no compiled Lean code of
/// Lean, Lake, Init or Std; a clean link is pure Rust, else the unresolved count is what Rust still
/// reaches in compiled Lean, by owner. Its link command comes from `cargo rustc
/// --print=link-args`, which prints nothing for a fresh slean-cli, so its main file is touched
/// first.
fn pure_rust(root: &Path, out: &Path, jobs: &str) -> Result<Step, String> {
    let main = root.join("crates/slean-cli/src/main.rs");
    std::fs::File::options()
        .append(true)
        .open(&main)
        .and_then(|f| f.set_modified(std::time::SystemTime::now()))
        .map_err(|e| format!("{}: {e}", main.display()))?;
    let log = out.join("link-check.log");
    if let Err(e) = run_xtask(root, &["link-check", "--init-std", "--jobs", jobs], &log) {
        return Ok(Step::Failed(e));
    }
    let text = std::fs::read_to_string(&log).map_err(|e| format!("{}: {e}", log.display()))?;
    Ok(link_check_verdict(&text))
}

/// Reads `xtask link-check --init-std`'s report: a clean link, or its unresolved count and the
/// owners with the most.
fn link_check_verdict(text: &str) -> Step {
    if text.contains(": slean links without ") {
        return Step::Ran("slean links with no compiled Lean code (C or .ir)".into());
    }
    let count = text
        .lines()
        .find_map(|l| {
            let (_, rest) = l.split_once(": ")?;
            let (n, tail) = rest.split_once(' ')?;
            tail.starts_with("unresolved symbols")
                .then(|| n.to_string())
        })
        .unwrap_or_else(|| "some".into());
    let owners: Vec<String> = text
        .lines()
        .filter(|l| l.starts_with("| ") && !l.starts_with("| owner") && !l.starts_with("|---"))
        .take(5)
        .filter_map(|l| {
            let cells: Vec<&str> = l.trim_matches('|').split('|').map(str::trim).collect();
            Some(format!("{} {}", cells.first()?, cells.get(1)?))
        })
        .collect();
    Step::Missing(format!(
        "{count} symbols Rust reaches in compiled Lean ({}); all in target/link-check/unresolved.tsv",
        owners.join(", ")
    ))
}

/// Whether a file of a toolchain's `lib/lean` is a module's (what a library build makes or the
/// release ships per module), as opposed to the toolchain's own (libraries, headers, tools).
fn is_module_file(name: &str) -> bool {
    let name = name.strip_suffix(".hash").unwrap_or(name);
    [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir",
        ".ir.sig",
        ".slean",
        ".ilean",
    ]
    .iter()
    .any(|ext| name.ends_with(ext))
        || name == ".slean-library-from-source"
}

/// Recreates the toolchain `from` at `to` without its module files: regular files hard-linked
/// (copied across file systems), symbolic links kept as they are (the multi-call binary's tool
/// names point at `lean` beside them), so that the copy's `lean` finds `to` as its sysroot and no
/// module of the release. Returns how many module files it left out.
fn empty_toolchain(from: &Path, to: &Path) -> Result<usize, String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    if to.exists() {
        std::fs::remove_dir_all(to).map_err(|e| io(to, e))?;
    }
    fn go(from: &Path, to: &Path, skipped: &mut usize) -> Result<(), String> {
        let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
        std::fs::create_dir_all(to).map_err(|e| io(to, e))?;
        for entry in std::fs::read_dir(from).map_err(|e| io(from, e))? {
            let entry = entry.map_err(|e| io(from, e))?;
            let src = entry.path();
            let dst = to.join(entry.file_name());
            let ft = entry.file_type().map_err(|e| io(&src, e))?;
            if ft.is_dir() {
                go(&src, &dst, skipped)?;
            } else if ft.is_symlink() {
                let target = std::fs::read_link(&src).map_err(|e| io(&src, e))?;
                crate::util::symlink_any(&target, &dst).map_err(|e| io(&dst, e))?;
            } else if is_module_file(&entry.file_name().to_string_lossy()) {
                *skipped += 1;
            } else if std::fs::hard_link(&src, &dst).is_err() {
                std::fs::copy(&src, &dst).map_err(|e| io(&dst, e))?;
            }
        }
        Ok(())
    }
    let mut skipped = 0;
    go(from, to, &mut skipped)?;
    Ok(skipped)
}

/// Two library builds' `.slean` files, module by module.
#[derive(Debug, Default, PartialEq)]
pub(crate) struct Comparison {
    pub(crate) same: usize,
    /// Different bytes, the same module but for theorem proofs (spec 001 DEC-7).
    pub(crate) equivalent: usize,
    pub(crate) differ: Vec<String>,
    pub(crate) only_first: Vec<String>,
    pub(crate) only_second: Vec<String>,
}

impl Comparison {
    pub(crate) fn describe(&self) -> String {
        let few = |v: &[String]| v.iter().take(10).cloned().collect::<Vec<_>>().join(", ");
        let mut parts = vec![format!("{} modules identical", self.same)];
        if self.equivalent > 0 {
            parts.push(format!(
                "{} the same but for theorem proofs (spec 001 DEC-7)",
                self.equivalent
            ));
        }
        if !self.differ.is_empty() {
            parts.push(format!(
                "{} differ ({})",
                self.differ.len(),
                few(&self.differ)
            ));
        }
        if !self.only_first.is_empty() {
            parts.push(format!(
                "{} only in the first build ({})",
                self.only_first.len(),
                few(&self.only_first)
            ));
        }
        if !self.only_second.is_empty() {
            parts.push(format!(
                "{} only in the second ({})",
                self.only_second.len(),
                few(&self.only_second)
            ));
        }
        parts.join("; ")
    }
}

/// Compares the `.slean` files under `a` and `b` byte for byte, by path relative to each.
pub(crate) fn compare_libraries(a: &Path, b: &Path) -> Result<Comparison, String> {
    let sleans = |dir: &Path| -> Result<std::collections::BTreeSet<PathBuf>, String> {
        let mut files = Vec::new();
        util::walk(dir, &mut files);
        files
            .into_iter()
            .filter(|f| f.extension().is_some_and(|e| e == "slean"))
            .map(|f| {
                f.strip_prefix(dir)
                    .map(Path::to_path_buf)
                    .map_err(|e| e.to_string())
            })
            .collect()
    };
    let (fa, fb) = (sleans(a)?, sleans(b)?);
    let name = |p: &PathBuf| p.with_extension("").to_string_lossy().replace('/', ".");
    let mut c = Comparison::default();
    for p in &fa {
        if !fb.contains(p) {
            c.only_first.push(name(p));
            continue;
        }
        let read = |d: &Path| std::fs::read(d.join(p)).map_err(|e| format!("{}: {e}", p.display()));
        if read(a)? == read(b)? {
            c.same += 1;
        } else {
            match equivalent(&a.join(p), &b.join(p), &name(p)) {
                Ok(()) => c.equivalent += 1,
                Err(why) => {
                    eprintln!("bootstrap: {} differs: {why}", name(p));
                    c.differ.push(name(p));
                }
            }
        }
    }
    c.only_second = fb.difference(&fa).map(name).collect();
    Ok(c)
}

/// Whether two module files (each a module's own `.slean`) hold the same module but for theorem
/// proofs (`slean_olean::equiv`, spec 001 DEC-7); `Err` names the first difference.
fn equivalent(a: &Path, b: &Path, module: &str) -> Result<(), String> {
    let (x, y) = (slean_image(a, module)?, slean_image(b, module)?);
    slean_olean::equiv::equivalent(&x, &y)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// A module's own `.slean` as Lean's module image: its `.olean` part, and its `.olean.server` and
/// `.olean.private` parts when it has them (spec 038's part files, `slean_db::native`).
pub(crate) fn slean_image(path: &Path, module: &str) -> Result<slean_olean::image::Image, String> {
    let held = slean_db::native::Held::Own(path.to_path_buf());
    let files = slean_db::native::module_files(&held, module, &Vec::new)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut parts = Vec::new();
    for ext in slean_db::values::DATA_SUFFIXES {
        if let Some((_, bytes)) = files.iter().find(|(e, _)| *e == ext) {
            let at = PathBuf::from(format!("{}{ext}", path.with_extension("").display()));
            parts.push(
                slean_olean::image::Part::from_vec(at, bytes.clone()).map_err(|e| e.to_string())?,
            );
        }
    }
    if parts.is_empty() {
        return Err(format!("{}: no .olean part", path.display()));
    }
    slean_olean::image::Image::from_parts(parts).map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR31: step 1 reads link-check's report: a clean link is pure Rust, otherwise the
    /// count and its owners.
    #[test]
    fn the_pure_rust_step_reads_link_check() {
        assert_eq!(
            link_check_verdict(
                "link-check at 1234abcd: slean links without Lean's compiled implementation"
            ),
            Step::Ran("slean links with no compiled Lean code (C or .ir)".into())
        );
        let text = "link-check at 1234abcd: 1128 unresolved symbols without Lean's compiled implementation (585 of them ...)\n\n| owner | symbols | modules | most |\n|---|--:|--:|---|\n| frontend | 322 | 132 | Init.Prelude 36 |\n| runtime | 229 | 46 | Std.Time 26 |\n";
        assert_eq!(
            link_check_verdict(text),
            Step::Missing(
                "1128 symbols Rust reaches in compiled Lean (frontend 322, runtime 229); all in target/link-check/unresolved.tsv".into()
            )
        );
    }

    fn scratch(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-bootstrap-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 002 FR31: the toolchain the library is built with holds none of the release's module
    /// files, and keeps its own files and its tools' links to `lean`.
    #[test]
    fn the_empty_toolchain_keeps_no_module_file() {
        let root = scratch("tc");
        let from = root.join("from");
        for f in [
            "bin/lean",
            "include/lean/lean.h",
            "lib/lean/libleanshared.so",
            "lib/lean/Init.olean",
            "lib/lean/Init.ir",
            "lib/lean/Init.ilean",
            "lib/lean/Init/Prelude.slean",
            "lib/lean/Init/Prelude.ilean.hash",
            "lib/lean/Lean.olean.server",
            "lib/lean/.slean-library-from-source",
        ] {
            let p = from.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, f).unwrap();
        }
        crate::util::symlink_any(Path::new("lean"), &from.join("bin/lake")).unwrap();
        let to = root.join("to");
        assert_eq!(empty_toolchain(&from, &to).unwrap(), 7);
        assert!(to.join("bin/lean").is_file());
        assert_eq!(
            std::fs::read_link(to.join("bin/lake")).unwrap(),
            Path::new("lean")
        );
        assert!(to.join("include/lean/lean.h").is_file());
        assert!(to.join("lib/lean/libleanshared.so").is_file());
        let mut left = Vec::new();
        util::walk(&to.join("lib/lean"), &mut left);
        assert_eq!(left, vec![to.join("lib/lean/libleanshared.so")]);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 002 FR31: the fixpoint names the modules whose `.slean` differ or that only one build
    /// made.
    #[test]
    fn the_fixpoint_names_the_modules_that_differ() {
        let root = scratch("fix");
        let (a, b) = (root.join("a"), root.join("b"));
        for (d, f, text) in [
            (&a, "Init/Prelude.slean", "x"),
            (&b, "Init/Prelude.slean", "x"),
            (&a, "Init/Core.slean", "1"),
            (&b, "Init/Core.slean", "2"),
            (&a, "Init/Only.slean", "a"),
            (&b, "Std/New.slean", "b"),
            (&a, "Init/Prelude.ilean", "ignored"),
        ] {
            let p = d.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, text).unwrap();
        }
        let c = compare_libraries(&a, &b).unwrap();
        assert_eq!(
            c,
            Comparison {
                same: 1,
                equivalent: 0,
                differ: vec!["Init.Core".into()],
                only_first: vec!["Init.Only".into()],
                only_second: vec!["Std.New".into()],
            }
        );
        assert!(c.describe().contains("1 differ (Init.Core)"));
        let _ = std::fs::remove_dir_all(&root);
    }
}
