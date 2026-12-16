//! `cargo xtask bootstrap` (spec 002 FR31): whether slean bootstraps with no stage0. B0 (slean
//! with no Lean-generated C and no IR compiled from the release) builds Lean's library from source
//! with no module file of the release in sight; B1 (slean whose cold tail is compiled from that
//! library's IR) builds the library again; and the two libraries are the same. Each step either
//! runs or names the piece it is missing, and the command fails unless every step ran and the
//! libraries agree.

use crate::util::{self, Args};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  bootstrap [--out DIR] [--b0 TOOLCHAIN] [--library-src DIR] [--lean-version V] [--jobs N]
      spec 002 FR31: the stage0-free bootstrap end to end, naming the first missing piece:
      (1) B0, slean with no Lean-generated C and no IR compiled from the release, built with
      `xtask slean` then `xtask link-check --init-std --b0` (spec 002 FR30's run-time resolver);
      --b0 DIR names a toolchain to stand in for it instead, reported as missing; (2) B0 builds Lean's library from
      source (--library-src, default the version's pinned sources) in a copy of its toolchain whose
      lib/lean holds no module file; (3) B1, `xtask slean --cold-tail --cold-tail-ir-from` that
      library (rebuilding target/slean-toolchain); (4) B1 builds the library again in a copy of its
      toolchain with no module file, each module's .slean the same as step 2's. Works in DIR
      (default target/bootstrap); fails unless every step ran and the libraries agree. Two builds
      agree when each module's .slean is the same or holds the same module but for theorem proofs
      (spec 001 DEC-7). --compare A B compares two builds' lib/lean only.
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
        &[
            "out",
            "b0",
            "library-src",
            "lean-version",
            "jobs",
            "compare",
        ],
    )?;
    args.check(&[
        "out",
        "b0",
        "library-src",
        "lean-version",
        "jobs",
        "compare",
    ])?;
    // --compare A B: only the fixpoint's comparison, of two library builds' lib/lean.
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
    let mut steps: Vec<(&str, Step)> = Vec::new();

    // (1) B0: slean linked with no Init/Std C and no cold tail, its unported Init/Std functions
    // resolved at run time from IR (spec 002 FR30's resolver: `xtask link-check --init-std --b0`,
    // perf-jit's). `--b0 DIR` names a toolchain to stand in for it instead.
    let b0 = match args.value("b0") {
        Some(d) => {
            let d = PathBuf::from(d);
            steps.push((
                "B0",
                Step::Missing(format!(
                    "a B0 of this tree (`xtask link-check --init-std --b0`): stood in for by {}",
                    d.display()
                )),
            ));
            d
        }
        None => match build_b0(&root, &out, util::jobs(&args)) {
            Ok(d) => {
                steps.push((
                    "B0",
                    Step::Ran(format!(
                        "slean with no Init/Std C and no cold tail ({})",
                        d.display()
                    )),
                ));
                d
            }
            Err(e) => {
                steps.push(("B0", Step::Failed(e)));
                return report(&steps);
            }
        },
    };
    if !b0.join("bin/lean").is_file() {
        return Err(format!("bootstrap: {}: no bin/lean", b0.display()));
    }
    // (1b) The closure, measured: B0 builds the library with the release's IR as its resolver's
    // fallback (`SLEAN_INTERNAL_B0_IR`, never imports) and logs every symbol it resolves or fills
    // (`SLEAN_LOG=b0-resolve=`); those first needed before their module's `.slean` was written are
    // what the lanes still owe (functions and data alike, `xtask link-check --hits --built`).
    if args.value("b0").is_none() {
        steps.push(("closure", measure_closure(&root, &out, &b0, &src, minor)?));
    }

    // (2) The library from source, by B0, with no module file of the release in its lib/lean.
    let tc = out.join("toolchain");
    let skipped = empty_toolchain(&b0, &tc)?;
    eprintln!(
        "bootstrap: {} copied without its {skipped} module files",
        tc.display()
    );
    let first = out.join("library-1");
    let library = match crate::library_src::build_and_install(&tc, &src, &first, &[]) {
        Ok(b) => {
            let s = format!(
                "{} modules built from {} in {:.0} s, no release module file in sight",
                b.modules,
                src.display(),
                b.seconds
            );
            steps.push(("library", Step::Ran(s)));
            true
        }
        Err(e) => {
            steps.push(("library", Step::Failed(e)));
            false
        }
    };

    // (3) B1: slean whose cold tail is compiled from that library's IR (its `.slean` files, read
    // through slean-ir's `slean_ir_dir`), linked by `xtask slean` into target/slean-toolchain.
    let built = first.join("build/lib/lean");
    let mut b1: Option<PathBuf> = None;
    if library {
        let log = out.join("b1.log");
        let file = std::fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let status =
            std::process::Command::new(std::env::current_exe().map_err(|e| format!("xtask: {e}"))?)
                .args(["slean", "--jobs", &util::jobs(&args).to_string()])
                .args(["--cold-tail", "--cold-tail-ir-from"])
                .arg(&built)
                .current_dir(&root)
                .stdout(file.try_clone().map_err(|e| e.to_string())?)
                .stderr(file)
                .status()
                .map_err(|e| format!("xtask slean: {e}"))?;
        if status.success() {
            let tc1 = out.join("toolchain-b1");
            empty_toolchain(&root.join("target/slean-toolchain"), &tc1)?;
            steps.push((
                "B1",
                Step::Ran(format!(
                    "the cold tail compiled from {} ({})",
                    built.display(),
                    tc1.display()
                )),
            ));
            b1 = Some(tc1);
        } else {
            steps.push((
                "B1",
                Step::Failed(format!(
                    "`xtask slean --cold-tail --cold-tail-ir-from {}` ({status}; {})",
                    built.display(),
                    log.display()
                )),
            ));
        }
    }

    // (4) The library again, by B1 in its own toolchain with no module file (by B0's toolchain,
    // which holds the first library, when B1 could not be built), each module's `.slean` the same
    // as the first build's.
    if library {
        let second = out.join("library-2");
        let by = b1.as_deref().unwrap_or(&tc);
        let who = if b1.is_some() { "B1" } else { "B0" };
        match crate::library_src::build_and_install(by, &src, &second, &[]) {
            Ok(_) => {
                let c = compare_libraries(&built, &second.join("build/lib/lean"))?;
                steps.push((
                    "fixpoint",
                    if c.differ.is_empty() && c.only_first.is_empty() && c.only_second.is_empty() {
                        Step::Ran(format!("{who}'s library: {}", c.describe()))
                    } else {
                        Step::Failed(format!("{who}'s library: {}", c.describe()))
                    },
                ));
            }
            Err(e) => steps.push(("fixpoint", Step::Failed(format!("{who}'s library: {e}")))),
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

/// `xtask bootstrap`'s step 1b (see `run`): the declarations B0 needed before their module was
/// built, measured on a library build whose resolver falls back on the release's IR.
fn measure_closure(
    root: &Path,
    out: &Path,
    b0: &Path,
    src: &Path,
    minor: slean_version::LeanMinor,
) -> Result<Step, String> {
    let Some(release) = crate::stdlib::official_toolchain_for(minor) else {
        return Ok(Step::Missing(
            "the release's toolchain, whose IR the measuring build falls back on".into(),
        ));
    };
    let tc = out.join("toolchain-measure");
    empty_toolchain(b0, &tc)?;
    let log = out.join("b0-resolve");
    let _ = std::fs::remove_file(&log);
    let lib0 = out.join("library-0");
    let env = [
        (
            "SLEAN_INTERNAL_B0_IR",
            release.join("lib/lean").into_os_string(),
        ),
        ("SLEAN_LOG", format!("b0-resolve={}", log.display()).into()),
    ];
    if let Err(e) = crate::library_src::build_and_install(&tc, src, &lib0, &env) {
        return Ok(Step::Failed(format!(
            "B0 could not build the library even with the release's IR to fall back on: {e}"
        )));
    }
    let built = lib0.join("build/lib/lean");
    let status =
        std::process::Command::new(std::env::current_exe().map_err(|e| format!("xtask: {e}"))?)
            .args(["link-check", "--hits"])
            .arg(&log)
            .arg("--built")
            .arg(&built)
            .current_dir(root)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map_err(|e| format!("xtask link-check: {e}"))?;
    if !status.success() {
        return Ok(Step::Failed(format!(
            "`xtask link-check --hits {}` ({status})",
            log.display()
        )));
    }
    let tsv = root.join("target/link-check/bootstrap.tsv");
    let rows: Vec<String> = std::fs::read_to_string(&tsv)
        .map_err(|e| format!("{}: {e}", tsv.display()))?
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| l.split('\t').skip(1).collect::<Vec<_>>().join(" "))
        .collect();
    Ok(if rows.is_empty() {
        Step::Ran("no declaration is needed before its module is built".into())
    } else {
        Step::Missing(format!(
            "{} declarations needed before their module is built, functions and data ({}{}; all in {})",
            rows.len(),
            rows.iter().take(8).cloned().collect::<Vec<_>>().join(", "),
            if rows.len() > 8 { ", ..." } else { "" },
            tsv.display()
        ))
    })
}

/// Builds B0 at `<out>/b0`: `xtask slean`, then `xtask link-check --init-std --b0 <out>/b0`, which
/// relinks that build's `lean` with no Init/Std C and no cold tail (spec 002 FR30). Its link command
/// comes from `cargo rustc --print=link-args`, which prints nothing for a fresh slean-cli, so
/// slean-cli's main file is touched first.
fn build_b0(root: &Path, out: &Path, jobs: usize) -> Result<PathBuf, String> {
    let xtask = std::env::current_exe().map_err(|e| format!("xtask: {e}"))?;
    let run = |args: &[&str], log: &Path| -> Result<(), String> {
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
    };
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    run(
        &["slean", "--jobs", &jobs.to_string()],
        &out.join("b0-slean.log"),
    )?;
    let main = root.join("crates/slean-cli/src/main.rs");
    std::fs::File::options()
        .append(true)
        .open(&main)
        .and_then(|f| f.set_modified(std::time::SystemTime::now()))
        .map_err(|e| format!("{}: {e}", main.display()))?;
    let dir = out.join("b0");
    let d = dir.to_string_lossy().into_owned();
    run(
        &["link-check", "--init-std", "--b0", &d],
        &out.join("b0.log"),
    )?;
    Ok(dir)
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
