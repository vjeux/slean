//! `cargo xtask bootstrap` (spec 002 FR31): whether slean bootstraps with no stage0. B0 (slean
//! with no Lean-generated C and no IR compiled from the release) builds Lean's library from source
//! with no module file of the release in sight; B1 (slean whose cold tail is compiled from that
//! library's IR) builds the library again; and the two libraries are the same. Each step either
//! runs or names the piece it is missing, and the command fails unless every step ran and the
//! libraries agree.

use crate::util::{self, Args};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  bootstrap [--out DIR] [--b0 TOOLCHAIN] [--library-src DIR] [--lean-version V]
      spec 002 FR31: the stage0-free bootstrap end to end, naming the first missing piece:
      (1) B0, slean with no Lean-generated C and no IR compiled from the release (spec 002 FR30's
      run-time resolver); until it exists, --b0 names the toolchain to use instead (default
      target/slean-toolchain), reported as not stage0-free; (2) B0 builds Lean's library from
      source (--library-src, default the version's pinned sources) in a copy of its toolchain whose
      lib/lean holds no module file; (3) B1, slean whose cold tail is compiled from that library's
      IR; (4) the library built again by the toolchain holding step 2's, each module's .slean the
      same as step 2's. Works in DIR (default target/bootstrap); fails unless every step ran and
      the libraries agree.
";

/// A step's outcome, for the report.
#[derive(Debug, PartialEq)]
enum Step {
    Ran(String),
    Missing(String),
    Failed(String),
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["out", "b0", "library-src", "lean-version"])?;
    args.check(&["out", "b0", "library-src", "lean-version"])?;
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

    // (1) B0. The run-time resolver (spec 002 FR30, `slean_ir::jit::shim::resolve_symbol`) is what
    // lets a plain `cargo build -p slean-cli` link with neither Init's and Std's C nor a cold tail
    // compiled from the release's IR.
    let b0 = args
        .value("b0")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("target/slean-toolchain"));
    if !b0.join("bin/lean").is_file() {
        return Err(format!(
            "bootstrap: {}: no bin/lean (build it with `cargo xtask slean`, or pass --b0)",
            b0.display()
        ));
    }
    steps.push((
        "B0",
        Step::Missing(format!(
            "spec 002 FR30's run-time resolver (`slean_ir::jit::shim::resolve_symbol`), for a slean \
             linked with no Init/Std C and no IR compiled from the release; stood in for by {}",
            b0.display()
        )),
    ));

    // (2) The library from source, by B0, with no module file of the release in its lib/lean.
    let tc = out.join("toolchain");
    let skipped = empty_toolchain(&b0, &tc)?;
    eprintln!(
        "bootstrap: {} copied without its {skipped} module files",
        tc.display()
    );
    let first = out.join("library-1");
    let library = match crate::library_src::build_and_install(&tc, &src, &first) {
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

    // (3) B1: the cold tail compiled from that library's IR (`xtask cold-tail` reads each module's
    // `.ir`; the library slean builds writes `.slean`, spec 038).
    let built = first.join("build/lib/lean");
    if library && built.join("Init.ir").is_file() {
        steps.push((
            "B1",
            Step::Missing(
                "`xtask slean --cold-tail` taking its IR from the library just built".into(),
            ),
        ));
    } else if library {
        steps.push((
            "B1",
            Step::Missing(format!(
                "IR the cold tail can read in the library slean built ({} has `.slean` files and no \
                 `.ir`; `xtask cold-tail` compiles from `<lib>/<Module>.ir`)",
                built.display()
            )),
        ));
    }

    // (4) The library again, by the toolchain holding the first (B0's, until B1 exists), each
    // module's `.slean` the same as the first build's.
    if library {
        let second = out.join("library-2");
        match crate::library_src::build_and_install(&tc, &src, &second) {
            Ok(_) => {
                let c = compare_libraries(&built, &second.join("build/lib/lean"))?;
                steps.push((
                    "fixpoint",
                    if c.differ.is_empty() && c.only_first.is_empty() && c.only_second.is_empty() {
                        Step::Ran(format!("{} modules' .slean identical", c.same))
                    } else {
                        Step::Failed(c.describe())
                    },
                ));
            }
            Err(e) => steps.push(("fixpoint", Step::Failed(e))),
        }
    }

    let mut ok = true;
    for (name, step) in &steps {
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
                std::os::unix::fs::symlink(&target, &dst).map_err(|e| io(&dst, e))?;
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
struct Comparison {
    same: usize,
    differ: Vec<String>,
    only_first: Vec<String>,
    only_second: Vec<String>,
}

impl Comparison {
    fn describe(&self) -> String {
        let few = |v: &[String]| v.iter().take(10).cloned().collect::<Vec<_>>().join(", ");
        let mut parts = vec![format!("{} modules identical", self.same)];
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
fn compare_libraries(a: &Path, b: &Path) -> Result<Comparison, String> {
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
            c.differ.push(name(p));
        }
    }
    c.only_second = fb.difference(&fa).map(name).collect();
    Ok(c)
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
        std::os::unix::fs::symlink("lean", from.join("bin/lake")).unwrap();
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
                differ: vec!["Init.Core".into()],
                only_first: vec!["Init.Only".into()],
                only_second: vec!["Std.New".into()],
            }
        );
        assert!(c.describe().contains("1 differ (Init.Core)"));
        let _ = std::fs::remove_dir_all(&root);
    }
}
