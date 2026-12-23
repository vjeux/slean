//! `cargo xtask core-modules`: a toolchain whose Lean library was built from source (spec 004
//! FR31, `xtask slean --library-from-source`) checked module by module (spec 040 FR63): each of
//! the stock release's core modules against the toolchain's own `.slean`, compared as modules
//! (`slean_olean::equiv`, spec 001 DEC-8), and with `--against`, two such toolchains' `.slean`
//! files byte for byte (the CDN's Mathlib deltas sit on the core's bytes, so its builds must be
//! deterministic).

use crate::util::{self, Args};
use rayon::prelude::*;
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  core-modules --toolchain DIR [--reference DIR] [--against DIR] [--json FILE]
      A toolchain whose library was built from source (`xtask slean --library-from-source`)
      checked module by module (spec 040 FR63): every core module of the stock release
      (--reference, default stock Lean's) against the toolchain's own `.slean`, as modules
      (`slean_olean::equiv`: the same declarations but for theorem proofs); with --against,
      the `.slean` files of two such toolchains byte for byte (determinism). Exits 1 on any
      missing, extra or different module.
";

/// One module's verdict against the stock release.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
pub enum Verdict {
    /// The same module (`proofs` theorem proofs differ, spec 001 DEC-7).
    Equivalent { proofs: usize },
    /// Not the same module: the first difference.
    Differs(String),
    /// The stock release has it; the toolchain has no `.slean` for it.
    Missing,
}

/// The stock release's core modules under `lib` (`lib/lean`): each `.olean`'s module name and
/// path, sorted (`.olean.server` and `.olean.private` are parts of the module, not modules).
pub fn stock_modules(lib: &Path) -> Vec<(String, PathBuf)> {
    let mut files = Vec::new();
    util::walk(lib, &mut files);
    let mut out: Vec<(String, PathBuf)> = files
        .into_iter()
        .filter(|f| f.extension().is_some_and(|e| e == "olean"))
        .filter_map(|f| {
            let rel = f.strip_prefix(lib).ok()?.with_extension("");
            let name = rel.to_string_lossy().replace(['/', '\\'], ".");
            Some((name, f))
        })
        .collect();
    out.sort();
    out
}

/// The toolchain's own module files under `lib`, by module name.
pub fn slean_modules(lib: &Path) -> std::collections::BTreeMap<String, PathBuf> {
    let mut files = Vec::new();
    util::walk(lib, &mut files);
    files
        .into_iter()
        .filter(|f| f.extension().is_some_and(|e| e == "slean"))
        .filter_map(|f| {
            let rel = f.strip_prefix(lib).ok()?.with_extension("");
            let name = rel.to_string_lossy().replace(['/', '\\'], ".");
            // A hidden file (an earlier slean's `.store.slean`) is no module.
            (!name.starts_with('.') && !name.is_empty()).then_some((name, f))
        })
        .collect()
}

/// The modules of the pack `core`, their files written under `to`, by module name: each one's `.olean`.
fn unpacked(core: &Path, to: &Path) -> Result<std::collections::BTreeMap<String, PathBuf>, String> {
    let at = |e: &dyn std::fmt::Display| format!("{}: {e}", core.display());
    let pack = slean_pack::adapter::open_mapped(core).ok_or_else(|| at(&"no pack"))?;
    let names = slean_pack::adapter::module_names(&pack).map_err(|e| at(&e))?;
    let mut dirs = std::collections::BTreeSet::new();
    let mut failed: Option<std::io::Error> = None;
    // (one decoding of the pack's tables serves them all)
    slean_pack::adapter::for_each_module_file(&pack, |info, bytes| {
        let suffix = slean_pack::adapter::part_suffix(info.level).unwrap_or(".unknown");
        let name = &names[info.module as usize];
        let file = slean_base::modname::path(to, name, suffix.trim_start_matches('.'));
        let dir = file.parent().unwrap_or(to);
        let made = match dirs.insert(dir.to_path_buf()) {
            true => std::fs::create_dir_all(dir),
            false => Ok(()),
        };
        if let Err(e) = made.and_then(|()| std::fs::write(&file, bytes)) {
            failed.get_or_insert(e);
        }
        Ok(())
    })
    .map_err(|e| at(&e))?;
    if let Some(e) = failed {
        return Err(format!("{}: {e}", to.display()));
    }
    let files = names.into_iter().map(|n| {
        let file = slean_base::modname::path(to, &n, "olean");
        (n, file)
    });
    Ok(files.collect())
}

/// Every stock module's verdict, with `compare` judging a pair (the stock `.olean`, the
/// toolchain's `.slean`, the module's name), and the toolchain's modules the release lacks.
pub fn check_with(
    stock: &[(String, PathBuf)],
    slean: &std::collections::BTreeMap<String, PathBuf>,
    compare: &(dyn Fn(&Path, &Path, &str) -> Result<usize, String> + Sync),
) -> (Vec<(String, Verdict)>, Vec<String>) {
    let verdicts: Vec<(String, Verdict)> = stock
        .par_iter()
        .map(|(name, olean)| {
            let v = match slean.get(name) {
                None => Verdict::Missing,
                Some(s) => match compare(olean, s, name) {
                    Ok(proofs) => Verdict::Equivalent { proofs },
                    Err(e) => Verdict::Differs(e),
                },
            };
            (name.clone(), v)
        })
        .collect();
    let known: std::collections::BTreeSet<&str> = stock.iter().map(|(n, _)| n.as_str()).collect();
    let extra = slean
        .keys()
        .filter(|n| !known.contains(n.as_str()))
        .cloned()
        .collect();
    (verdicts, extra)
}

/// The stock module at `olean` and the toolchain's `.slean`, as modules: the number of theorem
/// proofs that differ, or the first difference.
fn compare_modules(olean: &Path, slean: &Path, name: &str) -> Result<usize, String> {
    use slean_olean::image::Image;
    use slean_oracle::olean_store::ir_same;
    let x = Image::open_module(olean).map_err(|e| e.to_string())?;
    let y = match slean.extension() {
        Some(e) if e == "olean" => Image::open_module(slean).map_err(|e| e.to_string())?,
        _ => slean_image(slean, name)?,
    };
    // (its compiled code, where both have it in files of their own)
    let code = |olean: &Path| -> Option<Image> {
        let parts = ["ir.sig", "ir"].map(|e| olean.with_extension(e));
        let parts: Vec<PathBuf> = parts.into_iter().filter(|p| p.is_file()).collect();
        match parts.is_empty() {
            true => None,
            false => Image::open_chain(&parts).ok(),
        }
    };
    let code_differs = match (code(olean), code(slean)) {
        (Some(a), Some(b)) => !ir_same(&a, &b),
        (a, b) => a.is_some() != b.is_some() && slean.extension().is_some_and(|e| e == "olean"),
    };
    slean_olean::equiv::equivalent_with(&x, &y, &ir_same)
        .map(|e| e.proofs_differ.len())
        .map_err(|e| e.to_string())
        .and_then(|n| match code_differs {
            true => Err("its compiled code differs".to_string()),
            false => Ok(n),
        })
        .map_err(|e| {
            // spec 040 FR63: which names, when the names are what differs.
            match module_names(&x).zip(module_names(&y)) {
                Some((a, b)) if e.contains("names") => format!("{e}: {}", name_difference(&a, &b)),
                _ => e,
            }
        })
}

/// A module's declaration names, in its order.
fn module_names(img: &slean_olean::image::Image) -> Option<Vec<String>> {
    let m = slean_olean::module::ModuleData::read(img, img.root()).ok()?;
    m.const_names
        .iter()
        .map(|&p| img.name_string(p).ok())
        .collect()
}

/// spec 040 FR63: how two modules' declaration names differ: the names only one side has (a
/// few of each), or, when both have the same names, the first place their orders part.
pub fn name_difference(stock: &[String], ours: &[String]) -> String {
    let (a, b): (
        std::collections::BTreeSet<&String>,
        std::collections::BTreeSet<&String>,
    ) = (stock.iter().collect(), ours.iter().collect());
    let few = |v: Vec<&&String>| {
        v.iter()
            .take(4)
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (only_a, only_b): (Vec<&&String>, Vec<&&String>) =
        (a.difference(&b).collect(), b.difference(&a).collect());
    if only_a.is_empty() && only_b.is_empty() {
        return match stock.iter().zip(ours).position(|(p, q)| p != q) {
            Some(i) => format!(
                "the same {} names in another order (first at #{i}: the release's {} where this has {})",
                stock.len(),
                stock[i],
                ours[i]
            ),
            None => "the same names in the same order".into(),
        };
    }
    format!(
        "{} name(s) only in the release ({}), {} only here ({})",
        only_a.len(),
        few(only_a.clone()),
        only_b.len(),
        few(only_b.clone())
    )
}

/// The report line of a check, and whether it passed.
pub fn summary(verdicts: &[(String, Verdict)], extra: &[String]) -> (String, bool) {
    let few = |v: &[&str]| v.iter().take(8).cloned().collect::<Vec<_>>().join(", ");
    let equivalent = verdicts
        .iter()
        .filter(|(_, v)| matches!(v, Verdict::Equivalent { .. }))
        .count();
    let proofs: usize = verdicts
        .iter()
        .map(|(_, v)| match v {
            Verdict::Equivalent { proofs } => *proofs,
            _ => 0,
        })
        .sum();
    let differ: Vec<&str> = verdicts
        .iter()
        .filter(|(_, v)| matches!(v, Verdict::Differs(_)))
        .map(|(n, _)| n.as_str())
        .collect();
    let missing: Vec<&str> = verdicts
        .iter()
        .filter(|(_, v)| matches!(v, Verdict::Missing))
        .map(|(n, _)| n.as_str())
        .collect();
    let mut parts = vec![format!(
        "{equivalent}/{} modules the stock release's ({proofs} theorem proofs differ)",
        verdicts.len()
    )];
    if !differ.is_empty() {
        parts.push(format!("{} differ ({})", differ.len(), few(&differ)));
    }
    if !missing.is_empty() {
        parts.push(format!("{} missing ({})", missing.len(), few(&missing)));
    }
    if !extra.is_empty() {
        let e: Vec<&str> = extra.iter().map(String::as_str).collect();
        parts.push(format!("{} not in the release ({})", extra.len(), few(&e)));
    }
    let ok = differ.is_empty() && missing.is_empty() && extra.is_empty();
    (format!("core-modules: {}", parts.join("; ")), ok)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = ["toolchain", "reference", "against", "json"];
    let args = Args::parse(args, &flags)?;
    args.check(&flags)?;
    let toolchain = PathBuf::from(
        args.value("toolchain")
            .ok_or_else(|| format!("--toolchain is required\n\nusage:\n{USAGE}"))?,
    );
    let reference = crate::util::stock_dir(args.value("reference"))?;
    let lib = toolchain.join("lib/lean");
    let stock = stock_modules(&reference.join("lib/lean"));
    // (a toolchain holds the core library in one pack)
    let core = lib.join(slean_pack::install::CORE);
    let scratch = std::env::temp_dir().join(format!("slean-core-files-{}", std::process::id()));
    let slean = match core.is_file() {
        true => unpacked(&core, &scratch)?,
        false => slean_modules(&lib),
    };
    if slean.is_empty() {
        return Err(format!(
            "{}: no `.slean` module (a toolchain built with --library-from-source?)",
            lib.display()
        ));
    }
    let t = std::time::Instant::now();
    let (verdicts, extra) = check_with(&stock, &slean, &compare_modules);
    let _ = std::fs::remove_dir_all(&scratch);
    let (line, mut ok) = summary(&verdicts, &extra);
    println!("{line} in {} s", t.elapsed().as_secs());
    for (name, v) in &verdicts {
        if let Verdict::Differs(why) = v {
            println!("  {name}: {}", slean_oracle::slean::truncate(why, 300));
        }
    }
    if let Some(j) = args.value("json") {
        let v: Vec<serde_json::Value> = verdicts
            .iter()
            .map(|(n, v)| serde_json::json!({"module": n, "verdict": v}))
            .collect();
        let doc = serde_json::json!({"modules": v, "extra": extra, "pass": ok});
        std::fs::write(j, serde_json::to_string_pretty(&doc).unwrap_or_default())
            .map_err(|e| format!("{j}: {e}"))?;
    }
    if let Some(other) = args.value("against") {
        let c = compare_libraries(&lib, &Path::new(other).join("lib/lean"))?;
        let identical = c.equivalent == 0
            && c.differ.is_empty()
            && c.only_first.is_empty()
            && c.only_second.is_empty();
        println!(
            "core-modules: against {other}: {}{}",
            c.describe(),
            if identical {
                ": byte-identical"
            } else {
                ": NOT byte-identical"
            }
        );
        ok &= identical;
    }
    if ok {
        Ok(())
    } else {
        Err("core-modules: the toolchain's library is not the release's".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR63: a names difference says which names only one side has, or where the same
    /// names part order (positive control: identical lists).
    #[test]
    fn name_differences_are_named() {
        let v = |s: &[&str]| s.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(
            name_difference(&v(&["a", "b", "c"]), &v(&["a", "c", "b"])),
            "the same 3 names in another order (first at #1: the release's b where this has c)"
        );
        assert_eq!(
            name_difference(&v(&["a", "b._hyg.12"]), &v(&["a", "b._hyg.13"])),
            "1 name(s) only in the release (b._hyg.12), 1 only here (b._hyg.13)"
        );
        assert_eq!(
            name_difference(&v(&["a"]), &v(&["a"])),
            "the same names in the same order"
        );
    }

    /// spec 040 FR63: every stock module is judged against the toolchain's own module file
    /// (missing ones named), the toolchain's extra modules are named, and the check passes only
    /// when every module is the release's (positive control: all equivalent passes).
    #[test]
    fn core_modules_are_judged_against_the_release() {
        let root = std::env::temp_dir().join(format!("slean-core-modules-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (stock_lib, slean_lib) = (root.join("stock/lib/lean"), root.join("slean/lib/lean"));
        for f in [
            "Init.olean",
            "Init.olean.server",
            "Init/Core.olean",
            "Lean/Elab.olean",
        ] {
            let p = stock_lib.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, "o").unwrap();
        }
        for f in [
            "Init.slean",
            "Init/Core.slean",
            "Extra.slean",
            ".store.slean",
        ] {
            let p = slean_lib.join(f);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, "s").unwrap();
        }
        let stock = stock_modules(&stock_lib);
        let names: Vec<&str> = stock.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["Init", "Init.Core", "Lean.Elab"]);
        let slean = slean_modules(&slean_lib);
        assert_eq!(
            slean.keys().map(String::as_str).collect::<Vec<_>>(),
            ["Extra", "Init", "Init.Core"]
        );
        let same = |_: &Path, _: &Path, _: &str| Ok(2);
        let core_differs = |_: &Path, _: &Path, n: &str| {
            if n == "Init.Core" {
                Err("declaration x".to_string())
            } else {
                Ok(0)
            }
        };
        let (v, extra) = check_with(&stock, &slean, &core_differs);
        assert_eq!(
            v[1],
            ("Init.Core".into(), Verdict::Differs("declaration x".into()))
        );
        assert_eq!(v[2], ("Lean.Elab".into(), Verdict::Missing));
        assert_eq!(extra, ["Extra"]);
        let (line, ok) = summary(&v, &extra);
        assert!(!ok);
        assert!(
            line.contains("1 differ (Init.Core)") && line.contains("1 missing (Lean.Elab)"),
            "{line}"
        );
        let full: std::collections::BTreeMap<String, PathBuf> =
            stock.iter().map(|(n, p)| (n.clone(), p.clone())).collect();
        let (v, extra) = check_with(&stock, &full, &same);
        let (line, ok) = summary(&v, &extra);
        assert!(ok, "{line}");
        assert!(
            line.starts_with(
                "core-modules: 3/3 modules the stock release's (6 theorem proofs differ)"
            ),
            "{line}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }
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
                    eprintln!("core-modules: {} differs: {why}", name(p));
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
/// `.olean.private` parts when it has them (spec 017's part files, a module pack's).
pub(crate) fn slean_image(path: &Path, module: &str) -> Result<slean_olean::image::Image, String> {
    let held = slean_pack::held::Held::Own(path.to_path_buf());
    let files = slean_pack::held::module_files(&held, module)?;
    let mut parts = Vec::new();
    for ext in slean_pack::records::DATA_SUFFIXES {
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
mod comparison_tests {
    use super::*;

    fn scratch(tag: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-core-modules-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// The comparison of two library builds names the modules whose `.slean` differ or that only
    /// one build made.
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
