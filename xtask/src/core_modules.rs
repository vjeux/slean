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
      (--reference, default elan's v4.36.0) against the toolchain's own `.slean`, as modules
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
            // The toolchain's library store (`.store.slean`) is no module.
            (!name.starts_with('.') && !name.is_empty()).then_some((name, f))
        })
        .collect()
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
    let x = slean_olean::image::Image::open_module(olean).map_err(|e| e.to_string())?;
    let y = crate::bootstrap::slean_image(slean, name)?;
    slean_olean::equiv::equivalent(&x, &y)
        .map(|e| e.proofs_differ.len())
        .map_err(|e| {
            let e = e.to_string();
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
    let reference = match args.value("reference") {
        Some(r) => PathBuf::from(r),
        None => crate::stdlib::official_toolchain_for(slean_version::LeanMinor::V4_36)
            .ok_or("no stock v4.36.0 toolchain installed (pass --reference)")?,
    };
    let lib = toolchain.join("lib/lean");
    let stock = stock_modules(&reference.join("lib/lean"));
    let slean = slean_modules(&lib);
    if slean.is_empty() {
        return Err(format!(
            "{}: no `.slean` module (a toolchain built with --library-from-source?)",
            lib.display()
        ));
    }
    let t = std::time::Instant::now();
    let (verdicts, extra) = check_with(&stock, &slean, &compare_modules);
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
        let c = crate::bootstrap::compare_libraries(&lib, &Path::new(other).join("lib/lean"))?;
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
