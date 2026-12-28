//! What an import allocates for each extension's state, beside stock Lean.

use std::collections::BTreeMap;
use std::path::Path;

/// An extension's entries in an import of `Lean`, and the small objects that its `addImportedFn` allocates for them, as the `lean` of the
/// toolchain `of` has it: `env_folds_of_an_import.lean` says how the lines read.
fn folds_in(of: &Path) -> BTreeMap<String, (u64, u64)> {
    let out = std::process::Command::new(of.join("bin/lean"))
        .args(["--run", "env_folds_of_an_import.lean", "Lean"])
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .env("LEAN_SYSROOT", of)
        .output()
        .expect("lean runs");
    let said = String::from_utf8(out.stdout).unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}: {err}{said}", of.display());
    let line = |l: &str| {
        let words: Vec<&str> = l.split(' ').collect();
        let [name, entries, objects, "ok"] = words[..] else {
            panic!("{l}");
        };
        let number = |s: &str| s.parse().unwrap();
        (name.to_owned(), (number(entries), number(objects)))
    };
    said.lines().map(line).collect()
}

/// spec 002 FR34: the state that an import makes for an extension, entry by entry, is changed in place as in stock Lean, so it takes no more
/// objects. (Until Dec 27 `grind`'s theorems took two and a half times as many, the classes more than four times: a port held a second reference
/// to what it changed, so that each entry copied the way to its place, and for a class all buckets of two maps.) What the parsers among the
/// entries allocate while they're evaluated is left out: that's another matter, and slean takes twice as much there.
#[test]
fn an_import_makes_no_more_objects_than_stock_leans() {
    let toolchains = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain());
    let Some((stock, slean)) = toolchains else {
        return;
    };
    let (stock, ours) = (folds_in(&stock), folds_in(&slean));
    assert!(stock.len() > 100, "{} extensions", stock.len());
    assert_eq!(ours.len(), stock.len());
    let more: Vec<String> = stock
        .iter()
        .filter_map(|(name, &(entries, leans))| {
            let &(ours_entries, objects) = ours.get(name).unwrap_or_else(|| panic!("no {name}"));
            assert_eq!(ours_entries, entries, "{name}");
            let may = leans + leans / 10 + 16;
            (objects > may)
                .then(|| format!("{name}: {objects} for {entries} entries, stock Lean {leans}"))
        })
        .collect();
    assert!(more.is_empty(), "{}", more.join("\n"));
}
