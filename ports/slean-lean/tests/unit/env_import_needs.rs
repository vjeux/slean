//! slean_lean::env::import_needs: what an import takes of the modules that it comes to, as stock Lean has it.

use std::collections::BTreeSet;
use std::path::Path;

/// It reaches modules in every way that there is: `import all`, `public import`, `import`, `meta import`.
const ROOT: &str = "Init.SizeOfLemmas";

/// What an import of [`ROOT`] takes of each module that it comes to, at each level and by each kind of import, as the `lean` of the
/// toolchain `of` has it: `env_import_needs.lean` says how the lines read.
fn taken_by(of: &Path) -> BTreeSet<String> {
    let out = std::process::Command::new(of.join("bin/lean"))
        .args(["--run", "env_import_needs.lean", ROOT])
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .env("LEAN_SYSROOT", of)
        .output()
        .expect("lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}: {err}", of.display());
    let said = String::from_utf8(out.stdout).unwrap();
    said.lines().map(str::to_owned).collect()
}

/// spec 017 FR58, FR65: an import takes of each module that it comes to what stock Lean's takes (all of it, its data, its code), at each
/// level and by each kind of import, `leanir`'s too.
#[test]
fn an_import_takes_what_stock_leans_takes() {
    let toolchains = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain());
    let Some((stock, slean)) = toolchains else {
        return;
    };
    assert_eq!(taken_by(&slean), taken_by(&stock));
}
