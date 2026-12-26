//! slean_lean::env::import_needs: what an import takes of the modules that it comes to, as stock Lean has it.

use crate::env_pack_read::{WALKS, core_pack_of, module};
use lean_types::lean::environment::OLeanLevel;
use slean_lean::env::import_needs::{Asks, Takes};
use slean_olean_abi::reader::Imported;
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

/// spec 017 FR58, FR65: the walk that builds a pack's modules ahead of an import says of each what stock Lean's import takes of it, so
/// that nothing is built that isn't read. (Until Dec 25 it took the data of every module that it reached: of the 1,652 of Lean's own
/// that a module of Mathlib reaches, 354 are wanted for their code alone.)
#[test]
fn what_is_built_ahead_is_what_stock_leans_import_takes() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let stock = taken_by(&stock);
    let modules: BTreeSet<&str> = stock.iter().map(|l| l.split(' ').nth(4).unwrap()).collect();
    assert!(modules.len() > 50, "{modules:?}");
    let dir = std::env::temp_dir().join(format!("slean-import-needs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let files: Vec<(&str, String)> = modules.iter().map(|m| (*m, m.replace('.', "/"))).collect();
    let files: Vec<(&str, &str)> = files.iter().map(|(m, f)| (*m, f.as_str())).collect();
    let pack = core_pack_of(&dir, &files).unwrap();
    let _turn = WALKS.lock().unwrap_or_else(|e| e.into_inner());
    let mut ahead = BTreeSet::new();
    for (name, level) in [
        ("exported", OLeanLevel::Exported),
        ("server", OLeanLevel::Server),
        ("private", OLeanLevel::Private),
    ] {
        for flags in 0..8u8 {
            let [signatures, all, meta] = [4, 2, 1].map(|bit| flags & bit != 0);
            let import = Imported {
                module: module(ROOT),
                import_all: all,
                is_exported: false,
                is_meta: meta,
            };
            let kind = format!("{name} {signatures} {all} {meta}");
            ahead.extend(built_ahead(
                &pack,
                &import,
                Asks { level, signatures },
                &kind,
            ));
        }
    }
    assert_eq!(ahead, stock);
    slean_lean::env::pack_read::release_open();
    let _ = std::fs::remove_dir_all(&dir);
}

/// What the walk ahead of an import says of each module of the pack at `pack`, in lines that begin with `kind`.
fn built_ahead(pack: &Path, import: &Imported, asks: Asks, kind: &str) -> BTreeSet<String> {
    use slean_lean::env::pack_read::{held_by_packs, open_pack};
    let mut lines = BTreeSet::new();
    crate::env_fs_view::in_session(|| {
        let opened = open_pack(pack).unwrap_or_else(|_| panic!("the pack"));
        let find = |m: &lean_types::init::prelude::Name| {
            let row = slean_pack::held::row_of(&opened, &lean_types::names::kept(m));
            Ok(row.map(|row| (pack.to_path_buf(), row)))
        };
        let imports = std::slice::from_ref(import);
        let held = held_by_packs(imports, Takes::at_first(false), asks, &find);
        let held = held.unwrap_or_else(|_| panic!("the pack holds them"));
        let names = slean_pack::adapter::module_names(&opened).unwrap();
        for (w, takes) in held {
            let [data, code] = takes.parts(asks).map(|n| n > 0);
            let name = &names[w.row() as usize];
            lines.insert(format!("{kind} {name} {} {data} {code}", takes.all));
        }
    });
    lines
}
