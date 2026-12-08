//! The instance index against Lean: the discrimination tree slean-db derives for an environment
//! is the one Lean builds when it imports the same modules (tests/lean/DumpInstances.lean prints
//! it: roots in `PersistentHashMap.foldl` order, children and values in array order).

use slean_db::{Db, build};
use slean_olean::closure::{SearchPath, mod_name};
use std::path::PathBuf;

fn sysroot() -> PathBuf {
    match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    }
}

#[test]
fn instance_tree_is_leans() {
    let root = sysroot();
    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/lean/DumpInstances.lean");
    let out = std::process::Command::new(root.join("bin").join("lean"))
        .arg(&script)
        .env("PATH", root.join("bin"))
        .output()
        .expect("run lean");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let expected = String::from_utf8(out.stdout).unwrap();

    // The script's environment: `Init` (implicit), then its import.
    let search = SearchPath::new(vec![root.join("lib").join("lean")]);
    let roots = [mod_name("Init"), mod_name("Lean.Meta.Instances")];
    let (bytes, _) = build(&search, &roots).unwrap();
    let db = Db::from_vec(bytes).unwrap();
    let env = db.env(&db.roots());
    let mut got = Vec::new();
    db.instances().dump(&env, &mut got).unwrap();
    let got = String::from_utf8(got).unwrap();
    assert!(expected.lines().count() > 1000);
    if got != expected {
        let (a, b): (Vec<&str>, Vec<&str>) = (got.lines().collect(), expected.lines().collect());
        let i = a
            .iter()
            .zip(&b)
            .position(|(x, y)| x != y)
            .unwrap_or(a.len().min(b.len()));
        panic!(
            "instance trees differ at line {} (slean-db {} lines, Lean {} lines):\n  slean-db: {:?}\n  Lean:     {:?}",
            i + 1,
            a.len(),
            b.len(),
            a.get(i),
            b.get(i)
        );
    }
}
