//! The instance and simp indexes against Lean: the discrimination trees slean-db derives for an
//! environment are the ones Lean builds when it imports the same modules. The Lean scripts in
//! tests/lean print them (roots in `PersistentHashMap.foldl` order, children and values in array
//! order); the database prints the same format.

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

/// Run a dump script with Lean; returns what it wrote.
fn lean_dump(script: &str) -> String {
    let root = sysroot();
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/lean")
        .join(script);
    let out_file =
        std::env::temp_dir().join(format!("slean-db-{script}-{}.txt", std::process::id()));
    let out = std::process::Command::new(root.join("bin").join("lean"))
        .arg(&path)
        .env("PATH", root.join("bin"))
        .env("DUMP_OUT", &out_file)
        .output()
        .expect("run lean");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let s = std::fs::read_to_string(&out_file).unwrap();
    std::fs::remove_file(&out_file).unwrap();
    s
}

/// A database of the environment of a file importing `imports` (`Init` first).
fn db_for(imports: &[&str]) -> Db {
    let search = SearchPath::new(vec![sysroot().join("lib").join("lean")]);
    let roots: Vec<_> = std::iter::once("Init")
        .chain(imports.iter().copied())
        .map(mod_name)
        .collect();
    let (bytes, _) = build(&search, &roots).unwrap();
    Db::from_vec(bytes).unwrap()
}

fn assert_same(what: &str, got: &str, expected: &str) {
    if got != expected {
        let (a, b): (Vec<&str>, Vec<&str>) = (got.lines().collect(), expected.lines().collect());
        let i = a
            .iter()
            .zip(&b)
            .position(|(x, y)| x != y)
            .unwrap_or(a.len().min(b.len()));
        panic!(
            "{what}: trees differ at line {} (slean-db {} lines, Lean {} lines):\n  slean-db: {:?}\n  Lean:     {:?}",
            i + 1,
            a.len(),
            b.len(),
            a.get(i),
            b.get(i)
        );
    }
}

/// spec 017 FR31: the instance index is the tree Lean builds, node for node.
#[test]
fn instance_tree_is_leans() {
    let expected = lean_dump("DumpInstances.lean");
    let db = db_for(&["Lean.Meta.Instances"]);
    let env = db.env(&db.roots());
    let mut got = Vec::new();
    db.instances().dump(&env, &mut got).unwrap();
    assert!(expected.lines().count() > 1000);
    assert_same("instances", &String::from_utf8(got).unwrap(), &expected);
}

/// Every simp set (registered simp attributes, norm_cast's and grind's): the sets with entries
/// match Lean's trees, and the others are empty in Lean.
/// spec 017 FR31: every simp set's index is the tree Lean builds.
#[test]
fn simp_trees_are_leans() {
    let expected = lean_dump("DumpSimp.lean");
    let db = db_for(&[
        "Lean.Meta.Tactic.Simp",
        "Lean.Meta.Tactic.NormCast",
        "Lean.Meta.Tactic.Grind",
    ]);
    let env = db.env(&db.roots());
    let simp = db.simp();
    let mut sections = expected.split("SET ").skip(1);
    let mut compared = 0;
    for sec in &mut sections {
        let name = sec.lines().next().unwrap();
        let body = &sec[name.len() + 1..];
        match simp.set(name) {
            Some(s) => {
                let mut got = Vec::new();
                simp.dump(s, &env, &mut got).unwrap();
                assert_same(name, &String::from_utf8(got).unwrap(), body);
                compared += 1;
            }
            None => assert_eq!(
                body, "PRE\nPOST\n",
                "{name} has entries in Lean but not in the database"
            ),
        }
    }
    assert!(compared >= 10, "only {compared} simp sets compared");
    assert_eq!(
        compared,
        simp.sets.len(),
        "the database has sets Lean did not print"
    );
}

/// spec 003 FR18 (perf-sat's fuzzing): a database whose module record claims imports past the
/// imports table is refused by `Db::validate`, which read them unchecked and panicked ("range end
/// index 524288 out of range").
#[test]
fn a_module_record_past_the_imports_table_is_refused() {
    let search = SearchPath::new(vec![sysroot().join("lib").join("lean")]);
    let (bytes, _) = build(&search, &[mod_name("Init.Prelude")]).unwrap();
    let db = Db::from_vec(bytes.clone()).unwrap();
    db.validate().unwrap();
    // The module record, found by its bytes: its imports moved far past the table.
    let r = db.modules()[0];
    let rec: Vec<u8> = [
        r.name,
        r.imports_off,
        r.imports_len,
        r.consts_off,
        r.consts_len,
        r.flags,
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();
    let at = bytes
        .windows(rec.len())
        .position(|w| w == rec)
        .expect("the module record");
    let mut bad = bytes;
    bad[at + 4..at + 8].copy_from_slice(&0x4_0000u32.to_le_bytes());
    let err = Db::from_vec(bad).and_then(|db| db.validate());
    let err = err.err().expect("refused").to_string();
    assert!(err.contains("past the imports table"), "{err}");
}
