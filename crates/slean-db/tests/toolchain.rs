//! Build a database from the reference toolchain's .olean files and check it against them.

use slean_db::{Db, build};
use slean_olean::closure::{SearchPath, mod_name};
use slean_olean::decode::ConstantInfo;
use slean_term::Terms;
use std::path::PathBuf;

fn lib_lean() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    let lib = root.join("lib").join("lean");
    assert!(
        lib.join("Init.olean").is_file(),
        "no Init.olean in {}",
        lib.display()
    );
    lib
}

/// spec 018 FR1: the module order of an environment is Lean's (Init.Prelude first, the root last).
#[test]
fn build_open_and_look_up() {
    let search = SearchPath::new(vec![lib_lean()]);
    let (bytes, stats) = build(&search, &[mod_name("Init.Core")]).unwrap();
    assert!(stats.modules > 5 && stats.proofs > 100, "{stats:?}");
    let db = Db::from_vec(bytes).unwrap();
    db.validate().unwrap();
    assert_eq!(db.module_name(db.roots()[0]), "Init.Core");
    // Module order: Init.Prelude first, the root last.
    let env = db.env(&db.roots());
    assert_eq!(db.module_name(env.order[0]), "Init.Prelude");
    assert_eq!(db.module_name(*env.order.last().unwrap()), "Init.Core");

    let nat = db.name_id("Nat").unwrap();
    let c = env.find(&db, nat).unwrap().unwrap();
    match db.constant(c).unwrap() {
        ConstantInfo::Induct { ctors, .. } => {
            let names: Vec<String> = ctors
                .iter()
                .map(|n| db.terms().name_to_string(*n))
                .collect();
            assert_eq!(names, ["Nat.zero", "Nat.succ"]);
        }
        other => panic!("Nat is {}", other.kind_str()),
    }

    // A theorem: its private version resolves, and its proof decodes into an overlay.
    let thm = db.name_id("Nat.lt_irrefl").unwrap();
    let recs = db.records_named(thm);
    let c = env.find(&db, thm).unwrap().unwrap();
    assert!(recs.contains(&c));
    let mut local = db.terms().local();
    let proof = db.load_proof(c, &mut local).unwrap();
    assert!(!proof.is_none());
    assert!(db.name_id("Not.A.Name.Anywhere").is_none());
}
