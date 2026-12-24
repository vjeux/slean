//! Unit tests of `slean_lean::compiler_ir::compiler::two_of_a_name`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _};
use slean_lean::compiler_ir::compiler::two_of_a_name::made_for;
use std::collections::HashSet;

/// The name of the parts `parts`, the last one first, as `names_of_functions.lean` writes them.
fn of_parts(parts: &str) -> Name {
    let parts = parts.split('\t').rev();
    parts.fold(Name::anonymous(), |n, part| match part.split_at(1) {
        ("#", number) => Name::num(n, Nat::from_u64(number.parse().expect("a number"))),
        (_, text) => Name::str(n, LString::new(text)),
    })
}

/// spec 015 FR92: in all of Lean's library no constant has a name of the compiler's, and every function that is no
/// constant has one, for a constant: what the compiler makes is told from what is declared, and what it is for is found.
#[test]
fn every_function_that_the_compiler_made_has_a_name_of_its_own() {
    use slean_rt::containers::Key as _;
    let Some(lean) = slean_test_env::stock_lean() else {
        return;
    };
    let file = std::env::temp_dir().join(format!("slean-function-names-{}", std::process::id()));
    let bin = lean.join("bin");
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path = std::env::join_paths(
        [bin.clone()]
            .into_iter()
            .chain(std::env::split_paths(&path)),
    );
    let out = std::process::Command::new(bin.join("lean"))
        .args(["--run", "names_of_functions.lean"])
        .arg(&file)
        .env("PATH", path.expect("a path"))
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .output()
        .expect("stock Lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "stock Lean: {err}");
    let names = std::fs::read_to_string(&file).expect("the names");
    let _ = std::fs::remove_file(&file);
    let of_kind = |kind: &'static str| {
        let parts = names.lines().filter_map(move |l| l.strip_prefix(kind));
        parts.map(|parts| of_parts(&parts[1..]))
    };
    let mut constants = HashSet::new();
    for c in of_kind("c") {
        assert!(made_for(&c).is_none(), "{c:?}");
        constants.insert(c.key_hash());
    }
    let mut functions = 0;
    for f in of_kind("f") {
        let of = made_for(&f).unwrap_or_else(|| panic!("{f:?} is for no function"));
        assert!(constants.contains(&of.key_hash()), "{f:?} is for {of:?}");
        functions += 1;
    }
    // (A module's data lists the functions that it exports, from Lean v4.37.0 on, and no longer all.)
    assert!(
        constants.len() > 200_000 && functions > 60_000,
        "{} {functions}",
        constants.len()
    );
}
