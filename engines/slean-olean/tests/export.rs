//! `slean export` against the toolchain's `leanexport`: byte-identical NDJSON, for a whole
//! environment (constants in `env.constants.toList` order) and for named constants.

use slean_olean::closure::{SearchPath, mod_name};
use slean_olean::export::{Options, export, load};
use slean_term::{NameId, TermsMut};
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

fn leanexport(args: &[&str]) -> Vec<u8> {
    let root = sysroot();
    let out = std::process::Command::new(root.join("bin").join("leanexport"))
        .args(args)
        .env("PATH", root.join("bin"))
        .output()
        .expect("run leanexport");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

fn slean_export(modules: &[&str], constants: Option<&[&str]>) -> Vec<u8> {
    let search = SearchPath::new(vec![sysroot().join("lib").join("lean")]);
    let modules: Vec<_> = modules.iter().map(|m| mod_name(m)).collect();
    let env = load(&search, &modules).unwrap();
    let ids: Option<Vec<NameId>> = constants.map(|cs| {
        let mut local = env.store.local();
        cs.iter()
            .map(|c| {
                let n = local.mk_name_from_dotted(c);
                assert!(!n.is_local(), "{c} is not in the environment");
                n
            })
            .collect()
    });
    let mut out = Vec::new();
    // Deep terms recurse deeply.
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                export(&env, ids.as_deref(), Options::default(), &mut out).unwrap()
            })
            .unwrap()
            .join()
            .unwrap()
    });
    out
}

fn assert_same(got: &[u8], expected: &[u8]) {
    if got != expected {
        let (a, b) = (
            String::from_utf8_lossy(got),
            String::from_utf8_lossy(expected),
        );
        let i = a
            .lines()
            .zip(b.lines())
            .position(|(x, y)| x != y)
            .unwrap_or(0);
        panic!(
            "exports differ at line {} (slean {} lines, leanexport {} lines):\n  slean:      {:?}\n  leanexport: {:?}",
            i + 1,
            a.lines().count(),
            b.lines().count(),
            a.lines().nth(i),
            b.lines().nth(i)
        );
    }
}

/// spec 017 FR2: every constant read is the one Lean's exporter writes.
#[test]
fn whole_environment_is_leanexports() {
    let expected = leanexport(&["Init.Prelude"]);
    assert!(expected.len() > 1_000_000);
    assert_same(&slean_export(&["Init.Prelude"], None), &expected);
}

/// spec 017 FR2: the whole environment of several modules comes in `env.constants.toList` order,
/// the fold of the modules' prefix trees as v4.37's `finalizeImport` merges them (prefixes such as
/// `Nat` or `List` are shared by several modules, so their nodes are merged ones).
#[test]
fn several_modules_are_leanexports_in_their_merged_trees_order() {
    let expected = leanexport(&["Init.Core"]);
    assert_same(&slean_export(&["Init.Core"], None), &expected);
}

/// spec 017 FR2: named constants read as Lean's exporter writes them.
#[test]
fn named_constants_are_leanexports() {
    let cs = [
        "Nat.add",
        "List.map",
        "Quot.lift",
        "Function.comp",
        "Eq.mpr",
        "Decidable.decide",
    ];
    let mut args = vec!["Init.Core", "--"];
    args.extend(cs);
    let expected = leanexport(&args);
    assert_same(&slean_export(&["Init.Core"], Some(&cs)), &expected);
}
