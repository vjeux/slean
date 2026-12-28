//! slean_lean::data::util::path: which modules a search path has.

use crate::env_pack_read::{core_pack_of, fp};
use lean_types::List;
use lean_types::prelude::*;
use slean_base::random::Random;
use slean_lean::data::util::path::modules_in;
use std::fs::create_dir_all;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};

/// The modules in the search path `sp`, as Lean prints their names, in the order in which they're found.
fn found(sp: &[PathBuf]) -> Vec<String> {
    let sp = List::from_vec(sp.iter().map(|d| fp(d)).collect());
    let modules = modules_in(&sp).expect("directories that can be read");
    modules.iter().map(ToString::to_string).collect()
}

/// An empty directory of this test's own.
fn empty(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("slean-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    create_dir_all(&dir).unwrap();
    dir
}

/// Three trees of directories with files in them, `a`, `b` and `c`, and links to files and to directories: of these from `a` to `b` and `c`
/// alone and from `b` to `c`, so that none leads back to where it is. Some search path over them.
fn tree(r: &mut Random, at: &Path) -> Vec<PathBuf> {
    const NAMES: [&str; 10] = [
        "A", "B", "Ab", "x.y", "0", "Ω", "a b", ".h", "A.olean", "server",
    ];
    let mut trees: Vec<Vec<PathBuf>> = vec![];
    let mut files: Vec<PathBuf> = vec![at.join("nowhere.olean")];
    // (`c` first, to which the others have links)
    for tree in ["c", "b", "a"] {
        let mut dirs = vec![at.join(tree)];
        for _ in 0..r.below(6) {
            let dir = r.pick(&dirs).join(*r.pick(&NAMES));
            dirs.push(dir);
        }
        dirs.iter().for_each(|d| create_dir_all(d).unwrap());
        for _ in 0..r.below(12) {
            let ext = *r.pick(&[".olean", ".olean", ".olean", ".olean.server", ".ilean", ""]);
            let file = r.pick(&dirs).join(format!("{}{ext}", r.pick(&NAMES)));
            if file.symlink_metadata().is_ok() {
                continue;
            }
            match r.below(4) {
                0 => symlink(r.pick(&files), &file).unwrap(),
                1 if !trees.is_empty() => {
                    let to = r.pick(&trees);
                    symlink(r.pick(to), &file).unwrap();
                }
                _ => std::fs::write(&file, "").unwrap(),
            }
            files.push(file);
        }
        trees.push(dirs);
    }
    symlink(at.join("a"), at.join("l")).unwrap();
    let mut ways = vec![
        at.join("a"),
        at.join("a/"),
        at.join("b"),
        at.join("l"),
        at.join("a/../b/."),
        at.join("none"),
    ];
    ways.push(r.pick(&trees[2]).clone());
    ways.push(
        at.join("l")
            .join(r.pick(&trees[2]).strip_prefix(at.join("a")).unwrap()),
    );
    // (from where the test runs, which is where official Lean runs)
    let here = std::env::current_dir().unwrap();
    let up: PathBuf = here.components().skip(1).map(|_| "..").collect();
    let from_here = |way: &PathBuf| up.join(way.strip_prefix("/").unwrap());
    let some = (0..1 + r.below(4)).map(|_| r.pick(&ways).clone());
    let some: Vec<PathBuf> = some.collect();
    some.iter()
        .map(|way| {
            if r.chance(1, 4) {
                from_here(way)
            } else {
                way.clone()
            }
        })
        .collect()
}

/// spec 014 FR16: a search path has the modules that Lean's `searchModuleNameOfFileName` says of the files that its `findAllWithExt` lists, in its
/// order. Official Lean is asked about 500 trees, whose search paths have directories in one another, twice, by links, from the current one, and that aren't there.
#[test]
fn a_search_path_has_the_modules_that_lean_finds() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let dir = empty("modules-in");
    let made = |case| tree(&mut Random::of_case(16, case), &dir.join(case.to_string()));
    let paths: Vec<Vec<PathBuf>> = (0..500).map(made).collect();
    let joined = |sp: &Vec<PathBuf>| std::env::join_paths(sp).unwrap();
    let out = std::process::Command::new(stock.join("bin/lean"))
        .arg("--run")
        .arg(slean_test_env::root().join("ports/slean-lean/tests/unit/data_util_path.lean"))
        .args(paths.iter().map(joined))
        .env("LEAN_SYSROOT", &stock)
        .output()
        .expect("lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    let said = String::from_utf8(out.stdout).unwrap();
    let mut said = said.lines();
    let (mut all, mut most) = (0, 0);
    for (case, sp) in paths.iter().enumerate() {
        let theirs: Vec<&str> = said.by_ref().take_while(|l| *l != ".").collect();
        assert_eq!(found(sp), theirs, "case {case}: {sp:?}");
        all += theirs.len();
        most = most.max(theirs.len());
    }
    assert!(all > 1000 && most > 20, "{all} modules, at most {most}");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 014 FR16, spec 017 FR54: a module that a pack holds has no file, nor need its directory be there. It has the name by which the pack has
/// it, also where the search path has a link to the pack's directory. What it is is worked out by hand: official Lean reads no packs.
#[test]
fn a_search_path_has_the_modules_of_its_packs() {
    let dir = empty("modules-in-packs");
    let (real, link) = (dir.join("real"), dir.join("link"));
    create_dir_all(&real).unwrap();
    let modules = [("Init.Prelude", "Init/Prelude"), ("Init.Coe", "Init/Coe")];
    if core_pack_of(&real, &modules).is_none() {
        return;
    }
    symlink(&real, &link).unwrap();
    let sorted = |sp: &[PathBuf]| {
        let mut found = found(sp);
        found.sort();
        found
    };
    assert_eq!(sorted(&[link.clone()]), ["Init.Coe", "Init.Prelude"]);
    assert_eq!(
        sorted(&[real.join("none"), real.clone()]),
        ["Init.Coe", "Init.Prelude"]
    );
    // The directory is there, with a file of its own; and it's a link to one elsewhere, which the search path has not.
    create_dir_all(real.join("Init")).unwrap();
    std::fs::write(real.join("Init/New.olean"), "").unwrap();
    assert_eq!(
        sorted(&[link.clone()]),
        ["Init.Coe", "Init.New", "Init.Prelude"]
    );
    std::fs::rename(real.join("Init"), dir.join("elsewhere")).unwrap();
    symlink(dir.join("elsewhere"), real.join("Init")).unwrap();
    assert_eq!(sorted(&[link]), [""; 0]);
    std::fs::remove_dir_all(&dir).unwrap();
}
