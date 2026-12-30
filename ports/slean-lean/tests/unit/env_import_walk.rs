//! slean_lean::env::import_walk: an import's walk over its modules, as stock Lean's.

use slean_pack::form::layout::module;
use std::path::Path;

/// What the `lean` of the toolchain `of` prints for `env_import_walk.lean ARGS`, which says how the lines read; with `threads` of them.
fn walks(of: &Path, args: &[&str], threads: &str) -> Result<String, String> {
    let out = std::process::Command::new(of.join("bin/lean"))
        .args(["--run", "env_import_walk.lean"])
        .args(args)
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .env("LEAN_SYSROOT", of)
        .env("LEAN_NUM_THREADS", threads)
        .output()
        .expect("lean runs");
    let err = String::from_utf8_lossy(&out.stderr);
    match out.status.success() {
        true => Ok(String::from_utf8(out.stdout).unwrap()),
        false => Err(format!("{}: {}{err}", of.display(), out.status)),
    }
}

/// The module packs of the `.olean` files in `from/M`, in `to/M`.
fn packs_of(from: &Path, to: &Path) {
    std::fs::create_dir_all(to.join("M")).unwrap();
    for file in std::fs::read_dir(from.join("M")).unwrap() {
        let olean = file.unwrap().path();
        if olean.extension().is_none_or(|e| e != "olean") {
            continue;
        }
        let of = olean.file_stem().unwrap().to_str().unwrap();
        let module: slean_base::names::Name =
            slean_base::names::printed(&format!("M.{of}")).collect();
        let data = slean_olean::image::Image::open_module(&olean).unwrap();
        let [sig, ir] = ["ir.sig", "ir"].map(|e| olean.with_extension(e));
        let code = sig
            .is_file()
            .then(|| slean_olean::image::Image::open_chain(&[sig, ir]).unwrap());
        let pack = slean_pack::adapter::module_pack(&module, &data, code.as_ref(), Vec::new());
        std::fs::write(to.join("M").join(format!("{of}.slean")), pack.unwrap()).unwrap();
    }
}

/// spec 012 FR2, spec 017 FR58, FR65: an import leaves the modules, their order, their flags, the parts of each that somebody may ask for and the map's buckets that
/// stock Lean's does, or ends with its error. For some 100 sets of 2 to 14 modules that import each other by chance, in each of the ways that there are, at each level, `leanir`'s imports too;
/// where the search path finds the modules and where `--setup` names their files; from nothing and on from what another import left, with an error or without; by one thread and by eight at once; in `.olean` files and in packs; with one thread and with many.
#[test]
fn an_import_leaves_what_stock_leans_leaves() {
    let toolchains = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain());
    let Some((stock, slean)) = toolchains else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-import-walk-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let [files, packs] = ["files", "packs"].map(|d| dir.join(d));
    let cases = "100";
    let ask = |of: &Path, at: &Path, ends: &str, threads: &str| {
        let args = [at.to_str().unwrap(), ends, cases, "graphs", "ask"];
        walks(of, &args, threads).unwrap_or_else(|e| panic!("{e}"))
    };
    let made = [files.to_str().unwrap(), "olean", cases, "graphs", "make"];
    walks(&stock, &made, "8").unwrap_or_else(|e| panic!("{e}"));
    for case in std::fs::read_dir(&files).unwrap() {
        let case = case.unwrap();
        packs_of(&case.path(), &packs.join(case.file_name()));
    }
    let want = ask(&stock, &files, "olean", "8");
    // (16 imports at once for each set, then 24 ways to ask for each of its four, and on from there)
    assert_eq!(want.lines().count(), 100 * 16 + 2 * 9_600);
    let is = |what: &str| want.lines().filter(|line| line.contains(what)).count();
    assert!(is(": error ") > 5_000 && is(": right ") > 5_000);
    for (at, ends) in [(&files, "olean"), (&packs, "slean")] {
        for threads in ["1", "16"] {
            let got = ask(&slean, at, ends, threads);
            let differ = want.lines().zip(got.lines()).find(|(w, g)| w != g);
            assert_eq!(differ, None, "{ends}, {threads} threads");
            assert_eq!(got.lines().count(), want.lines().count());
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What `importModulesCore` leaves of `imports` in the directory `dir`, with the `lean` of the toolchain `of`: its error's first line or `right`, the
/// modules' names and those in the map.
fn leaves(of: &Path, dir: &Path, imports: &[&str]) -> String {
    let program = r##"module
import all Lean.Environment
public import Lean.Environment
open Lean

public def main (imports : List String) : IO Unit := do
  searchPathRef.set ["."]
  let imports := imports.toArray.map fun of => { module := of.toName : Import }
  let (said, s) ← StateRefT'.run (s := {}) do
    try importModulesCore imports; return "right" catch e => return s!"{e}"
  IO.println s!"{(said.splitOn "\n").head!} | {s.moduleNames} | {s.moduleNameMap.toList.map (·.1)}"
"##;
    std::fs::write(dir.join("Asks.lean"), program).unwrap();
    let out = std::process::Command::new(of.join("bin/lean"))
        .args(["--run", "Asks.lean"])
        .args(imports)
        .env("LEAN_SYSROOT", of)
        .current_dir(dir)
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout).trim_end().to_owned();
    assert!(
        out.status.success(),
        "{said}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    said
}

/// The modules `A`, `B`, `C`, `D`, which import each other so: `D` `A`, `C` `D` and one that isn't there, `B` `A` and `C`; as stock Lean's files in
/// a directory of its own, each with an axiom.
fn four_modules(stock: &Path, called: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("slean-import-{called}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("Gone")).unwrap();
    std::fs::write(dir.join("Gone.lean"), "prelude\n").unwrap();
    let compile = |m: &str| {
        let out = std::process::Command::new(stock.join("bin/lean"))
            .args([&format!("{m}.lean"), "-o", &format!("{m}.olean")])
            .env("LEAN_PATH", &dir)
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(out.status.success(), "{m}: {out:?}");
    };
    compile("Gone");
    for (m, imports) in [
        ("A", "prelude\n"),
        ("D", "prelude\nimport A\n"),
        ("C", "prelude\nimport D\nimport Gone\n"),
        ("B", "prelude\nimport A\nimport C\n"),
    ] {
        let axiom = m.to_lowercase();
        std::fs::write(
            dir.join(format!("{m}.lean")),
            format!("{imports}axiom {axiom} : Prop\n"),
        )
        .unwrap();
        compile(m);
    }
    std::fs::remove_file(dir.join("Gone.olean")).unwrap();
    dir
}

/// spec 012 FR2: an error ends an import where it ends stock Lean's, two levels below a module: that one isn't left, and what came before it is.
#[test]
fn an_error_leaves_no_module_that_its_import_was_in() {
    let toolchains = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain());
    let Some((stock, slean)) = toolchains else {
        return;
    };
    let dir = four_modules(&stock, "error");
    let want = leaves(&stock, &dir, &["B"]);
    // (`A` before `C`, `D` in `C` before `Gone`: these two are there, and neither `C` nor `B`)
    let gone = "object file './Gone.olean' of module Gone does not exist";
    assert_eq!(want, format!("{gone} | #[A, D] | [A, D]"));
    assert_eq!(leaves(&slean, &dir, &["B"]), want);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 012 FR2, spec 017 FR58: a module's pack that opens, and says what it imports, and that can't be built, ends the import where Lean would read the
/// module: with that error, which names the file, though the walk came to another one behind it; and what's left is what Lean had come to there. A constant that can't be read is no such thing
/// (spec 012 FR45): an import reads none, and whoever asks for it is told which file it is.
#[test]
fn what_cannot_be_built_ends_an_import_where_lean_reads_it() {
    let toolchains = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain());
    let Some((stock, slean)) = toolchains else {
        return;
    };
    let dir = four_modules(&stock, "unread");
    for m in ["A", "B", "C", "D"] {
        let olean = dir.join(format!("{m}.olean"));
        let module: slean_base::names::Name = slean_base::names::printed(m).collect();
        let data = slean_olean::image::Image::open_module(&olean).unwrap();
        let pack = slean_pack::adapter::module_pack(&module, &data, None, Vec::new()).unwrap();
        std::fs::write(olean.with_extension("slean"), pack).unwrap();
        std::fs::remove_file(olean).unwrap();
    }
    // (as it is, `D` is no error: the one that isn't there is)
    let right = leaves(&slean, &dir, &["A", "B"]);
    assert!(right.ends_with(" | #[A, D] | [A, D]"), "{right}");
    let path = dir.join("D.slean");
    let its = std::fs::read(&path).unwrap();
    let changed = || slean_pack::form::changed::Apart::of(&its).unwrap();
    // What it says are its entries are none, in a pack that says so of itself: they're its imports.
    let mut wrong = changed();
    let imports = wrong.word_of_module(0, module::IMPORTS).unwrap().to_vec();
    let entries = wrong.word_of_module(0, module::ENTRIES).unwrap();
    entries.copy_from_slice(&imports);
    std::fs::write(&path, wrong.file()).unwrap();
    let said = leaves(&slean, &dir, &["A", "B"]);
    assert!(
        said.starts_with("failed to read './D.slean': ") && said.ends_with(" | #[A] | [A]"),
        "{said}"
    );
    // Its constant has a kind that there isn't.
    let mut wrong = changed();
    wrong.no_constants().unwrap();
    std::fs::write(&path, wrong.file()).unwrap();
    assert_eq!(leaves(&slean, &dir, &["A", "B"]), right);
    std::fs::write(dir.join("Uses.lean"), "prelude\nimport D\naxiom e : d\n").unwrap();
    let out = std::process::Command::new(slean.join("bin/lean"))
        .arg("Uses.lean")
        .env("LEAN_SYSROOT", &slean)
        .env("LEAN_PATH", ".")
        .current_dir(&dir)
        .output()
        .unwrap();
    let said = [out.stdout, out.stderr].concat();
    let said = String::from_utf8_lossy(&said);
    assert!(
        out.status.code() == Some(1) && said.contains("failed to read './D.slean': "),
        "{:?}: {said}",
        out.status
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 044 FR22: each way in which a build can change where a module lies and what's there, while a program imports it (`env_packs_changed.lean`): no import has a newer `M.X` over an older `N.Y`, which
/// that imports, whatever others were told of `N.Y` before, or the import itself of its package and its directory. And as nothing goes wrong here, each has both as they are when its walk comes there.
/// And none has two versions of a package's pack, which was replaced between two modules that it took of it.
/// (Stock Lean reads no packs. Of `.olean` files it's asked the same: tests/lean/adversarial/modules/files_changed_under_an_import.lean.)
#[test]
fn whatever_a_build_does_no_new_module_stands_over_an_old_one() {
    let Some(slean) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-packs-changed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let lean = |what: &str| {
        let out = std::process::Command::new(slean.join("bin/lean"))
            .args([
                "--run",
                "env_packs_changed.lean",
                dir.to_str().unwrap(),
                what,
            ])
            .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
            .env("LEAN_SYSROOT", &slean)
            .env("LEAN_NUM_THREADS", "8")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{said}{err}");
        said
    };
    lean("make");
    // (beside each `.olean` file the module's own pack, and its package's)
    let pack = |olean: std::path::PathBuf, name: &str| {
        let module: slean_base::names::Name = slean_base::names::printed(name).collect();
        let data = slean_olean::image::Image::open_module(&olean).unwrap();
        let raw = slean_pack::adapter::module_pack(&module, &data, None, Vec::new()).unwrap();
        std::fs::write(olean.with_extension("slean"), &raw).unwrap();
        slean_pack::raw::Pack::of_bytes(raw).unwrap()
    };
    for n in ["0", "1"] {
        let of = dir.join(n);
        let pack = |name: &str| pack(of.join(format!("{name}.olean")), name);
        let [x, y, a] = ["M.X", "N.Y", "N.A"].map(pack);
        let package = |file: &str, modules: &[&slean_pack::raw::Pack]| {
            std::fs::write(of.join(file), slean_pack::merge::package(modules).unwrap()).unwrap();
        };
        package("N.package", &[&a, &y]);
        package("M.package", &[&x]);
    }
    let said = lean("ask");
    assert_eq!(said.lines().count(), 2 * 8, "{said}");
    let is_right = |l: &str| l.contains(": 0 of 8 have") && l.contains(", 0 two versions");
    assert!(said.lines().all(is_right), "{said}");
    let _ = std::fs::remove_dir_all(&dir);
}
