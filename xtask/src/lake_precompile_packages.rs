//! spec 015 FR77, for `cargo xtask lake-precompile-check`: the packages of `tests/precompile/`. Their files say
//! what the code of precompiled libraries computes for them, or why it is refused, so that each package builds
//! with slean's `lake` where all of it holds.

use crate::lake_precompile_check::{Outcome, copy_tree, run_in};
use std::path::Path;

/// The packages with a file that is elaborated in steps too ([`in_steps`]), and an edit of it. A file that loads a
/// shared library goes on from nothing.
const IN_STEPS: [(&str, &str, [&str; 2]); 2] = [
    (
        "saved_state",
        "Snap.lean",
        ["(entries.addEntry · 7)", "(entries.addEntry · 8)"],
    ),
    ("c_among_pure", "OnlyQ.lean", ["now 15", "now 16"]),
];

/// The one of them whose library is built again.
const SAVED_STATE: &str = "saved_state";

/// The variables of a run.
type Vars<'a> = &'a [(&'a str, &'a Path)];

/// Builds each package under `packages` with `lake`, each in a directory of its own under `scratch`: what does
/// not hold.
pub fn check(packages: &Path, lake: &Path, sysroot: &Path, scratch: &Path) -> Vec<String> {
    let mut wrong = Vec::new();
    for package in crate::soundness_packages::dirs_in(packages) {
        let name = package.file_name().unwrap_or_default().to_string_lossy();
        let dir = scratch.join(&*name);
        let cache = dir.join(".cache");
        let vars = [
            ("LEAN_SYSROOT", sysroot),
            ("XDG_CACHE_HOME", &cache),
            // (some files make Lean panic, which says where)
            ("LEAN_BACKTRACE", Path::new("0")),
        ];
        let built = || {
            copy_tree(&package, &dir)?;
            let o = run_in(&dir, lake, &["build"], &vars)?;
            if o.code != 0 {
                return Err(format!("exit {}:\n{}{}", o.code, o.out, o.err));
            }
            for (package, file, edit) in IN_STEPS {
                if *name == *package {
                    in_steps(&dir, lake, &vars, file, edit, package == SAVED_STATE)?;
                }
            }
            fails(&dir, lake, &vars)
        };
        let r = built();
        let shown = if r.is_ok() {
            "as its files say"
        } else {
            "WRONG"
        };
        println!(" 0. {name:<22} {shown}");
        wrong.extend(r.err().map(|e| format!("tests/precompile/{name}: {e}")));
    }
    wrong
}

/// The modules `Fails*.lean` of the package `dir` do not build, for the reason in the comment that is their first line.
fn fails(dir: &Path, lake: &Path, vars: Vars<'_>) -> Result<(), String> {
    let files = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for file in files.flatten().map(|f| f.path()) {
        let module = file.file_stem().unwrap_or_default().to_string_lossy();
        if !module.starts_with("Fails") || file.extension().is_none_or(|e| e != "lean") {
            continue;
        }
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        let why = text.lines().next().and_then(|l| l.strip_prefix("-- "));
        let why = why.ok_or_else(|| format!("{module}.lean does not say why it fails"))?;
        let o = run_in(dir, lake, &["build", &module], vars)?;
        if o.code != 1 || !o.out.contains(why) {
            return Err(format!(
                "{module}: exit {}, and not `{why}`:\n{}{}",
                o.code, o.out, o.err
            ));
        }
    }
    Ok(())
}

/// The file `file` of the package `dir`, which is built, from a saved state: `lean` says what it says without one, after
/// the edit `[from, to]` too. The state has closures over the libraries' functions, which mean the same in another
/// process; and where `again`, the library `dep/Lib.lean` is changed then and built again.
fn in_steps(
    dir: &Path,
    lake: &Path,
    vars: Vars<'_>,
    file: &str,
    [from, to]: [&str; 2],
    again: bool,
) -> Result<(), String> {
    let e = |e: std::io::Error| format!("{}: {e}", dir.display());
    let edited = |file: &str, from: &str, to: &str| {
        let text = std::fs::read_to_string(dir.join(file)).map_err(e)?;
        match text.contains(from) {
            true => Ok(text.replace(from, to)),
            false => Err(format!("{file} has no `{from}`")),
        }
    };
    // Lake's answer for the file, as it is now
    let setup = |answer: &str| {
        let o = run_in(dir, lake, &["setup-file", file], vars)?;
        std::fs::write(dir.join(answer), o.out).map_err(e)
    };
    let run = |file: &str, setup: &str, more: Option<&str>| {
        let args = ["env", "lean", file, "--setup", setup];
        let args: Vec<&str> = args.into_iter().chain(more).collect();
        run_in(dir, lake, &args, vars)
    };
    let same = |what: &str, file: &str, setup: &str, more: &str| {
        let said = |o: &Outcome| format!("exit {}:\n{}{}", o.code, o.out, o.err);
        let (from_state, from_nothing) = (run(file, setup, Some(more))?, run(file, setup, None)?);
        match said(&from_state) == said(&from_nothing) {
            true => Ok(from_nothing.code),
            false => Err(format!(
                "{what}: {}\nand without `{more}`: {}",
                said(&from_state),
                said(&from_nothing)
            )),
        }
    };
    let load = "--incr-load=snap.state";
    setup("setup.json")?;
    let codes = [
        same("saving", file, "setup.json", "--incr-save=snap.state")?,
        same("the same file", file, "setup.json", load)?,
    ];
    std::fs::write(dir.join("Edited.lean"), edited(file, from, to)?).map_err(e)?;
    let after_edit = same("after an edit", "Edited.lean", "setup.json", load)?;
    if codes != [0, 0] || after_edit != 0 {
        return Err(format!("exit {codes:?}, {after_edit}, not 0"));
    }
    if !again {
        return Ok(());
    }
    let lib = edited("dep/Lib.lean", "n * 7 + 1", "n * 7 + 2")?;
    std::fs::write(dir.join("dep/Lib.lean"), lib).map_err(e)?;
    let built = run_in(dir, lake, &["build", "Lib"], vars)?;
    let old = run("Edited.lean", "setup.json", Some(load))?;
    let told = "the module `Lib` of a precompiled library was built again since Lake listed it: run Lake again";
    if built.code != 0 || old.code != 1 || !old.out.contains(told) {
        return Err(format!(
            "with Lake's old answer, after the library was built again: exit {}, {}{}",
            old.code, old.out, old.err
        ));
    }
    setup("setup.json")?;
    // (its theorem is about the library as it was)
    match same(
        "after the library was built again",
        "Edited.lean",
        "setup.json",
        load,
    )? {
        1 => Ok(()),
        code => Err(format!("exit {code} with the library's new code, not 1")),
    }
}
