//! spec 015 FR77, for `cargo xtask lake-precompile-check`: the packages of `tests/precompile/`. Their files say
//! what the code of precompiled libraries computes for them, or why it is refused, so that each package builds
//! with slean's `lake` where all of it holds.

use crate::lake_precompile_check::{Outcome, copy_tree, run_in};
use crate::lake_slean_check::OpenRepl;
use slean_oracle::corpora::derived::version;
use std::path::Path;

/// The packages with a file that is elaborated in steps too ([`in_steps`]), and an edit of it. A file that loads a
/// shared library goes on from nothing.
const IN_STEPS: [(&str, &str, [&str; 2]); 3] = [
    (
        "saved_state",
        "Snap.lean",
        ["(entries.addEntry · 7)", "(entries.addEntry · 8)"],
    ),
    ("c_among_pure", "OnlyQ.lean", ["now 15", "now 16"]),
    (
        "names_by_module",
        "Inlined.lean",
        ["often 30000", "often 30001"],
    ),
];

/// The one of them whose library is built again.
const SAVED_STATE: &str = "saved_state";

/// The variables of a run.
type Vars<'a> = &'a [(&'a str, &'a Path)];

/// The libraries of the package in `dir` that stock Lake builds, on lines `# stock Lean builds: …` of its `lakefile.toml`, or
/// `# stock Lean builds from 4.36.0: …`: modules that slean compiles with an error, a function of theirs being one of two of
/// its name (spec 015 FR92), or otherwise, where a body that stock Lean inlines names other functions there (FR96).
fn built_by_stock(dir: &Path) -> Result<Vec<String>, String> {
    let file = dir.join("lakefile.toml");
    let text = match std::fs::read_to_string(&file) {
        // (its settings are in a `lakefile.lean`)
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        text => text.map_err(|e| format!("{}: {e}", file.display()))?,
    };
    let mut named = Vec::new();
    for line in text.lines() {
        let Some((from, libraries)) = line
            .strip_prefix("# stock Lean builds")
            .and_then(|l| l.split_once(": "))
        else {
            continue;
        };
        let is_on = from.is_empty() || {
            let (from, _) = (from.strip_prefix(" from ").and_then(version))
                .ok_or_else(|| format!("{}: `{line}`", file.display()))?;
            version(slean_base::lean_release::VERSION).is_some_and(|(this, _)| from <= this)
        };
        if is_on {
            named.extend(libraries.split_whitespace().map(String::from));
        }
    }
    Ok(named)
}

/// Builds each package under `packages` with `lake`, each in a directory of its own under `scratch`, after stock Lake
/// (`reference`) has built the libraries that its lakefile says ([`built_by_stock`]): what does not hold.
pub fn check(
    packages: &Path,
    lake: &Path,
    reference: &Path,
    sysroot: &Path,
    scratch: &Path,
) -> Vec<String> {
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
            let build = |lake: &Path, args: &[&str], vars| {
                let args: Vec<&str> = ["build"].into_iter().chain(args.iter().copied()).collect();
                let o = run_in(&dir, lake, &args, vars)?;
                match o.code {
                    0 => Ok(()),
                    code => Err(format!("exit {code}:\n{}{}", o.out, o.err)),
                }
            };
            let by_stock = built_by_stock(&dir)?;
            if !by_stock.is_empty() {
                let args: Vec<&str> = by_stock.iter().map(String::as_str).collect();
                build(reference, &args, &vars[1..]).map_err(|e| format!("stock Lake: {e}"))?;
            }
            // (`--old`: as they are, though slean's Lake knows a module that a library is loaded for by another trace)
            let old: &[&str] = if by_stock.is_empty() { &[] } else { &["--old"] };
            build(lake, old, &vars)?;
            for (package, file, edit) in IN_STEPS {
                if *name == *package {
                    in_steps(&dir, lake, &vars, file, edit, package == SAVED_STATE)?;
                }
            }
            from_a_lean_on(&dir, lake, old, &vars)?;
            fails(&dir, lake, old, &vars)?;
            match &*name {
                "c_among_pure" => gone(&dir, lake, &vars),
                "names_by_module" => imported_in_turn(&dir.join("dep"), lake, &vars),
                _ => Ok(()),
            }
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

/// spec 015 FR78: what one process computes that imports `A`, then `B`, then both, a REPL's commands: the module that each of
/// the two hides has an `initialize counter`. Each runs its own initializer, once, and has its own value, whichever of
/// them was imported first. (Kept by the declaration's name alone, `B`'s never ran, and `B` counted in `A`'s.)
fn imported_in_turn(dep: &Path, lake: &Path, vars: Vars<'_>) -> Result<(), String> {
    let vars = vars.iter().map(|(k, v)| Some((*k, v.to_str()?)));
    let vars: Option<Vec<(&str, &str)>> = vars.collect();
    let vars = vars.ok_or("a path that is no text")?;
    let mut repl = OpenRepl::start(lake, dep, &vars)?;
    for (imports, asked, says) in [
        ("meta import A", "A.count 1", "12"),
        ("meta import B", "B.count 1", "22"),
        (
            "meta import A\nmeta import B",
            "show IO _ from do return (← A.count 1, ← B.count 1)",
            "(13, 23)",
        ),
    ] {
        let answer = repl.ask(&format!("module\n{imports}\n#eval {asked}"))?;
        if !answer.contains(&format!("\"data\": \"{says}\"")) {
            return Err(format!("`{asked}` in a REPL is not {says}: {answer}"));
        }
    }
    Ok(())
}

/// spec 003 FR25: `SharedAlone`'s values where `CallsLow`'s shared library is deleted after the process loads
/// it. What was loaded still says what that library calls (Linux; elsewhere nothing does, and its code is not
/// used): the call for which it gets another file's function would be the one that `native_decide` believes.
#[cfg(unix)]
fn gone(dir: &Path, lake: &Path, vars: Vars<'_>) -> Result<(), String> {
    let e = |e: std::io::Error| format!("{}: {e}", dir.display());
    let libs = dir.join(".lake/build/lib");
    let library = std::fs::read_dir(&libs)
        .map_err(e)?
        .flatten()
        .map(|f| f.path())
        .find(|p| {
            let name = p.file_name().unwrap_or_default().to_string_lossy();
            let shared = p
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| matches!(e, "so" | "dylib"));
            name.contains("CallsLow") && shared
        })
        .ok_or("no shared library of `CallsLow`")?;
    let setup = run_in(dir, lake, &["setup-file", "SharedAlone.lean"], vars)?;
    if setup.code != 0 {
        return Err(format!(
            "setup-file SharedAlone.lean: exit {}, {}{}",
            setup.code, setup.out, setup.err
        ));
    }
    std::fs::write(dir.join("gone-setup.json"), setup.out).map_err(e)?;
    let name = library.file_name().unwrap_or_default().to_string_lossy();
    let text = format!(
        "import Behind\nimport CallsLow\n#eval IO.FS.removeFile \".lake/build/lib/{name}\"\n\
         theorem values : (low 1, viaLow 1, viaBehind 1, [1, 2].map viaLow) = (4, 8, 2, [8, 10]) := by \
         native_decide\n"
    );
    std::fs::write(dir.join("Gone.lean"), text).map_err(e)?;
    let o = run_in(
        dir,
        lake,
        &["env", "lean", "Gone.lean", "--setup", "gone-setup.json"],
        vars,
    )?;
    match o.code {
        0 => Ok(()),
        _ => Err(format!(
            "with `CallsLow`'s library deleted after it was loaded: exit {}, {}{}",
            o.code, o.out, o.err
        )),
    }
}

/// A loaded DLL cannot be deleted.
#[cfg(not(unix))]
fn gone(_dir: &Path, _lake: &Path, _vars: Vars<'_>) -> Result<(), String> {
    Ok(())
}

/// The modules of the package `dir` that build from some Lean on, which `-- min-lean: X.Y.Z (why)`, their first line, says, and
/// which are in no default target: they build where slean is for one as new.
fn from_a_lean_on(dir: &Path, lake: &Path, old: &[&str], vars: Vars<'_>) -> Result<(), String> {
    use slean_oracle::corpora::derived::min_lean;
    let this = slean_base::lean_release::VERSION;
    let (now, _) = version(this).ok_or("no version of Lean")?;
    let files = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for file in files.flatten().map(|f| f.path()) {
        if file.extension().is_none_or(|e| e != "lean") {
            continue;
        }
        let module = file.file_stem().unwrap_or_default().to_string_lossy();
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        if !text.starts_with("-- min-lean:") {
            continue;
        }
        let (from, _) = min_lean(&text).ok_or_else(|| format!("{module}.lean names no Lean"))?;
        if now < from {
            println!(" 0. {module:<22} not on Lean {this}");
            continue;
        }
        let args: Vec<&str> = [&["build", &*module], old].concat();
        let o = run_in(dir, lake, &args, vars)?;
        if o.code != 0 {
            return Err(format!("{module}: exit {}:\n{}{}", o.code, o.out, o.err));
        }
    }
    Ok(())
}

/// The modules `Fails*.lean` of the package `dir` do not build, for the reason in the comment that is their first line;
/// `old`: what `lake build` is given beside a module's name.
fn fails(dir: &Path, lake: &Path, old: &[&str], vars: Vars<'_>) -> Result<(), String> {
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
        let args: Vec<&str> = [&["build", &*module], old].concat();
        let o = run_in(dir, lake, &args, vars)?;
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
/// process; and where `again`, `lean` starts from nothing in a run without the library, and once `dep/Lib.lean` is changed
/// and built again, the state is refused.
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
        let setup = ["--setup", setup].into_iter().filter(|_| !setup.is_empty());
        let args = ["env", "lean", file].into_iter().chain(setup);
        run_in(dir, lake, &args.chain(more).collect::<Vec<_>>(), vars)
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
    same("without the library", "Edited.lean", "", load)?;
    let lib = edited("dep/Lib.lean", "n * 7 + 1", "n * 7 + 2")?;
    std::fs::write(dir.join("dep/Lib.lean"), lib).map_err(e)?;
    let built = run_in(dir, lake, &["build", "Lib"], vars)?;
    let refused = |what: &str| {
        let o = run("Edited.lean", "setup.json", Some(load))?;
        match o.code == 1 && o.err.contains("changed since it was saved") {
            true => Ok(()),
            false => Err(format!("{what}: exit {}, {}{}", o.code, o.out, o.err)),
        }
    };
    refused("the state, with Lake's old answer")?;
    let old = run("Edited.lean", "setup.json", None)?;
    let told = "the module `Lib` of a precompiled library was built again since Lake listed it: run Lake again";
    if built.code != 0 || old.code != 1 || !old.out.contains(told) {
        return Err(format!(
            "with Lake's old answer, after the library was built again: exit {}, {}{}",
            old.code, old.out, old.err
        ));
    }
    setup("setup.json")?;
    refused("the state, after the library was built again")
}
