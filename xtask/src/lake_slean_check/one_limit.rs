//! Step 107 (spec 031 FR66): a build runs at most `LEAN_NUM_THREADS` modules at once, whatever runs them.

use super::{run_in, write};
use std::path::Path;

/// Builds three packages of modules that note when their elaboration starts and ends, in whatever process:
/// sessions of Lake's process or of a worker, `lean`s of their own (the library `B`, whose `--tstack`
/// changes the process) and those the `:c`s run. A first build, and one after an edit of the modules the
/// others import, with 1 and 4 threads: how more modules, or fewer, ran at once than there are threads.
/// `LEAN_NUM_THREADS` `:c`s are asked for: a job holds one of Lake's threads while its `lean` waits, and
/// those past the threads Lake lends do not wait for the sessions, which need them.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(root);
    let mut wrong = Vec::new();
    for n in [1usize, 4] {
        // On a busy machine modules start late, and fewer are at work at once than may be: they work longer
        // then. More than may be is wrong at once.
        for nap in [100, 1000, 4000] {
            let dir = root.join(format!("{n}-{nap}"));
            let saw = built(&dir, lake, sysroot, n, nap)?;
            if nap == 4000 || saw.iter().any(|s| !s.too_few) || saw.is_empty() {
                wrong.extend(saw.into_iter().map(|s| s.what));
                break;
            }
        }
    }
    Ok(wrong)
}

/// What is wrong with a build, and whether it is only that fewer modules were at work at once than may be.
struct Wrong {
    what: String,
    too_few: bool,
}

/// [`wrong`] with `n` threads and modules that work for `nap` milliseconds, in `dir`.
fn built(
    dir: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    n: usize,
    nap: u32,
) -> Result<Vec<Wrong>, String> {
    let mut wrong = Vec::new();
    let notes = dir.join("notes.txt");
    let module = |name: &str, imports: &str, text: &str| -> String {
        let note = |what: &str| {
            format!(
                "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk {:?} .append\n  h.putStrLn s!\"{name} {what} {{← IO.monoMsNow}}\"\n",
                notes.display().to_string()
            )
        };
        format!(
            "{imports}\n{}\n#eval IO.sleep {nap}\n\n{text}\n{}",
            note("start"),
            note("end")
        )
    };
    let requires =
        "[[require]]\nname = \"a\"\npath = \"../a\"\n[[require]]\nname = \"b\"\npath = \"../b\"\n";
    for (package, lib, requires, args) in [
        ("a", "A", "", ""),
        ("b", "B", "", "moreLeanArgs = [\"--tstack=1048576\"]\n"),
        ("top", "T", requires, ""),
    ] {
        let ws = dir.join(package);
        write(
            &ws.join("lakefile.toml"),
            &format!(
                "name = \"{package}\"\ndefaultTargets = [\"{lib}\"]\n{requires}[[lean_lib]]\nname = \"{lib}\"\nglobs = [\"{lib}.+\"]\n{args}"
            ),
        )?;
        write(&ws.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        for k in 0..8 {
            let imports = if lib == "T" {
                format!("import A.M{k}\nimport B.M{k}\n")
            } else {
                format!("import {lib}.Base\n")
            };
            let used = if lib == "B" { "bBase" } else { "aBase" };
            write(
                &ws.join(format!("{lib}/M{k}.lean")),
                &module(&format!("{lib}.M{k}"), &imports, &format!("#eval {used}\n")),
            )?;
        }
    }
    let threads = n.to_string();
    let env = [sysroot, ("LEAN_NUM_THREADS", threads.as_str())];
    let targets: Vec<String> = (0..n).map(|k| format!("+A.M{k}:c")).collect();
    let args: Vec<&str> = ["build", "T"]
        .into_iter()
        .chain(targets.iter().map(String::as_str))
        .collect();
    for (what, v) in [("the first build", 1), ("after an edit", 2)] {
        for (lib, name) in [("a/A", "a"), ("b/B", "b")] {
            write(
                &dir.join(lib).join("Base.lean"),
                &module(
                    &format!("{}.Base", name.to_uppercase()),
                    "",
                    &format!("def {name}Base : Nat := {v}\n"),
                ),
            )?;
        }
        let _ = std::fs::remove_file(&notes);
        let o = run_in(&dir.join("top"), lake, &args, &env)?;
        if o.code != 0 {
            wrong.push(Wrong {
                what: format!("{n} threads, {what}: exit {}\n{}{}", o.code, o.out, o.err),
                too_few: false,
            });
            continue;
        }
        let text = std::fs::read_to_string(&notes).unwrap_or_default();
        // (when; an end before a start of the same millisecond; the module)
        let mut events: Vec<(u64, bool, &str)> = text
            .lines()
            .filter_map(|l| {
                let mut f = l.split(' ');
                let (name, kind, at) = (f.next()?, f.next()?, f.next()?);
                Some((at.parse().ok()?, kind == "start", name))
            })
            .collect();
        events.sort_unstable();
        let (mut now, mut most) = (Vec::new(), Vec::new());
        for (_, start, name) in &events {
            if *start {
                now.push(*name);
                if now.len() > most.len() {
                    most.clone_from(&now);
                }
            } else if let Some(i) = now.iter().position(|x| x == name) {
                now.remove(i);
            }
        }
        let modules: std::collections::BTreeSet<&str> = events.iter().map(|e| e.2).collect();
        // (26 modules; as many at once as threads at some time, or the notes show nothing)
        if most.len() != n || modules.len() != 26 {
            wrong.push(Wrong {
                what: format!(
                    "{n} threads, {what}: {} modules at once ({}), {} modules noted of 26",
                    most.len(),
                    most.join(", "),
                    modules.len()
                ),
                too_few: most.len() < n && modules.len() == 26,
            });
        }
    }
    Ok(wrong)
}
