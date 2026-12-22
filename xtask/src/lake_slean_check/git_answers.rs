//! Step 110 (spec 031 FR63, FR107): what git says of a dependency is what `lake build` acts on, whatever
//! kind of repository the dependency is, also when slean's prints the last build's output again.

use super::{Outcome, comparable, write};
use std::path::Path;
use std::process::Command;

/// The kinds of repository Lake finds as a package's: a name, how it is cloned (`None`: a linked worktree
/// of another clone), and what is done with it then.
type Kind = (
    &'static str,
    Option<&'static [&'static str]>,
    &'static [&'static [&'static str]],
);

const KINDS: &[Kind] = &[
    ("as Lake clones it", Some(&[]), &[]),
    (
        "packed references",
        Some(&[]),
        &[&["pack-refs", "--all", "--prune"]],
    ),
    (
        "references to one another",
        Some(&[]),
        &[
            &["branch", "-q", "work"],
            &["symbolic-ref", "refs/heads/alias", "refs/heads/work"],
            &["symbolic-ref", "HEAD", "refs/heads/alias"],
        ],
    ),
    (
        "references in tables",
        Some(&["--ref-format=reftable"]),
        &[],
    ),
    ("another one's objects", Some(&["--shared"]), &[]),
    ("a linked worktree", None, &[]),
    (
        "a split index",
        Some(&[]),
        &[&["update-index", "--split-index"]],
    ),
    (
        "a configuration that includes one not there yet",
        Some(&[]),
        &[&["config", "include.path", "../later.cfg"]],
    ),
    (
        "a replaced commit",
        Some(&[]),
        &[&["replace", "HEAD", "HEAD~1"], &["replace", "-d", "HEAD"]],
    ),
];

/// Runs `git args` in `dir`, `home` its user's home: whether it succeeded, and its trimmed output.
fn git(home: &Path, dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    const WHEN: &str = "2026-12-22T00:00:00Z";
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let o = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("HOME", home)
        .env_remove("XDG_CONFIG_HOME")
        .env("GIT_AUTHOR_DATE", WHEN)
        .env("GIT_COMMITTER_DATE", WHEN)
        .output()
        .map_err(|e| format!("git: {e}"))?;
    let out = String::from_utf8_lossy(&o.stdout).trim().to_string();
    Ok((o.status.success(), out))
}

fn done(home: &Path, dir: &Path, args: &[&str]) -> Result<String, String> {
    match git(home, dir, args)? {
        (true, out) => Ok(out),
        (false, _) => Err(format!("git {args:?} in {}", dir.display())),
    }
}

/// One side's builds of a workspace whose package `dep` is a repository of the kind, and which of them a
/// plan answered: three with nothing changed, then two after each change of the repository.
fn builds(
    lake: &Path,
    root: &Path,
    dir: &Path,
    kind: &Kind,
    sysroot: Option<(&str, &str)>,
) -> Result<Vec<((i32, Vec<String>), bool)>, String> {
    let home = root.join("home");
    let up = root.join("up").to_string_lossy().into_owned();
    let url = format!("file://{up}");
    let w = dir.join("w");
    let _ = std::fs::remove_dir_all(dir);
    let packages = w.join(".lake/packages");
    let dep = packages.join("dep");
    let (_, clone, then) = kind;
    let rev = done(&home, &root.join("up"), &["rev-parse", "HEAD"])?;
    match clone {
        Some(more) => {
            let mut args = vec!["clone", "-q"];
            args.extend(*more);
            args.extend([url.as_str(), "dep"]);
            if !git(&home, &packages, &args)?.0 {
                // (a git too old for the option has no such repositories)
                done(&home, &packages, &["clone", "-q", &url, "dep"])?;
            }
        }
        None => {
            done(&home, dir, &["clone", "-q", &url, "main"])?;
            let at = dep.to_string_lossy().into_owned();
            done(
                &home,
                &dir.join("main"),
                &["worktree", "add", "-q", "--detach", &at, "HEAD"],
            )?;
        }
    }
    done(&home, &dep, &["checkout", "-q", "--detach", &rev])?;
    for args in *then {
        done(&home, &dep, args)?;
    }
    write(&w.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    write(
        &w.join("lakefile.toml"),
        &format!(
            "name = \"w\"\ndefaultTargets = [\"W\"]\n[[require]]\nname = \"dep\"\ngit = \"{url}\"\nrev = \"main\"\n[[lean_lib]]\nname = \"W\"\n"
        ),
    )?;
    write(&w.join("W.lean"), "import Dep\ndef w := dep\n")?;
    write(
        &w.join("lake-manifest.json"),
        &format!(
            "{{\"version\": \"1.2.0\", \"packagesDir\": \".lake/packages\", \"packages\": [{{\"url\": \"{url}\", \"type\": \"git\", \"subDir\": null, \"scope\": \"\", \"rev\": \"{rev}\", \"name\": \"dep\", \"manifestFile\": \"lake-manifest.json\", \"inputRev\": \"main\", \"inherited\": false, \"configFile\": \"lakefile.toml\"}}], \"name\": \"w\", \"lakeDir\": \".lake\"}}\n"
        ),
    )?;
    let log = dir.join("plan.log");
    let mut out = Vec::new();
    let mut build = || -> Result<(), String> {
        let _ = std::fs::remove_file(&log);
        let mut c = Command::new(lake);
        c.arg("build")
            .current_dir(&w)
            .env("HOME", &home)
            .env_remove("XDG_CONFIG_HOME")
            .env("SLEAN_CDN", "0")
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .env("SLEAN_LOG", format!("lake-plan={}", log.display()))
            .env_remove("SLEAN_PACK")
            .envs(sysroot);
        let o = c.output().map_err(|e| format!("{}: {e}", lake.display()))?;
        let o = Outcome {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        };
        let said = std::fs::read_to_string(&log).unwrap_or_default();
        out.push((comparable(&o, &w), said.contains("lake plan: taken")));
        Ok(())
    };
    // (as [`super::reads_of_the_world`]'s: a plan trusts no younger stamp)
    let settle = || std::thread::sleep(std::time::Duration::from_millis(2_100));
    settle();
    build()?;
    // (git writes the index of a fresh clone again when first asked)
    settle();
    build()?;
    build()?;
    let changes: [&dyn Fn() -> Result<(), String>; 4] = [
        // `HEAD` at another commit, its files as they were.
        &|| git(&home, &dep, &["update-ref", "HEAD", "HEAD~1"]).map(|_| ()),
        // Another commit in the place of `HEAD`'s: its files are changes.
        &|| git(&home, &dep, &["replace", "HEAD", "HEAD~1"]).map(|_| ()),
        &|| write(&dep.join("Dep.lean"), "def dep := 7\n"),
        // Another URL, by a file the configuration may include.
        &|| {
            write(
                &dep.join("later.cfg"),
                "[url \"file:///nowhere\"]\n\tinsteadOf = file://\n",
            )
        },
    ];
    for change in changes {
        change()?;
        settle();
        for _ in 0..2 {
            build()?;
        }
    }
    Ok(out)
}

/// Builds the same workspace with stock Lake and slean for each of [`KINDS`]: what differs, and a package
/// as Lake clones it whose third build no plan answered.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let stock = super::reference_lake()?;
    let _ = std::fs::remove_dir_all(root);
    let home = root.join("home");
    let up = root.join("up");
    write(
        &home.join(".gitconfig"),
        "[user]\n\tname = a\n\temail = a@b\n[protocol \"file\"]\n\tallow = always\n",
    )?;
    done(&home, &up, &["init", "-q", "-b", "main"])?;
    write(
        &up.join("lakefile.toml"),
        "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&up.join(".gitignore"), "/.lake\n")?;
    for n in 1..=3 {
        write(&up.join("Dep.lean"), &format!("def dep := {n}\n"))?;
        done(&home, &up, &["add", "."])?;
        done(&home, &up, &["commit", "-qm", &n.to_string()])?;
    }
    let sides = [
        ("stock", stock.as_path(), None),
        ("slean", lake, Some(sysroot)),
    ];
    let of = |kind: &Kind| -> Result<Vec<String>, String> {
        let name = kind.0;
        let dir = root.join(name.replace([' ', '\''], "-"));
        let mut said = Vec::new();
        for (side, lake, sysroot) in sides {
            said.push(builds(lake, root, &dir.join(side), kind, sysroot)?);
        }
        let mut wrong = Vec::new();
        for (i, (a, b)) in said[0].iter().zip(&said[1]).enumerate() {
            if a.0 != b.0 {
                wrong.push(format!(
                    "{name}: build {}: slean (its plan taken: {}) {:?}, stock Lake {:?}",
                    i + 1,
                    b.1,
                    b.0,
                    a.0
                ));
            }
        }
        if name == KINDS[0].0 && !said[1][2].1 {
            wrong.push(format!(
                "{name}: the third build, nothing changed, ran again"
            ));
        }
        Ok(wrong)
    };
    let mut wrong = Vec::new();
    std::thread::scope(|s| {
        let of = &of;
        let all: Vec<_> = KINDS.iter().map(|k| s.spawn(move || of(k))).collect();
        for one in all {
            wrong.extend(one.join().expect("a kind's builds")?);
        }
        Ok::<(), String>(())
    })?;
    Ok(wrong)
}
