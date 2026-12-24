//! Step 145 (spec 031 FR137): a directory that Lake is to remove, and that somebody has replaced by a link to another one: the link
//! goes, and nothing of what it leads to. In each place where people have links: a build directory on another disk, a shared Lake
//! cache, a shared package whose Git address has changed. (Stock Lake empties what the link leads to and then ends with an error,
//! DIFFERENCES.md. So what's right here is written down, not asked of it.) Where a directory above it is the
//! link, the one that Lake is to remove goes, and what's beside it stays.

use super::{Outcome, git, run_in, write};
use std::path::{Path, PathBuf};

/// The package `name` with the one library `lib` in `dir`, `more` said in its configuration, and `text` its module.
fn package(dir: &Path, [name, lib, more, text]: [&str; 4]) -> Result<(), String> {
    let configuration = format!(
        "name = \"{name}\"\ndefaultTargets = [\"{lib}\"]\n{more}\n[[lean_lib]]\nname = \"{lib}\"\n"
    );
    write(&dir.join("lakefile.toml"), &configuration)?;
    write(&dir.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
    write(&dir.join(format!("{lib}.lean")), text)
}

/// A link at `at` to `to`, where the directory that's at `at` goes first: it's moved there, if nothing is.
fn linked(at: &Path, to: &Path) -> Result<(), String> {
    let err = |e: std::io::Error| format!("{}: {e}", at.display());
    match to.exists() {
        true => std::fs::remove_dir_all(at).map_err(err)?,
        false => std::fs::rename(at, to).map_err(err)?,
    }
    crate::util::symlink_any(to, at).map_err(err)
}

/// Every file below `dir`, with what's in it.
fn files(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let (mut found, mut open) = (Vec::new(), vec![dir.to_path_buf()]);
    while let Some(dir) = open.pop() {
        for e in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            match e.file_type().is_ok_and(|t| t.is_dir()) {
                true => open.push(e.path()),
                false => found.push((e.path(), std::fs::read(e.path()).unwrap_or_default())),
            }
        }
    }
    found.sort();
    found
}

/// What is wrong with what `lake`, whose toolchain `sysroot` names, does with links.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let cache = scratch.join("cache");
    // (a directory of its own for Lake's cache: one of its commands is to remove that)
    let env = [sysroot, ("LAKE_CACHE_DIR", &*cache.to_string_lossy())];
    let lake = |ws: &Path, args: &[&str]| run_in(ws, lake, args, &env);
    let done = |ws: &Path, args: &[&str]| match lake(ws, args)? {
        Outcome { code: 0, .. } => Ok(()),
        o => Err(format!(
            "lake {args:?}: exit {}\n{}{}",
            o.code, o.out, o.err
        )),
    };
    let (mut wrong, mut others) = (Vec::new(), Vec::new());
    // `args` in `ws`, where the directory `at` that they remove is a link to `to` by then, and a build after it.
    let mut ask = |ws: &Path, args: &[&str], at: &Path, to: &Path| {
        linked(at, to)?;
        let before = files(to);
        if before.is_empty() {
            return Err(format!("nothing in {}", to.display()));
        }
        let o = lake(ws, args)?;
        let (after, link) = (files(to), at.is_symlink());
        let next = lake(ws, &["build"])?;
        if o.code != 0 || link || before != after || next.code != 0 {
            let left = before.iter().filter(|f| after.contains(f)).count();
            wrong.push(format!(
                "`lake {}`, {} a link: exit {}, {left} of the {} files that it led to are left, the link is {}\n{}{}\
                 `lake build` after it: exit {}\n{}{}",
                args.join(" "),
                at.strip_prefix(scratch).unwrap_or(at).display(),
                o.code,
                before.len(),
                if link { "there" } else { "gone" },
                o.out,
                o.err,
                next.code,
                next.out,
                next.err
            ));
        }
        Ok(())
    };

    // A build directory on another disk, and a link to a directory inside one.
    let ws = scratch.join("one");
    package(&ws, ["one", "One", "", "def one := 1\n"])?;
    let build = ws.join(".lake/build");
    for (at, to) in [(&build, "a-build"), (&build.join("lib"), "a-library")] {
        done(&ws, &["build"])?;
        ask(&ws, &["clean"], at, &scratch.join(to))?;
    }

    // A link that leads nowhere any more: it goes too. (Stock Lake leaves it and says that all is well, and no build can make a
    // directory there.)
    let build = ws.join(".lake/build");
    let gone = scratch.join("a-build");
    linked(&build, &gone)?;
    std::fs::remove_dir_all(&gone).map_err(|e| format!("{}: {e}", gone.display()))?;
    let o = lake(&ws, &["clean"])?;
    let after = lake(&ws, &["build"])?;
    if o.code != 0 || build.is_symlink() || after.code != 0 {
        others.push(format!(
            "`lake clean` where .lake/build leads nowhere: exit {}\n{}{}`lake build` after it: exit {}\n{}{}",
            o.code, o.out, o.err, after.code, after.out, after.err
        ));
    }

    // All that Lake makes on another disk, the commonest link of these: the build goes there, and the link stays with the rest.
    let ws = scratch.join("four");
    package(&ws, ["four", "Four", "", "def four := 4\n"])?;
    done(&ws, &["build"])?;
    let (at, to) = (ws.join(".lake"), scratch.join("all-of-lake-s"));
    linked(&at, &to)?;
    write(&to.join("notes.txt"), "mine")?;
    let o = lake(&ws, &["clean"])?;
    let (build, notes) = (to.join("build").exists(), to.join("notes.txt").is_file());
    let after = lake(&ws, &["build"])?;
    if o.code != 0 || build || !notes || !at.is_symlink() || after.code != 0 {
        others.push(format!(
            "`lake clean`, .lake a link: exit {}, the build behind it is {}, a file beside it is {}, the link is {}\n{}{}`lake build` after \
             it: exit {}\n{}{}",
            o.code,
            if build { "there" } else { "gone" },
            if notes { "there" } else { "gone" },
            if at.is_symlink() { "there" } else { "gone" },
            o.out,
            o.err,
            after.code,
            after.out,
            after.err
        ));
    }

    // Lake's artifact cache.
    let ws = scratch.join("two");
    let own = "enableArtifactCache = true";
    package(&ws, ["two", "Two", own, "def two := 2\n"])?;
    done(&ws, &["build"])?;
    ask(&ws, &["cache", "clean"], &cache, &scratch.join("a-cache"))?;

    // (v4.35.0's Lake copies a dependency by its path where the configuration says so, and removes the copy: here it doesn't.)

    // A package from a Git repository that several projects share, and its other address: this Lake removes the package and clones it
    // anew (v4.35.0's changes its remote). On Windows it leaves it there and says so.
    if cfg!(not(windows)) {
        let repository = |name: &str| -> Result<PathBuf, String> {
            let dir = scratch.join(name);
            package(
                &dir,
                ["dep", "Dep", "", &format!("def dep := 5 -- {name}\n")],
            )?;
            write(&dir.join(".gitignore"), ".lake\n")?;
            git(&dir, &["init", "-q", "-b", "main"])?;
            git(&dir, &["add", "-A"])?;
            let who = ["-c", "user.name=a", "-c", "user.email=a@b"];
            git(&dir, &[&who[..], &["commit", "-qm", name]].concat())?;
            Ok(dir)
        };
        let ws = scratch.join("five");
        let from = |dir: &Path| {
            let at = dir.display();
            let require = format!("[[require]]\nname = \"dep\"\ngit = \"{at}\"\nrev = \"main\"\n");
            package(
                &ws,
                ["five", "Five", &require, "import Dep\ndef five := dep\n"],
            )
        };
        from(&repository("a-package")?)?;
        done(&ws, &["update"])?;
        done(&ws, &["build"])?;
        from(&repository("the-same-elsewhere")?)?;
        let package = ws.join(".lake/packages/dep");
        ask(
            &ws,
            &["update"],
            &package,
            &scratch.join("a-shared-package"),
        )?;
    }

    wrong.extend(others);
    Ok(wrong)
}
