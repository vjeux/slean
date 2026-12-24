//! spec 031 FR134: `cargo xtask lake-upgrade`. A package that an older slean built is, after one `lake build` with this
//! one, what a build from nothing makes: no file is left as the older one made it where this one makes another, and
//! nobody has to clean anything.

use crate::lake_repeats::{Build, CACHES, Package, builds, chosen, fresh, on_each, sleans_lake};
use crate::util::{Args, repo_root};
use slean_oracle::fetch::remove_tree;
use slean_oracle::toolchain::users_command;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  lake-upgrade --older DIR --lean-src DIR [--slean BIN] [--filter TEXT] [--jobs N]
      Checks spec 031 FR134: builds each package that lake-repeats does with the slean whose toolchain is DIR (a
      published release's, of this Lean version, unpacked), then twice with this one (BIN, default
      target/slean-toolchain/bin/lake), as packs and under SLEAN_PACK=0, each with Lake's artifact cache off
      and on (emptied in between under SLEAN_PACK=0, as the release notes ask), and compares the exit codes,
      the messages and every file with those of a build from nothing. --filter runs the packages whose path
      holds TEXT, --jobs that many at once.
";

/// How often a package that differs is built from nothing again, whether it varies by itself: an archive holds the
/// times of its files, and the list of a precompiled library's modules is named by when they were made.
const AGAIN: usize = 2;

/// What is said of a file that a build from nothing does not make.
const LEFT: &str = ": only after the older slean";

/// What `SLEAN_PACK=0` was called in sleans up to 1.6: a build of theirs without it leaves `.slean` files.
const OLDER_SWITCH: [(&str, &str); 1] = [("SLEAN_OLEAN", "1")];

/// The code of its own that a program runs in place of Lean's modules' (spec 035 FR10), where that's a library beside it, called after
/// what it was made of: an older slean's stays there, and the program loads this one's, or has it within it.
const OLD_SHIM: &str = "/bin/SleanExeShim_";

/// What builds in one copy of a package made.
struct Made {
    builds: Vec<Build>,
    files: Files,
    /// What the packages' configurations say as they are elaborated, which a build says once: Lake keeps them, and an older
    /// slean's may do, as stock Lake keeps those of another build of the same Lean.
    configured: Vec<String>,
}

/// The files of a copy, each with what's in it, a pack's by the parts it holds.
#[derive(Default)]
struct Files {
    all: BTreeMap<String, u64>,
    /// Those that name the older slean's directory: C of the package's own, compiled with the `lean.h` there, and what's
    /// linked of it. Lake builds that again for another release of Lean, not for another slean of the same
    /// one, as stock Lake does for another build of the same Lean.
    of_older: BTreeSet<String>,
}

impl Files {
    /// Whether `file`, or the file that this is the hash of or the linker's arguments for, names the older slean's
    /// directory.
    fn is_of_older(&self, file: &str) -> bool {
        let of = file.strip_suffix(".hash").or(file.strip_suffix(".rsp"));
        self.of_older.contains(of.unwrap_or(file))
    }

    /// The files that `other` has otherwise, or not at all.
    fn that_vary(&self, other: &Files) -> BTreeSet<String> {
        let one = self.all.keys().chain(other.all.keys());
        let varies = one.filter(|f| self.all.get(*f) != other.all.get(*f));
        varies.cloned().collect()
    }
}

/// The files under `dir` and what's in them, a pack's by the parts it holds, or as it is where this slean can't read
/// it. Not Lake's traces, which hold times; nor git's own files, locks and logs; nor what slean keeps beside a build and
/// checks before it uses it (the record of a build that did nothing, spec 031 FR106; the archive of a
/// directory's modules, spec 003 FR18), or no longer reads (`.lake/build/slean`, the native libraries that
/// sleans up to 1.9 made of a package).
fn files(dir: &Path, older: &Path) -> Result<Files, String> {
    let (mut found, mut dirs) = (Files::default(), vec![dir.to_path_buf()]);
    let older = older.to_string_lossy().into_owned().into_bytes();
    let hash = |bytes: &[u8]| {
        let mut h = DefaultHasher::new();
        bytes.hash(&mut h);
        h.finish()
    };
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let e = e.map_err(|e| format!("{}: {e}", d.display()))?;
            let (file, kind) = (e.path(), e.file_type().map_err(|e| e.to_string())?);
            let name = file
                .strip_prefix(dir)
                .unwrap_or(&file)
                .display()
                .to_string();
            let is = |ext: &str| file.extension().is_some_and(|x| x == ext);
            if kind.is_dir() {
                let read = e.file_name() != ".git" && !file.ends_with(".lake/build/slean");
                dirs.extend(read.then_some(file));
                continue;
            }
            let beside = e.file_name().to_string_lossy().starts_with("slean-plan.")
                || e.file_name() == ".slean-regions";
            if !kind.is_file() || beside || is("trace") || is("lock") || is("log") {
                continue;
            }
            let pack = is("slean").then(|| slean_pack::install::open(&file).ok());
            if let Some(pack) = pack.flatten() {
                let parts = slean_pack::adapter::module_files(&pack);
                for (part, bytes) in parts.map_err(|e| format!("{name}: {e}"))? {
                    let part = format!("{name}, part {}", part.level);
                    found.all.insert(part, hash(&bytes));
                }
            } else {
                let bytes = std::fs::read(&file).map_err(|e| format!("{name}: {e}"))?;
                if bytes.windows(older.len()).any(|w| w == older) {
                    found.of_older.insert(name.clone());
                }
                found.all.insert(name, hash(&bytes));
            }
        }
    }
    Ok(found)
}

/// Every `.lake` under `dir` removed.
fn forget_builds(dir: &Path) -> Result<(), String> {
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let e = e.map_err(|e| format!("{}: {e}", dir.display()))?;
        if e.file_name() == ".lake" {
            remove_tree(&e.path())?;
        } else if e.file_type().is_ok_and(|t| t.is_dir()) {
            forget_builds(&e.path())?;
        }
    }
    Ok(())
}

/// Where a package that this slean built `after` an older one is not what it makes `from_nothing`: the first build's
/// end and messages, all of the second, and the files but those in `vary`.
fn differences(from_nothing: &Made, after: &Made, vary: &BTreeSet<String>) -> Vec<String> {
    let mut all = Vec::new();
    for (n, (nothing, build)) in from_nothing.builds.iter().zip(&after.builds).enumerate() {
        let same = match n {
            // (a build after another needn't make every file again, nor get a package that is there)
            0 => {
                let said = |b: &Build| {
                    let of_what_is_there = |l: &&String| {
                        !l.contains(": materializing new dep")
                            && !from_nothing.configured.contains(l)
                    };
                    b.said.iter().filter(of_what_is_there).cloned().collect()
                };
                let (nothing_said, build_said): (Vec<_>, Vec<_>) = (said(nothing), said(build));
                (&nothing.exit, nothing_said) == (&build.exit, build_said)
            }
            _ => nothing == build,
        };
        if !same {
            all.push(format!(
                "build {}: {build:?}, from nothing {nothing:?}",
                n + 1
            ));
        }
    }
    let steady = |f: &&String| !vary.contains(*f);
    for (file, was) in from_nothing.files.all.iter().filter(|(f, _)| steady(f)) {
        match after.files.all.get(file) {
            None => all.push(format!("{file}: missing")),
            Some(is) if is != was && !after.files.is_of_older(file) => {
                all.push(format!("{file}: another"));
            }
            Some(_) => {}
        }
    }
    let new = |f: &&String| !from_nothing.files.all.contains_key(*f) && !f.contains(OLD_SHIM);
    let left = after.files.all.keys().filter(steady).filter(new);
    all.extend(left.map(|f| format!("{f}{LEFT}")));
    all
}

/// Whether the difference `d` is that a build did more than it had to.
fn is_harmless(d: &str) -> bool {
    d.starts_with("build 2: ") || d.ends_with(LEFT)
}

/// What an upgrade did to a package.
#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
struct Upgraded {
    differ: Vec<String>,
    /// What only one of two upgrades did, and did too much.
    once: Vec<String>,
    /// Of the settings, those in which the older slean's build succeeded.
    built: usize,
    /// The files that the older slean had made otherwise, or not at all.
    otherwise: usize,
    /// The files of the package's own C that stay as they were ([`Files::of_older`]).
    stay: usize,
}

/// `package` built by `older` and then by `newer`, against `newer` alone, in every setting.
fn upgrade(
    package: &Package,
    dir: &Path,
    lean: &str,
    (older, newer): (&Path, &Path),
) -> Result<Upgraded, String> {
    let mut all = Upgraded::default();
    let of_older = older.parent().and_then(Path::parent).unwrap_or(older);
    for (cache, pack) in [("false", "1"), ("false", "0"), ("true", "1"), ("true", "0")] {
        let env = [("LAKE_ARTIFACT_CACHE", cache), ("SLEAN_PACK", pack)];
        let made = |older: Option<&Path>| {
            let ws = fresh(package, dir, lean)?;
            let top = dir.join("test");
            let first = [&env[..], &OLDER_SWITCH[..usize::from(pack == "0")]].concat();
            let build = builds(1, (&ws, dir), older.unwrap_or(newer), &first)?.remove(0);
            let before = (build, files(&top, of_older)?);
            if pack == "0" {
                // (what an older slean put there has no mark of who made it: the release notes ask for this, and a
                // package may turn the cache on by itself)
                remove_tree(&dir.join("artifacts"))?;
            }
            if older.is_none() {
                // (what a first build says of the manifest it makes, the next one doesn't)
                forget_builds(&top)?;
                for cache in CACHES {
                    remove_tree(&dir.join(cache))?;
                }
            }
            let made = builds(2, (&ws, dir), newer, &env)?;
            let files = files(&top, of_older)?;
            let mut configured = Vec::new();
            if older.is_none() {
                remove_tree(&ws.join(".lake/config"))?;
                configured = builds(1, (&ws, dir), newer, &env)?.remove(0).said;
            }
            let made = Made {
                builds: made,
                files,
                configured,
            };
            Ok::<_, String>((before, made))
        };
        let (_, nothing) = made(None)?;
        let ((build, was), after) = made(Some(older))?;
        all.built += usize::from(build.exit == "Code(0)");
        let otherwise = |(f, is): &(&String, &u64)| was.all.get(*f) != Some(*is);
        all.otherwise += nothing.files.all.iter().filter(otherwise).count();
        all.stay += after.files.of_older.len();
        let mut vary = BTreeSet::new();
        let mut differ = differences(&nothing, &after, &vary);
        for _ in 0..AGAIN {
            if !differ.is_empty() {
                let again = made(None)?.1;
                vary.append(&mut again.files.that_vary(&nothing.files));
                let again = differences(&again, &after, &vary);
                differ = differences(&nothing, &after, &vary);
                differ.retain(|d| again.contains(d));
            }
        }
        let mut once = Vec::new();
        if !differ.is_empty() {
            let again = differences(&nothing, &made(Some(older))?.1, &vary);
            (once, differ) = differ
                .into_iter()
                .partition(|d| is_harmless(d) && !again.contains(d));
        }
        let what = format!(
            "{}, SLEAN_PACK={pack}, artifact cache {cache}",
            package.name
        );
        let of_this = |d| format!("{what}: {d}");
        all.differ.extend(differ.into_iter().map(of_this));
        all.once.extend(once.into_iter().map(of_this));
    }
    remove_tree(dir)?;
    Ok(all)
}

/// `cargo xtask lake-upgrade`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let options = ["older", "lean-src", "slean", "filter", "jobs"];
    let args = Args::parse(args, &options)?;
    args.check(&options)?;
    let older = args.value("older").ok_or("--older DIR is required")?;
    let older = std::path::absolute(older).map_err(|e| format!("{older}: {e}"))?;
    let (older, newer) = (older.join("bin/lake"), sleans_lake(&args)?);
    let version = |lake: &Path| {
        let out = users_command(lake.with_file_name("lean"))
            .arg("--short-version")
            .output()
            .map_err(|e| format!("{}: {e}", lake.display()))?;
        Ok::<_, String>(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let (was, is) = (version(&older)?, version(&newer)?);
    if was != is {
        return Err(format!(
            "the older slean is of Lean {was}, this one of {is}"
        ));
    }
    let lean = format!("leanprover/lean4:v{is}\n");
    let all = chosen(&args)?;
    let scratch: PathBuf = repo_root().join("target/lake-upgrade");
    let found = on_each(&all, &args, &scratch, |p, dir| {
        upgrade(p, dir, &lean, (&older, &newer)).unwrap_or_else(|why| Upgraded {
            differ: vec![format!("{}: {why}", p.name)],
            ..Upgraded::default()
        })
    })?;
    let sum = |f: fn(&Upgraded) -> usize| found.iter().map(|(_, u)| f(u)).sum::<usize>();
    let wrong: Vec<&String> = found.iter().flat_map(|(_, u)| &u.differ).collect();
    println!(
        "{} packages, each as packs and as files, with Lake's artifact cache off and on: the older slean built {} of these {}, and made {} files otherwise than this one or not at all; after an upgrade {} differences from a build from nothing, and {} in one of two upgrades where a build did too much; {} files of the packages' own C stay, compiled with the older one's lean.h",
        found.len(),
        sum(|u| u.built),
        4 * found.len(),
        sum(|u| u.otherwise),
        wrong.len(),
        sum(|u| u.once.len()),
        sum(|u| u.stay),
    );
    for d in found.iter().flat_map(|(_, u)| &u.once) {
        println!("in one of two upgrades: {d}");
    }
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "lake-upgrade:\n{}",
            wrong
                .iter()
                .map(|d| d.as_str())
                .collect::<Vec<_>>()
                .join("\n")
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR134: another end or message of the first build, anything in the second, and a file that is
    /// missing, another or left over are differences; that the first build made less is none.
    #[test]
    fn what_an_older_slean_leaves_is_a_difference() {
        let build = |jobs: &[&str], said: &[&str]| Build {
            exit: "Code(0)".into(),
            jobs: jobs.iter().map(|j| j.to_string()).collect(),
            said: said.iter().map(|s| s.to_string()).collect(),
        };
        let made = |builds: [Build; 2], files: &[(&str, u64)]| Made {
            builds: builds.into(),
            files: Files {
                all: files.iter().map(|(f, h)| (f.to_string(), *h)).collect(),
                of_older: BTreeSet::new(),
            },
            configured: vec!["warning: an old option".into()],
        };
        let none_vary = BTreeSet::new();
        let (all, none) = (
            || build(&["Built A", "Built A:c.o"], &["info: hello"]),
            || build(&[], &[]),
        );
        let nothing = made([all(), none()], &[("a", 1), ("b", 2)]);
        let less = made(
            [build(&["Built A"], &["info: hello"]), none()],
            &[("a", 1), ("b", 2)],
        );
        assert_eq!(
            differences(&nothing, &less, &none_vary),
            Vec::<String>::new()
        );
        // (nor that a configuration is elaborated once more, or once less)
        let says_it = |jobs: &[&str]| build(jobs, &["warning: an old option", "info: hello"]);
        let configured = made([says_it(&["Built A"]), none()], &[("a", 1), ("b", 2)]);
        assert_eq!(
            differences(&configured, &less, &none_vary),
            differences(&nothing, &configured, &none_vary)
        );
        assert!(differences(&configured, &less, &none_vary).is_empty());
        let left = made(
            [build(&["Built A"], &[]), build(&["Built A"], &[])],
            &[("a", 3), ("c", 1)],
        );
        let d = differences(&nothing, &left, &none_vary);
        let starts = [
            "build 1: ",
            "build 2: ",
            "a: another",
            "b: missing",
            "c: only after",
        ];
        assert!(
            d.len() == starts.len() && d.iter().zip(starts).all(|(d, s)| d.starts_with(s)),
            "{d:?}"
        );
        // (an object of the package's own C, and its hash, may stay as they were)
        let mut c = made(
            [build(&["Built A"], &["info: hello"]), none()],
            &[("a", 3), ("a.hash", 4), ("b", 2)],
        );
        let nothing = made([all(), none()], &[("a", 1), ("a.hash", 2), ("b", 2)]);
        assert_eq!(differences(&nothing, &c, &none_vary).len(), 2);
        c.files.of_older.insert("a".into());
        assert_eq!(differences(&nothing, &c, &none_vary), Vec::<String>::new());
        // (nor does a file count that two builds from nothing make otherwise)
        let again = made([all(), none()], &[("a", 5), ("a.hash", 2), ("b", 2)]);
        let vary = nothing.files.that_vary(&again.files);
        assert_eq!(vary, BTreeSet::from(["a".to_string()]));
        let after = made([all(), none()], &[("a", 7), ("a.hash", 6), ("b", 2)]);
        assert_eq!(differences(&nothing, &after, &vary), ["a.hash: another"]);
    }
}
