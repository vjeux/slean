//! spec 031 FR133: `cargo xtask lake-repeats`. Every package of Lean's Lake tests and of ours is built from nothing and
//! then twice more, by stock Lake and by slean: each build must build what stock Lake's builds, say what it
//! says and end as it does. (Dec 22: with Lake's artifact cache on, every build of slean's compiled all of a
//! program's objects again. The answers were right, so no check saw it.)

use crate::util::{Args, repo_root};
use slean_oracle::fetch::{copy_tree, remove_tree};
use slean_oracle::process::{self, Spec};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

pub const USAGE: &str = "  lake-repeats --lean-src DIR [--slean BIN] [--reference LAKE] [--filter TEXT] [--jobs N]
      Checks spec 031 FR133: builds each package under DIR's (Lean's source tree) tests/lake/{tests,examples}
      and under tests/soundness/packages three times from nothing, with stock Lake (LAKE, default
      $LEAN_SYSROOT/bin/lake), with slean's (BIN, default target/slean-toolchain/bin/lake) and with
      slean's under SLEAN_PACK=0, each with Lake's artifact cache off and on, and compares the exit
      codes, the jobs that did something and the messages, build by build. --filter runs the
      packages whose path holds TEXT, --jobs that many at once (default: a processor in 16, at most 12).
";

/// How often each package is built.
const BUILDS: usize = 3;

/// How often stock Lake is asked again whether its own answer varies.
const AGAIN: usize = 3;

/// The packages that slean builds otherwise than stock Lake, and why (`DIFFERENCES.md`).
const KNOWN: &[(&str, &str)] = &[(
    "tests/lake/tests/check-audit-reject",
    "stock Lean accepts a natural number literal that holds a negative number, and with it a proof of False",
)];

/// The jobs' native files of a library that Lake precompiles, which slean makes only when something needs them
/// (spec 015 FR21).
const PRECOMPILED: [&str; 3] = [":c.o", ":dynlib", ":shared"];

/// A package: its name, the directory a copy is made of (a package of Lean's tests may name its neighbours in
/// the test's directory), and its own directory there.
pub(crate) struct Package {
    pub(crate) name: String,
    top: PathBuf,
    within: PathBuf,
    precompiles: bool,
}

/// The packages in the directories under `group`, one test each, their names from `root` on.
fn packages(root: &Path, group: &str, out: &mut Vec<Package>) -> Result<(), String> {
    fn of(top: &Path, dir: &Path, name: &str, out: &mut Vec<Package>) -> Result<(), String> {
        let config =
            ["lakefile.lean", "lakefile.toml"].map(|f| std::fs::read_to_string(dir.join(f)));
        let config: Vec<String> = config.into_iter().flatten().collect();
        if !config.is_empty() {
            out.push(Package {
                name: name.to_string(),
                top: top.to_path_buf(),
                within: dir.strip_prefix(top).unwrap_or(dir).to_path_buf(),
                precompiles: config.iter().any(|c| c.contains("precompile")),
            });
        }
        for sub in directories(dir)? {
            let file = sub.file_name().unwrap_or_default().to_string_lossy();
            if file != ".lake" && file != ".git" {
                of(top, &sub, &format!("{name}/{file}"), out)?;
            }
        }
        Ok(())
    }
    for test in directories(&root.join(group))? {
        let name = format!(
            "{group}/{}",
            test.file_name().unwrap_or_default().to_string_lossy()
        );
        of(&test, &test, &name, out)?;
    }
    Ok(())
}

/// The directories in `dir`, sorted.
fn directories(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut all: Vec<PathBuf> = entries
        .flatten()
        .filter(|e| e.file_type().is_ok_and(|t| t.is_dir()))
        .map(|e| e.path())
        .collect();
    all.sort();
    Ok(all)
}

/// What one build did.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Build {
    /// How it ended.
    pub(crate) exit: String,
    /// The jobs it names, each with what it did (`Built A:c.o`).
    pub(crate) jobs: BTreeSet<String>,
    /// Its messages, sorted.
    pub(crate) said: Vec<String>,
}

/// What a build did whose output is `log`, `names` in it said otherwise: each directory of its own by a name that
/// all sides share.
fn read(exit: String, log: &str, names: &[(&Path, &str)]) -> Build {
    let mut log = log.to_string();
    for (dir, name) in names {
        log = log.replace(&*dir.to_string_lossy(), name);
    }
    let mut build = Build {
        exit,
        ..Build::default()
    };
    for line in log.lines() {
        if ["info: ", "warning: ", "error: "]
            .iter()
            .any(|p| line.starts_with(p))
        {
            build.said.push(line.to_string());
        } else if let Some((mark, job)) = line.split_once("] ")
            && mark.contains(" [")
        {
            // (`✔ [3/8] Built A:c.o (57ms)`)
            let job = job.rsplit_once(" (").map_or(job, |(j, _)| j);
            build.jobs.insert(job.to_string());
        }
    }
    build.said.sort();
    build
}

/// Where slean's builds differ from stock Lake's, build by build. `precompiles`: the package has a library that Lake
/// precompiles.
fn differences(stock: &[Build], slean: &[Build], precompiles: bool) -> Vec<String> {
    let mut all = Vec::new();
    for (n, (theirs, ours)) in stock.iter().zip(slean).enumerate() {
        let mut theirs = theirs.clone();
        if precompiles {
            let native = |j: &str| PRECOMPILED.iter().any(|p| j.ends_with(p));
            theirs.jobs.retain(|j| ours.jobs.contains(j) || !native(j));
        }
        if theirs == *ours {
            continue;
        }
        let only = |a: &BTreeSet<String>, b: &BTreeSet<String>| {
            a.difference(b).cloned().collect::<Vec<_>>()
        };
        let said = |b: &Build| b.said.iter().cloned().collect::<BTreeSet<_>>();
        all.push(format!(
            "build {}: {} (stock {}); jobs only here {:?}, only stock's {:?}; said only here {:?}, only by stock {:?}",
            n + 1,
            ours.exit,
            theirs.exit,
            only(&ours.jobs, &theirs.jobs),
            only(&theirs.jobs, &ours.jobs),
            only(&said(ours), &said(&theirs)),
            only(&said(&theirs), &said(ours)),
        ));
    }
    all
}

/// The directories beside a copy that its builds have to themselves: a home, slean's caches and Lake's artifacts.
pub(crate) const CACHES: [&str; 3] = ["home", "caches", "artifacts"];

/// A fresh copy of `package` in `dir`, for the Lean version `lean`: its directory there.
pub(crate) fn fresh(package: &Package, dir: &Path, lean: &str) -> Result<PathBuf, String> {
    remove_tree(dir)?;
    let copy = dir.join("test");
    copy_tree(&package.top, &copy, &[".lake", ".git"])?;
    let ws = copy.join(&package.within);
    if !ws.join("lean-toolchain").is_file() {
        std::fs::write(ws.join("lean-toolchain"), lean)
            .map_err(|e| format!("{}: {e}", ws.display()))?;
    }
    Ok(ws)
}

/// `n` builds in the package `ws` of the copy at `dir` by `lake`, with these variables.
pub(crate) fn builds(
    n: usize,
    (ws, dir): (&Path, &Path),
    lake: &Path,
    env: &[(&str, &str)],
) -> Result<Vec<Build>, String> {
    let bin = lake.parent().unwrap_or(lake);
    let toolchain = bin.parent().unwrap_or(bin);
    let mut path = vec![bin.to_path_buf()];
    path.extend(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    ));
    let mut spec = slean_oracle::toolchain::clean_env(Spec::new(lake, ws));
    spec.args = vec!["build".into()];
    spec.timeout = Duration::from_secs(600);
    let mut set = |k: &str, v: std::ffi::OsString| spec.env.push((k.into(), Some(v)));
    set(
        "PATH",
        std::env::join_paths(path).map_err(|e| e.to_string())?,
    );
    for (k, sub) in ["HOME", "XDG_CACHE_HOME", "LAKE_CACHE_DIR"]
        .into_iter()
        .zip(CACHES)
    {
        set(k, dir.join(sub).into_os_string());
    }
    set("LEAN_NUM_THREADS", "4".into());
    set("SLEAN_CDN", "0".into());
    env.iter().for_each(|(k, v)| set(k, v.into()));
    let names = [(dir, "<dir>"), (toolchain, "<toolchain>")];
    let log = dir.join("build.log");
    let one = |_| {
        let ended = process::run(&spec, &log)?;
        let text = std::fs::read(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let text = String::from_utf8_lossy(&text);
        Ok(read(format!("{:?}", ended.exit), &text, &names))
    };
    (0..n).map(one).collect()
}

/// The builds of a fresh copy of `package` in `dir` by `lake`, with these variables.
fn build(
    package: &Package,
    dir: &Path,
    lake: &Path,
    env: &[(&str, &str)],
) -> Result<Vec<Build>, String> {
    let ws = fresh(package, dir, crate::util::TOOLCHAIN_FILE)?;
    let all = builds(BUILDS, (&ws, dir), lake, env)?;
    remove_tree(dir)?;
    Ok(all)
}

/// How slean builds a package otherwise than stock Lake, and whether it compiled objects again that it needn't
/// ([`take_out_known`]).
type Compared = (Vec<String>, bool);

/// How slean builds `package` otherwise than stock Lake, whose own answer may vary: a difference that stock Lake has
/// too when it's asked again is none.
fn compare(package: &Package, dir: &Path, stock: &Path, slean: &Path) -> Result<Compared, String> {
    let (mut all, mut again) = (Vec::new(), false);
    for cache in ["false", "true"] {
        let of_cache = ("LAKE_ARTIFACT_CACHE", cache);
        let theirs = build(package, dir, stock, &[of_cache])?;
        for (side, pack) in [
            ("slean", None),
            ("slean with SLEAN_PACK=0", Some(("SLEAN_PACK", "0"))),
        ] {
            let env: Vec<_> = [of_cache].into_iter().chain(pack).collect();
            let mut ours = build(package, dir, slean, &env)?;
            if cache == "true" && pack.is_none() {
                again |= take_out_known(&mut ours, &theirs);
            }
            let mut differ = differences(&theirs, &ours, package.precompiles);
            for _ in 0..AGAIN {
                if differ.is_empty() {
                    break;
                }
                let theirs = build(package, dir, stock, &[of_cache])?;
                if differences(&theirs, &ours, package.precompiles).is_empty() {
                    differ.clear();
                }
            }
            let what = format!("{}, {side}, artifact cache {cache}", package.name);
            all.extend(differ.into_iter().map(|d| format!("{what}, {d}")));
        }
    }
    Ok((all, again))
}

/// Takes out of slean's builds `ours` after the first one what they are known to do too much with Lake's artifact cache on, and
/// stock Lake's `theirs` don't, and says whether there was any: as packs, a build copies the modules out of the
/// cache each time, since it doesn't know a file of the build directory for the cache's (spec 031 FR60), and
/// compiles their objects again, after `leanir`'s part where their code is postponed. 1.9.0 did so too.
fn take_out_known(ours: &mut [Build], theirs: &[Build]) -> bool {
    let mut any = false;
    for (ours, theirs) in ours.iter_mut().zip(theirs).skip(1) {
        let all = ours.jobs.len();
        let known = |j: &String| {
            [":c.o", ":irArts"].iter().any(|x| j.ends_with(x)) && !theirs.jobs.contains(j)
        };
        ours.jobs.retain(|j| !known(j));
        any |= ours.jobs.len() < all;
    }
    any
}

/// The packages of Lean's sources `lean_src` and of ours whose path holds `--filter`'s text.
pub(crate) fn chosen(args: &Args) -> Result<Vec<Package>, String> {
    let lean_src = args
        .value("lean-src")
        .ok_or("--lean-src DIR (Lean's source tree) is required")?;
    let mut all = Vec::new();
    for group in ["tests/lake/tests", "tests/lake/examples"] {
        packages(Path::new(lean_src), group, &mut all)?;
    }
    packages(&repo_root(), "tests/soundness/packages", &mut all)?;
    let filter = args.value("filter").unwrap_or("");
    all.retain(|p| p.name.contains(filter));
    match all.is_empty() {
        true => Err(format!("no package has `{filter}` in its path")),
        false => Ok(all),
    }
}

/// `--slean`'s `lake`, or the one of the toolchain built here.
pub(crate) fn sleans_lake(args: &Args) -> Result<PathBuf, String> {
    let lake = match args.value("slean") {
        Some(lake) => PathBuf::from(lake),
        None => repo_root().join("target/slean-toolchain/bin/lake"),
    };
    std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))
}

/// What `f` finds in each of the packages `all`, given a directory of its own under `scratch`: `--jobs` at once.
pub(crate) fn on_each<'a, T: Send + Ord>(
    all: &'a [Package],
    args: &Args,
    scratch: &Path,
    f: impl Fn(&Package, &Path) -> T + Sync,
) -> Result<Vec<(&'a str, T)>, String> {
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let at_once = match args.value("jobs") {
        Some(n) => n.parse().map_err(|e| format!("--jobs {n}: {e}"))?,
        None => (threads / 16).clamp(1, 12),
    };
    remove_tree(scratch)?;
    let (next, found) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    std::thread::scope(|s| {
        for _ in 0..at_once {
            s.spawn(|| {
                while let Some(p) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let of = f(p, &scratch.join(p.name.replace('/', "-")));
                    found.lock().unwrap().push((p.name.as_str(), of));
                }
            });
        }
    });
    let mut found = found.into_inner().unwrap();
    found.sort();
    Ok(found)
}

/// `cargo xtask lake-repeats`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let options = ["lean-src", "slean", "reference", "filter", "jobs"];
    let args = Args::parse(args, &options)?;
    args.check(&options)?;
    let all = chosen(&args)?;
    let slean = sleans_lake(&args)?;
    let stock = crate::util::stock_program(args.value("reference"), "lake")?;
    let scratch = repo_root().join("target/lake-repeats");
    let found = on_each(&all, &args, &scratch, |p, dir| {
        compare(p, dir, &stock, &slean)
            .unwrap_or_else(|why| (vec![format!("{}: {why}", p.name)], false))
    })?;
    let again = found.iter().filter(|(_, (_, again))| *again).count();
    let found: Vec<_> = found.into_iter().map(|(p, (d, _))| (p, d)).collect();
    let mut wrong = judge(&found);
    if again == 0 && args.value("filter").is_none() {
        wrong.push(
            "with Lake's artifact cache on, no build compiles objects again any more: take `take_out_known` out"
                .into(),
        );
    }
    println!(
        "{} packages, each built {BUILDS} times by stock Lake, by slean and with SLEAN_PACK=0, with Lake's artifact cache off and on: {} as stock Lake's ({again} but for objects compiled again with the cache on), {} of the {} listed otherwise, {} differences",
        found.len(),
        found.iter().filter(|(_, d)| d.is_empty()).count(),
        found
            .iter()
            .filter(|(p, d)| !d.is_empty() && why(p).is_some())
            .count(),
        KNOWN.len(),
        wrong.len(),
    );
    match wrong.is_empty() {
        true => Ok(()),
        false => Err(format!("lake-repeats:\n{}", wrong.join("\n"))),
    }
}

/// Why slean builds the package `name` otherwise than stock Lake, if it's listed.
fn why(name: &str) -> Option<&'static str> {
    KNOWN.iter().find(|(p, _)| *p == name).map(|(_, why)| *why)
}

/// What's wrong with these packages' differences: one that isn't listed, and a listed package that has none.
fn judge(found: &[(&str, Vec<String>)]) -> Vec<String> {
    let of = |(package, differ): &(&str, Vec<String>)| match why(package) {
        None => differ.clone(),
        Some(_) if !differ.is_empty() => Vec::new(),
        Some(why) => vec![format!(
            "{package}: as stock Lake's now, take it off the list ({why})"
        )],
    };
    found.iter().flat_map(of).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR133: what a build's output says, without its times and its directories.
    #[test]
    fn a_builds_output_is_read() {
        let log = "ℹ [2/6] Built A (1.2s)\ninfo: A.lean:1:0: /w/a says\n✔ [3/6] Built A:c.o (with exports) (57ms)\n\
                   ✖ [4/6] Building B\nerror: B.lean:3:1: no\nSome required targets logged failures:\n- B\nerror: build failed\n";
        let b = read("Code(1)".into(), log, &[(Path::new("/w"), "<dir>")]);
        let jobs = ["Built A", "Built A:c.o (with exports)", "Building B"].map(String::from);
        assert_eq!(b.jobs, jobs.into());
        let said = [
            "error: B.lean:3:1: no",
            "error: build failed",
            "info: A.lean:1:0: <dir>/a says",
        ];
        assert_eq!(
            (b.exit.as_str(), b.said),
            ("Code(1)", said.map(String::from).into())
        );
    }

    /// spec 031 FR133: what slean's builds are known to do too much with the artifact cache on is taken out of the builds
    /// after the first, and nothing else.
    #[test]
    fn only_objects_compiled_again_are_known() {
        let build = |jobs: &[&str]| Build {
            jobs: jobs.iter().map(|j| j.to_string()).collect(),
            ..Build::default()
        };
        let theirs = [build(&["Built A", "Built A:c.o"]), build(&["Built t:c.o"])];
        let mut ours = [
            build(&["Built A", "Built A:c.o", "Built B:c.o"]),
            build(&[
                "Built A",
                "Built A:c.o",
                "Built A:irArts",
                "Built t:c.o",
                "Built m:exe",
            ]),
        ];
        assert!(take_out_known(&mut ours, &theirs));
        let left = ["Built A", "Built m:exe", "Built t:c.o"].map(String::from);
        assert_eq!((ours[0].jobs.len(), &ours[1].jobs), (3, &left.into()));
        assert!(!take_out_known(&mut ours, &theirs));
    }

    /// spec 031 FR133: a job, a message or an end that stock Lake's build has not, or has alone, is a difference in any of
    /// the builds, but for the native files that stock Lake makes of a precompiled library; a package on the
    /// list may differ, and must.
    #[test]
    fn a_build_that_does_more_than_stock_lakes_differs() {
        let build = |jobs: &[&str], said: &[&str]| Build {
            exit: "Code(0)".into(),
            jobs: jobs.iter().map(|j| j.to_string()).collect(),
            said: said.iter().map(|s| s.to_string()).collect(),
        };
        let first = build(&["Built A", "Built A:c.o"], &["info: hello"]);
        let nothing = build(&[], &[]);
        let stock = [first.clone(), nothing.clone()];
        assert!(differences(&stock, &stock, false).is_empty());
        for second in [build(&["Built A:c.o"], &[]), build(&[], &["info: hello"])] {
            let d = differences(&stock, &[first.clone(), second], true);
            assert!(d.len() == 1 && d[0].starts_with("build 2: "), "{d:?}");
        }
        let failed = Build {
            exit: "Code(1)".into(),
            ..first.clone()
        };
        assert_eq!(
            differences(&stock, &[failed, nothing.clone()], true).len(),
            1
        );
        let without = [build(&["Built A"], &["info: hello"]), nothing];
        assert!(differences(&stock, &without, true).is_empty());
        assert_eq!(differences(&stock, &without, false).len(), 1);
        let one = || vec!["build 2: …".to_string()];
        assert_eq!(
            judge(&[("p", vec![]), (KNOWN[0].0, one())]),
            Vec::<String>::new()
        );
        assert_eq!(judge(&[("p", one()), (KNOWN[0].0, vec![])]).len(), 2);
    }
}
