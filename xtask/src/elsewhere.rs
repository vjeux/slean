//! `cargo xtask release elsewhere` (spec 035 FR42): what a release whose archives are made here needs of another system, done by
//! machines of GitHub's (`release-check.yml`, driven through `gh`, as `release cut` drives its own): a Mac compiles the C and C++
//! of slean's crates, a Mac trains Apple Silicon's profile, and a machine of each platform checks the archive that was made for it, the
//! very file that is attached afterwards. The files that they need go there in a draft release of their own, and what they made
//! comes back as artifacts of the run.

use crate::platform::Platform;
use crate::release::{DEFAULT_REPO, Tag, bootstrapper_name, gh, sha256_file};
use crate::release_cut::{jobs, platforms_arg, platforms_json, utc_now};
use crate::util::Args;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  release elsewhere c-libraries --out DIR [--ref BRANCH] [--repo OWNER/NAME]
  release elsewhere train|verify --tag TAG --from DIR [--platforms P,P,...] [--ref BRANCH] [--repo OWNER/NAME]
      What a release whose archives are made here needs of another system (spec 035 FR42), on GitHub's machines
      (release-check.yml, started, watched and read through `gh`). c-libraries: the C and C++ of slean's crates for both
      processors of a Mac, into DIR (for ~/.cache/slean/release-deps). train: Apple Silicon's counts, with the files that
      `release pack-training` wrote into DIR; they lie in DIR/counts afterwards, for `release profile`. verify: `release
      verify` of each platform's archive in DIR (`release build --platform P --out DIR`), and on Windows `release user-check`: the
      verdicts lie beside the archives afterwards, as `release publish` wants them. The files that a machine needs go there in a
      draft release, which is deleted when all was right; called again, it uploads only what isn't there. What was right is
      fetched also when another platform wasn't: then `--platforms` names that one the next time.
";

/// The workflow's file.
const WORKFLOW: &str = "release-check.yml";

/// What a run of the workflow does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum What {
    CLibraries,
    Train,
    Verify,
}

impl What {
    const ALL: [What; 3] = [What::CLibraries, What::Train, What::Verify];

    fn name(self) -> &'static str {
        match self {
            What::CLibraries => "c-libraries",
            What::Train => "train",
            What::Verify => "verify",
        }
    }

    /// The platforms that it's for when none are named.
    fn platforms(self) -> Vec<Platform> {
        match self {
            What::CLibraries => Vec::new(),
            What::Train => vec![Platform::DarwinAarch64],
            What::Verify => {
                let all = [
                    Platform::LinuxAarch64,
                    Platform::Windows,
                    Platform::DarwinAarch64,
                    Platform::Darwin,
                ];
                all.to_vec()
            }
        }
    }

    /// The files that the machine of `platform` needs for the release `tag`.
    fn files(self, tag: &Tag, platform: Platform) -> Vec<String> {
        let with_sum = |name: String| [format!("{name}.sha256"), name];
        let mut all = vec![xtask_name(platform)];
        match self {
            What::CLibraries => all.clear(),
            What::Train => all.push(training_name(platform)),
            What::Verify => {
                all.extend(with_sum(tag.archive(platform)));
                all.extend(with_sum(bootstrapper_name(platform)));
                all.extend(platform.is_windows().then(|| starter_test_name(platform)));
            }
        }
        all
    }

    /// The jobs of a run for `platforms` that make something, as GitHub names them, each with the artifact that has it.
    fn asked(self, platforms: &[Platform]) -> Vec<(String, String)> {
        let of = |p: &Platform| {
            (
                format!("{} ({})", self.name(), p.informal()),
                self.artifact(*p),
            )
        };
        match self {
            What::CLibraries => vec![(self.name().into(), self.name().into())],
            _ => platforms.iter().map(of).collect(),
        }
    }

    /// The artifact of the run that has what it made for `platform`.
    fn artifact(self, platform: Platform) -> String {
        match self {
            What::CLibraries => "c-libraries".into(),
            What::Train => format!("counts-{}", platform.informal()),
            What::Verify => format!("verified-{}", platform.informal()),
        }
    }
}

/// This program for `platform`, beside what it's to do there.
pub fn xtask_name(platform: Platform) -> String {
    platform.program(&format!("xtask-{}", platform.informal()))
}

/// slean-start's test for `platform` (Windows), beside its archive.
pub fn starter_test_name(platform: Platform) -> String {
    platform.program(&format!("slean-start-test-{}", platform.informal()))
}

/// The packed toolchain that is trained on `platform`, with Lean's tests.
pub fn training_name(platform: Platform) -> String {
    format!("train-{}.tar.zst", platform.informal())
}

/// The draft release that has the files of a run.
fn files_tag(what: What, tag: &Tag) -> String {
    format!("files-{}-{}", what.name(), tag.name())
}

/// The `gh` call that starts a run at `branch`, for the files of the draft `files`.
fn dispatch(
    repo: &str,
    branch: &str,
    what: What,
    files: &str,
    platforms: &[Platform],
) -> Vec<String> {
    let mut argv = ["workflow", "run", WORKFLOW, "--repo", repo, "--ref", branch].map(String::from);
    let mut argv = std::mem::take(&mut argv).to_vec();
    let mut input = |name: &str, value: &str| argv.extend(["-f".into(), format!("{name}={value}")]);
    input("what", what.name());
    if what != What::CLibraries {
        input("files", files);
        input("platforms", &platforms_json(platforms));
    }
    argv
}

/// `release elsewhere`.
pub fn run(args: &Args) -> Result<(), String> {
    let named = args.positional.first().map(String::as_str);
    let what = What::ALL.into_iter().find(|w| Some(w.name()) == named);
    let what = what.ok_or("release elsewhere: c-libraries, train or verify")?;
    let repo = args.value("repo").unwrap_or(DEFAULT_REPO);
    let branch = args.value("ref").unwrap_or("main");
    let platforms = platforms_arg(args, what.platforms())?;
    let need = |flag: &str| {
        args.value(flag)
            .ok_or(format!("release elsewhere {}: --{flag}", what.name()))
    };
    let (dir, files) = match what {
        What::CLibraries => (PathBuf::from(need("out")?), String::new()),
        _ => {
            let (dir, tag) = (PathBuf::from(need("from")?), Tag::parse(need("tag")?)?);
            let files = files_tag(what, &tag);
            let of = |p: &Platform| what.files(&tag, *p);
            let names: Vec<String> = platforms.iter().flat_map(of).collect();
            if what == What::Verify {
                // (a run that goes wrong brings no verdict: none of an earlier one stays)
                for name in &names {
                    crate::release::forget_verdict(&dir.join(name))?;
                }
            }
            hand_over(repo, &files, &dir, &names)?;
            (dir, files)
        }
    };
    let started = utc_now();
    let argv = dispatch(repo, branch, what, &files, &platforms);
    gh(&argv.iter().map(String::as_str).collect::<Vec<_>>())?;
    let (run, url) = started_run(repo, &format!("{} {files}", what.name()), &started)?;
    println!("release elsewhere: {url}");
    let all = ended(repo, run)?;
    // (what was right is worth its time: the check of one platform's archive says nothing of another's)
    let (right, wrong) = what_was_right(&all, &what.asked(&platforms));
    for artifact in &right {
        bring(repo, run, artifact, &dir)?;
    }
    if !wrong.is_empty() {
        let brought = match right[..] {
            [] => String::new(),
            _ => format!("; {} brought {}", dir.display(), right.join(", ")),
        };
        return Err(format!("{url}: not right: {}{brought}", wrong.join(", ")));
    }
    if !files.is_empty() {
        gh(&["release", "delete", &files, "--repo", repo, "--yes"])?;
    }
    println!("release elsewhere {}: ok, {}", what.name(), dir.display());
    Ok(())
}

/// The files of the release `tag`, a draft too, with their SHA-256; `None`: GitHub lists no such release.
fn assets(repo: &str, tag: &str) -> Result<Option<BTreeMap<String, String>>, String> {
    let all = format!("repos/{repo}/releases?per_page=100");
    let what = ".[] | {tag_name, assets: [.assets[] | {name, digest}]}";
    for line in gh(&["api", "--paginate", &all, "--jq", what])?.lines() {
        let release: serde_json::Value =
            serde_json::from_str(line).map_err(|e| format!("GitHub's releases: {e}"))?;
        if release["tag_name"] == tag {
            let its = release["assets"].as_array().into_iter().flatten();
            let text = |v: &serde_json::Value| v.as_str().unwrap_or_default().to_string();
            return Ok(Some(
                its.map(|a| (text(&a["name"]), text(&a["digest"])))
                    .collect(),
            ));
        }
    }
    Ok(None)
}

/// Puts the files `names` of `dir` into the draft release `tag`, but for the ones that are there already.
fn hand_over(repo: &str, tag: &str, dir: &Path, names: &[String]) -> Result<(), String> {
    let mut there = assets(repo, tag)?;
    if there.is_none() {
        let notes = "Files for a run of release-check.yml. Not a release.";
        gh(&[
            "release", "create", tag, "--repo", repo, "--draft", "--title", tag, "--notes", notes,
        ])?;
        // (GitHub lists a new draft some seconds later, and nothing can be put into it before)
        for _ in 0..30 {
            std::thread::sleep(Duration::from_secs(2));
            there = assets(repo, tag)?;
            if there.is_some() {
                break;
            }
        }
    }
    let there = there.ok_or_else(|| format!("GitHub doesn't list the draft {tag} made for it"))?;
    for name in names {
        let file = dir.join(name);
        let digest = format!("sha256:{}", sha256_file(&file)?);
        if there.get(name) != Some(&digest) {
            let file = file.display().to_string();
            gh(&["release", "upload", tag, &file, "--repo", repo, "--clobber"])?;
            println!("release elsewhere: {tag}: {name}");
        }
    }
    Ok(())
}

/// The run with the name `name` that was started at `since` or later: its number and its page.
fn started_run(repo: &str, name: &str, since: &str) -> Result<(u64, String), String> {
    for _ in 0..30 {
        let runs = gh(&[
            "run",
            "list",
            "--repo",
            repo,
            "--workflow",
            WORKFLOW,
            "--limit",
            "50",
            "--json",
            "databaseId,displayTitle,createdAt,url",
        ])?;
        if let Some(run) = newest_run(&runs, name, since)? {
            return Ok(run);
        }
        std::thread::sleep(Duration::from_secs(5));
    }
    Err(format!("GitHub doesn't list the run `{name}` made for it"))
}

/// [`started_run`] in what `gh run list` says.
fn newest_run(runs: &str, name: &str, since: &str) -> Result<Option<(u64, String)>, String> {
    let runs: Vec<serde_json::Value> =
        serde_json::from_str(runs).map_err(|e| format!("gh run list: {e}"))?;
    let created = |r: &serde_json::Value| r["createdAt"].as_str().unwrap_or_default().to_string();
    let its = runs.iter().filter(|r| {
        r["displayTitle"].as_str().map(str::trim) == Some(name.trim()) && *created(r) >= *since
    });
    Ok(its.max_by_key(|r| created(r)).and_then(|r| {
        let url = r["url"].as_str().unwrap_or_default().to_string();
        Some((r["databaseId"].as_u64()?, url))
    }))
}

/// Of the jobs `asked` for, each with its artifact, the artifacts of those that were right, and the jobs that weren't; `all`: how each job
/// of the run ended. A job that is wrong may have left its artifact: `release verify` was right, and what came after it wasn't.
fn what_was_right(
    all: &[(String, String)],
    asked: &[(String, String)],
) -> (Vec<String>, Vec<String>) {
    let is = |name: &str| all.iter().find(|(n, _)| n == name).map(|(_, how)| &**how);
    let (right, wrong): (Vec<_>, Vec<_>) =
        (asked.iter()).partition(|(job, _)| is(job) == Some("success"));
    let mut names: Vec<String> = Vec::new();
    // (what they needed first: a job that never ran is wrong by another)
    let others = all.iter().map(|(name, _)| name).filter(|name| {
        !asked.iter().any(|(job, _)| job == *name)
            && !matches!(is(name), Some("success" | "skipped"))
    });
    names.extend(others.cloned());
    names.extend(wrong.iter().map(|(job, _)| match is(job) {
        Some("skipped") | None => format!("{job} (it didn't run)"),
        _ => job.clone(),
    }));
    (right.into_iter().map(|(_, a)| a.clone()).collect(), names)
}

/// Says how the jobs of `run` go until all have ended: each one's name and how it ended.
fn ended(repo: &str, run: u64) -> Result<Vec<(String, String)>, String> {
    let mut said: BTreeMap<String, String> = BTreeMap::new();
    loop {
        let all = jobs(repo, run)?;
        for (name, status, conclusion) in &all {
            let is = if status == "completed" {
                conclusion
            } else {
                status
            };
            if said.insert(name.clone(), is.clone()).as_ref() != Some(is) {
                println!("release elsewhere: {name}: {is}");
            }
        }
        let ended = |(_, status, _): &(String, String, String)| status == "completed";
        // (a job that needs others is listed when these have ended)
        let whole = gh(&[
            "run",
            "view",
            &run.to_string(),
            "--repo",
            repo,
            "--json",
            "status",
            "--jq",
            ".status",
        ])?;
        if whole.trim() == "completed" && all.iter().all(ended) {
            return Ok(all.into_iter().map(|(name, _, how)| (name, how)).collect());
        }
        std::thread::sleep(Duration::from_secs(20));
    }
}

/// Puts what the artifact `artifact` of `run` has into `dir`.
fn bring(repo: &str, run: u64, artifact: &str, dir: &Path) -> Result<(), String> {
    let to = dir.join(artifact);
    let _ = std::fs::remove_dir_all(&to);
    let (run, into) = (run.to_string(), to.display().to_string());
    gh(&[
        "run", "download", &run, "--repo", repo, "--name", artifact, "--dir", &into,
    ])?;
    let brought = take(&to, dir)?;
    println!("release elsewhere: {artifact}: {}", brought.join(", "));
    Ok(())
}

/// Moves what is in `from` into `dir`, each file and directory in the place of what had its name there: an earlier training's
/// counts would be merged with the new ones.
fn take(from: &Path, dir: &Path) -> Result<Vec<String>, String> {
    let io = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let mut taken = Vec::new();
    for entry in std::fs::read_dir(from).map_err(|e| io(from, e))? {
        let entry = entry.map_err(|e| io(from, e))?;
        let at = dir.join(entry.file_name());
        let _ = std::fs::remove_dir_all(&at);
        std::fs::rename(entry.path(), &at).map_err(|e| io(&at, e))?;
        taken.push(entry.file_name().to_string_lossy().into_owned());
    }
    let _ = std::fs::remove_dir_all(from);
    taken.sort();
    Ok(taken)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR42: each machine gets this program for its platform with what it works on, by the names that the workflow
    /// asks for, and what comes back has the names that it gives.
    #[test]
    fn a_machine_of_githubs_gets_what_it_works_on() {
        let yml = include_str!("../../.github/workflows/release-check.yml");
        let tag = Tag::parse("v4.36.0-slean.1.13.0").unwrap();
        let of = |what: What, p| what.files(&tag, p).join(" ");
        assert_eq!(
            of(What::Train, Platform::DarwinAarch64),
            "xtask-darwin_aarch64 train-darwin_aarch64.tar.zst"
        );
        assert_eq!(
            of(What::Verify, Platform::Windows),
            "xtask-windows.exe slean-4.36.0-slean.1.13.0-windows.tar.zst.sha256 \
             slean-4.36.0-slean.1.13.0-windows.tar.zst slean-install-windows-x86_64.exe.sha256 slean-install-windows-x86_64.exe slean-start-test-windows.exe"
        );
        // (`gh release download` takes globs: each file is under one of these, and no other platform's archive is)
        let globs = [
            "xtask-$PLATFORM*",
            "slean-install-$PLATFORM*",
            "slean-start-test-$PLATFORM*",
            "*-$PLATFORM.tar.zst*",
        ];
        for glob in globs {
            assert!(yml.contains(&format!("--pattern \"{glob}\"")), "{glob}");
        }
        let matches = |name: &str, p: Platform| {
            globs.iter().any(|glob| {
                let glob = glob.replace("$PLATFORM", p.informal());
                let glob = glob.strip_suffix('*').unwrap_or(&glob);
                match glob.strip_prefix('*') {
                    Some(within) => name.contains(within),
                    None => name.starts_with(glob),
                }
            })
        };
        for what in [What::Train, What::Verify] {
            for p in what.platforms() {
                for name in what.files(&tag, p) {
                    assert!(matches(&name, p), "{name}");
                }
                let from = yml.find(&format!(
                    "name: {}-${{{{ matrix.platform }}}}",
                    what.artifact(p).split('-').next().unwrap()
                ));
                assert!(from.is_some(), "{}", what.artifact(p));
                for other in What::Verify.platforms().into_iter().filter(|o| *o != p) {
                    assert!(
                        !matches(&tag.archive(other), p),
                        "{other:?}'s is not {p:?}'s"
                    );
                }
            }
        }
        assert!(yml.contains(&format!(
            "name: {}\n",
            What::CLibraries.artifact(Platform::Darwin)
        )));
        assert!(yml.contains("\nrun-name: ${{ inputs.what }} ${{ inputs.files }}\n"));
        let call = dispatch("a/b", "main", What::Verify, "files-x", &[Platform::Windows]).join(" ");
        assert_eq!(
            call,
            "workflow run release-check.yml --repo a/b --ref main -f what=verify -f files=files-x -f platforms=[\"windows\"]"
        );
        for input in ["what", "files", "platforms"] {
            assert!(yml.contains(&format!("\n      {input}:\n")), "{input}");
        }
        let call = dispatch("a/b", "main", What::CLibraries, "", &[]).join(" ");
        assert!(call.ends_with("--ref main -f what=c-libraries"), "{call}");
    }

    /// spec 035 FR42: of a run in which one platform's archive is wrong, the others' verdicts are brought, and it isn't right; a verdict
    /// isn't that its job left before a later step was wrong; and the jobs have the names that GitHub gives them.
    #[test]
    fn what_was_right_is_brought_from_a_run_that_wasnt() {
        let all = |of: &[(&str, &str)]| -> Vec<(String, String)> {
            of.iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect()
        };
        let two = [Platform::Windows, Platform::LinuxAarch64];
        let asked = What::Verify.asked(&two);
        let files = [
            ("files (windows)", "success"),
            ("files (linux_aarch64)", "success"),
        ];
        let ended = |windows: &'static str, arm: &'static str| {
            let its = [
                ("train", "skipped"),
                ("c-libraries", "skipped"),
                files[0],
                files[1],
            ];
            let its = [
                &its[..],
                &[
                    ("verify (windows)", windows),
                    ("verify (linux_aarch64)", arm),
                ],
            ];
            what_was_right(&all(&its.concat()), &asked)
        };
        let both = ["verified-windows", "verified-linux_aarch64"].map(String::from);
        assert_eq!(ended("success", "success"), (both.to_vec(), vec![]));
        let (right, wrong) = ended("failure", "success");
        assert_eq!(
            (&right[..], &wrong[..]),
            (&both[1..], &["verify (windows)".to_string()][..])
        );
        assert_eq!(ended("failure", "cancelled").0, Vec::<String>::new());
        // the files didn't get there, so that nothing was checked
        let none = all(&[("files (windows)", "failure"), ("verify", "skipped")]);
        let (right, wrong) = what_was_right(&none, &What::Verify.asked(&two[..1]));
        assert!(right.is_empty(), "{right:?}");
        assert_eq!(
            wrong,
            ["files (windows)", "verify (windows) (it didn't run)"]
        );

        let yml = include_str!("../../.github/workflows/release-check.yml");
        for what in What::ALL {
            let job = format!("\n  {}:\n", what.name());
            let its = yml.split(&job).nth(1).expect(what.name());
            let its = its.split("\n    steps:\n").next().unwrap();
            assert!(!its.contains("\n    name:"), "{job}");
            assert_eq!(
                its.contains("\n        platform: "),
                what != What::CLibraries
            );
        }
    }

    /// spec 035 FR42: what a run brings takes the place of what an earlier one brought.
    #[test]
    fn what_a_run_brings_replaces_what_was_there() {
        let dir = std::env::temp_dir().join(format!("slean-elsewhere-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |f: &str, text: &str| {
            let f = dir.join(f);
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
            std::fs::write(f, text).unwrap();
        };
        write("counts/old.profraw", "");
        write("a.verified.json", "old");
        write("slean.tar.zst", "archive");
        write("run/counts/new.profraw", "");
        write("run/a.verified.json", "new");
        let taken = take(&dir.join("run"), &dir).unwrap();
        assert_eq!(taken, ["a.verified.json", "counts"]);
        let mut there = Vec::new();
        crate::util::walk(&dir, &mut there);
        there.sort();
        let there: Vec<_> = there
            .iter()
            .map(|f| f.strip_prefix(&dir).unwrap())
            .collect();
        let want = ["a.verified.json", "counts/new.profraw", "slean.tar.zst"];
        assert_eq!(there, want.map(Path::new));
        assert_eq!(std::fs::read(dir.join("a.verified.json")).unwrap(), b"new");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 035 FR42: the run that was started is told from another version's at the same time and from an earlier one.
    #[test]
    fn a_run_is_found_by_its_name_and_time() {
        let run = |id: u64, title: &str, created: &str| {
            format!(
                "{{\"databaseId\": {id}, \"displayTitle\": \"{title}\", \"createdAt\": \"{created}\", \"url\": \"u{id}\"}}"
            )
        };
        let runs = [
            run(4, "verify files-b", "2026-12-25T11:00:09Z"),
            run(3, "verify files-a", "2026-12-25T11:00:08Z"),
            run(2, "train files-a", "2026-12-25T11:00:08Z"),
            run(1, "verify files-a", "2026-12-25T10:00:00Z"),
        ];
        let runs = format!("[{}]", runs.join(","));
        let found = |name: &str, since: &str| newest_run(&runs, name, since).unwrap();
        assert_eq!(
            found("verify files-a", "2026-12-25T11:00:07Z"),
            Some((3, "u3".into()))
        );
        assert_eq!(found("verify files-c", "2026-12-25T11:00:07Z"), None);
        assert_eq!(found("train files-a", "2026-12-25T11:00:09Z"), None);
    }
}
