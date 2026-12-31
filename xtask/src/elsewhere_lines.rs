//! `cargo xtask elsewhere` (spec 040 FR137): what slean does on macOS and Windows, which none of our own machines has. Lines, each run on a
//! machine of GitHub's of each platform (`elsewhere.yml`, driven through `gh` as `release elsewhere` drives its own), in a checkout with Rust and
//! stock Lean, whatever became of the line before; with `--compare` the lines that hold slean beside stock Lean there, file by file. What they
//! said comes back whole.

use crate::elsewhere::{ended, hand_over, started_run, what_was_right};
use crate::platform::Platform;
use crate::release::{DEFAULT_REPO, LEAN_VERSION, gh, sha256_file};
use crate::release_cut::{platforms_arg, platforms_json, utc_now};
use crate::util::Args;
use std::path::{Path, PathBuf};

#[cfg(test)]
mod there;

pub const USAGE: &str = "  elsewhere --out DIR [--platforms P,P,...] [--parts N] [--with DIR] [--minutes N] [--mac 15|26] [--ref BRANCH] [--commit SHA] [--repo OWNER/NAME] LINE...
  elsewhere --compare [--filter TEXT] --with DIR --out DIR [...]
      Runs each LINE (`cargo test -p slean-os`; quote it) with bash on a machine of GitHub's of each platform (darwin_aarch64 and windows, if
      none is named), one after the other and all of them, in a checkout of BRANCH (main), with Rust there and stock Lean in LEAN_SYSROOT
      (spec 040 FR137; elsewhere.yml, started, watched and read through `gh`). It has to be on GitHub: what isn't pushed isn't run. A line is
      ended after 60 minutes, or --minutes N. --parts N:
      N machines of each platform, whose lines have their number in $PART. --mac: the macOS of Apple Silicon's, 15 if none is named. --with DIR: what is in DIR/<platform> goes there, too, into the
      directory `with`. --compare: slean's own tests and Lean's, by slean and by stock Lean, both sides' output compared: DIR/<platform> has the
      platform's archive (slean-*-<platform>.tar.zst) and `release xtask --platform P`'s program; in 4 parts unless --parts says another number.
      What each line said is in OUT/<platform>-<part>/<number>.txt, and lines.txt there says how each ended.
";

/// The workflow's file.
const WORKFLOW: &str = "elsewhere.yml";

/// The versions of macOS that GitHub has machines of Apple Silicon with (`macos-<version>`). It waits a day for a machine of any other name.
const MACS: [&str; 2] = ["15", "26"];

/// The macOS that `--mac` names, for the machines of Apple Silicon among `platforms`: `None` leaves it to the workflow.
fn mac_arg<'a>(args: &'a Args, platforms: &[Platform]) -> Result<Option<&'a str>, String> {
    let mac = args.value("mac");
    match mac {
        Some(mac) if !MACS.contains(&mac) => Err(format!("--mac: one of {}", MACS.join(", "))),
        Some(_) if !platforms.contains(&Platform::DarwinAarch64) => {
            Err("--mac: it's for Apple Silicon's machine, and that isn't asked".into())
        }
        _ => Ok(mac),
    }
}

/// How many minutes a comparison has for the items that run when it stops: the longest take ten.
const LAST_ITEMS: u32 = 15;

/// The corpora of `--compare`, which need nothing but the two toolchains (and Lean's sources, which they get from GitHub).
const COMPARED: [&str; 2] = ["slean-tests", "lean-files"];

/// The lines that compare slean with stock Lean on a machine that has its part of `parts`; `filter`: only the items that have it in their name. Each
/// says all that it has found (`--details`), and stops by itself before the machine ends it, or nothing would come back.
fn comparing(parts: usize, filter: Option<&str>) -> Vec<String> {
    let only = filter.map_or(String::new(), |f| format!(" --filter {f}"));
    let of = |corpus: &str| {
        format!(
            "with/xtask-$PLATFORM oracle {corpus} --strict --no-latest --slean with/slean-*-$PLATFORM.tar.zst \
             --reference \"$LEAN_SYSROOT\" --shard $PART/{parts} --minutes $((MINUTES > 2 * {LAST_ITEMS} ? MINUTES - {LAST_ITEMS} : MINUTES)) \
             --details 1000{only}"
        )
    };
    COMPARED.map(of).to_vec()
}

/// The `gh` call that starts the run `name` of `lines`.
fn dispatch(
    repo: &str,
    branch: &str,
    name: &str,
    lines: &[String],
    platforms: &[Platform],
    parts: usize,
    more: &[(&str, &str)],
) -> Vec<String> {
    let argv = ["workflow", "run", WORKFLOW, "--repo", repo, "--ref", branch];
    let mut argv = argv.map(String::from).to_vec();
    let mut input = |name: &str, value: &str| argv.extend(["-f".into(), format!("{name}={value}")]);
    input("name", name);
    input("lines", &lines.join("\n"));
    input("platforms", &platforms_json(platforms));
    let numbers: Vec<String> = (1..=parts).map(|n| n.to_string()).collect();
    input("parts", &format!("[{}]", numbers.join(",")));
    input("stock", LEAN_VERSION);
    more.iter().for_each(|(name, value)| input(name, value));
    argv
}

/// What the machine of `platform` gets, as one file in `to`: all that's in `from/<platform>`, each file one that may be run.
fn packed(from: &Path, platform: Platform, to: &Path) -> Result<(String, String), String> {
    let dir = from.join(platform.informal());
    let of = |e: std::io::Error| format!("{}: {e}", dir.display());
    let mut files = Vec::new();
    crate::util::walk(&dir, &mut files);
    files.sort();
    if files.is_empty() {
        return Err(format!("{}: nothing is there", dir.display()));
    }
    let name = format!("with-{}.tar", platform.informal());
    let file = to.join(&name);
    let mut tar = tar::Builder::new(std::fs::File::create(&file).map_err(of)?);
    for f in &files {
        let inside = f.strip_prefix(&dir).map_err(|e| e.to_string())?;
        let mut header = tar::Header::new_gnu();
        header.set_size(std::fs::metadata(f).map_err(of)?.len());
        header.set_mode(0o755);
        let read = std::fs::File::open(f).map_err(of)?;
        tar.append_data(&mut header, inside, read).map_err(of)?;
    }
    tar.into_inner().map_err(of)?;
    let sum = sha256_file(&file)?;
    Ok((name, sum))
}

/// `N of M items right` of `text`, what a corpus of the oracle said at its end, with the corpus' name.
fn items_right(text: &str) -> Option<(&str, u64, u64)> {
    text.lines().rev().find_map(|line| {
        let (corpus, said) = line.split_once(": ")?;
        let (right, rest) = said.split_once(" of ")?;
        let (all, _) = rest.split_once(" items right")?;
        Some((corpus, right.parse().ok()?, all.parse().ok()?))
    })
}

/// How the lines of one machine ended, from its `lines.txt` (`2: exit 1, 34 s: LINE`): each line's number, and whether it was right.
fn ended_lines(text: &str) -> Vec<(usize, bool)> {
    let of = |line: &str| {
        let (number, rest) = line.split_once(": exit ")?;
        Some((number.parse().ok()?, rest.starts_with("0, ")))
    };
    text.lines().filter_map(of).collect()
}

/// What all machines said, in `out`: a line for each line that isn't right, and for each corpus and platform how many items were.
fn said(out: &Path, asked: &[(String, String)]) -> Vec<String> {
    let mut all = Vec::new();
    let mut counts: std::collections::BTreeMap<(String, String), (u64, u64)> = Default::default();
    for (job, dir) in asked {
        let dir = out.join(dir);
        let lines = std::fs::read_to_string(dir.join("lines.txt")).unwrap_or_default();
        if lines.is_empty() {
            all.push(format!("{job}: said nothing"));
        }
        for (number, right) in ended_lines(&lines) {
            let file = dir.join(format!("{number}.txt"));
            let text = std::fs::read(&file).unwrap_or_default();
            if let Some((corpus, right, items)) = items_right(&String::from_utf8_lossy(&text)) {
                let platform = job.trim_start_matches("lines (").split(',').next();
                let key = (platform.unwrap_or_default().to_string(), corpus.to_string());
                let sum = counts.entry(key).or_default();
                (sum.0, sum.1) = (sum.0 + right, sum.1 + items);
            }
            if !right {
                all.push(format!(
                    "{job}: line {number} isn't right: {}",
                    file.display()
                ));
            }
        }
    }
    all.extend(
        (counts.iter()).map(|((p, c), (right, items))| format!("{p}: {c}: {right} of {items}")),
    );
    all
}

/// The jobs of a run as GitHub names them, each with the artifact that has what it said.
fn asked(platforms: &[Platform], parts: usize) -> Vec<(String, String)> {
    let of = |p: &Platform| {
        let p = p.informal();
        (1..=parts).map(move |n| (format!("lines ({p}, {n})"), format!("said-{p}-{n}")))
    };
    platforms.iter().flat_map(of).collect()
}

/// `cargo xtask elsewhere`.
pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "out",
        "platforms",
        "parts",
        "with",
        "ref",
        "commit",
        "repo",
        "filter",
        "minutes",
        "mac",
    ];
    let args = Args::parse(args, &known)?;
    args.check(&[&known[..], &["compare"]].concat())?;
    let compare = args.has("compare");
    if compare != args.positional.is_empty() || (args.has("filter") && !compare) {
        return Err(format!("elsewhere: lines, or --compare\n{USAGE}"));
    }
    let out = PathBuf::from(args.value("out").ok_or("elsewhere: --out DIR")?);
    let repo = args.value("repo").unwrap_or(DEFAULT_REPO);
    let both = vec![Platform::DarwinAarch64, Platform::Windows];
    let platforms = platforms_arg(&args, both)?;
    let parts = args.value("parts").map(str::parse::<usize>);
    let parts = parts.unwrap_or(Ok(if compare { 4 } else { 1 }));
    let parts = (parts.ok().filter(|n| (1..=20).contains(n))).ok_or("elsewhere: --parts 1..20")?;
    let lines = match compare {
        true => comparing(parts, args.value("filter")),
        false => args.positional.clone(),
    };
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let started = utc_now();
    let mut more = Vec::new();
    let draft = format!("files-elsewhere-{}", started.replace([':', '-'], ""));
    if let Some(from) = args.value("with") {
        let files = (platforms.iter()).map(|p| packed(Path::new(from), *p, &out));
        let files = files.collect::<Result<Vec<_>, _>>()?;
        hand_over(repo, &draft, &out, &files)?;
        for (name, _) in &files {
            let _ = std::fs::remove_file(out.join(name));
        }
        more.push(("files", &*draft));
    } else if compare {
        return Err("elsewhere --compare: --with DIR".into());
    }
    let given = |name| args.value(name).map(|value| (name, value));
    more.extend([given("commit"), given("minutes")].into_iter().flatten());
    more.extend(mac_arg(&args, &platforms)?.map(|mac| ("mac", mac)));
    let branch = args.value("ref").unwrap_or("main");
    let argv = dispatch(repo, branch, &started, &lines, &platforms, parts, &more);
    gh(&argv.iter().map(String::as_str).collect::<Vec<_>>())?;
    let (run, url) = started_run(repo, WORKFLOW, &format!("elsewhere {started}"), &started)?;
    println!("elsewhere: {url}");
    let all = ended(repo, run)?;
    let asked = asked(&platforms, parts);
    // (what a line said is worth as much where it's wrong)
    for (_, artifact) in &asked {
        let into = out.join(artifact);
        let _ = std::fs::remove_dir_all(&into);
        let (run, into) = (run.to_string(), into.display().to_string());
        let brought = gh(&[
            "run", "download", &run, "--repo", repo, "--name", artifact, "--dir", &into,
        ]);
        if let Err(e) = brought {
            eprintln!("elsewhere: {artifact}: {e}");
        }
    }
    if args.has("with") {
        gh(&["release", "delete", &draft, "--repo", repo, "--yes"])?;
    }
    said(&out, &asked)
        .iter()
        .for_each(|line| println!("elsewhere: {line}"));
    match what_was_right(&all, &asked).1 {
        wrong if wrong.is_empty() => Ok(()),
        wrong => Err(format!("{url}: not right: {}", wrong.join(", "))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const YML: &str = include_str!("../../.github/workflows/elsewhere.yml");

    /// spec 040 FR137: a run gets every input that the workflow has, by its name, and each of its jobs has the name and the artifact that this
    /// looks for.
    #[test]
    fn a_run_is_asked_as_the_workflow_reads_it() {
        let lines = ["cargo test -p slean-os".to_string(), "true".to_string()];
        let both = [Platform::DarwinAarch64, Platform::Windows];
        let more = [
            ("files", "files-x"),
            ("commit", "abc"),
            ("minutes", "9"),
            ("mac", "26"),
        ];
        let argv = dispatch("a/b", "main", "now", &lines, &both, 2, &more);
        assert_eq!(
            argv[..7].join(" "),
            "workflow run elsewhere.yml --repo a/b --ref main"
        );
        assert!(argv.contains(&"lines=cargo test -p slean-os\ntrue".into()));
        assert!(argv.contains(&"parts=[1,2]".into()));
        assert!(argv.contains(&"platforms=[\"darwin_aarch64\", \"windows\"]".into()));
        let given = argv.iter().filter_map(|a| a.split_once('='));
        let given: std::collections::BTreeSet<&str> = given.map(|(name, _)| name).collect();
        let inputs = YML.split("\n    inputs:\n").nth(1).unwrap();
        let inputs = inputs.split("\n\n").next().unwrap().lines();
        let inputs = inputs.filter_map(|l| l.strip_prefix("      ")?.strip_suffix(':'));
        assert_eq!(given, inputs.filter(|l| !l.starts_with(' ')).collect());
        assert!(YML.contains("\nrun-name: elsewhere ${{ inputs.name }}\n"));
        assert!(YML.contains("name: said-${{ matrix.platform }}-${{ matrix.part }}\n"));
        let jobs = asked(&both, 2);
        assert_eq!(
            jobs[3],
            ("lines (windows, 2)".into(), "said-windows-2".into())
        );
        let job = YML.split("\n  lines:\n").nth(1).unwrap();
        // (GitHub names a job by its matrix, in this order)
        let (platform, part) = (job.find("        platform: "), job.find("        part: "));
        assert!(platform < part && !job.contains("\n    name:"));
    }

    /// spec 040 FR137: nobody starts it but by hand, and no token of its may write but the one that reads the files' draft.
    #[test]
    fn it_runs_by_hand_alone() {
        let on = YML.split("\non:\n").nth(1).unwrap();
        let on = on.split("\npermissions:").next().unwrap().lines();
        let events: Vec<&str> = (on.filter(|l| l.starts_with("  ") && !l.starts_with("   ")))
            .map(str::trim)
            .collect();
        assert_eq!(events, ["workflow_dispatch:"]);
        assert!(YML.contains("\npermissions: {}\n"));
        assert_eq!(YML.matches(": write\n").count(), 1);
        let files = YML.split("\n  files:\n").nth(1).unwrap();
        let files = files.split("\n  lines:\n").next().unwrap();
        assert!(files.contains("contents: write\n") && !files.contains("checkout"));
    }

    /// spec 040 FR137: what runs the lines there is compiled from this file, which needs nothing but `rustc`.
    #[test]
    fn what_runs_the_lines_is_a_program_of_its_own() {
        assert!(YML.contains("xtask/src/elsewhere_lines/there.rs && ./there "));
        let source = include_str!("elsewhere_lines/there.rs");
        assert!(source.contains("\nfn main() {") && !source.contains("use crate::"));
        for variable in ["ASKED", "MINUTES"] {
            assert!(YML.contains(&format!("\n          {variable}: ")));
            assert!(source.contains(&format!("var(\"{variable}\")")));
        }
        // (Lake takes `LEAN` for the path of a `lean`)
        assert!(!YML.contains(" LEAN: "));
    }

    /// Windows' tests are made with the compiler that its releases are made with.
    #[test]
    fn windows_has_the_release_s_compiler() {
        let mingw = &crate::release_src::LLVM_MINGW;
        assert!(YML.contains(mingw.url));
        assert!(YML.contains(&format!("$PWD/{}/bin", mingw.root)));
    }

    /// spec 040 FR137: a comparison takes slean's archive and this program as they are named in a release, each part its share.
    #[test]
    fn a_comparison_takes_a_release_s_files() {
        let lines = comparing(3, None);
        assert_eq!(lines.len(), COMPARED.len());
        for (line, corpus) in lines.iter().zip(COMPARED) {
            assert!(
                line.contains(&format!(" oracle {corpus} --strict ")),
                "{line}"
            );
            assert!(line.contains(" --shard $PART/3 "), "{line}");
            // (its own end comes before the machine's, and it says all that it found)
            let ends = " --minutes $((MINUTES > 2 * 15 ? MINUTES - 15 : MINUTES)) --details 1000";
            assert!(line.ends_with(ends), "{line}");
            assert!(slean_oracle::corpora::by_name(corpus).is_some());
        }
        let one = &comparing(1, Some("uv_"))[0];
        assert!(one.contains(" --shard $PART/1 ") && one.ends_with(" --filter uv_"));
        let tag = crate::release::Tag::parse("v4.36.0-slean.1.13.0").unwrap();
        for p in [Platform::DarwinAarch64, Platform::Windows] {
            let archive = tag.archive(p);
            assert!(archive.starts_with("slean-"));
            assert!(archive.ends_with(&format!("-{}.tar.zst", p.informal())));
            let program = crate::elsewhere::xtask_name(p);
            // (Git's bash finds a program without its `.exe`)
            assert_eq!(
                program.trim_end_matches(".exe"),
                format!("xtask-{}", p.informal())
            );
        }
    }

    /// spec 040 FR137: Apple Silicon's machine has the macOS that's named, one that GitHub has.
    #[test]
    fn a_mac_has_the_macos_that_is_named() {
        let args = |line: &str| {
            let words = line.split_whitespace().map(String::from);
            Args::parse(words, &["mac"]).unwrap()
        };
        let both = [Platform::Windows, Platform::DarwinAarch64];
        assert_eq!(mac_arg(&args("verify"), &both), Ok(None));
        for mac in MACS {
            let named = args(&format!("--mac {mac}"));
            assert_eq!(mac_arg(&named, &both), Ok(Some(mac)));
            assert!(mac_arg(&named, &[Platform::Windows, Platform::Darwin]).is_err());
        }
        for other in ["macos-26", "14", "latest"] {
            assert!(mac_arg(&args(&format!("--mac {other}")), &both).is_err());
        }
        let yml = include_str!("../../.github/workflows/elsewhere.yml");
        let input = yml.split("\n      mac:\n").nth(1).unwrap();
        let default = input
            .lines()
            .find_map(|l| l.trim().strip_prefix("default: "));
        assert_eq!(default, Some("\"15\""));
        assert!(
            yml.contains(
                "matrix.platform == 'darwin_aarch64' && format('macos-{0}', inputs.mac) ||"
            )
        );
    }

    /// spec 040 FR137: what the machines said is summed over the parts, and each line that isn't right is named with its file.
    #[test]
    fn what_was_said_is_summed() {
        let out = std::env::temp_dir().join(format!("slean-elsewhere-said-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out);
        let jobs = asked(&[Platform::Windows], 3);
        let write = |part: usize, file: &str, text: &str| {
            let dir = out.join(format!("said-windows-{part}"));
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join(file), text).unwrap();
        };
        let line =
            |n: usize, exit: i32| format!("{n}: exit {exit}, 12 s: oracle: x: exit 0, 3 s\n");
        write(1, "lines.txt", &(line(1, 0) + &line(2, 1)));
        write(
            1,
            "1.txt",
            "slean-tests: 7 of 7 items right, 1 of them with\n",
        );
        write(
            1,
            "2.txt",
            "cost: x\nlean-files: 5 of 9 items right\n\nerror: 4 of 9\n",
        );
        write(2, "lines.txt", &line(1, 0));
        write(2, "1.txt", "slean-tests: 3 of 3 items right\n");
        let text = said(&out, &jobs);
        let wrong = out.join("said-windows-1/2.txt");
        assert_eq!(
            text,
            [
                format!(
                    "lines (windows, 1): line 2 isn't right: {}",
                    wrong.display()
                ),
                "lines (windows, 3): said nothing".into(),
                "windows: lean-files: 5 of 9".into(),
                "windows: slean-tests: 10 of 10".into(),
            ]
        );
        let _ = std::fs::remove_dir_all(&out);
    }

    /// spec 040 FR137: a machine gets all that's in its platform's directory, as files that may be run, and nothing of another's.
    #[test]
    fn a_machine_gets_its_platform_s_files() {
        let dir = std::env::temp_dir().join(format!("slean-elsewhere-with-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (file, text) in [
            ("windows/a.exe", "a"),
            ("windows/x/b", "b"),
            ("darwin/c", "c"),
        ] {
            let file = dir.join(file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        }
        let (name, sum) = packed(&dir, Platform::Windows, &dir).unwrap();
        assert_eq!(name, "with-windows.tar");
        assert!(YML.contains("\"with-$PLATFORM.tar\"") && sum.len() == 64);
        let mut tar = tar::Archive::new(std::fs::File::open(dir.join(name)).unwrap());
        let its = |e: std::io::Result<tar::Entry<'_, std::fs::File>>| {
            let e = e.unwrap();
            let path = e.path().unwrap().to_string_lossy().into_owned();
            (path, e.header().mode().unwrap())
        };
        let files: Vec<_> = tar.entries().unwrap().map(its).collect();
        assert_eq!(files, [("a.exe".into(), 0o755), ("x/b".into(), 0o755)]);
        assert!(packed(&dir, Platform::LinuxAarch64, &dir).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
