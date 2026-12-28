//! spec 040 FR123: all that a package declares, not its default targets alone: what else there is to build, and what its programs and its
//! tests do. (On Dec 24 the 395 workspaces of the lists declared 520 programs, of which `lake build` alone makes 118, and 282 libraries
//! that it leaves out; none of those had ever been built here.)

use super::compare::{NormalizedLog, lean_result, normalize_log, only};
use super::untested;
use serde::{Deserialize, Serialize};
use slean_oracle::process::{self, Exit, Spec};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::time::{Duration, Instant};

/// What a package's configuration declares, as the reference's Lake says it (`lake translate-config toml`).
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct Declared {
    #[serde(default, rename = "defaultTargets")]
    default: Vec<String>,
    #[serde(default, rename = "lean_lib")]
    libraries: Vec<Named>,
    #[serde(default, rename = "lean_exe")]
    programs: Vec<Named>,
    #[serde(default, rename = "testDriver")]
    test: Option<String>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
struct Named {
    name: String,
}

impl Declared {
    pub fn read(toml: &Path) -> Result<Declared, String> {
        let bad = |e: &dyn std::fmt::Display| format!("{}: {e}", toml.display());
        let text = std::fs::read_to_string(toml).map_err(|e| bad(&e))?;
        toml::from_str(&text).map_err(|e| bad(&e))
    }

    /// Every target there is to build: those that the manifest names, or the package's default ones, and the rest.
    pub fn targets(&self, named: &[String]) -> Vec<String> {
        let mut all = match named {
            [] => self.default.clone(),
            _ => named.to_vec(),
        };
        for t in self.libraries.iter().chain(&self.programs) {
            if !all.contains(&t.name) {
                all.push(t.name.clone());
            }
        }
        all
    }
}

/// What a run of a program gave, or `lake test`: how it ended, and what it said.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct ProgramRun {
    pub name: String,
    pub exit: Exit,
    pub said: NormalizedLog,
    /// Further runs (the reference's side alone), where the second wasn't as the first: the time, a random number, an order of threads.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub again: Vec<Again>,
    /// The targets that couldn't be made for it, for want of something that isn't there, each with what it was ([`untested::of`]).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub lacked: BTreeMap<String, String>,
}

impl ProgramRun {
    /// Why the run says nothing of the program, a line for each reason: it was stopped, or something wasn't there.
    fn unsaid(&self) -> Vec<String> {
        let line = |why: &dyn std::fmt::Display| format!("not tested, {why}: {}", self.name);
        let lacked: BTreeSet<&String> = self.lacked.values().collect();
        match self.exit.limit() {
            true => vec![line(&self.exit)],
            false => lacked.iter().map(|what| line(what)).collect(),
        }
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct Again {
    pub exit: Exit,
    pub said: NormalizedLog,
}

/// How `lake test` is called in a report.
const TEST: &str = "lake test";
/// How long a program may take that is started without arguments and gets nothing to read, and the tests.
const PROGRAM: Duration = Duration::from_secs(60);
const TESTS: Duration = Duration::from_secs(900);
/// As much of what one says is kept and compared: one that asks for an answer again and again, and gets none, says 7 GB in that minute.
const SAID: u64 = 4 << 20;
/// How often the reference's program runs that says something else in its second run, and how long that may go on: two runs of one that
/// draws a map from random numbers have a third of their lines alike.
const RUNS: usize = 8;
const ALL_RUNS: Duration = Duration::from_secs(300);

/// The beginning of what a program wrote into `file`, which is cut there.
fn beginning(file: &Path) -> std::io::Result<String> {
    use std::io::Read;
    let mut text = Vec::new();
    let file = std::fs::File::options().read(true).write(true).open(file)?;
    (&file).take(SAID).read_to_end(&mut text)?;
    file.set_len(text.len() as u64)?;
    Ok(String::from_utf8_lossy(&text).into_owned())
}

/// Runs what `declared` declares in a tree that's built: each program that is there, eight at once, and then the tests; and `own_tests`, those that the
/// manifest's entry names, eight at once, too (FR135). `lake` says how Lake is started there with some arguments; `again`: to see what a run says differently by itself.
pub fn run(
    declared: Option<&Declared>,
    own_tests: &[String],
    lake: &(dyn Fn(&[String]) -> Spec + Sync),
    logs: &Path,
    side: &str,
    replacements: &[(String, String)],
    again: bool,
) -> Result<Vec<ProgramRun>, String> {
    let one = |args: &[&str], name: &str, limit: Duration| -> Result<Option<ProgramRun>, String> {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        let file = super::manifest::sanitize(name);
        let once = |time: usize| -> Result<Again, String> {
            let spec = lake(&args).timeout(limit);
            let at = |end: &str| logs.join(format!("{side}.{file}.{time}.{end}"));
            let (out, err) = (at("stdout"), at("stderr"));
            let o = process::run_split(&spec, &out, &err)?;
            let read = |p: &Path| beginning(p).map_err(|e| format!("{}: {e}", p.display()));
            let text = format!("{}\n{}", read(&out)?, read(&err)?);
            let said = normalize_log(&text, replacements);
            Ok(Again { exit: o.exit, said })
        };
        let begun = Instant::now();
        let first = once(0)?;
        // (one that isn't built has its say in the build's own log)
        let unbuilt = "target is out-of-date and needs to be rebuilt";
        if first.said.blocks.iter().any(|b| b.contains(unbuilt)) {
            return Ok(None);
        }
        let lacked = untested::of(&first.said);
        let mut more = Vec::new();
        if again && !first.exit.limit() && lacked.is_empty() {
            more.push(once(1)?);
            if more[0] == first {
                more.clear();
            }
            while !more.is_empty() && more.len() + 1 < RUNS && begun.elapsed() < ALL_RUNS {
                more.push(once(more.len() + 1)?);
            }
        }
        let Again { exit, said } = first;
        Ok(Some(ProgramRun {
            name: name.to_string(),
            exit,
            said,
            again: more,
            lacked,
        }))
    };
    let program = |p: &Named| {
        one(
            &["--no-build", "--log-level=error", "exe", &p.name],
            &p.name,
            PROGRAM,
        )
    };
    let programs = declared.map_or(&[][..], |d| &d.programs);
    let programs = crate::util::par_map(programs, 8, program);
    let test = declared.and_then(|d| d.test.as_ref());
    let test = test.map(|_| one(&["--log-level=error", "test"], TEST, TESTS));
    let own = |test: &String| {
        let args = ["env"].into_iter().chain(test.split_whitespace());
        one(&args.collect::<Vec<_>>(), test, TESTS)
    };
    let own = crate::util::par_map(own_tests, 8, own);
    let runs = programs
        .into_iter()
        .chain(test)
        .chain(own)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(runs.into_iter().flatten().collect())
}

/// `text` with each number as `#`, or, by `of_times`, only those that a unit of time follows: `21 ms`, `3.8µs`.
fn without_numbers(text: &str, of_times: bool) -> String {
    let is_of_number = |c: char| c.is_ascii_digit() || c == '.';
    let (mut out, mut rest) = (String::with_capacity(text.len()), text);
    while let Some(at) = rest.find(|c: char| c.is_ascii_digit()) {
        let (before, from) = rest.split_at(at);
        let number = from.find(|c| !is_of_number(c)).unwrap_or(from.len());
        let (number, after) = from.split_at(number);
        let word = after.trim_start_matches(' ');
        let unit = &word[..word
            .find(|c: char| !c.is_alphabetic())
            .unwrap_or(word.len())];
        const UNITS: &[&str] = &[
            "ns", "us", "µs", "μs", "ms", "s", "sec", "secs", "second", "seconds",
        ];
        out.push_str(before);
        out.push_str(match of_times && !UNITS.contains(&unit) {
            true => number,
            false => "#",
        });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// What a run said, by lines: without the times, and where Lake speaks of a job of its (`lake test` builds the tests), what counts of
/// that in a build ([`lean_result`]).
fn lines(said: &NormalizedLog) -> Vec<String> {
    let result = |block: &String| match block.starts_with(['✔', '⚠', '✖', 'ℹ']) {
        true => lean_result(block),
        false => Some(block.clone()),
    };
    let all = said.blocks.iter().filter_map(result);
    let all = all.chain(said.summary.iter().cloned());
    all.flat_map(|b| {
        b.lines()
            .map(|l| without_numbers(l, true))
            .collect::<Vec<_>>()
    })
    .collect()
}

/// The lines that slean's run lacks, and those that it has beyond the reference's, `runs` being all that the reference said. Where it says
/// the same each time, slean has to say it in that order. Else only those lines are held against slean's that it says equally often each
/// time; if none of its runs has a line that no other one has, slean's may have none either (another run would hardly bring one).
fn apart(runs: &[Vec<String>], got: &[String]) -> Option<(Vec<String>, Vec<String>)> {
    let first = &runs[0];
    let mut sides = (first.clone(), got.to_vec());
    if runs.iter().any(|r| r != first) {
        let often: Vec<HashMap<&String, usize>> = runs
            .iter()
            .map(|r| {
                let mut often = HashMap::new();
                r.iter().for_each(|l| *often.entry(l).or_default() += 1);
                often
            })
            .collect();
        let others = |i: usize| often[..i].iter().chain(&often[i + 1..]);
        let alone = |i: usize, l: &String| !others(i).any(|o| o.contains_key(l));
        let closed = (0..runs.len()).all(|i| !runs[i].iter().any(|l| alone(i, l)));
        let compared = |l: &String| {
            let times = often[0].get(l);
            (closed || times.is_some()) && often.iter().all(|o| o.get(l) == times)
        };
        for side in [&mut sides.0, &mut sides.1] {
            side.retain(compared);
            side.sort();
        }
    }
    let (want, got) = sides;
    (want != got).then(|| (only(&want, &got), only(&got, &want)))
}

/// How slean's run of a program ends, where none of the reference's ends so.
fn ends_otherwise(r: &ProgramRun, s: &ProgramRun) -> Option<String> {
    let so = |exit| exit == s.exit;
    let some = so(r.exit) || r.again.iter().any(|a| so(a.exit));
    (!some).then(|| format!("ends with {}, slean's with {}", r.exit, s.exit))
}

/// How slean's run of a program differs from the reference's, None where it doesn't: line by line, and, where the reference says something
/// else each time, once more without the numbers.
fn difference(r: &ProgramRun, s: &ProgramRun) -> Option<String> {
    if let Some(ends) = ends_otherwise(r, s) {
        return Some(ends);
    }
    let all = std::iter::once(&r.said).chain(r.again.iter().map(|a| &a.said));
    let (runs, got) = (all.map(lines).collect::<Vec<_>>(), lines(&s.said));
    let masked = |v: &Vec<String>| v.iter().map(|l| without_numbers(l, false)).collect();
    let (r, s) = apart(&runs, &got).or_else(|| {
        let runs: Vec<Vec<String>> = runs.iter().map(masked).collect();
        apart(&runs, &masked(&got))
    })?;
    let first = |v: &[String]| match v {
        [] => "nothing that the other doesn't".to_string(),
        [l, ..] => format!("{l:?} ({} line(s) of its own)", v.len()),
    };
    Some(match r.is_empty() && s.is_empty() {
        true => "says the same in another order".to_string(),
        false => format!("says {}, slean's {}", first(&r), first(&s)),
    })
}

/// Slean's runs held against the reference's: what differs, and what says nothing (a program that runs until it's stopped, or that lacks
/// something). One that ends by a signal with slean says enough: whatever the reference's lacked, that's not it.
pub fn compare(r: &[ProgramRun], s: &[ProgramRun]) -> (Vec<String>, Vec<String>) {
    let (mut differ, mut untested) = (vec![], vec![]);
    for a in r {
        let (name, unsaid) = (&a.name, a.unsaid());
        let of = |d| format!("the program {name}: the reference's {d}");
        match s.iter().find(|b| b.name == *name) {
            Some(b) if unsaid.is_empty() => differ.extend(difference(a, b).map(of)),
            Some(b) if matches!(b.exit, Exit::Signal(_)) => {
                differ.extend(ends_otherwise(a, b).map(of));
            }
            None if unsaid.is_empty() => {
                differ.push(format!("the program {name}: slean's side has none"));
            }
            _ => (),
        }
        untested.extend(unsaid);
    }
    for b in s.iter().filter(|b| !r.iter().any(|a| a.name == b.name)) {
        // (a run of the reference's that was kept before Dec 25 is none where something was lacking)
        match b.lacked.is_empty() {
            true => differ.push(format!(
                "the program {}: the reference's side has none",
                b.name
            )),
            false => untested.extend(b.unsaid()),
        }
    }
    (differ, untested)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR123: every library and program is a target, once, whether or not `lake build` makes it by itself.
    #[test]
    fn all_that_is_declared_is_built() {
        let d = std::env::temp_dir().join(format!("slean-declared-{}.toml", std::process::id()));
        let text = "name = \"p\"\ntestDriver = \"t\"\ndefaultTargets = [\"A\", \"gen\"]\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"B\"\n\
                    [[lean_exe]]\nname = \"«a-b»\"\nroot = \"X\"\n";
        std::fs::write(&d, text).unwrap();
        let declared = Declared::read(&d).unwrap();
        assert_eq!(declared.targets(&[]), ["A", "gen", "B", "«a-b»"]);
        assert_eq!(declared.targets(&["B".into()]), ["B", "A", "«a-b»"]);
        assert_eq!(declared.test.as_deref(), Some("t"));
        std::fs::write(&d, "name = \"p\"\n").unwrap();
        assert!(Declared::read(&d).unwrap().targets(&[]).is_empty());
        let _ = std::fs::remove_file(&d);
    }

    /// A program's first run, and the further ones, which all end like it.
    fn ran(name: &str, exit: Exit, said: &str, again: &[&str]) -> ProgramRun {
        let run = |said: &&str| Again {
            exit,
            said: normalize_log(said, &[]),
        };
        ProgramRun {
            name: name.to_string(),
            exit,
            said: run(&said).said,
            again: again.iter().map(run).collect(),
            lacked: BTreeMap::new(),
        }
    }

    /// spec 040 FR123: a program that ends otherwise with slean, or says something else, is a difference; what it says otherwise by
    /// itself isn't, as far as the reference's two runs differ.
    #[test]
    fn what_a_program_does_is_compared() {
        let ok = Exit::Code(0);
        let differs = |r: ProgramRun, s: ProgramRun| !compare(&[r], &[s]).0.is_empty();
        let p = |said: &str| ran("p", ok, said, &[]);
        assert!(!differs(p("a\nb"), p("a\nb")));
        assert!(differs(p("a\nb"), p("b\na")));
        assert!(differs(p("a\nb"), p("a\nb\nc")));
        assert!(differs(p("a"), ran("p", Exit::Code(1), "a", &[])));
        assert!(differs(p("a"), ran("p", Exit::Signal(6), "a", &[])));
        assert!(differs(p("a"), ran("q", ok, "a", &[])));
        // a time isn't compared, in one run or in two; any other number is, unless it's another one by itself
        let timed = || p("took 12 ms, 3.5µs each\nsum 5");
        assert!(!differs(timed(), p("took 3 ms, 12µs each\nsum 5")));
        assert!(differs(timed(), p("took 3 s, 12µs each\nsum 5")));
        assert!(differs(timed(), p("took 12 ms, 3.5µs each\nsum 6")));
        let random = || ran("p", ok, "seed 12\nsum five", &["seed 7\nsum five"]);
        assert!(!differs(random(), p("seed 3\nsum five")));
        assert!(differs(random(), p("seed 3\nsum six")));
        // `lake test` builds the tests: what it says of a job is compared as a build's is
        let job = |lean: &str, of: &str, says: &str| {
            let (built, error) = (
                format!("✖ [2/3] Building T ({of})\ntrace: .> {lean}"),
                "error: T.lean:1:0: ",
            );
            ran(
                "lake test",
                Exit::Code(1),
                &format!("{built}\n{error}{says}\nerror: build failed"),
                &[],
            )
        };
        assert!(!differs(
            job("lean T.lean -o T.olean", "1.5s", "no"),
            job("lean T.lean -o T.slean", "2s", "no")
        ));
        assert!(differs(job("lean", "1s", "no"), job("lean", "1s", "yes")));
        // lines of the moment: those that every run has are asked for
        let threads = || {
            let more = ["y\nx\nseed 9q\ndone", "x\ny\nseed 0c\ndone"];
            ran("p", ok, "x\ny\nseed k3f\ndone", &more)
        };
        assert!(!differs(threads(), p("y\nseed w\nx\ndone")));
        assert!(differs(threads(), p("y\nseed w\ndone")));
        assert!(differs(threads(), p("y\nseed w\nx\nx\ndone")));
        // (one that ends otherwise by itself may end so with slean)
        let mut ends = threads();
        ends.again[0].exit = Exit::Code(3);
        assert!(!differs(
            ends.clone(),
            ran("p", Exit::Code(3), "x\ny\ndone", &[])
        ));
        assert!(differs(ends, ran("p", Exit::Code(4), "x\ny\ndone", &[])));
    }

    /// spec 040 FR123: a map that random numbers draw has a third of its lines in any two runs, not the same third in all; what all runs
    /// say equally often is asked for. Of a list whose order alone changes, slean may add nothing.
    #[test]
    fn what_all_runs_say_equally_often_is_compared() {
        let ok = Exit::Code(0);
        let differs = |r: &ProgramRun, said: &str| {
            let (differ, _) = compare(std::slice::from_ref(r), &[ran("p", ok, said, &[])]);
            differ.into_iter().next()
        };
        let maps = ["|* |\n|  |\n|  |", "|  |\n| *|\n|  |", "|* |\n| *|\n|**|"];
        let [first, second, third] = maps.map(|m| format!("arena\n{m}\nover"));
        let drawn = ran("p", ok, &first, &[&second, &third]);
        assert_eq!(differs(&drawn, "arena\n|**|\n|* |\n**|\nover"), None);
        assert!(differs(&drawn, "arena\n|**|\n| *|\n|* |").is_some());
        // the slowest test comes first: any of them may be it, but there are three, and no fourth
        let tests = |first: &str, more: &str| format!("ran 3\n  1ms {first}\n{more}");
        let list = ran(
            "p",
            ok,
            &tests("a", "  0ms b\n  0ms c"),
            &[
                &tests("b", "  0ms a\n  0ms c"),
                &tests("c", "  0ms a\n  0ms b"),
                &tests("a", "  0ms b\n  0ms c"),
                &tests("b", "  0ms a\n  0ms c"),
                &tests("c", "  0ms a\n  0ms b"),
            ],
        );
        assert_eq!(differs(&list, &tests("c", "  0ms b\n  0ms a")), None);
        assert!(differs(&list, &tests("c", "  0ms b\n  0ms a\n  0ms d")).is_some());
        assert!(differs(&list, &tests("c", "  0ms b")).is_some());
        // an order that doesn't change is asked for
        let same = ran("p", ok, "a\nb", &[]);
        let order = "the program p: the reference's says the same in another order";
        assert_eq!(differs(&same, "b\na").as_deref(), Some(order));
    }

    /// spec 040 FR123: each program runs, the reference's twice, and what it says is kept up to a limit; one that isn't built has no run.
    #[test]
    fn a_program_that_never_stops_talking_is_cut() {
        let dir = std::env::temp_dir().join(format!("slean-programs-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let named = |name: &str| Named { name: name.into() };
        let declared = Declared {
            programs: vec![named("talks"), named("isnt-built"), named("random")],
            test: Some("t".into()),
            ..Declared::default()
        };
        let lake = |args: &[String]| {
            let does = match args.last().map(String::as_str) {
                Some("talks") => "yes ä | head -c 9000000",
                Some("isnt-built") => {
                    "echo 'error: target is out-of-date and needs to be rebuilt'; exit 3"
                }
                Some("random") => "echo $$ sum 5; echo $$ $$ $$ | tr 0-9 a-j",
                // (its tests need something that isn't here)
                _ => "printf '✖ [1/2] Running p/lib\\ncurl: (7) Failed to connect to x\\n'; exit 1",
            };
            Spec::new("sh", &dir).args(["-c", does])
        };
        let runs = run(Some(&declared), &[], &lake, &dir, "reference", &[], true).unwrap();
        let names: Vec<_> = runs.iter().map(|r| (r.name.as_str(), r.exit)).collect();
        let (ok, tests) = (Exit::Code(0), ("lake test", Exit::Code(1)));
        assert_eq!(names, [("talks", ok), ("random", ok), tests]);
        assert!(runs[0].again.is_empty());
        for time in 0..2 {
            let kept = std::fs::metadata(dir.join(format!("reference.talks.{time}.stdout")));
            assert_eq!(kept.unwrap().len(), SAID);
        }
        assert_eq!(runs[1].again.len(), RUNS - 1);
        let slean = run(Some(&declared), &[], &lake, &dir, "slean", &[], false).unwrap();
        assert!(slean.iter().all(|r| r.again.is_empty()));
        let lacks = "not tested, curl: (7) Failed to connect to x: lake test";
        assert_eq!(compare(&runs, &slean), (vec![], vec![lacks.to_string()]));
        assert!(runs[2].again.is_empty() && runs[2].lacked.contains_key("p/lib"));
        // (as it was kept before: without that run)
        assert_eq!(compare(&runs[..2], &slean).1, [lacks]);
        let mut crashes = slean.clone();
        crashes[2].exit = Exit::Signal(11);
        assert_eq!(compare(&runs, &crashes).0.len(), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR135: a test that a package's entry names runs in its workspace by `lake env`, whether or not the package's own programs are asked for, and
    /// what it says is compared.
    #[test]
    fn a_test_that_the_list_names_is_compared() {
        let dir = std::env::temp_dir().join(format!("slean-own-tests-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("one"), "PASS 1\n").unwrap();
        let own = ["cat one", "ls missing"].map(String::from);
        // (`lake env` runs what's behind it)
        let lake = |args: &[String]| {
            assert_eq!(args[0], "env");
            Spec::new(&args[1], &dir).args(&args[2..])
        };
        let runs = run(None, &own, &lake, &dir, "reference", &[], true).unwrap();
        let ran_so: Vec<_> = runs.iter().map(|r| (r.name.as_str(), r.exit)).collect();
        assert_eq!(ran_so[0], ("cat one", Exit::Code(0)));
        assert!(ran_so[1].0 == "ls missing" && ran_so[1].1 != Exit::Code(0));
        assert_eq!(lines(&runs[0].said), ["PASS 1"]);
        assert_eq!(compare(&runs, &runs), (vec![], vec![]));
        let mut other = runs.clone();
        other[0] = ran("cat one", Exit::Code(0), "PASS 2 of 3", &[]);
        assert_eq!(compare(&runs, &other).0.len(), 1);
        // one that slean's side doesn't have is a difference
        assert_eq!(compare(&runs, &runs[..1]).0.len(), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR123: a program that has to be stopped on both sides says nothing.
    #[test]
    fn a_program_that_is_stopped_is_no_agreement() {
        let served = |exit| ran("server", exit, "listening", &[]);
        let (differ, untested) = compare(&[served(Exit::Timeout)], &[served(Exit::Timeout)]);
        assert_eq!((differ.len(), untested.len()), (0, 1), "{untested:?}");
        assert!(untested[0].starts_with("not tested, ") && untested[0].ends_with(": server"));
        // one that crashes with slean is a difference, and one that slean alone doesn't end
        let (differ, _) = compare(&[served(Exit::Timeout)], &[served(Exit::Signal(6))]);
        assert_eq!(differ.len(), 1, "{differ:?}");
        assert_eq!(
            compare(&[served(Exit::Code(0))], &[served(Exit::Timeout)])
                .0
                .len(),
            1
        );
    }
}
