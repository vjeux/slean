//! `cargo xtask moved-numbers`: spec 043 FR38 asked of any Lean file: a command that nobody noted a fresh name's number of says the same whatever numbers it has.
//! Each file gets a command in front of its own that takes many fresh names, a few, or one, in a text that's as long each time, so that nothing below stands elsewhere.
//!
//! Two questions are asked of it. The commands that a snapshot of one version gives back in another: messages and `.olean` have to be those of a run without it. That
//! goes up to the first command with a note, since all behind it is elaborated again. And every command by itself: if it says something else in another version, its
//! recording must have the note. (The recording is logged at the command's end, so nothing may be left to a task then: `Elab.async` is off.)
use crate::util::{Args, par_map, run_with_budget, walk};
use slean_oracle::toolchain::users_command;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  moved-numbers [--slean BIN] [--reference LEAN] [--jobs N] <file or dir>...
      spec 043 FR38 over any Lean files (every `.lean` file below a directory): each is elaborated with a command
      in front that takes more fresh names, and fewer, in a text that's as long. What a snapshot of one version
      gives back in another has to be what a run without it says, and leaves in the `.olean`. Where stock Lean
      (LEAN, else the stock toolchain's `lean`) says what slean does behind a snapshot of its own, or its `.olean`
      is another there, too, that's right: a program can ask how often it ran, and a macro scope has another
      number. And a command that says something else in another version has to have a note in its recording that
      a number showed; one that says it below another command with that note is only listed, since it can read
      what that one left. Each file that's left out is listed with the reason: a run takes more than two minutes,
      or no command can stand in front of its own; and each one that has no snapshot in that time.
      BIN defaults to target/slean-toolchain/bin/lean.
";

/// How many variables the command in front of a file's own has.
const NAMES: [usize; 3] = [8, 1, 4];

/// The command in front: as long whatever `n` is. (It leaves nothing behind. A linter's warning would stand in the `.olean`, so no variable gets one.)
fn in_front(n: usize) -> String {
    let names: Vec<&str> = "_a _b _c _d _e _f _g _h".split(' ').take(n).collect();
    format!(" #check fun ({:<23} : Nat) => Nat ", names.join(" "))
}

/// Where the header of the file `text` ends: behind its last import, or at its start. `None` where no command can stand there: in a part of `Init`,
/// whose header is `prelude`, or behind a comment that doesn't end.
fn behind_imports(text: &str) -> Option<usize> {
    let blank = |mut at: usize| {
        loop {
            let rest = &text[at..];
            let gap = rest.len() - rest.trim_start().len();
            at += gap;
            let rest = &text[at..];
            let documents = rest.starts_with("/--") || rest.starts_with("/-!");
            if rest.starts_with("--") {
                at += rest.find('\n').unwrap_or(rest.len());
            } else if rest.starts_with("/-") && !documents {
                at += comment(rest)?;
            } else if gap == 0 {
                return Some(at);
            }
        }
    };
    let (mut ends, mut at) = (0, 0);
    loop {
        at = blank(at)?;
        let word = |at: usize| text[at..].split(char::is_whitespace).next().unwrap_or("");
        let is = word(at);
        at += is.len();
        match is {
            "prelude" => return None,
            "module" => ends = at,
            "public" | "meta" | "private" => {}
            "import" => {
                at = blank(at)?;
                while matches!(word(at), "all" | "runtime") {
                    at = blank(at + word(at).len())?;
                }
                at += word(at).len();
                ends = at;
            }
            _ => return Some(ends),
        }
    }
}

/// How long the comment is that `text` begins with, others in it counted; `None` if it doesn't end.
fn comment(text: &str) -> Option<usize> {
    let (mut depth, mut at) = (0, 0);
    loop {
        let rest = &text[at..];
        if rest.starts_with("/-") {
            (depth, at) = (depth + 1, at + 2);
        } else if rest.starts_with("-/") {
            (depth, at) = (depth - 1, at + 2);
            if depth == 0 {
                return Some(at);
            }
        } else {
            at += rest.chars().next()?.len_utf8();
        }
    }
}

/// What one run of a file said.
struct Ran {
    /// Each message, by the byte that it's at.
    messages: Vec<(usize, String)>,
    /// Where each command begins, and whether it has to run again below any edit that moves numbers: its recording has the note, or that it reached outside Lean.
    commands: BTreeMap<usize, bool>,
}

impl Ran {
    /// What the command said that begins at `at`.
    fn of(&self, at: usize) -> Vec<&str> {
        let next = self.commands.range(at + 1..).next();
        let next = next.map_or(usize::MAX, |(next, _)| *next);
        let its = self.messages.iter().filter(|m| (at..next).contains(&m.0));
        its.map(|m| m.1.as_str()).collect()
    }
}

/// Runs `lean` in `dir` on the file `text` there with `args`; `None` if it doesn't end in time.
fn lean(
    bin: &Path,
    dir: &Path,
    text: &str,
    args: &[&str],
    log: &str,
) -> Result<Option<std::process::Output>, String> {
    let io = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::write(dir.join("Scenario.lean"), text).map_err(io)?;
    let mut lean = users_command(bin);
    lean.current_dir(dir)
        .args(args)
        .arg("./Scenario.lean")
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("SLEAN_LOG", log);
    let (out, ended) = run_with_budget(&mut lean, Duration::from_secs(120)).map_err(io)?;
    Ok(ended.then_some(out))
}

/// What a run of a version says, with its exit code, and the `.olean` that it leaves.
type Left = (Vec<u8>, Option<i32>, Option<Vec<u8>>);

/// How many of a file's commands a snapshot of `texts[0]` gives back in the others, and what's wrong with them; `None` if a run doesn't end in time.
fn given_back(
    bin: &Path,
    stock: &Path,
    dir: &Path,
    texts: &[String],
) -> Result<Option<(usize, Vec<String>)>, String> {
    let left = |bin: &Path, text: &str, args: &[&str]| -> Result<Option<(Left, String)>, String> {
        let args: Vec<&str> = args.iter().copied().chain(["-o", "left.olean"]).collect();
        let out = lean(bin, dir, text, &args, "incr")?;
        let olean = std::fs::read(dir.join("left.olean")).ok();
        let _ = std::fs::remove_file(dir.join("left.olean"));
        let log = |out: &std::process::Output| String::from_utf8_lossy(&out.stderr).into_owned();
        Ok(out.map(|out| ((out.stdout.clone(), out.status.code(), olean), log(&out))))
    };
    let loaded = |bin: &Path, text: &str, to: &str| -> Result<Option<(Left, String)>, String> {
        if !dir.join(to).exists()
            && left(bin, &texts[0], &[&format!("--incr-save={to}")])?.is_none()
        {
            return Ok(None);
        }
        // (one that ends its file's run by itself leaves none)
        match dir.join(to).exists() {
            true => left(bin, text, &[&format!("--incr-load={to}")]),
            false => left(bin, text, &[]),
        }
    };
    let (mut given, mut wrong) = (0, Vec::new());
    for text in &texts[1..] {
        let Some((its, log)) = loaded(bin, text, "saved.incr")? else {
            return Ok(None);
        };
        let spliced = log.split("slean incr: spliced ").nth(1);
        let spliced = spliced.and_then(|s| s.split(' ').next()?.parse::<usize>().ok());
        given += spliced.unwrap_or(0);
        let Some((clean, _)) = left(bin, text, &[])? else {
            return Ok(None);
        };
        if its == clean {
            continue;
        }
        // (another run without it, since a program can say something else each time)
        let another = left(bin, text, &[])?.is_some_and(|(again, _)| again != clean);
        let says = |left: &Left| (left.0.clone(), left.1);
        let says_otherwise = says(&its) != says(&clean);
        let its_own = loaded(stock, text, "stock.incr")?;
        let as_stock = match (its_own, left(stock, text, &[])?) {
            (Some((its_own, _)), _) if says_otherwise => says(&its) == says(&its_own),
            // (slean's `.olean` isn't always stock Lean's, byte for byte: whether stock Lean's is another behind a snapshot, too)
            (Some((its_own, _)), Some((clean, _))) => its_own.2 != clean.2,
            _ => false,
        };
        if !another && !as_stock {
            let what = match says_otherwise {
                true => "it says something else behind a snapshot",
                false => "its .olean is another behind a snapshot",
            };
            wrong.push(what.into());
        }
    }
    wrong.dedup();
    Ok(Some((given, wrong)))
}

/// Runs the file `text` in `dir`, one command after the other; `None` if it doesn't end in time.
fn run(bin: &Path, dir: &Path, text: &str) -> Result<Option<Ran>, String> {
    let log = dir.join("record.jsonl");
    let _ = std::fs::remove_file(&log);
    let record = format!("record={}", log.display());
    let Some(out) = lean(bin, dir, text, &["--json", "-DElab.async=false"], &record)? else {
        return Ok(None);
    };
    let lines: Vec<usize> = std::iter::once(0)
        .chain(text.match_indices('\n').map(|(at, _)| at + 1))
        .collect();
    let byte = |pos: &serde_json::Value| -> Option<usize> {
        let line = *lines.get(
            usize::try_from(pos["line"].as_u64()?)
                .ok()?
                .checked_sub(1)?,
        )?;
        let column = usize::try_from(pos["column"].as_u64()?).ok()?;
        let into: usize = text[line..].chars().take(column).map(char::len_utf8).sum();
        Some(line + into)
    };
    let mut messages = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        // (what a program writes itself has no place)
        if let Ok(mut m) = serde_json::from_str::<serde_json::Value>(line)
            && let Some(at) = byte(&m["pos"])
        {
            if let Some(m) = m.as_object_mut() {
                m.remove("fileName");
            }
            messages.push((at, m.to_string()));
        }
    }
    let mut commands = BTreeMap::new();
    for line in std::fs::read_to_string(&log).unwrap_or_default().lines() {
        let v: serde_json::Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        let Some(at) = v["pos"].as_u64().and_then(|at| usize::try_from(at).ok()) else {
            continue;
        };
        let runs_again = v["reads"].as_array().into_iter().flatten().any(|r| {
            let read = r[0].as_str().unwrap_or("");
            matches!(read, "FreshIdBase" | "Volatile") || read.starts_with("IoFile ")
        });
        *commands.entry(at).or_insert(false) |= runs_again;
    }
    Ok(Some(Ran { messages, commands }))
}

/// `text` without the numbers of fresh names, as Lean writes these: a command with such a one in a message runs again for that alone.
fn without_names(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(|c: char| c.is_ascii_digit()) {
        let (before, after) = rest.split_at(at);
        out.push_str(before);
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let is_names = ["_uniq.", "?m.", "?u.", "_mvar.", "_fvar."];
        match is_names.iter().any(|n| before.ends_with(n)) {
            true => out.push('#'),
            false => out.push_str(&after[..digits]),
        }
        rest = &after[digits..];
    }
    out + rest
}

/// What's found of a file.
#[derive(Default)]
struct Found {
    commands: usize,
    noted: usize,
    /// How many files snapshots of were loaded, and how many commands they gave back.
    loaded: usize,
    given: usize,
    /// Those that say something else, unnoted, below none that's noted.
    wrong: Vec<String>,
    /// Those that do below one.
    below: Vec<String>,
}

/// Compares the runs of the file `name`, whose text is `text` with the command in front at `front`: the first one, that again, and those with other numbers.
fn compared(name: &str, text: &str, front: usize, runs: &[Ran]) -> Found {
    let mut found = Found::default();
    let first = &runs[0];
    let noted_from = |ran: &Ran| ran.commands.iter().find(|c| *c.1).map(|c| *c.0);
    let own = first.commands.keys().filter(|at| **at > front);
    for &at in own {
        found.commands += 1;
        found.noted += usize::from(first.commands[&at]);
        if first.of(at) != runs[1].of(at) {
            continue; // (another at each run)
        }
        let mut otherwise = BTreeSet::new();
        for was in &runs[1..] {
            for is in &runs[1..] {
                let unnoted = was.commands.get(&at) == Some(&false);
                let (a, b) = (was.of(at), is.of(at));
                let texts =
                    |of: &[&str]| -> Vec<String> { of.iter().map(|m| without_names(m)).collect() };
                if unnoted && a != b && texts(&a) != texts(&b) {
                    let below = noted_from(was).is_some_and(|noted| noted < at);
                    let differs = a.iter().zip(&b).find(|(a, b)| a != b);
                    let short = |m: &str| -> String {
                        let data = serde_json::from_str::<serde_json::Value>(m).ok();
                        let data = data.and_then(|m| Some(m["data"].as_str()?.to_owned()));
                        data.unwrap_or_default().chars().take(160).collect()
                    };
                    let what = differs.map_or_else(
                        || format!("{} messages, then {}", a.len(), b.len()),
                        |(a, b)| format!("{:?}, then {:?}", short(a), short(b)),
                    );
                    otherwise.insert((below, what));
                }
            }
        }
        // (the shortest one says enough)
        if let Some((below, what)) = otherwise.into_iter().min_by_key(|o| (o.0, o.1.len())) {
            let line = text[..at].lines().count() + usize::from(text[..at].ends_with('\n'));
            let begins = text[at..].lines().next().unwrap_or("");
            let begins: String = begins.chars().take(80).collect();
            let said = format!("{name}:{line}: `{begins}`: {what}");
            match below {
                true => found.below.push(said),
                false => found.wrong.push(said),
            }
        }
    }
    found
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["slean", "jobs", "reference"])?;
    args.check(&["slean", "jobs", "reference"])?;
    let stock = crate::util::stock_program(args.value("reference"), "lean")?;
    let bin = args.value("slean").map_or_else(
        || crate::util::repo_root().join("target/slean-toolchain/bin/lean"),
        PathBuf::from,
    );
    let mut files = Vec::new();
    for i in &args.positional {
        let path = PathBuf::from(i);
        match path.is_dir() {
            true => walk(&path, &mut files),
            false => files.push(path),
        }
    }
    files.retain(|f| f.extension().is_some_and(|x| x == "lean"));
    files.sort();
    let scratch = std::env::temp_dir().join(format!("slean-moved-numbers-{}", std::process::id()));
    const TOO_LONG: &str = "a run takes more than two minutes";
    // (what's found, or why the file is left out)
    let one = |(k, f): &(usize, PathBuf)| -> Result<Result<Found, &str>, String> {
        let name = f.display().to_string();
        let text = std::fs::read(f).map_err(|e| format!("{name}: {e}"))?;
        // (Lean has a test of one that isn't)
        let Ok(text) = String::from_utf8(text) else {
            return Ok(Err("it isn't UTF-8"));
        };
        let Some(at) = behind_imports(&text) else {
            return Ok(Err("no command can stand in front of its own"));
        };
        let with = |n| format!("{}{}{}", &text[..at], in_front(n), &text[at..]);
        let dir = scratch.join(k.to_string());
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let mut runs = Vec::new();
        for n in [NAMES[0]].into_iter().chain(NAMES) {
            match run(&bin, &dir, &with(n))? {
                Some(ran) => runs.push(ran),
                None => return Ok(Err(TOO_LONG)),
            }
        }
        let mut found = compared(&name, &with(NAMES[0]), at + 1, &runs);
        match given_back(&bin, &stock, &dir, &NAMES.map(with))? {
            Some((given, wrong)) => {
                (found.given, found.loaded) = (given, 1);
                let wrong = wrong.iter().map(|w| format!("{name}: {w}"));
                found.wrong.extend(wrong);
            }
            // (stock Lean's own `--incr-save` doesn't end on some files, as tests/elab/5634.lean)
            None => println!("only without a snapshot, {TOO_LONG} with one: {name}"),
        }
        let _ = std::fs::remove_dir_all(&dir);
        for said in &found.wrong {
            println!("WRONG {said}");
        }
        for said in &found.below {
            println!("below a command with the note: {said}");
        }
        Ok(Ok(found))
    };
    let files: Vec<(usize, PathBuf)> = files.into_iter().enumerate().collect();
    let jobs = crate::util::jobs(&args, slean_oracle::room::GIB);
    let (mut all, mut ran) = (Found::default(), 0);
    for (found, (_, f)) in par_map(&files, jobs, one).into_iter().zip(&files) {
        let found = match found? {
            Ok(found) => found,
            Err(why) => {
                println!("left out, {why}: {}", f.display());
                continue;
            }
        };
        ran += 1;
        all.commands += found.commands;
        all.noted += found.noted;
        all.loaded += found.loaded;
        all.given += found.given;
        all.wrong.extend(found.wrong);
        all.below.extend(found.below);
    }
    let _ = std::fs::remove_dir_all(&scratch);
    println!(
        "{ran} of {} files, {} commands, {} with a note; {} files with a snapshot, which gave {} commands back: {} wrong, and {} say something else below one with the note",
        files.len(),
        all.commands,
        all.noted,
        all.loaded,
        all.given,
        all.wrong.len(),
        all.below.len()
    );
    match all.wrong.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "{} times a number showed that nobody noted",
            all.wrong.len()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR38: the command stands behind the imports, whatever is among them, and every version of it is as long.
    #[test]
    fn the_command_in_front_moves_nothing() {
        let ends = |text: &str| behind_imports(text).map(|at| text[..at].to_owned());
        let some = |s: &str| Some(s.to_owned());
        assert_eq!(ends("def a := 1\nimport B"), some(""));
        assert_eq!(ends("import Lean\nopen Lean"), some("import Lean"));
        let long =
            "/- a /- b -/ import X -/\nmodule\n-- c\npublic import A.B\nmeta import all C -- d\n";
        assert_eq!(
            ends(&format!("{long}/-! e -/ public section\nimport D")),
            some(long.strip_suffix(" -- d\n").expect("the comment"))
        );
        assert_eq!(ends("prelude\nimport Init.Core"), None);
        assert!(
            NAMES
                .iter()
                .all(|n| in_front(*n).len() == in_front(0).len())
        );
    }

    /// A command that says something else with other numbers and has no note is found, and only listed where another one above it has the note. One with the note
    /// isn't, nor one that says something else each time, nor one that prints the names themselves.
    #[test]
    fn a_command_without_its_note_is_found() {
        let text = "#a\n#b\n#c\n#d\n#e\n#f\n";
        let noted = [false, false, true, false, false, false];
        let ran = |says: [&str; 6]| Ran {
            messages: (says.iter().enumerate())
                .map(|(i, m)| (3 * i, format!("{{\"data\":\"{m}\"}}")))
                .collect(),
            commands: (noted.iter().enumerate())
                .map(|(i, noted)| (3 * i, *noted))
                .collect(),
        };
        // (the first one is the command in front)
        let runs = [
            ran(["8", "one", "1", "x", "_uniq.8", "now"]),
            ran(["8", "one", "1", "x", "_uniq.8", "then"]),
            ran(["1", "two", "2", "y", "_uniq.1", "later"]),
        ];
        let found = compared("F", text, 0, &runs);
        assert_eq!((found.commands, found.noted), (5, 1));
        assert_eq!(found.wrong, ["F:2: `#b`: \"one\", then \"two\""]);
        assert_eq!(found.below, ["F:4: `#d`: \"x\", then \"y\""]);
    }

    /// The numbers of fresh names go out of a text, and no others.
    #[test]
    fn a_text_without_its_names() {
        assert_eq!(
            without_names("_uniq.55 : ?m.3 12 a.4 ?u.7"),
            "_uniq.# : ?m.# 12 a.4 ?u.#"
        );
    }
}
