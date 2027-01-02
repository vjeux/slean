//! spec 004 FR89: `cargo xtask cycle`: what a merge doesn't wait for runs on `main` without an end, on as many machines as ask, and a check that's
//! wrong there gets the commit named that made it so. There's no process in the middle that can stand still: what the cycle knows lies in a
//! directory that all of them reach ([`Store`]), and each machine asks it for its next job ([`plan`]) and says what came of it.
//! (Until Dec 23, 2026 one process did everything in turn: it stood for 5.5 hours at the 38 builds of a search, and `main` was wrong meanwhile.)

mod plan;
mod search;

use crate::checks::{file_name, found_in, needs_a_build, needs_a_release};
use plan::{BUILDS, Given, Has, Job, State};
pub(crate) use plan::{Row, Said};
pub(crate) use search::Ended;
use slean_oracle::slean::truncate;
use std::collections::{BTreeSet, HashMap};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  cycle work --store DIR --clone URL [--by COMMAND] [--tell COMMAND] [--name NAME]
      One machine of the cycle (spec 004 FR89), without an end: asks the store for its next job, does it in this worktree, which it needs
      for itself, and says what came of it. A job is some of the checks that `main`'s newest commit lacks, by `full-check`; or one check on an older commit, to
      find since when it's wrong; or, when nothing is lacking, those that go by random numbers again, with new ones. The store is the
      directory DIR, here or where COMMAND, with a program and its arguments behind it, runs that; `main` is that of the clone at URL, one for all machines.
      What it has to say goes to `--tell`, a program that gets the commits it's about as its arguments and the text on its input: each wrong
      answer of the newest commit at once, one of an older commit once the newest one has said the same, and later the commit that made it so. With
      `--gone` before the commits it's a wrong answer that `main` hasn't got any more. What that program fails to send is tried again. A
      file `stop` in the store ends every machine after its job, `stop.NAME` one.
  cycle now --store DIR [--by COMMAND]
      What the cycle knows: `main`'s newest commit and what it lacks, who does what, what's looked for, and what was found.
";

/// How long a machine waits before it asks again, where there's nothing to do or the store isn't there.
const PAUSE: Duration = Duration::from_secs(30);

/// How often a machine says that it's at its job.
const HEARD: Duration = Duration::from_secs(60);

/// How many times in a row the store may not answer before a machine gives up: after an hour.
const ASKS: u32 = 120;

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let what = args.next().unwrap_or_default();
    let known = ["store", "clone", "by", "name", "tell"];
    let args = crate::util::Args::parse(args, &known)?;
    args.check(&known)?;
    let given = |name: &str| args.value(name).map(str::to_string);
    let lacks = |name: &str| format!("cycle: --{name} is missing\n{USAGE}");
    let asked = |name: &str| given(name).ok_or_else(|| lacks(name));
    let store = Store {
        dir: asked("store")?,
        by: given("by"),
    };
    match what.as_str() {
        "now" => {
            println!("{}", store.read()?.shown(clock()));
            Ok(())
        }
        "work" => Worker {
            name: given("name").map_or_else(own_name, Ok)?,
            root: crate::util::repo_root(),
            store,
            clone: asked("clone")?,
            tell: given("tell"),
            has: has(
                &crate::oracle::work_dir(None),
                crate::session_stress::tsan_rust().as_deref(),
                crate::every_platform::can_rehearse(&crate::util::repo_root()),
            ),
            checks: &FullCheck,
            pause: PAUSE,
        }
        .work(),
        _ => Err(format!("cycle: what?\n{USAGE}")),
    }
}

/// What this machine is called: Linux's name for it.
fn own_name() -> Result<String, String> {
    let name = std::fs::read_to_string("/proc/sys/kernel/hostname");
    let name = name.map_err(|e| format!("cycle: --name is missing: {e}"))?;
    Ok(name.trim().to_string())
}

/// The seconds since 1970.
fn clock() -> u64 {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    now.map_or(0, |n| n.as_secs())
}

/// What this machine has of [`plan::NEEDS`], in the oracle's directory `work`: each at the commit that the checks want, and Mathlib built; in `rust`, the Rust that ThreadSanitizer's builds take; and by `kits`, all that
/// slean is built with for the other systems.
fn has(work: &Path, rust: Option<&Path>, kits: bool) -> Has {
    use slean_oracle::corpora::{lean_bench, mathlib};
    let there = |what: &&str| {
        let dir = work.join(what);
        let is_at = |rev: &str| slean_oracle::fetch::is_at(&dir, rev);
        match *what {
            "src/mathlib4" => is_at(mathlib::REV) && dir.join(".lake/build/lib").is_dir(),
            "mathlib-modules" => is_at(mathlib::REV) && slean_oracle::fetch::is_built(&dir),
            "src/lean-bench" => is_at(lean_bench::REV),
            "rust-src" => rust.is_some_and(crate::session_stress::has_its_sources),
            "kits" => kits,
            _ => unreachable!("{what}: nobody says when it's there"),
        }
    };
    let all = plan::NEEDS.iter().map(|(what, _)| *what);
    all.filter(there).map(String::from).collect()
}

/// The directory that the cycle's machines share: `state.json`, `records/` with what `full-check` wrote of each commit, by whoever ran it, and
/// `logs/` of what was wrong.
struct Store {
    dir: String,
    /// The command that runs a shell line where the directory is, if that's another machine.
    by: Option<String>,
}

const STATE: &str = "cat state.json 2>/dev/null || true";

impl Store {
    /// Runs `line` in the directory, with `input` as its standard input: what it prints.
    fn sh(&self, line: &str, input: Stdio) -> Result<Vec<u8>, String> {
        let mut line = format!("cd {} && {{ {line}; }}", quoted(&self.dir));
        let there: Vec<&str> = self.by.iter().flat_map(|by| by.split(' ')).collect();
        // (`ssh` makes one line of its arguments, which a shell there takes apart once more. Others hand them over as they are.)
        let is_ssh = |program: &&str| Path::new(program).file_name().is_some_and(|n| n == "ssh");
        if there.first().is_some_and(is_ssh) {
            line = quoted(&line);
        }
        let words = [&there[..], &["sh", "-c", &line]].concat();
        let mut c = Command::new(words[0]);
        c.args(&words[1..]);
        let ran = c.stdin(input).stderr(Stdio::piped()).output();
        let ran = ran.map_err(|e| format!("cycle: the store: {e}"))?;
        if !ran.status.success() {
            let why = String::from_utf8_lossy(&ran.stderr);
            return Err(format!("cycle: the store: {}", truncate(why.trim(), 600)));
        }
        Ok(ran.stdout)
    }

    fn text(&self, line: &str) -> Result<String, String> {
        let said = self.sh(line, Stdio::null())?;
        Ok(String::from_utf8_lossy(&said).into_owned())
    }

    fn read(&self) -> Result<State, String> {
        state_of(&self.sh(STATE, Stdio::null())?)
    }

    /// Changes what the cycle knows by `f`. Two machines that do so at once do it one after the other: it goes back only where it still is what
    /// was read, else `f` is asked again with what the other one left.
    fn change<T>(&self, mut f: impl FnMut(&mut State) -> Result<T, String>) -> Result<T, String> {
        for _ in 0..200 {
            let was = self.sh(STATE, Stdio::null())?;
            let mut state = state_of(&was)?;
            let result = f(&mut state)?;
            let new = serde_json::to_vec(&state).map_err(|e| e.to_string())?;
            if new == was {
                return Ok(result);
            }
            let part = format!("state.{}.part", std::process::id());
            let is = "$(cat state.json 2>/dev/null | sha256sum | cut -c1-64)";
            let line = format!(
                "touch state.lock && p=$(mktemp {part}.XXXXXX) && {} && exec 9<state.lock && flock 9 && \
                 if [ \"{is}\" = {} ]; then mv $p state.json && echo changed; else rm $p; fi",
                all_of_it(new.len()),
                sha256(&was)
            );
            if self.sh(&line, as_input(&new)?)? == b"changed\n" {
                return Ok(result);
            }
        }
        Err("cycle: others change the state all the time".into())
    }

    /// Puts the file `from` there as `to`, whole or not at all.
    fn put(&self, from: &Path, to: &str) -> Result<(), String> {
        let failed = |e: std::io::Error| format!("{}: {e}", from.display());
        let file = std::fs::File::open(from).map_err(failed)?;
        let bytes = file.metadata().map_err(failed)?.len() as usize;
        let (dir, to) = (Path::new(to).parent(), quoted(to));
        let dir = dir.map_or("".into(), |d| quoted(&d.to_string_lossy()));
        let line = format!(
            "mkdir -p ./{dir} && p=$(mktemp ./{dir}/part.XXXXXX) && {} && chmod 644 $p && mv $p {to}",
            all_of_it(bytes)
        );
        self.sh(&line, file.into()).map(drop)
    }
}

/// The line that writes its input to `$p`, which is there already, and fails, without the file, where fewer than `bytes` came: whoever sends them may be cut off,
/// and all that's seen of that here is an input that ends.
fn all_of_it(bytes: usize) -> String {
    format!(
        "{{ cat > $p && [ $(wc -c < $p) = {bytes} ] || {{ rm $p; echo cut off >&2; false; }}; }}"
    )
}

fn state_of(bytes: &[u8]) -> Result<State, String> {
    if bytes.is_empty() {
        return Ok(State::default());
    }
    serde_json::from_slice(bytes).map_err(|e| format!("cycle: state.json: {e}"))
}

/// SHA-256 as `sha256sum` prints it.
fn sha256(bytes: &[u8]) -> String {
    use sha2::Digest as _;
    let sum = sha2::Sha256::digest(bytes);
    sum.iter().map(|b| format!("{b:02x}")).collect()
}

/// `text` as one word of a shell.
fn quoted(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// `bytes` as a program's input.
fn as_input(bytes: &[u8]) -> Result<Stdio, String> {
    let (read, mut write) = std::io::pipe().map_err(|e| e.to_string())?;
    let bytes = bytes.to_vec();
    // (a program that ends before it has read all of it says so itself)
    slean_base::thread::spawn(move || drop(write.write_all(&bytes)));
    Ok(read.into())
}

/// Says that something is over when it's dropped, by a panic too.
struct AtItsEnd<'a>(&'a AtomicBool);

impl Drop for AtItsEnd<'_> {
    fn drop(&mut self) {
        self.0.store(true, SeqCst);
    }
}

/// What builds and runs a commit's checks: its own `xtask`, or a test's.
trait Checks: Sync {
    /// The checks of `commit` that the cycle runs.
    fn of(&self, root: &Path, commit: &str) -> Result<Vec<Row>, String>;

    /// Builds what runs the checks of the commit that's checked out in `root`, and its toolchain where they need one.
    fn build(&self, root: &Path, toolchain: Option<Built>) -> Result<(), String>;

    /// Runs `rows` on that commit, which was `built` so, each with its random numbers if they're given. What they said is in the
    /// commit's record then.
    fn run(&self, root: &Path, rows: &[(String, Option<u64>)], how: How) -> Result<(), String>;
}

/// How a toolchain is built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Built {
    /// As a release's is.
    Released,
    /// Without optimization at link time, which takes half as long. The checks that go by what a release's build alone has need the other.
    Quickly,
}

/// How checks run.
#[derive(Clone, Copy, Debug)]
struct How {
    /// The toolchain that's there; none for the checks that need none.
    built: Option<Built>,
    /// Several side by side, and one that's wrong once more by itself; else one after another, each once.
    side_by_side: bool,
    /// Whether an answer that the commit's record has already is asked again.
    again: bool,
}

/// The commit's own `xtask`.
struct FullCheck;

impl FullCheck {
    /// Runs the program `name` with `args` in `root`, what it says in a log: the errors of that where it doesn't end well.
    fn call(&self, root: &Path, name: &str, args: &[&str]) -> Result<(), String> {
        let log = root.join(LOG);
        let failed = |e: std::io::Error| format!("{}: {e}", log.display());
        std::fs::create_dir_all(root.join("target")).map_err(failed)?;
        let out = std::fs::File::create(&log).map_err(failed)?;
        let mut c = Command::new(name);
        c.args(args).current_dir(root).stdin(Stdio::null());
        c.stderr(out.try_clone().map_err(failed)?).stdout(out);
        let ended = c.status().map_err(|e| format!("{name}: {e}"))?;
        if ended.success() {
            return Ok(());
        }
        let said = std::fs::read(&log).map_err(failed)?;
        let said = String::from_utf8_lossy(&said);
        let from = said.find("\nerror").or_else(|| said.rfind("error"));
        let said = said[from.unwrap_or(0)..].trim();
        Err(format!("{name} {}: {}", args[0], truncate(said, 900)))
    }

    fn xtask(&self, root: &Path, args: &[&str]) -> Result<(), String> {
        let xtask = root.join("target/xtask/xtask");
        self.call(root, &xtask.to_string_lossy(), args)
    }

    /// Builds the commit's toolchain, by `args`, with a library that its own compiler makes. A commit from before that had to be asked for (spec 004
    /// FR81) doesn't know the word for it, and does it.
    fn slean(&self, root: &Path, args: &[&str]) -> Result<(), String> {
        let built = self.xtask(root, &[args, &[OWN_LIBRARY]].concat());
        match built {
            Err(e) if e.contains(&format!("unknown flag {OWN_LIBRARY}")) => self.xtask(root, args),
            built => built,
        }
    }
}

/// Asks `xtask slean` for a library that the commit's own compiler makes.
const OWN_LIBRARY: &str = "--library";

/// What the last build said.
const LOG: &str = "target/cycle.log";

impl Checks for FullCheck {
    fn of(&self, root: &Path, commit: &str) -> Result<Vec<Row>, String> {
        let table = crate::git::out(root, &["show", &format!("{commit}:xtask/src/checks.rs")])?;
        crate::checks::of_the_cycle(&table)
    }

    fn build(&self, root: &Path, toolchain: Option<Built>) -> Result<(), String> {
        self.call(
            root,
            "cargo",
            &["build", "--profile", "xtask", "-p", "xtask"],
        )?;
        let there = root.join("target/slean-toolchain");
        match toolchain {
            Some(Built::Released) if crate::checks::is_a_release_s(&there, root).is_err() => {
                self.slean(root, &["slean", "--lto"])
            }
            Some(Built::Quickly) if crate::tcb::made_of(&there, root, false).is_err() => {
                self.slean(root, &["slean"])
            }
            _ => Ok(()),
        }
    }

    fn run(&self, root: &Path, rows: &[(String, Option<u64>)], how: How) -> Result<(), String> {
        let args = asked_with(rows, how, crate::checks::new_numbers());
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        self.xtask(root, &args)
    }
}

/// What `full-check` is called with for `rows`, each with its random numbers if they're given. Where one has some, each other that takes some gets
/// `new` ones: `full-check` runs nothing where only a few have theirs. (Dec 26, 2026: it had begun to refuse that at 15:39, and each round of the cycle in
/// which something was asked with the numbers of an earlier find ended without a word, for two and a half hours.)
fn asked_with(rows: &[(String, Option<u64>)], how: How, new: u64) -> Vec<String> {
    let mut args = vec!["full-check".to_string()];
    let flags = [
        (how.built.is_none(), "--without-toolchain"),
        (how.built == Some(Built::Quickly), "--landing"),
        (!how.side_by_side, "--alone"),
        (how.again, "--again"),
    ];
    let flags = flags.iter().filter(|(is, _)| *is);
    args.extend(flags.map(|(_, flag)| flag.to_string()));
    let given = rows.iter().any(|(_, seed)| seed.is_some());
    for (row, seed) in rows {
        args.extend(["--row".to_string(), row.clone()]);
        let new = (given && row.contains("{seed}")).then_some(new);
        if let Some(seed) = seed.or(new) {
            args.extend(["--seed".to_string(), seed.to_string()]);
        }
    }
    args
}

/// One machine of the cycle.
struct Worker<'a> {
    name: String,
    root: PathBuf,
    store: Store,
    clone: String,
    tell: Option<String>,
    has: Has,
    checks: &'a dyn Checks,
    pause: Duration,
}

impl Worker<'_> {
    /// Says `what` with the time before it.
    fn say(&self, what: &str) {
        println!("{} {}: {what}", clock(), self.name);
        let _ = std::io::stdout().flush();
    }

    fn work(&self) -> Result<(), String> {
        // (each job checks another commit out, over whatever is there)
        let beside = self.git(&["status", "--porcelain", "--untracked-files=no"])?;
        if let Some(first) = beside.lines().next() {
            return Err(format!(
                "cycle: this worktree has changes that no commit has ({first}), which the first job would take away"
            ));
        }
        let mut unanswered = 0;
        loop {
            match self.one_job() {
                Ok(Asked::Worked) => {
                    unanswered = 0;
                    continue;
                }
                Ok(Asked::Nothing) => unanswered = 0,
                Ok(Asked::Stop) => {
                    self.say("stopped");
                    return Ok(());
                }
                // (the network, or the store's machine: it's there again in a while)
                Err(e) if unanswered < ASKS => {
                    self.say(&e);
                    unanswered += 1;
                }
                Err(e) => return Err(e),
            }
            std::thread::sleep(self.pause);
        }
    }

    fn git(&self, args: &[&str]) -> Result<String, String> {
        crate::git::out(&self.root, args)
    }

    /// Those of the commits `known` that `main` hasn't got any more, and `main` as it is, the newest last, from the last of the others on. (One
    /// that nobody else has yet may get another text. On Dec 25, 2026 the cycle asked for such a one's old hash every half minute, for an hour.)
    fn main(&self, known: &[String]) -> Result<(Vec<String>, Vec<String>), String> {
        let to = "+refs/heads/main:refs/cycle/main";
        // (a clone that a command of the machine's reaches)
        let allow = "protocol.ext.allow=always";
        self.git(&["-c", allow, "fetch", "-q", "--no-tags", &self.clone, to])?;
        // (one question for all of them: a git that fails is an error, and no answer about any)
        let there = self.git(&["rev-list", "--first-parent", "refs/cycle/main"])?;
        let there: Vec<&str> = there.lines().collect();
        let newest = there.first().ok_or("cycle: there's no `main`")?.to_string();
        let Some(oldest) = known.first() else {
            return Ok((vec![], vec![newest]));
        };
        let places: HashMap<&str, usize> = there.iter().enumerate().map(|(i, c)| (*c, i)).collect();
        let is_there = |c: &String| places.contains_key(c.as_str());
        let Some(last) = known.iter().rposition(is_there) else {
            // Nothing that the cycle knows is there: it begins anew, if this is the same repository.
            self.git(&["merge-base", oldest, &newest])
                .map_err(|e| format!("cycle: `main` has no commit that the cycle knows: {e}"))?;
            return Ok((known.to_vec(), vec![newest]));
        };
        let since = &there[..=places[known[last].as_str()]];
        let main = since.iter().rev().map(|c| c.to_string());
        Ok((known[last + 1..].to_vec(), main.collect()))
    }

    /// Asks for a job, and does it.
    fn one_job(&self) -> Result<Asked, String> {
        let own = quoted(&format!("stop.{}", self.name));
        let stop = self
            .store
            .text(&format!("ls stop {own} 2>/dev/null || true"))?;
        if !stop.is_empty() {
            return Ok(Asked::Stop);
        }
        let known = self.store.read()?;
        let (gone, main) = self.main(&known.main)?;
        let newest = main.last().ok_or("cycle: there's no `main`")?;
        let rows = match known.newest() == Some(newest) {
            true => known.rows,
            false => self.checks.of(&self.root, newest)?,
        };
        let machines = known.machines.into_keys().collect();
        let (names, records) = self.records(&main, &known.read, &machines)?;
        let given = self.store.change(|s| {
            s.lost(&gone);
            s.main_is(&main, rows.clone())?;
            for (commit, row, said) in &records {
                s.heard_of(commit, row, said.clone());
            }
            s.read = names.clone();
            Ok(s.next_job(&self.name, &self.has, clock()))
        })?;
        self.send()?;
        let Some(given) = given else {
            return Ok(Asked::Nothing);
        };
        self.say(&format!("job {}: {:?}", given.id, given.job));
        let found = self.found(&given);
        self.store.change(|s| {
            s.done(&given, found.clone(), clock());
            Ok(())
        })?;
        self.send()?;
        Ok(Asked::Worked)
    }

    /// What those files of the store's `records/` say of the commits `main` that nobody has `read`, from landings and releases; and the names of
    /// all. (The cycle's own `machines` have said what theirs say.)
    fn records(
        &self,
        main: &[String],
        read: &BTreeSet<String>,
        machines: &BTreeSet<String>,
    ) -> Result<(BTreeSet<String>, Vec<(String, String, Said)>), String> {
        // (one that's written again has another time or size)
        let list = "mkdir -p records && find records -name '*.json' -printf '%f %T@ %s\\n'";
        let there = self.store.text(list)?;
        let there: BTreeSet<String> = there.lines().map(str::to_string).collect();
        let mut found = vec![];
        for new in there.difference(read) {
            let name = new.split(' ').next().unwrap_or_default();
            let Some(commit) = main.iter().find(|c| name.starts_with(c.as_str())) else {
                continue;
            };
            let by = name[commit.len()..].trim_start_matches('.');
            let by = by.trim_end_matches(".json");
            if machines.contains(by) {
                continue;
            }
            let cat = format!("cat records/{}", quoted(name));
            let text = self.store.sh(&cat, Stdio::null())?;
            let said = found_in(&text, by, true).into_iter();
            found.extend(said.map(|(row, said)| (commit.clone(), row, said)));
        }
        Ok((there, found))
    }

    /// Sends what nobody has sent. A line is the store's until it's gone out: a machine that's lost with it, or whose program fails, leaves it to
    /// the next one. (That one may send it twice, so the program should give what it sends a name that goes by the text.)
    fn send(&self) -> Result<(), String> {
        while let Some(tell) = self.store.change(|s| Ok(s.to_send(clock())))? {
            self.say(&tell.text);
            if let Some(program) = &self.tell {
                let mut words = program.split(' ');
                let mut c = Command::new(words.next().unwrap_or_default());
                c.args(words).args(tell.gone.then_some("--gone"));
                c.args(&tell.about).current_dir(&self.root);
                let sent = c.stdin(as_input(tell.text.as_bytes())?).status();
                if !sent.is_ok_and(|s| s.success()) {
                    self.say("nobody was told of that: it's tried again in a while");
                    continue;
                }
            }
            self.store.change(|s| {
                s.sent(&tell);
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Does a job: each run's answer, none where something else went wrong. Every minute it says that it's at it, and what was right so far.
    fn found(&self, given: &Given) -> Vec<(String, Said)> {
        let (done, head) = (AtomicBool::new(false), Mutex::new(None::<String>));
        let still = || {
            let mut last = Instant::now();
            while !done.load(SeqCst) {
                std::thread::sleep(Duration::from_millis(200));
                if last.elapsed() < HEARD {
                    continue;
                }
                let head = head.lock().unwrap().clone();
                let mut right = head.map_or(vec![], |head| self.said(&head));
                right.retain(|(row, s)| given.has(row) && s.ended == Ended::Right);
                if let Err(e) = (self.store).change(|s| Ok(s.still(given, right.clone(), clock())))
                {
                    self.say(&e);
                }
                last = Instant::now();
            }
        };
        slean_base::sync::scope(|s| {
            // (also where a run ends in a panic: else the one that says so would go on for ever, and this machine with it)
            let _ends = AtItsEnd(&done);
            s.spawn(still);
            self.runs(given, &head).unwrap_or_else(|e| {
                self.say(&e);
                vec![]
            })
        })
    }

    /// What the records of `commit` say that lie here.
    fn said(&self, commit: &str) -> Vec<(String, Said)> {
        let dir = crate::checks::dir(&self.root);
        let names = [format!("{commit}.landing.json"), format!("{commit}.json")];
        let texts = names
            .iter()
            .filter_map(|name| std::fs::read(dir.join(name)).ok());
        texts
            .flat_map(|text| found_in(&text, &self.name, false))
            .collect()
    }

    /// Runs `rows` on `commit` again, as `how` says, and gives what this run said of them: one that ends without a word, killed with all that it had started, has no
    /// answer then, and not that of an earlier run, which stays in the record.
    fn asks_again(
        &self,
        commit: &str,
        rows: &[(String, Option<u64>)],
        how: How,
    ) -> Result<(Vec<(String, Said)>, Result<(), String>), String> {
        let was = crate::checks::forget(&self.root, commit, rows)?;
        let ended = self.checks.run(&self.root, rows, how);
        let said = self.of(commit, rows);
        was.put_back(&self.root, commit)?;
        Ok((said, ended))
    }

    /// What the records of `commit` that lie here say of `rows`.
    fn of(&self, commit: &str, rows: &[(String, Option<u64>)]) -> Vec<(String, Said)> {
        let is_asked = |r: &str| rows.iter().any(|(row, _)| row == r);
        let said = self.said(commit).into_iter();
        said.filter(|(r, _)| is_asked(r)).collect()
    }

    /// Checks a job's commit out, `head` from then on, and runs the checks on it: what each run said, and of `main` whether it builds.
    fn runs(
        &self,
        given: &Given,
        head: &Mutex<Option<String>>,
    ) -> Result<Vec<(String, Said)>, String> {
        let (point, rows, times) = given.job.runs();
        self.git(&["checkout", "-q", "-f", "--detach", &point.commit])?;
        for culprit in point.without.iter().rev() {
            let who = ["-c", "user.name=cycle", "-c", "user.email=cycle@localhost"];
            // (a merge brings what it has beside the commit of `main` before it; of one that `main` has taken out itself there's nothing left; and no file that came
            // since is another one renamed, which Git 2.34 understands by the older way of merging alone: its default one doesn't know that option)
            let revert = [
                "revert",
                "--no-commit",
                "--strategy=recursive",
                "-Xno-renames",
            ];
            let revert = [&revert[..], &["-m", "1", culprit]].concat();
            let text = format!("without {culprit}");
            let commit = [&who[..], &["commit", "-q", "--allow-empty", "-m", &text]].concat();
            if let Err(e) = self.git(&revert).and_then(|_| self.git(&commit)) {
                // (a revert that stands still there conflicts: no machine can do it, and this one is well)
                let conflicts = self.git(&["rev-parse", "-q", "--verify", "REVERT_HEAD"]);
                let _ = self.git(&["revert", "--abort"]);
                let text = format!("{culprit} can't be taken out of {}: {e}", point.commit);
                self.say(&text);
                conflicts.map_err(|_| text.clone())?;
                let nothing = |(row, seed): &(String, Option<u64>)| {
                    let said = Said {
                        ended: Ended::Nothing,
                        text: text.clone(),
                        seed: *seed,
                        by: self.name.clone(),
                        log: None,
                    };
                    (row.clone(), said)
                };
                return Ok(rows.iter().map(nothing).collect());
            }
        }
        let commit = self.git(&["rev-parse", "HEAD"])?;
        *head.lock().unwrap() = Some(commit.clone());
        let mut found = match &given.job {
            Job::Rows { again, .. } => self.round(&commit, &rows, *again)?,
            Job::Try { row, .. } => self.tries(&commit, &rows, row == BUILDS, times)?,
        };
        for (row, said) in &mut found {
            if said.ended == Ended::Wrong {
                self.say(&format!("WRONG on {commit}: {row}: {}", said.text));
                said.log = self.keeps(&commit, given.id, row);
            }
        }
        Ok(found)
    }

    /// Runs some of the checks on a commit of `main`'s, and says whether it builds.
    fn round(
        &self,
        commit: &str,
        rows: &[(String, Option<u64>)],
        again: bool,
    ) -> Result<Vec<(String, Said)>, String> {
        // First those that no build has to be there for: a wrong one is known ten minutes sooner.
        let (with, bare): (Vec<_>, Vec<_>) =
            (rows.iter().cloned()).partition(|(row, _)| needs_a_build(row));
        let mut found = vec![];
        for (rows, built) in [(bare, None), (with, Some(Built::Released))] {
            if rows.is_empty() {
                continue;
            }
            if let Err(why) = self.checks.build(&self.root, built) {
                found.push((BUILDS.to_string(), self.builds(Some(why))));
                break;
            }
            let how = How {
                built,
                side_by_side: true,
                again,
            };
            let (said, ended) = if again {
                self.asks_again(commit, &rows, how)?
            } else {
                let ended = self.checks.run(&self.root, &rows, how);
                (self.of(commit, &rows), ended)
            };
            // (one that's wrong makes it end so, too: then the record says it)
            found.extend(said);
            if let Err(e) = ended {
                self.say(&e);
            }
            if built.is_some() {
                found.push((BUILDS.to_string(), self.builds(None)));
            }
        }
        let record = crate::checks::dir(&self.root).join(format!("{commit}.json"));
        let to = format!("records/{commit}.{}.json", self.name);
        if record.is_file() {
            self.store.put(&record, &to)?;
        }
        Ok(found)
    }

    /// Runs one check `times` times on a commit, by itself; or asks whether that `builds`.
    fn tries(
        &self,
        commit: &str,
        rows: &[(String, Option<u64>)],
        builds: bool,
        times: usize,
    ) -> Result<Vec<(String, Said)>, String> {
        let row = &rows[0].0;
        let built = match () {
            () if builds || needs_a_release(row) => Some(Built::Released),
            () => needs_a_build(row).then_some(Built::Quickly),
        };
        let built_it = self.checks.build(&self.root, built);
        if builds {
            return Ok(vec![(row.clone(), self.builds(built_it.err()))]);
        }
        built_it?;
        let mut found = vec![];
        for _ in 0..times {
            let how = How {
                built,
                side_by_side: false,
                again: true,
            };
            let (said, ended) = self.asks_again(commit, rows, how)?;
            match said.into_iter().next() {
                Some(said) => found.push(said),
                None => ended?,
            }
        }
        Ok(found)
    }

    /// That a commit builds, or `why` it doesn't.
    fn builds(&self, why: Option<String>) -> Said {
        Said {
            ended: if why.is_none() {
                Ended::Right
            } else {
                Ended::Wrong
            },
            text: why.unwrap_or_else(|| "it builds".into()),
            seed: None,
            by: self.name.clone(),
            log: None,
        }
    }

    /// Puts the log of `row`, which was wrong on `commit`, in the store: its name there.
    fn keeps(&self, commit: &str, job: u64, row: &str) -> Option<String> {
        let name = file_name(row);
        let log = match row == BUILDS {
            true => self.root.join(LOG),
            false => {
                let logs = crate::checks::dir(&self.root).join(commit);
                logs.join(format!("{name}.log"))
            }
        };
        let to = format!("logs/{}.{job}.{name}.log", &commit[..10]);
        self.store.put(&log, &to).ok().map(|()| to)
    }
}

/// What came of asking for a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Asked {
    Worked,
    /// There's nothing to do.
    Nothing,
    /// The machine has to stop.
    Stop,
}

// (Linux': what the store's lines call, `flock`, `sha256sum` and `find -printf`, is what its machines have)
#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::commits::tests::Repo;

    /// spec 004 FR89: a machine has what's there at the commit that the checks want, and whole.
    #[test]
    fn a_machine_has_what_is_there_whole() {
        use slean_oracle::corpora::{lean_bench, mathlib};
        let repo = Repo::new("cycle-has");
        let (work, rust) = (&repo.dir(), &repo.dir().join("rust"));
        let all = || Vec::from_iter(has(work, Some(rust), false));
        let put = |file: &str, text: &str| {
            let file = work.join(file);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        };
        assert!(all().is_empty());
        // (another commit's, as the last Lean's checks left them)
        for what in ["src/mathlib4", "mathlib-modules", "src/lean-bench"] {
            put(&format!("{what}/.oracle-rev"), "another\n");
        }
        put("src/mathlib4/.lake/build/lib/lean/Mathlib.olean", "");
        put("mathlib-modules/.oracle-built", "a key\n");
        assert!(all().is_empty(), "{:?}", all());
        put("src/lean-bench/.oracle-rev", lean_bench::REV);
        assert_eq!(all(), ["src/lean-bench"]);
        put("src/mathlib4/.oracle-rev", mathlib::REV);
        assert_eq!(all(), ["src/lean-bench", "src/mathlib4"]);
        put("mathlib-modules/.oracle-rev", mathlib::REV);
        // (a Rust without its library's sources builds none of that)
        put("rust/bin/cargo", "");
        assert_eq!(all().len(), plan::NEEDS.len() - 2);
        put("rust/lib/rustlib/src/rust/library/Cargo.lock", "");
        assert_eq!(all().len(), plan::NEEDS.len() - 1);
        assert_eq!(has(work, None, false).len(), plan::NEEDS.len() - 2);
        assert_eq!(has(work, Some(rust), true).len(), plan::NEEDS.len());
        // (a build that ended halfway)
        std::fs::remove_file(work.join("mathlib-modules/.oracle-built")).unwrap();
        assert_eq!(all(), ["rust-src", "src/lean-bench", "src/mathlib4"]);
    }

    const DEPTHS: &str = "oracle depths --slean {lean}";
    const EDITS: &str = "edit-plans --seed {seed}";

    /// Checks that read the files of the commit that's checked out: `lints` is wrong with a file `bad-lint`, `oracle depths` with `bad-depth`, one
    /// that goes by random numbers with a file named after them, and the commit doesn't build with `bad-build`.
    struct Files {
        ran: Mutex<Vec<(String, How)>>,
        /// Runs end before they've said anything.
        silent: AtomicBool,
        /// They panic.
        panics: AtomicBool,
    }

    impl Checks for Files {
        fn of(&self, _: &Path, _: &str) -> Result<Vec<Row>, String> {
            let row = |name: &str, lane: &str, build| Row {
                name: name.into(),
                lane: lane.into(),
                minutes: 2,
                build,
                round: true,
            };
            Ok(vec![
                row("lints", "Code", false),
                row(DEPTHS, "Lean", true),
                row(EDITS, "Lake", true),
            ])
        }

        fn build(&self, root: &Path, built: Option<Built>) -> Result<(), String> {
            match built.is_some() && root.join("bad-build").exists() {
                true => Err("a letter too many".into()),
                false => Ok(()),
            }
        }

        fn run(&self, root: &Path, rows: &[(String, Option<u64>)], how: How) -> Result<(), String> {
            assert!(!self.panics.load(SeqCst), "a run's own mistake");
            if self.silent.load(SeqCst) {
                return Err("killed".into());
            }
            let commit = crate::git::out(root, &["rev-parse", "HEAD"])?;
            let mut found = serde_json::Map::new();
            for (row, seed) in rows {
                self.ran.lock().unwrap().push((row.clone(), how));
                let seed = row.contains("{seed}").then(|| seed.unwrap_or(7));
                let bad = match row.as_str() {
                    "lints" => "bad-lint".to_string(),
                    DEPTHS => "bad-depth".into(),
                    _ => format!("bad-{}", seed.unwrap_or_default()),
                };
                let right = !root.join(&bad).exists();
                let said = if right {
                    "ok".to_string()
                } else {
                    format!("{bad} is there")
                };
                let of = serde_json::json!({"right": right, "said": said, "secs": 1, "beside": null, "seed": seed});
                found.insert(row.clone(), of);
            }
            let quick = how.built == Some(Built::Quickly);
            let dir = crate::checks::dir(root);
            std::fs::create_dir_all(&dir).unwrap();
            let name = if quick { ".landing" } else { "" };
            let record = serde_json::json!({"commit": commit, "lean": "4", "landing": quick, "found": found});
            let at = dir.join(format!("{commit}{name}.json"));
            std::fs::write(at, record.to_string()).unwrap();
            Ok(())
        }
    }

    /// A clone of the repository for each machine, a store, and what was told.
    struct Machines {
        repo: Repo,
        dir: PathBuf,
        files: Files,
    }

    impl Machines {
        fn new(name: &str) -> Machines {
            let repo = Repo::new(name);
            let dir = repo.dir().parent().unwrap().to_path_buf();
            std::fs::create_dir_all(dir.join("store")).unwrap();
            let files = Files {
                ran: Mutex::new(vec![]),
                silent: AtomicBool::new(false),
                panics: AtomicBool::new(false),
            };
            Machines { repo, dir, files }
        }

        /// The machine `name`.
        fn at(&self, name: &str) -> Worker<'_> {
            let root = self.dir.join(name);
            let clone = self.dir.join("origin.git").to_string_lossy().into_owned();
            if !root.exists() {
                crate::git::out(&self.dir, &["clone", "-q", &clone, name]).unwrap();
            }
            Worker {
                name: name.into(),
                root,
                store: Store {
                    dir: self.dir.join("store").to_string_lossy().into_owned(),
                    by: None,
                },
                clone,
                tell: None,
                has: Has::new(),
                checks: &self.files,
                pause: Duration::ZERO,
            }
        }

        /// A commit on `main` that brings a file.
        fn lands(&self, file: &str) -> String {
            self.repo
                .commit(file, "a line\n", &format!("brings {file}"));
            crate::git::out(&self.repo.dir(), &["push", "-q", "origin", "HEAD:main"]).unwrap();
            self.repo.at("main")
        }

        /// Lets the machines `names` work by turns until there's nothing to do but random numbers.
        fn work(&self, names: &[&str]) {
            for _ in 0..60 {
                for name in names {
                    self.at(name).one_job().unwrap();
                }
                let state = self.at(names[0]).store.read().unwrap();
                let over = state.searches.iter().all(|s| s.end.is_some());
                if over
                    && state.missing().is_empty()
                    && state.newest() == Some(&self.repo.at("main"))
                {
                    return;
                }
            }
            let state = self.at(names[0]).store.read().unwrap();
            panic!("no end: {}", state.shown(clock()));
        }

        /// How `row` ends on `commit` without `culprit`, asked of the machine `m1`.
        fn without(&self, row: &str, commit: &str, culprit: &str) -> Vec<Ended> {
            let point = search::Point {
                commit: commit.into(),
                without: vec![culprit.into()],
            };
            let job = Job::Try {
                row: row.into(),
                seed: None,
                point,
                times: 1,
            };
            let given = Given {
                id: 1,
                machine: "m1".into(),
                job,
                heard: 0,
            };
            let found = self.at("m1").runs(&given, &Mutex::new(None)).unwrap();
            found.iter().map(|(_, said)| said.ended).collect()
        }

        /// What was to be told of. (There's no program to tell it to, and so it's in the state no more.)
        fn told(&self, name: &str) -> BTreeSet<String> {
            self.at(name).store.read().unwrap().told
        }

        /// That `row` is wrong since `commit`, and on `on`, where it was asked first.
        fn wrong(row: &str, commit: &str, on: &str) -> [String; 2] {
            [format!("{row} {commit}"), format!("{row} is wrong on {on}")]
        }
    }

    impl Drop for Machines {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }

    /// spec 004 FR89: three machines, each with a clone of its own and nothing in common but the store: they run what `main`'s newest commit lacks,
    /// name the commits that made two checks wrong, one behind another that doesn't build, and leave a record that a landing reads.
    #[test]
    fn machines_find_what_made_checks_wrong() {
        let m = Machines::new("cycle-culprits");
        let all = ["m1", "m2", "m3"];
        m.work(&all);
        assert_eq!(m.told("m1"), BTreeSet::new());
        let (mut lint, mut depth) = (String::new(), String::new());
        for i in 0..12 {
            match i {
                3 => lint = m.lands("bad-lint"),
                // (one that doesn't build, taken away by the next but one)
                6 => drop(m.lands("bad-build")),
                7 => {
                    crate::commits::tests::git(&m.repo.dir(), &["rm", "-q", "bad-build"]);
                    depth = m.lands("bad-depth");
                }
                i => drop(m.lands(&format!("file-{i}"))),
            }
        }
        m.work(&all);
        let told = m.told("m1");
        let last = m.repo.at("main");
        let expected = [
            Machines::wrong("lints", &lint, &last),
            Machines::wrong(DEPTHS, &depth, &last),
        ];
        assert_eq!(told, BTreeSet::from_iter(expected.concat()));
        let state = m.at("m2").store.read().unwrap();
        let of = |row: &str| state.searches.iter().find(|s| s.row == row).unwrap();
        assert_eq!(
            of(DEPTHS).culprits[0].unknown.len(),
            1,
            "the one that doesn't build"
        );
        // On `main` several checks run side by side on what a release has; on older commits one by itself, on what's built quickly.
        let ran = m.files.ran.lock().unwrap();
        let quick = |h: &How| h.built == Some(Built::Quickly);
        assert!(ran.iter().all(|(_, h)| h.side_by_side || h.again));
        assert!(
            ran.iter()
                .any(|(row, h)| row == DEPTHS && quick(h) && !h.side_by_side)
        );
        assert!(ran.iter().all(|(row, h)| !quick(h) || row != "lints"));
        let records = std::fs::read_dir(m.dir.join("store/records")).unwrap();
        assert!(records.count() >= 2);
        let logs = m.dir.join("store/logs");
        assert!(!logs.exists(), "a check of the test's leaves no log");
    }

    /// spec 004 FR89: a commit that made two checks wrong, and that one landed since has built upon, can't be taken out of the newest one, by any machine: it's found all the same, and the machine that
    /// has tried is well, and goes on. (On Dec 30, 2026 one rested for half an hour behind three such jobs.)
    #[test]
    fn who_cannot_take_a_culprit_out_is_well() {
        let m = Machines::new("cycle-conflict");
        m.work(&["m1"]);
        std::fs::write(m.repo.dir().join("bad-depth"), "a line\n").unwrap();
        crate::commits::tests::git(&m.repo.dir(), &["add", "bad-depth"]);
        let both = m.lands("bad-lint");
        m.lands("file");
        m.repo
            .commit("bad-lint", "another line\n", "builds upon it");
        crate::git::out(&m.repo.dir(), &["push", "-q", "origin", "HEAD:main"]).unwrap();
        m.work(&["m1"]);
        let last = m.repo.at("main");
        let expected = ["lints", DEPTHS].map(|row| Machines::wrong(row, &both, &last));
        assert_eq!(m.told("m1"), BTreeSet::from_iter(expected.concat()));
        assert_eq!(m.without("lints", &last, &both), [Ended::Nothing]);
    }

    /// spec 004 FR89: a culprit that `main` has taken out itself is out, and so is a merge that brought the mistake: what the check says without them is asked.
    #[test]
    fn a_culprit_that_is_out_or_a_merge_can_be_taken_out() {
        let m = Machines::new("cycle-out");
        m.work(&["m1"]);
        let git = |args: &[&str]| crate::commits::tests::git(&m.repo.dir(), args);
        let push = || crate::git::out(&m.repo.dir(), &["push", "-q", "origin", "HEAD:main"]);
        let lint = m.lands("bad-lint");
        git(&["revert", "--no-edit", "HEAD"]);
        let depth = m.lands("bad-depth");
        m.work(&["m1"]);
        let last = m.repo.at("main");
        assert_eq!(m.without("lints", &last, &lint), [Ended::Right]);
        assert_eq!(m.without(DEPTHS, &last, &lint), [Ended::Wrong]);
        assert_eq!(m.without(DEPTHS, &last, &depth), [Ended::Right]);

        git(&["checkout", "-q", "-b", "side", "HEAD~1"]);
        m.repo.commit("bad-lint", "a line\n", "on another branch");
        git(&["checkout", "-q", "-"]);
        git(&["merge", "-q", "--no-ff", "--no-edit", "side"]);
        push().unwrap();
        m.work(&["m1"]);
        let merge = m.repo.at("main");
        assert_eq!(m.without("lints", &merge, &merge), [Ended::Right]);
        assert_eq!(m.without(DEPTHS, &merge, &merge), [Ended::Wrong]);
    }

    /// spec 004 FR89: what a landing's record in the store says isn't run again, and a commit reverted on `main` makes its check right.
    #[test]
    fn what_a_landing_ran_does_not_run_again() {
        let m = Machines::new("cycle-landing");
        m.work(&["m1", "m2"]);
        m.files.ran.lock().unwrap().clear();
        let commit = m.lands("bad-lint");
        let found =
            serde_json::json!({DEPTHS: {"right": true, "said": "ok", "secs": 1, "beside": null}});
        let record =
            serde_json::json!({"commit": commit, "lean": "4", "landing": true, "found": found});
        let at = m
            .dir
            .join(format!("store/records/{commit}.landing.another.json"));
        std::fs::write(at, record.to_string()).unwrap();
        m.work(&["m1", "m2"]);
        let ran = std::mem::take(&mut *m.files.ran.lock().unwrap());
        assert!(!ran.iter().any(|(row, _)| row == DEPTHS), "{ran:?}");
        assert_eq!(m.told("m1").len(), 2);
        crate::commits::tests::git(&m.repo.dir(), &["revert", "--no-edit", "HEAD"]);
        crate::commits::tests::git(&m.repo.dir(), &["push", "-q", "origin", "HEAD:main"]);
        m.work(&["m1", "m2"]);
        let state = m.at("m1").store.read().unwrap();
        assert!(state.searches.is_empty(), "{:?}", state.searches);
        assert_eq!(m.told("m1").len(), 2);
    }

    /// spec 004 FR89: a commit that `main` loses is forgotten, and told once, whether another one comes in its place or none; what's known of those
    /// before it stays. A `main` that has nothing the cycle knows changes nothing.
    #[test]
    fn a_commit_that_main_loses_is_forgotten() {
        let m = Machines::new("cycle-lost");
        let all = ["m1", "m2"];
        m.lands("a-file");
        m.work(&all);
        let git = |args: &[&str]| crate::git::out(&m.repo.dir(), args).unwrap();
        let before = m.repo.at("main");
        let old = m.lands("bad-lint");
        m.work(&all);
        m.files.ran.lock().unwrap().clear();
        git(&["commit", "-q", "--amend", "-m", "says it better"]);
        git(&["push", "-q", "--force", "origin", "HEAD:main"]);
        let new = m.repo.at("main");
        assert_ne!(old, new);
        m.work(&all);
        let state = || m.at("m1").store.read().unwrap();
        let of = |c: &String| Machines::wrong("lints", c, c);
        let told = [&of(&old)[..], &of(&new), &[format!("{old} is lost")]].concat();
        assert_eq!(m.told("m1"), BTreeSet::from_iter(told));
        assert_eq!(state().main.last(), Some(&new));
        assert!(!state().main.contains(&old) && !state().said.contains_key(&old));
        assert!(state().said.contains_key(&before));

        // main as it was before both
        m.files.ran.lock().unwrap().clear();
        git(&["reset", "-q", "--hard", &before]);
        git(&["push", "-q", "--force", "origin", "HEAD:main"]);
        m.work(&all);
        assert_eq!(state().main.last(), Some(&before));
        assert!(state().searches.is_empty());
        let once = |(_, h): &(String, How)| h.again;
        assert!(
            m.files.ran.lock().unwrap().iter().all(once),
            "what's known of it stays"
        );

        let known = state();
        git(&["checkout", "-q", "--orphan", "another"]);
        git(&["commit", "-q", "--allow-empty", "-m", "nothing of ours"]);
        git(&["push", "-q", "--force", "origin", "HEAD:main"]);
        let why = m.at("m1").one_job().unwrap_err();
        assert!(why.contains("no commit that the cycle knows"), "{why}");
        assert_eq!(state().main, known.main);
    }

    /// spec 004 FR89: a cycle that knows one commit alone, which gets another text, begins anew with it.
    #[test]
    fn the_only_commit_it_knows_is_lost() {
        let m = Machines::new("cycle-lost-first");
        let old = m.lands("a-file");
        m.work(&["m1"]);
        assert_eq!(m.at("m1").store.read().unwrap().main, [old]);
        let git = |args: &[&str]| crate::git::out(&m.repo.dir(), args).unwrap();
        git(&["commit", "-q", "--amend", "-m", "says it better"]);
        git(&["push", "-q", "--force", "origin", "HEAD:main"]);
        m.work(&["m1", "m2"]);
        let state = m.at("m1").store.read().unwrap();
        assert_eq!(state.main, [m.repo.at("main")]);
        assert_eq!(state.said.len(), 1);
    }

    /// spec 004 FR89: what machines say at once is all there afterwards.
    #[test]
    fn what_two_say_at_once_is_kept() {
        let m = Machines::new("cycle-at-once");
        let worker = m.at("m1");
        slean_base::sync::scope(|s| {
            for of in 0..6 {
                let store = &worker.store;
                s.spawn(move || {
                    for i in 0..5 {
                        let say = |s: &mut State| Ok(s.told.insert(format!("{of} {i}")));
                        assert!(store.change(say).unwrap());
                    }
                });
            }
        });
        assert_eq!(worker.store.read().unwrap().told.len(), 30);
        let left = std::fs::read_dir(m.dir.join("store")).unwrap();
        let mut left: Vec<_> = left.map(|e| e.unwrap().file_name()).collect();
        left.sort();
        assert_eq!(left, ["state.json", "state.lock"]);
    }

    /// spec 004 FR89: the store behind `ssh`, which hands its arguments to a shell there as one line, in the user's home.
    #[test]
    #[cfg(unix)]
    fn a_store_behind_ssh_is_the_same_store() {
        let m = Machines::new("cycle-ssh");
        let home = m.dir.join("home");
        std::fs::create_dir_all(&home).unwrap();
        // (what `ssh` does: the machine's name off, the rest as one line)
        let ssh = m.dir.join("ssh");
        let home_there = quoted(&home.to_string_lossy());
        program(&ssh, &format!("shift\ncd {home_there}\nexec sh -c \"$*\""));
        let mut worker = m.at("m1");
        worker.store.by = Some(format!("{} machine", ssh.display()));
        let say = |s: &mut State| Ok(s.told.insert("it's here".into()));
        assert_eq!(worker.store.change(say), Ok(true));
        assert!(m.at("m2").store.read().unwrap().told.contains("it's here"));
        assert_eq!(std::fs::read_dir(&home).unwrap().count(), 0);
    }

    /// spec 004 FR89: a machine that's cut off while it sends what it has to say changes nothing.
    #[test]
    #[cfg(unix)]
    fn half_of_a_state_is_none() {
        let m = Machines::new("cycle-cut");
        let mut worker = m.at("m1");
        let say = |s: &mut State| Ok(s.told.insert("it's here".into()));
        assert_eq!(worker.store.change(say), Ok(true));
        let cuts = m.dir.join("cuts");
        program(&cuts, "head -c 40 | \"$@\"");
        worker.store.by = Some(cuts.display().to_string());
        let more = |s: &mut State| Ok(s.told.insert("and this".into()));
        let why = worker.store.change(more).unwrap_err();
        assert!(why.contains("cut off"), "{why}");
        assert!(
            worker
                .store
                .put(&m.dir.join("m1/.git/config"), "records/a.json")
                .is_err()
        );
        let store = m.dir.join("store");
        assert_eq!(m.at("m2").store.read().unwrap().told.len(), 1);
        assert_eq!(std::fs::read_dir(store.join("records")).unwrap().count(), 0);
    }

    /// Writes a program of the shell's.
    #[cfg(unix)]
    fn program(at: &Path, does: &str) {
        slean_test_env::script(at, &format!("#!/bin/sh\n{does}\n"));
    }

    /// spec 004 FR82, FR89: `full-check` takes what the cycle calls it with: a check with the numbers that something was found with, beside others
    /// that take some and have none, and one that takes none.
    #[test]
    fn full_check_takes_what_the_cycle_asks() {
        let how = How {
            built: Some(Built::Released),
            side_by_side: true,
            again: true,
        };
        let row = |row: &str, seed| (row.to_string(), seed);
        let options = "oracle options --slean {lean} --seed {seed}";
        let fuzz = "oracle kernel-fuzz --seed {seed} --cases 4000";
        let read = |rows: &[(String, Option<u64>)]| {
            let args = asked_with(rows, how, 5);
            crate::checks::read_rows(&args[1..]).unwrap()
        };
        let mixed = [row(fuzz, None), row(options, Some(17)), row("lints", None)];
        let expected = [
            row(fuzz, Some(5)),
            row(options, Some(17)),
            row("lints", None),
        ];
        assert_eq!(read(&mixed), expected);
        // (with none given, `full-check` takes new ones itself)
        let none = [row(fuzz, None), row(options, None)];
        assert_eq!(read(&none), none);
    }

    /// spec 004 FR81, FR89: a commit from before `slean` had `--library` builds as well, without it, and one that doesn't build says why. (Dec 27, 2026: no commit
    /// older than an hour could be built, so two searches ended without an answer, and their machines rested.)
    #[test]
    #[cfg(unix)]
    fn an_older_commit_is_built_in_its_own_words() {
        let m = Machines::new("cycle-older");
        let (dir, bin) = (&m.dir, m.dir.join("target/xtask"));
        std::fs::create_dir_all(&bin).unwrap();
        let asked = || std::fs::read_to_string(dir.join("asked")).unwrap_or_default();
        let builds = |does: &str| {
            let _ = std::fs::remove_file(dir.join("asked"));
            program(&bin.join("xtask"), &format!("echo \"$*\" >> asked\n{does}"));
            FullCheck.slean(dir, &["slean", "--lto"])
        };
        let old = "case \"$*\" in *--library*) echo 'error: unknown flag --library (known: lto)'; exit 1;; esac";
        assert_eq!(builds(old), Ok(()));
        assert_eq!(asked(), "slean --lto --library\nslean --lto\n");
        assert_eq!(builds("exit 0"), Ok(()));
        assert_eq!(asked(), "slean --lto --library\n");
        let why = builds("echo 'error: a letter too many'; exit 1").unwrap_err();
        assert!(why.contains("a letter too many"), "{why}");
        assert_eq!(asked(), "slean --lto --library\n");
    }

    /// spec 004 FR89: a check whose runs end without a word the second time on one commit isn't what it was the first time.
    #[test]
    fn a_run_without_a_word_is_none_of_an_earlier_one() {
        let m = Machines::new("cycle-silent");
        let commit = m.lands("a-file");
        let worker = m.at("m1");
        crate::git::out(&worker.root, &["fetch", "-q"]).unwrap();
        crate::git::out(&worker.root, &["checkout", "-q", "--detach", &commit]).unwrap();
        let rows = [("lints".to_string(), None)];
        assert_eq!(worker.tries(&commit, &rows, false, 1).unwrap().len(), 1);
        m.files.silent.store(true, SeqCst);
        let again = worker.tries(&commit, &rows, false, 2);
        assert!(again.is_err(), "{again:?}");
        assert_eq!(worker.round(&commit, &rows, true), Ok(vec![]));
        let there = worker.said(&commit);
        assert_eq!(there.len(), 1, "{there:?}");
        assert_eq!(there[0].1.ended, Ended::Right);
    }

    /// spec 004 FR89: what random numbers found stays in the record, with them, though the runs after it end without a word.
    #[test]
    fn what_random_numbers_found_outlives_a_run_without_a_word() {
        let m = Machines::new("cycle-silent-find");
        let commit = m.lands("bad-7");
        let worker = m.at("m1");
        crate::git::out(&worker.root, &["fetch", "-q"]).unwrap();
        crate::git::out(&worker.root, &["checkout", "-q", "--detach", &commit]).unwrap();
        let its = |of: Vec<(String, Said)>| {
            let its = of.into_iter().filter(|(row, _)| row == EDITS);
            its.map(|(_, s)| (s.ended, s.seed)).collect::<Vec<_>>()
        };
        let asks = |seed| [(EDITS.to_string(), seed)];
        let wrong = [(Ended::Wrong, Some(7))];
        assert_eq!(
            its(worker.round(&commit, &asks(None), true).unwrap()),
            wrong
        );
        m.files.silent.store(true, SeqCst);
        let again = worker.tries(&commit, &asks(Some(7)), false, 2);
        assert!(again.is_err(), "{again:?}");
        assert_eq!(its(worker.said(&commit)), wrong);
        // (asked without numbers it's asked with the ones that it was wrong with: that answer stands)
        assert_eq!(
            its(worker.round(&commit, &asks(None), true).unwrap()),
            wrong
        );
        assert_eq!(its(worker.said(&commit)), wrong);
    }

    /// spec 004 FR89: what went wrong goes to the program, and is there still where that failed.
    #[test]
    #[cfg(unix)]
    fn what_no_program_sent_is_there_still() {
        let m = Machines::new("cycle-unsent");
        m.lands("bad-lint");
        let out = m.dir.join("sent");
        let mut worker = m.at("m1");
        worker.tell = Some("false".into());
        assert_eq!(worker.one_job(), Ok(Asked::Worked));
        let there = || m.at("m1").store.read().unwrap().to_tell;
        let text = there().first().expect("a line").text.clone();
        assert!(text.contains("`lints` is wrong on"), "{text}");
        // (ten minutes later)
        let later = |s: &mut State| Ok(s.to_tell.iter_mut().for_each(|t| t.free()));
        worker.store.change(later).unwrap();
        worker.tell = Some(format!("tee {}", out.display()));
        worker.send().unwrap();
        assert_eq!(std::fs::read_to_string(out).unwrap(), text);
        assert_eq!(there(), []);
    }

    /// spec 004 FR89: a run that panics ends the machine's work and says so. (On Dec 27 one stood still for an hour: a thread waited for the end of a run that
    /// was over.)
    #[test]
    fn a_run_that_panics_ends_the_work() {
        let m = Machines::new("cycle-panics");
        m.files.panics.store(true, SeqCst);
        let (told, ends) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let work = std::panic::AssertUnwindSafe(|| m.at("m1").one_job());
                told.send(std::panic::catch_unwind(work).is_err()).unwrap();
            });
            let is_over = ends.recv_timeout(Duration::from_secs(60));
            // (without that it would never end, nor would this test)
            if is_over.is_err() {
                eprintln!("the machine stands still");
                std::process::exit(1);
            }
            assert_eq!(is_over, Ok(true));
        });
    }

    /// `stop` ends each machine, `stop.NAME` one.
    #[test]
    fn a_file_stops_a_machine() {
        let m = Machines::new("cycle-stop");
        std::fs::write(m.dir.join("store/stop.m2"), "").unwrap();
        assert_eq!(m.at("m2").one_job(), Ok(Asked::Stop));
        assert_eq!(m.at("m1").one_job(), Ok(Asked::Worked));
        std::fs::write(m.dir.join("store/stop"), "").unwrap();
        assert_eq!(m.at("m1").one_job(), Ok(Asked::Stop));
        m.at("m1").work().unwrap();
    }
}
