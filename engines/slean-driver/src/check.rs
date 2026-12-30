//! `slean check`: many independent Lean files checked at once, each as `lean <file>` checks
//! it (spec 033).
//!
//! The files that import the same share a worker process (`--worker`). It imports that once, before
//! it has any session, and then each file is a session (spec 044) that begins with it, as if it had
//! just imported it: whatever Lean keeps in a process (the facts derived from an imported constant, the tables of linters, attributes and
//! elaborators) is each session's own, so nothing of one file reaches another's answer (FR2). Memory is not: so a file leaves
//! before any code of its own runs, and before it changes anything outside, and is checked from
//! the start in a process of its own ([`alone`]). So is each file that was running when its worker went, and
//! each one of a header that leaves something which sessions can't share.
//!
//! A file is taken up as `lean` does it: its header by Lean's parser, then its commands by `Lean.Elab.IO.processCommands`, on the whole text. Its verdict is the one `lean <file>` gives:
//! its errors, and whether a declaration uses `sorry`; `--strict` adds the axioms and the kernel's
//! check of everything the file declared (slean-lean's `env::claims`, FR12).

use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::{Name, PosRaw};
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::{BaseMessage, MessageData, MessageLog};
use lean_types::lean::parser::module::{ModuleParserState, ModuleParserStateApi as _};
use lean_types::lean::parser::types::{InputContext, InputContextApi as _};
use lean_types::prelude::*;
use serde_json::{Value as Json, json};
use slean_base::desks;
use slean_base::sync::{Arc, Mutex, OnceLock, Weak};
use slean_lean::env::add_decl::{AtWork, asks_for_unchecked};
use slean_rt::session::Session;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use crate::expected::Expected;

type Message = BaseMessage<MessageData>;

const USAGE: &str = "usage: slean check [OPTION]... FILE.lean... | DIR...
       slean check [OPTION]... LIST.jsonl... | -

Checks many Lean files at once, and gives each the answer that it gets alone: those that import the
same share that import and nothing else. Exit code: 0 if every file is right, 1 if one isn't, 2 if
they couldn't be checked. A file is right if it has no error and no declaration that uses `sorry`.

FILE.lean...    these files, and of a DIR all that are below it (but for names that begin with a
                dot, so not a project's `.lake`). It prints what `lean` prints of each, in order.
LIST.jsonl, -   a list, or one from standard input: a line of JSON for each file,
                {\"id\": ..., \"code\": \"<a Lean file>\"} or {\"id\": ..., \"path\": \"<file>\"}; with both, that
                text is taken for that file's. Or a proof of a statement that somebody else wrote,
                {\"id\": ..., \"header\": ..., \"statement\": ..., \"target\": ..., \"cmd\": \"<the proof>\"}: a file of the
                header and the proof behind it, which has to add the theorem `target`, and that has to say what
                the statement says behind the header, before anything of the proof is read.
                It writes a line of JSON for each, in the same order:
  {\"id\", \"ok\", \"errors\", \"sorry\", \"declarations\", \"axioms\", \"messages\": [{\"severity\", \"line\", \"column\", \"text\"}], \"elapsedMs\"}
                `declarations` are the names of what the file declared: a file whose theorem is not
                among them did not declare it.

  -j, --jobs N    files checked at once (default: the machine's parallelism), fewer where their
                  imports would not fit in memory
  -D NAME=VALUE   an option for each file, as for `lean`
  --json          a line of JSON for each Lean file, too; its id is the file's name
  --timeout-ms T  fail a file still running after T ms, on top of the `maxHeartbeats` limit
  --forbid-axioms a file that declares anything resting on an axiom beyond propext,
                  Classical.choice and Quot.sound (its `axioms`, always listed) is not right
  --kernel-replay check everything the file declares again with the kernel, from the imported
                  environment, whatever options or metaprograms added it: also an `example`, and a
                  theorem that a later command takes out of the environment
  --strict        --forbid-axioms and --kernel-replay
  -M, --memory-limit-mb M  fail a file whose process's own memory, beyond what its import took, goes
                  over M MB; each file has a process of its own then
  --out F         write to F instead of standard output

--strict checks proofs. It does not say that a file proves what its text seems to say (a file can
change what `theorem` means): say it yourself, by \"statement\" and \"target\". And it does not contain a
hostile program: a file's code runs as you (`#eval`, metaprograms), in a process of its own, and can
reach that one's memory and your files. Check files you do not trust in a sandbox, and compare what they
prove with `lake comparator`.
A file that imports modules itself (`importModules`) and declares something on them is refused: what
it declared cannot be judged from its own imports.";

/// One file to check: its text, and where it is, if it's a file that has a name.
#[derive(Default)]
struct Snippet {
    id: Json,
    code: String,
    path: Option<String>,
    /// What it has to prove, if that was said.
    expected: Option<Expected>,
    /// Why there's no text to check.
    lacks: Option<String>,
}

impl Snippet {
    /// What its messages call it, as `lean` does: the name that it was given by, or that of standard input.
    fn name(&self) -> &str {
        self.path.as_deref().unwrap_or("<stdin>")
    }

    /// The module that it is, as `lean` takes it: by its place below the current directory, and `_stdin` where it has none there.
    fn module(&self) -> Name {
        let of = |path: &String| {
            let path = lean_types::init::system::file_path::FilePath::mk(LString::new(path));
            slean_lean::data::util::path::module_name_of_file_name(path, LOption::none()).ok()
        };
        let its = self.path.as_ref().and_then(of);
        its.unwrap_or_else(nameless)
    }

    /// The text whose imports are the file's: of one with something to prove that's its header alone, whatever the proof says.
    fn header(&self) -> &str {
        let to = self.expected.as_ref().map_or(self.code.len(), |x| x.from);
        &self.code[..to]
    }

    /// As a worker is given it, in a line.
    fn line(&self) -> Json {
        match &self.expected {
            None => json!({"id": self.id, "code": self.code, "path": self.path}),
            Some(x) => json!({
                "id": self.id,
                "path": self.path,
                "header": self.header(),
                "statement": x.statement,
                "target": x.target,
                "cmd": self.code[x.from..],
            }),
        }
    }

    /// The file at `path`, read as `lean` reads it.
    fn at(id: Json, path: &str) -> Snippet {
        let of_lean = lean_types::init::system::file_path::FilePath::mk(LString::new(path));
        let path = Some(path.to_string());
        match slean_init::system::init::system::io::read_bin_file(&of_lean) {
            Ok(bytes) => {
                let bytes = lean_obj::LByteArray::cast_ref(bytes.as_obj()).as_slice();
                Snippet::of(id, slean_base::utf8::lossy(bytes).into_owned(), path)
            }
            Err(e) => {
                let lacks = Some(said_of(e));
                Snippet {
                    id,
                    path,
                    lacks,
                    ..Snippet::default()
                }
            }
        }
    }

    fn of(id: Json, code: String, path: Option<String>) -> Snippet {
        let (code, lacks) = match slean_lean::meta_match::shell::in_lean(&code) {
            Ok(its) if its.len() == code.len() => (code, None),
            Ok(its) => (its.to_string(), None),
            Err(other) => (String::new(), Some(format!("unknown language '{other}'"))),
        };
        Snippet {
            id,
            code,
            path,
            lacks,
            ..Snippet::default()
        }
    }

    /// The file with the text `header`, and behind it `proof`, which has to add the theorem `target` that says `statement`.
    fn proving(self, proof: &str, statement: String, target: String) -> Snippet {
        let mut code = self.code;
        if !code.is_empty() && !code.ends_with('\n') {
            code.push('\n');
        }
        let from = code.len();
        code.push_str(proof);
        let expected = Some(Expected {
            statement,
            target,
            from,
        });
        Snippet {
            code,
            expected,
            ..self
        }
    }
}

/// What the command was asked for, here and in the processes that it starts.
#[derive(Default)]
struct Asked {
    /// `--jobs` ([`threads`]).
    jobs: Option<usize>,
    /// `--timeout-ms`: a file still running after it is interrupted in place (spec 033 FR7, [`watch_deadline`]).
    timeout: Option<std::time::Duration>,
    /// `--forbid-axioms`: a file whose declarations use an axiom beyond the standard ones is not `ok`.
    forbid_axioms: bool,
    /// `--kernel-replay`: each file's constants are checked again by the kernel (spec 033 FR9).
    kernel_replay: bool,
    /// `--memory-limit-mb`, in KiB: a worker whose private memory (`RssAnon` plus `VmSwap`)
    /// goes over it is stopped, and the file that took it there found as a crash's is (spec 033 FR11).
    memory_limit_kb: Option<u64>,
    /// `-D`, each as it was given.
    options: Vec<String>,
    /// Whether an answer has what `lean` prints of its file, too.
    prints: bool,
}

static ASKED: OnceLock<Asked> = OnceLock::new();

fn asked() -> &'static Asked {
    ASKED.get_or_init(Asked::default)
}

impl Asked {
    /// Whether a file's memory has a limit, which is a process's: this command's own, or what `lean` has by that option.
    fn limits_a_process(&self) -> bool {
        let is_its = |o: &String| o.split('=').next() == Some("max_memory");
        self.memory_limit_kb.is_some() || self.options.iter().any(is_its)
    }

    /// The command line of a process that is to do the same with some of the files, by so many `threads`.
    fn of_a_worker(&self, threads: usize) -> Vec<String> {
        let mut args = vec!["--jobs".to_string(), threads.to_string()];
        if let Some(t) = self.timeout {
            args.extend(["--timeout-ms".into(), t.as_millis().to_string()]);
        }
        for (is, flag) in [
            (self.forbid_axioms, "--forbid-axioms"),
            (self.kernel_replay, "--kernel-replay"),
            (self.prints, "--prints"),
        ] {
            args.extend(is.then(|| flag.to_string()));
        }
        args.extend(self.options.iter().map(|o| format!("-D{o}")));
        args
    }
}

/// Worker processes started: one for each header, and one for each file that is checked alone ([`alone`]).
static WORKERS: AtomicUsize = AtomicUsize::new(0);

/// How long after its wall-clock limit a file interrupted in place may take to stop (its
/// elaboration's next interrupt check, its tasks' end) before its worker is stopped (spec 033
/// FR7): a quarter of the limit, at least 2 s.
fn grace(timeout: std::time::Duration) -> std::time::Duration {
    (timeout / 4).max(std::time::Duration::from_secs(2))
}

/// A file as it runs: when it started, its session (whose interruption stops its elaboration and
/// its tasks), and whether it was interrupted for running past the limit (spec 033 FR7).
struct Running {
    started: Instant,
    session: Arc<Session>,
    late: AtomicBool,
}

impl Running {
    /// The file whose run `session` is begins now.
    fn begins(session: Arc<Session>) -> Arc<Running> {
        let its = Arc::new(Running {
            started: Instant::now(),
            session,
            late: AtomicBool::new(false),
        });
        RUNNING
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(Arc::downgrade(&its));
        its
    }
}

/// This worker's files that run now.
static RUNNING: Mutex<Vec<Weak<Running>>> = Mutex::new(Vec::new());

/// spec 033 FR7: a worker's watch of its files' wall-clock limit: still running `timeout` after it started,
/// a file has its session interrupted (`IO.checkCanceled` true in its elaboration and its tasks), so that
/// it stops at its next check and fails as a timeout. One that shares the process and still runs after the grace period leaves it: whoever waits for it
/// goes on, and its thread stays behind.
fn watch_deadline(timeout: std::time::Duration) {
    let watch = move || {
        loop {
            std::thread::sleep(std::time::Duration::from_millis(20));
            RUNNING
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .retain(|r| {
                    let Some(r) = r.upgrade() else {
                        return false;
                    };
                    let since = r.started.elapsed();
                    if since >= timeout && !r.late.swap(true, Ordering::AcqRel) {
                        r.session.interrupt();
                    }
                    since < timeout + grace(timeout) || !r.session.is_told_to_leave(NO_TIME)
                });
        }
    };
    let _ = desks::outside("check-deadline", "a file's clock", watch);
}

/// What a file leaves for that has no time left.
const NO_TIME: &str = "no time left";

/// How often a worker's memory is read against `--memory-limit-mb`.
const MEMORY_CHECK_EVERY: std::time::Duration = std::time::Duration::from_millis(50);

/// What the process `pid` holds of its own ([`slean_base::mem::held_by`]), in KiB: imported modules' mapped files are
/// shared and not counted, and the pages that are swapped out still are (a worker whose cold pages were swapped would
/// otherwise pass the limit holding more).
pub(crate) fn own_kb(pid: u32) -> Option<u64> {
    slean_base::mem::held_by(pid).map(|h| h.own >> 10)
}

/// `slean check <args>`; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    match run(args) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("slean check: {e}");
            2
        }
    }
}

/// What the command reads.
enum Input {
    /// `.lean` files and directories: it writes what `lean` prints of each.
    Files(Vec<String>),
    /// Lists of files, or standard input (`-`): it writes a line of JSON for each file.
    Lists(Vec<String>),
}

impl Input {
    /// By the names on the command line, which are all of one kind.
    fn of(names: Vec<String>) -> Result<Input, String> {
        let is_list = |name: &String| name == "-" || name.ends_with(".jsonl");
        match names.iter().filter(|name| is_list(name)).count() {
            0 if names.is_empty() => Err(format!("no file to check\n\n{USAGE}")),
            0 => Ok(Input::Files(names)),
            n if n == names.len() => Ok(Input::Lists(names)),
            _ => Err("lists of files (.jsonl, -) and files to check don't go together".into()),
        }
    }

    fn files(&self) -> Result<Vec<Snippet>, String> {
        let mut files = Vec::new();
        match self {
            Input::Lists(lists) => {
                for list in lists {
                    let text = match list.as_str() {
                        "-" => std::io::read_to_string(std::io::stdin()),
                        list => std::fs::read_to_string(list),
                    };
                    let text = text.map_err(|e| format!("{list}: {e}"))?;
                    read_list(&text, &mut files)?;
                }
            }
            Input::Files(names) => {
                for name in names {
                    let mut below = vec![];
                    match std::path::Path::new(name).is_dir() {
                        true => lean_files_in(std::path::Path::new(name), &mut below)
                            .map_err(|e| format!("{name}: {e}"))?,
                        false => below.push(name.clone()),
                    }
                    if below.is_empty() {
                        return Err(format!("{name}: no `.lean` file is below it"));
                    }
                    files.extend(below.iter().map(|path| Snippet::at(json!(path), path)));
                }
            }
        }
        Ok(files)
    }
}

/// The `.lean` files below the directory `dir`, by their names: none whose name begins with a dot, and none below such a directory (a project's `.lake` has its packages). A link to a file is
/// that file, and one to a directory isn't followed: it can lead back.
fn lean_files_in(dir: &std::path::Path, files: &mut Vec<String>) -> std::io::Result<()> {
    let mut there = std::fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
    // order: no two of a directory have one name
    there.sort_by_key(std::fs::DirEntry::file_name);
    for entry in there {
        let path = entry.path();
        if entry.file_name().as_encoded_bytes().starts_with(b".") {
            continue;
        }
        if entry.file_type()?.is_dir() {
            lean_files_in(&path, files)?;
        } else if path.extension().is_some_and(|e| e == "lean") && path.is_file() {
            files.push(path.to_string_lossy().into_owned());
        }
    }
    Ok(())
}

/// The files that a list names, each in a line of JSON, pushed onto `files`. A file without an `id` has its number.
fn read_list(text: &str, files: &mut Vec<Snippet>) -> Result<(), String> {
    for (k, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let v: Json = serde_json::from_str(line).map_err(|e| format!("line {}: {e}", k + 1))?;
        let id = v.get("id").cloned().unwrap_or(json!(files.len()));
        let wrong = |why: &str| Err(format!("line {}: {why}", k + 1));
        // (nobody is to take a file for a proof of a statement that wasn't looked at: a field that's there and no text isn't taken for one that's missing)
        for field in ["code", "path", "header", "statement", "target", "cmd"] {
            let its = v.get(field).unwrap_or(&Json::Null);
            if !its.is_string() && !its.is_null() {
                return wrong(&format!("`{field}` is no text"));
            }
        }
        let text = |field| v.get(field).and_then(Json::as_str).map(str::to_string);
        let proves = ["header", "statement", "target", "cmd"].map(text);
        files.push(match (text("code"), text("path"), proves) {
            (Some(code), path, [None, None, None, None]) => Snippet::of(id, code, path),
            (None, Some(path), [None, None, None, None]) => Snippet::at(id, &path),
            (None, None, [None, None, None, None]) => return wrong("neither `code` nor `path`"),
            (None, path, [header, Some(says), Some(target), Some(proof)]) => {
                let header = Snippet::of(id, header.unwrap_or_default(), path);
                header.proving(&proof, says, target)
            }
            _ => {
                return wrong(
                    "`header`, `statement`, `target` and `cmd` go together, without `code`",
                );
            }
        });
    }
    Ok(())
}

/// The value of the option that `names` are, if `arg` is it: what stands behind it there (`-j8`, `--jobs=8`), or the next one of `rest`.
fn value_of(
    arg: &str,
    names: &[&str],
    rest: &mut std::slice::Iter<'_, String>,
) -> Option<Result<String, String>> {
    names.iter().find_map(|name| {
        let behind = arg.strip_prefix(name)?;
        if behind.is_empty() {
            let value = rest.next().cloned();
            return Some(value.ok_or_else(|| format!("{arg} needs a value")));
        }
        let value = match name.starts_with("--") {
            true => behind.strip_prefix('=')?,
            false => behind,
        };
        Some(Ok(value.to_string()))
    })
}

fn run(args: &[String]) -> Result<i32, String> {
    let (mut names, mut out, mut as_json) = (vec![], None, false);
    // (what slean itself says to a worker)
    let (mut worker, mut is_alone) = (false, false);
    let mut asks = Asked::default();
    let mut it = args.iter();
    let number = |of: &str, n: Result<String, String>| -> Result<u64, String> {
        n.and_then(|n| n.parse().map_err(|_| format!("{of}: {n}")))
    };
    while let Some(a) = it.next() {
        let mut is = |names: &[&str]| value_of(a, names, &mut it);
        if let Some(n) = is(&["-j", "--jobs"]) {
            let jobs = number("--jobs", n)?;
            asks.jobs = Some(jobs.clamp(1, u32::MAX.into()) as usize);
        } else if let Some(n) = is(&["-M", "--memory-limit-mb"]) {
            asks.memory_limit_kb =
                Some(number("--memory-limit-mb", n)?.max(1).saturating_mul(1024));
        } else if let Some(n) = is(&["--timeout-ms"]) {
            let ms = number("--timeout-ms", n)?.max(1);
            asks.timeout = Some(std::time::Duration::from_millis(ms));
        } else if let Some(option) = is(&["-D"]) {
            asks.options.push(option?);
        } else if let Some(f) = is(&["--out"]) {
            out = Some(f?);
        } else {
            match a.as_str() {
                "-h" | "--help" => {
                    println!("{USAGE}");
                    return Ok(0);
                }
                "--json" => as_json = true,
                "--worker" => worker = true,
                "--alone" => is_alone = true,
                "--prints" => asks.prints = true,
                "--forbid-axioms" => asks.forbid_axioms = true,
                "--kernel-replay" => asks.kernel_replay = true,
                "--strict" => (asks.forbid_axioms, asks.kernel_replay) = (true, true),
                s if s.starts_with('-') && s != "-" => {
                    return Err(format!("unknown option {s}\n\n{USAGE}"));
                }
                s => names.push(s.to_string()),
            }
        }
    }
    let input = Input::of(names)?;
    asks.prints |= matches!(input, Input::Files(_)) && !as_json;
    let _ = ASKED.set(asks);
    if worker {
        // (it reports on stdout as it goes, `emit`, and its parent assembles the results)
        reads_its_nonce()?;
        return works(input.files()?, is_alone);
    }
    let started = Instant::now();
    let files = input.files()?;
    let headers = files.iter().enumerate();
    let by_itself = |i: usize| format!("the header of file {i}");
    let headers = headers.map(|(i, s)| imports_of(s.header()).unwrap_or_else(|| by_itself(i)));
    let headers: Vec<String> = headers.collect();
    let answers = check_all(&files, &headers)?;
    let mut text = Vec::new();
    for answer in &answers {
        if asked().prints {
            text.extend(wrote(answer, "wrote"));
            text.extend_from_slice(answer["prints"].as_str().unwrap_or_default().as_bytes());
            let _ = std::io::stderr().write_all(&wrote(answer, "wrote_beside"));
        } else {
            text.extend_from_slice(answer.to_string().as_bytes());
            text.push(b'\n');
        }
    }
    match &out {
        Some(f) => std::fs::write(f, text).map_err(|e| format!("{f}: {e}"))?,
        None => std::io::stdout()
            .write_all(&text)
            .map_err(|e| e.to_string())?,
    }
    let ok = answers.iter().filter(|r| r["ok"] == true).count();
    let groups: std::collections::HashSet<&String> = headers.iter().collect();
    let (n, secs) = (files.len(), started.elapsed().as_secs_f64());
    eprintln!(
        "slean check: {n} files, {ok} ok, {} header group(s), {} worker(s), {secs:.2} s \
         ({:.1} files/s)",
        groups.len(),
        WORKERS.load(Ordering::Relaxed),
        n as f64 / secs.max(1e-9)
    );
    Ok(i32::from(ok < n))
}

/// What a worker does with its `files`.
fn works(files: Vec<Snippet>, is_alone: bool) -> Result<i32, String> {
    // spec 033 FR7: it interrupts its own files past the limit.
    if let Some(t) = asked().timeout {
        watch_deadline(t);
    }
    if is_alone || files.len() == 1 {
        for s in files {
            run_here(s)?;
        }
        is_over();
        return Ok(0);
    }
    run_together(files)?;
    is_over();
    // (what a file left running isn't waited for)
    slean_rt::ending::process_exit(0);
}

/// spec 033 FR2: the answers to `files`, whose imports are `headers`, in order. Files that import the same are checked by one process. Where that ends before it has answered
/// all of them, each one that it had begun is checked by a process of its own, and the others by one together again; where it had begun none, each has its own: the header
/// leaves what sessions can't share. With a memory limit, which is a process's, each file has one from the start.
fn check_all(files: &[Snippet], headers: &[String]) -> Result<Vec<Json>, String> {
    let together = cfg!(feature = "slean-runtime") && !asked().limits_a_process();
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut place = std::collections::HashMap::new();
    let with_a_text = |(i, _): &(usize, &String)| files[*i].lacks.is_none();
    for (i, h) in headers.iter().enumerate().filter(with_a_text) {
        let new = groups.len();
        let at = if together {
            *place.entry(h).or_insert(new)
        } else {
            new
        };
        if at == new {
            groups.push(Vec::new());
        }
        groups[at].push(i);
    }
    let no_text = |s: &Snippet| Some(failure(s, s.lacks.as_ref()?, 0.0));
    let mut answers: Vec<Option<Json>> = files.iter().map(no_text).collect();
    while !groups.is_empty() {
        // order: the largest first, which takes all places, and the small ones fill what's left; the answers don't go by it
        groups.sort_by_key(|its| std::cmp::Reverse(its.len()));
        let checked = check_groups(files, headers, &groups)?;
        let mut left: Vec<Vec<usize>> = Vec::new();
        for (its, of) in groups.iter().zip(checked) {
            for (i, answer) in of.answers {
                answers[i] = Some(answer);
            }
            let open = its.iter().copied().filter(|i| answers[*i].is_none());
            let has_begun = |i: &usize| of.begun.is_empty() || of.begun.contains(i);
            let (alone, together): (Vec<usize>, Vec<usize>) = open.partition(has_begun);
            left.extend(alone.into_iter().map(|i| vec![i]));
            left.extend((!together.is_empty()).then_some(together));
        }
        groups = left;
    }
    let answers: Option<Vec<Json>> = answers.into_iter().collect();
    answers.ok_or_else(|| "a file has no answer".into())
}

/// What a worker did of the files that it was given, each by its place among all.
struct Checked {
    answers: Vec<(usize, Json)>,
    begun: Vec<usize>,
}

/// The answers to `groups` of `files`, each by a worker process of its own. A file that's a group by itself has one always.
fn check_groups(
    files: &[Snippet],
    headers: &[String],
    groups: &[Vec<usize>],
) -> Result<Vec<Checked>, String> {
    let jobs = threads();
    let gate = Gate::new(jobs);
    let at_once = |its: &Vec<usize>| its.len().min(jobs);
    let all: usize = groups.iter().map(at_once).sum();
    // (A piece waits for its worker, or for room for one, at a place of this process's own: it's the worker that works there. A machine whose threads are all
    // taken has fewer pieces begun, one at least.)
    let checked = desks::each(groups.len(), |g| {
        let its = &groups[g];
        let n = at_once(its);
        // (one file each, and what nobody else takes)
        let threads = n.max(jobs * n / all);
        let place = gate.enter(&headers[its[0]], n);
        let imported = |kb| place.imported(kb);
        if let [i] = its[..] {
            let answers = vec![(i, alone(&files[i], threads, imported)?)];
            return Ok(Checked {
                answers,
                begun: vec![i],
            });
        }
        let group: Vec<&Snippet> = its.iter().map(|i| &files[*i]).collect();
        let run = run_worker(&group, threads, false, imported)?;
        // (`lean` has the import write that for each file, and so has a process of a file's own)
        let of_import = [0, 1].map(|i| run.wrote[i][..run.of_import[i]].to_vec());
        let whole = |r: Json| match r["is_beside_others"] == true {
            true => with_what_it_wrote(r, &of_import),
            false => r,
        };
        let done = run.done.into_iter();
        let answers = done.filter_map(|(at, r)| Some((*its.get(at)?, whole(r))));
        let begun = run.begun.into_iter().filter_map(|at| its.get(at).copied());
        Ok(Checked {
            answers: answers.collect(),
            begun: begun.collect(),
        })
    });
    checked.into_iter().collect()
}

/// The files that may be checked at once, and the memory that their workers may take: a worker reserves what its header's import took when it
/// was first measured, half of that again and [`FILE_KB`] for each file (or `--memory-limit-mb` in
/// place of those two), out of what was free at the start. The first worker of a header, whose
/// import nobody measured yet (Mathlib's modules from a pack are about 4.5 GB), starts alone and
/// holds everything until its import is done.
struct Gate {
    room_kb: u64,
    places: usize,
    state: Mutex<GateState>,
    changed: slean_base::sync::Condvar,
}

#[derive(Default)]
struct GateState {
    /// How many files' places are taken.
    files: usize,
    reserved_kb: u64,
    /// What each header's import took.
    known: std::collections::HashMap<String, u64>,
}

/// What a file's elaboration is taken to need beyond its import, in KiB.
const FILE_KB: u64 = 512 * 1024;

/// What a worker reserves whose import took `imported_kb`, for so many files at once.
fn needs(imported_kb: u64, files: usize) -> u64 {
    match asked().memory_limit_kb {
        None => imported_kb + imported_kb / 2 + FILE_KB * files as u64,
        Some(limit) => imported_kb + limit * files as u64,
    }
}

impl Gate {
    fn new(places: usize) -> Gate {
        Gate {
            room_kb: slean_base::mem::available() / 1024,
            places,
            state: Mutex::new(GateState::default()),
            changed: slean_base::sync::Condvar::new(),
        }
    }

    /// Waits until there is room for a worker with so many files of this header at once.
    fn enter(&self, header: &str, files: usize) -> Place<'_> {
        let mut s = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let kb = loop {
            let known = s.known.get(header);
            let kb = known.map_or(self.room_kb, |imported| needs(*imported, files));
            let fits =
                s.reserved_kb.saturating_add(kb) <= self.room_kb && s.files + files <= self.places;
            if s.files == 0 || fits {
                break kb;
            }
            s = self.changed.wait(s).unwrap_or_else(|e| e.into_inner());
        };
        s.files += files;
        s.reserved_kb = s.reserved_kb.saturating_add(kb);
        Place {
            gate: self,
            header: header.to_string(),
            files,
            kb: AtomicU64::new(kb),
        }
    }
}

/// A running worker's reservation, given back when it drops.
struct Place<'a> {
    gate: &'a Gate,
    header: String,
    files: usize,
    kb: AtomicU64,
}

impl Place<'_> {
    /// The worker imported its header, which took `imported_kb`.
    fn imported(&self, imported_kb: u64) {
        let need = needs(imported_kb, self.files);
        let mut s = self.gate.state.lock().unwrap_or_else(|e| e.into_inner());
        let had = self.kb.swap(need, Ordering::Relaxed);
        s.reserved_kb = s.reserved_kb.saturating_sub(had).saturating_add(need);
        s.known.insert(self.header.clone(), imported_kb);
        self.gate.changed.notify_all();
    }
}

impl Drop for Place<'_> {
    fn drop(&mut self) {
        let mut s = self.gate.state.lock().unwrap_or_else(|e| e.into_inner());
        s.files -= self.files;
        s.reserved_kb = s
            .reserved_kb
            .saturating_sub(self.kb.load(Ordering::Relaxed));
        self.gate.changed.notify_all();
    }
}

/// Checks a file in a process of its own (`slean check --worker --alone`), so that whatever its code does is done there alone, and one that brings its process
/// down (a stack overflow, an abort) takes no other file with it. A file its worker died on is run once
/// more, in another; when that one dies too, it fails with "the checker crashed" (spec 033 FR6). With a
/// wall-clock limit, a file running past it fails as a timeout (FR7). The process has so many `threads`; `imported` hears what its import took, in KiB.
fn alone(s: &Snippet, threads: usize, imported: impl Fn(u64)) -> Result<Json, String> {
    let mut again = true;
    loop {
        let mut run = run_worker(&[s], threads, true, &imported)?;
        let answer = if let Some((_, r)) = run.done.pop() {
            r
        } else if run.timed_out {
            timeout_failure(s)
        } else if run.begun.is_empty() || !std::mem::take(&mut again) {
            // (one that died before it started the file, on the header or the runtime, would again)
            failure(s, &run.crash_message(), 0.0)
        } else {
            continue;
        };
        return Ok(with_what_it_wrote(answer, &run.wrote));
    }
}

/// `answer` with what its file's code, or that of its imports, wrote itself to standard output and standard error, past Lean's messages: it goes where it goes for `lean`. (As bytes, which are
/// no text's.)
fn with_what_it_wrote(mut answer: Json, wrote: &[Vec<u8>; 2]) -> Json {
    if asked().prints {
        for (of, its) in ["wrote", "wrote_beside"].into_iter().zip(wrote) {
            let before: String = its.iter().map(|b| char::from(*b)).collect();
            answer[of] = format!("{before}{}", answer[of].as_str().unwrap_or_default()).into();
        }
    }
    answer
}

/// What [`with_what_it_wrote`] put into `answer`.
fn wrote(answer: &Json, of: &str) -> Vec<u8> {
    let its = answer[of].as_str().unwrap_or_default();
    // (each stands for a byte)
    its.chars().filter_map(|c| u8::try_from(c).ok()).collect()
}

/// What a file imports, as Lean's quick parser of headers reads it: files that import the same are given to one worker, whatever their headers' spelling. Nothing else goes by it: a file begins with
/// what it says itself ([`Read`]). `None` for one that this parser can't read.
fn imports_of(code: &str) -> Option<String> {
    use lean_types::lean::setup::{ImportApi as _, ModuleHeaderApi as _};
    let header = slean_lean::elab::parse_imports_fast::parse_imports_prime(
        LString::new(code),
        LString::new("<batch>"),
    );
    let header = header.ok()?;
    let name = |n: &Name| {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    };
    let mut key = format!("module: {}", header.is_module());
    for i in header.imports().iter() {
        let how = (i.import_all(), i.is_exported(), i.is_meta());
        key.push_str(&format!("\n{} {how:?}", name(i.module()).as_str()));
    }
    Some(key)
}

fn timeout_failure(s: &Snippet) -> Json {
    let ms = asked().timeout.map_or(0, |t| t.as_millis());
    let text = format!("timeout: still running after {ms} ms");
    failure(s, &text, ms as f64)
}

/// What a worker process reported before it exited.
struct WorkerRun {
    /// The answers, each with its file's place among those that the worker had.
    done: Vec<(usize, Json)>,
    /// The files that it began with, by their places: its import was there.
    begun: Vec<usize>,
    /// Whether the worker, on one file alone, was stopped with that still running past the wall-clock limit.
    timed_out: bool,
    /// Whether the worker was stopped for going over `--memory-limit-mb`.
    over_memory: bool,
    status: std::process::ExitStatus,
    /// What it wrote besides its reports: to standard output (where that's asked for), and to standard error.
    wrote: [Vec<u8>; 2],
    /// How much of each its import wrote.
    of_import: [usize; 2],
}

/// What a line of a worker's pipe says, if it's a line of slean's own: one with the `nonce`, which no file's code knows.
fn report_in(line: &[u8], nonce: &str) -> Option<Json> {
    let said = serde_json::from_slice::<Json>(line).ok()?;
    (said.get("nonce")?.as_str()? == nonce).then_some(said)
}

/// What stands before such a line, without the newline that each of these begins with.
fn before_a_report(mut wrote: Vec<u8>) -> Vec<u8> {
    if wrote.last() == Some(&b'\n') {
        wrote.pop();
    }
    wrote
}

impl WorkerRun {
    fn crash_message(&self) -> String {
        if self.over_memory {
            return format!(
                "the checker went over the memory limit on this file ({} MB of private memory)",
                asked().memory_limit_kb.unwrap_or(0) / 1024
            );
        }
        let said = String::from_utf8_lossy(&self.wrote[1]);
        let tail: Vec<&str> = said.lines().rev().take(3).collect();
        let tail: Vec<&str> = tail.into_iter().rev().collect();
        format!(
            "the checker crashed on this file ({}){}",
            self.status,
            if tail.is_empty() {
                String::new()
            } else {
                format!(": {}", tail.join(" / "))
            }
        )
    }
}

/// One worker process with so many `threads` on `files`, which import the same: its reports read as they come. One that has its file `alone` is stopped when that
/// runs past its time, or takes too much memory; one with several looks after that itself. `imported` hears what the import took, in KiB.
fn run_worker(
    files: &[&Snippet],
    threads: usize,
    alone: bool,
    imported: impl Fn(u64),
) -> Result<WorkerRun, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let nonce = fresh_nonce()?;
    WORKERS.fetch_add(1, Ordering::Relaxed);
    let failed = |e: std::io::Error| format!("slean check's worker: {e}");
    let (stdout, mut to_stdout) = std::io::pipe().map_err(failed)?;
    let (stderr_pipe, mut to_stderr) = std::io::pipe().map_err(failed)?;
    let mut worker = std::process::Command::new(exe);
    worker
        .args([crate::COMMAND, "check"])
        .args(asked().of_a_worker(threads))
        .args(alone.then_some("--alone"))
        .args(["--worker", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(to_stdout.try_clone().map_err(failed)?)
        .stderr(to_stderr.try_clone().map_err(failed)?);
    let mut child = slean_base::starts::spawn(&mut worker).map_err(failed)?;
    drop(worker);
    let mut input = json!({"nonce": nonce}).to_string();
    input.push('\n');
    for s in files {
        input.push_str(&s.line().to_string());
        input.push('\n');
    }
    let mut stdin = child.stdin.take().ok_or("worker stdin")?;
    // (reports, and the lines that are none)
    let (tx, rx) = std::sync::mpsc::channel::<Result<Json, Vec<u8>>>();
    const WORKERS_PIPE: &str = "a worker's pipe";
    // Both pipes end with a line of this process's own, once the worker has written its last: a program that a file has left running may have them open for as long
    // as it runs, and nobody waits for that.
    let ended = json!({"nonce": nonce, "ended": true});
    let is_the_end = |said: &Json| said.get("ended").is_some();
    let (of_out, of_err) = (nonce.clone(), nonce);
    let threads = desks::outside("check-in", WORKERS_PIPE, move || {
        stdin.write_all(input.as_bytes())
    })
    .and_then(|writer| {
        let stderr_reader = desks::outside("check-err", WORKERS_PIPE, move || {
            let mut pipe = std::io::BufReader::new(stderr_pipe);
            let (mut wrote, mut of_import, mut line) = (Vec::new(), 0, Vec::new());
            while pipe.read_until(b'\n', &mut line).unwrap_or(0) > 0 {
                let line = std::mem::take(&mut line);
                let Some(said) = report_in(&line, &of_err) else {
                    wrote.extend(line);
                    continue;
                };
                wrote = before_a_report(wrote);
                if is_the_end(&said) {
                    break;
                }
                of_import = wrote.len();
            }
            (wrote, of_import)
        })?;
        let stdout_reader = desks::outside("check-out", WORKERS_PIPE, move || {
            let (mut pipe, mut line) = (std::io::BufReader::new(stdout), Vec::new());
            while pipe.read_until(b'\n', &mut line).unwrap_or(0) > 0 {
                let said = report_in(&line, &of_out).ok_or(std::mem::take(&mut line));
                if said.as_ref().is_ok_and(is_the_end) || tx.send(said).is_err() {
                    break;
                }
            }
        })?;
        Ok((writer, stderr_reader, stdout_reader))
    });
    let (writer, stderr_reader, stdout_reader) = match threads {
        Ok(t) => t,
        Err(e) => {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("no thread could be started for a worker: {e}"));
        }
    };
    let (mut done, mut begun, mut timed_out) = (vec![], vec![], false);
    let mut refused = None;
    let mut started = None;
    let (mut over_memory, mut last_memory_check) = (false, Instant::now());
    // The worker's private memory once it imported its header (spec 033 FR11).
    let mut imported_kb = 0u64;
    let mut has_ended = false;
    let ends = |pipe: &mut std::io::PipeWriter| {
        // (after a newline: what it wrote may end in the middle of a line)
        let _ = pipe.write_all(format!("\n{ended}\n").as_bytes());
    };
    let (mut wrote, mut of_import) = (Vec::new(), 0);
    loop {
        match rx.recv_timeout(std::time::Duration::from_millis(20)) {
            Ok(Err(line)) if asked().prints => wrote.extend(line),
            Ok(Err(_)) => {}
            Ok(Ok(v)) => {
                wrote = before_a_report(wrote);
                if let Some(at) = v.get("start").and_then(Json::as_u64) {
                    started = Some(Instant::now());
                    begun.push(at as usize);
                } else if let Some(kb) = v.get("imported").and_then(Json::as_u64) {
                    of_import = wrote.len();
                    imported_kb = kb;
                    imported(kb);
                } else if let Some(why) = v.get("refuses").and_then(Json::as_str) {
                    refused = Some(why.to_string());
                } else if let Some(r) = v.get("result") {
                    let at = v.get("at").and_then(Json::as_u64).unwrap_or(0);
                    done.push((at as usize, r.clone()));
                } else if let Some(more) = v.get("over").and_then(Json::as_u64) {
                    WORKERS.fetch_add(more as usize, Ordering::Relaxed);
                    break;
                }
            }
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                // (one that says no more: it was ended, or crashed. All that it wrote is in the pipe by now.)
                if !has_ended && child.try_wait().is_ok_and(|ended| ended.is_some()) {
                    has_ended = true;
                    ends(&mut to_stdout);
                }
            }
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
        }
        // The file still runs (a header's import, which is no file's own time and memory, is left out).
        let runs = alone && done.is_empty() && !timed_out && !over_memory;
        let Some(started) = started.filter(|_| runs) else {
            continue;
        };
        // spec 033 FR7: the worker interrupts its file at the limit; one still running after the grace
        // period (an elaboration that checks for no interrupt) has the worker stopped.
        if (asked().timeout).is_some_and(|t| started.elapsed() >= t + grace(t)) {
            let _ = child.kill();
            timed_out = true;
            continue;
        }
        if let Some(limit_kb) = asked().memory_limit_kb
            && last_memory_check.elapsed() >= MEMORY_CHECK_EVERY
        {
            last_memory_check = Instant::now();
            if own_kb(child.id()).is_some_and(|kb| kb.saturating_sub(imported_kb) > limit_kb) {
                let _ = child.kill();
                over_memory = true;
            }
        }
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    if !has_ended {
        ends(&mut to_stdout);
    }
    ends(&mut to_stderr);
    let _ = writer.join();
    let _ = stdout_reader.join();
    // (what a stream of it still had is written as the process ends)
    if asked().prints {
        wrote.extend(rx.iter().filter_map(Result::err).flatten());
        wrote = before_a_report(wrote);
    }
    let (beside, of_import_beside) = stderr_reader.join().unwrap_or_default();
    if let Some(why) = refused {
        // (of what the command line says: it's the same for every file)
        return Err(why);
    }
    Ok(WorkerRun {
        done,
        begun,
        timed_out,
        over_memory,
        status,
        wrote: [wrote, beside],
        of_import: [of_import, of_import_beside],
    })
}

/// The nonce a worker's parent gave it on its first stdin line. Each report carries it, and the
/// parent ignores lines without it: a checked file that writes to the worker's stdout (an
/// `#eval` going around Lean's stream isolation) cannot forge a verdict.
static NONCE: OnceLock<String> = OnceLock::new();

/// A fresh nonce for a worker.
fn fresh_nonce() -> Result<String, String> {
    let mut b = [0u8; 16];
    slean_base::fill_by_chance(&mut b)?;
    Ok(b.iter().map(|x| format!("{x:02x}")).collect())
}

/// This worker's parent says the nonce, in a line of its own before the files.
fn reads_its_nonce() -> Result<(), String> {
    let mut line = String::new();
    let read = std::io::stdin().read_line(&mut line);
    read.map_err(|e| e.to_string())?;
    let said: Json = serde_json::from_str(&line).map_err(|e| e.to_string())?;
    let nonce = said.get("nonce").and_then(Json::as_str);
    let _ = NONCE.set(nonce.ok_or("a worker without a nonce")?.to_string());
    Ok(())
}

/// A worker's report line on stdout, written whole and flushed (the pool's threads share it),
/// with the parent's nonce.
fn emit(v: &Json) {
    static OUT: Mutex<()> = Mutex::new(());
    let _guard = OUT.lock().unwrap_or_else(|e| e.into_inner());
    let line = report(v);
    let mut out = std::io::stdout().lock();
    let said = out.write_all(line.as_bytes()).and_then(|()| out.flush());
    if said.is_err() {
        // (nobody reads it: whoever started this process was stopped, and the files that are left are nobody's)
        slean_rt::ending::force_exit(1);
    }
}

/// `v` as this worker says it, in a line with the nonce.
fn report(v: &Json) -> String {
    let mut v = v.clone();
    v["nonce"] = json!(NONCE.get().map(String::as_str).unwrap_or(""));
    // A newline first: output a checked file left without one (an `#eval` writing to the real
    // stdout) ends there instead of running into this line.
    format!("\n{v}\n")
}

/// This worker has said all that it has to say, and how many it has started itself.
fn is_over() {
    emit(&json!({"over": WORKERS.load(Ordering::Relaxed)}));
}

/// Runs the worker's file in this process: Lean starts as the `lean` executable does, imports the file's header
/// and elaborates the file on the pool.
fn run_here(snippet: Snippet) -> Result<(), String> {
    static FILE: OnceLock<Snippet> = OnceLock::new();
    if FILE.set(snippet).is_err() {
        return Err("a worker that checks a file alone has one".into());
    }
    slean_frontend::set_up();
    // spec 017 FR48: the files are elaborated as the command line elaborates a module (`run_frontend`'s batch elaboration): a
    // theorem's body is served from the proof-term cache and stored there (a file's result is its messages, which nothing here
    // takes from an info tree).
    let _batch = slean_lean::elab::info_tree::batch::enter_batch();
    let cargs = vec![std::ffi::CString::new("slean").expect("no NUL")];
    let main = |_| worker_main(FILE.get().expect("set"));
    let code =
        lean_obj::lean_main::run_lean_main_with_args(cargs, Some(threads() as u32), init, main);
    match code {
        0 => Ok(()),
        _ => Err(format!("the worker exited with {code}")),
    }
}

/// What `lean_main` does before option processing (src/util/shell.cpp): Lean's runtime and
/// packages, the search path from `LEAN_PATH`, initializers enabled.
pub(crate) fn init(_builtin: u8) -> Obj {
    lean_obj::lean_main::lean_initialize(false);
    if let Err(e) = slean_lean::data::util::path::init_search_path_internal() {
        return lean_obj::closure::est_out(Err(e.into_obj()));
    }
    slean_lean::data::util::importing_flag::enable_initializers_execution();
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

/// A file as `lean` takes it up: Lean's parser has read its header.
struct Read {
    header: lean_types::init::prelude::TSyntax,
    /// Where its commands begin.
    behind: ModuleParserState,
    /// What the parser says of the header.
    said: MessageLog,
    /// The text: of a file with something to prove the header that goes before the proof.
    input: InputContext,
    /// The whole of it then, whose proof begins where the other one ends.
    proof: Option<InputContext>,
}

impl Read {
    /// `s`, `begins_with` an environment where there's one: Lean's parser makes an empty one for each header otherwise, and asks it for nothing.
    fn of(s: &Snippet, begins_with: Option<&LeanEnvironment>) -> Result<Read, String> {
        use slean_lean::parser::safe::module::{parse_header, parse_header_in};
        let (code, name) = (LString::new(&s.code), LString::new(s.name()));
        let up_to = |end: usize| {
            let end = PosRaw::mk(Nat::small(end));
            slean_lean::parser::safe::extension::mk_input_context(&code, &name, true, &end)
        };
        let input = up_to(s.header().len());
        let parsed = match begins_with {
            Some(env) => parse_header_in(input.clone(), env.clone()),
            None => parse_header(input.clone()),
        };
        let r = parsed.map_err(said_of)?;
        Ok(Read {
            header: lean_obj::retype(r.fst().clone()),
            behind: r.snd().fst().clone(),
            said: r.snd().snd().clone(),
            input,
            proof: s.expected.as_ref().map(|_| up_to(s.code.len())),
        })
    }

    /// Whether `lean` ends with what the parser says.
    fn is_wrong(&self) -> bool {
        slean_lean::data::vocab::message::has_errors(&self.said)
    }

    /// What `lean` says before the first command: of each import that's deprecated, of those of `env`, and of the file's own name `module`, where another system can't have it. (`checkDeprecatedImports`,
    /// `checkModuleNamePortability`, as `processHeaderCore` asks them.)
    fn said_of_imports(&self, env: &LeanEnvironment, opts: &Options, module: Name) -> MessageLog {
        use slean_lean::elab::import::{
            check_deprecated_imports, check_module_name_portability, header_start_pos,
            header_to_imports,
        };
        let header = || LOption::some(self.header.clone());
        let begins = header_start_pos(&self.header);
        let said = check_deprecated_imports(
            env,
            &header_to_imports(self.header.clone(), true),
            opts.clone(),
            self.input.clone(),
            begins.clone(),
            no_messages(),
            header(),
            header(),
        );
        check_module_name_portability(module, self.input.clone(), &begins, said)
    }

    /// Where the header begins: there `lean` says that an import failed (`processHeaderCore`).
    fn begins(&self) -> [usize; 2] {
        self.place(&slean_lean::elab::import::header_start_pos(&self.header))
    }

    /// Line and column of `at`.
    fn place(&self, at: &PosRaw) -> [usize; 2] {
        use lean_types::lean::data::position::PositionApi as _;
        let map = self.input.file_map().clone();
        let at = slean_lean::data::data::position::to_position(map, at);
        [at.line(), at.column()].map(|n| n.to_small().unwrap_or(0))
    }
}

/// What there is to say of a file, as `lean` says it.
struct Said {
    messages: Vec<Json>,
    errors: Nat,
    /// Whether a message says that a declaration uses `sorry`.
    of_sorry: bool,
    /// There were more errors than `lean` tells of (`maxErrors`): it ends there.
    is_over: bool,
    /// The same as `lean` prints it, where that's asked for.
    prints: String,
}

impl Said {
    fn nothing() -> Said {
        Said {
            messages: vec![],
            errors: Nat::small(0),
            of_sorry: false,
            is_over: false,
            prints: String::new(),
        }
    }

    /// The messages of `log`, behind those before it. (An error that `lean` doesn't print, `isSilent`, counts all the same: it ends with 1 for it.)
    fn log(&mut self, log: &MessageLog, opts: &Options) {
        use slean_lean::elab::language::basic::to_report;
        if self.is_over {
            return;
        }
        let as_they_are = slean_lean::data::data::name_map::basic::mk_name_map().into_obj();
        let before = self.errors.clone();
        let its = to_report(log, opts, &as_they_are, before, &mut |msg| {
            self.message(msg, opts);
            Ok(())
        });
        if let Ok((errors, is_over)) = its {
            (self.errors, self.is_over) = (errors, is_over);
        }
    }

    fn message(&mut self, msg: Message, opts: &Options) {
        use lean_types::lean::data::position::PositionApi as _;
        use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
        use slean_lean::data::vocab::message_format::{message_to_string, message_to_string_full};
        use slean_lean::lean_globals::lean;
        let severity = match msg.severity() {
            MessageSeverity::Error => "error",
            MessageSeverity::Warning => "warning",
            _ => "information",
        };
        let place = [msg.pos().line(), msg.pos().column()].map(|n| n.to_small().unwrap_or(0));
        let text = match asked().prints {
            true => {
                let end = lean::language::basic::PRINT_MESSAGE_END_POS.get();
                let end = slean_lean::data::data::options::get(opts, end);
                message_to_string_full(msg, end)
            }
            false => message_to_string(msg.data().clone()),
        };
        let text = text.as_str();
        self.of_sorry |= severity == "warning"
            && ["declaration uses `sorry`", "declaration uses 'sorry'"]
                .iter()
                .any(|says| text.contains(says));
        match asked().prints {
            true => self.prints.push_str(text),
            false => self.says(severity, place, text),
        }
    }

    fn says(&mut self, severity: &str, [line, column]: [usize; 2], text: &str) {
        let its = json!({"severity": severity, "line": line, "column": column, "text": text});
        self.messages.push(its);
    }

    /// An error of `s` at `at` that no message of Lean's says.
    fn error(&mut self, s: &Snippet, at: [usize; 2], text: &str) {
        self.errors = self.errors.add(&Nat::small(1));
        match asked().prints {
            _ if self.is_over => {}
            true => self.prints(s, at, text),
            false => self.says("error", at, text),
        }
    }

    /// What's printed alone, as it says why the file isn't right.
    fn prints(&mut self, s: &Snippet, [line, column]: [usize; 2], text: &str) {
        let end = if text.ends_with('\n') { "" } else { "\n" };
        let its = format!("{}:{line}:{column}: error: {text}{end}", s.name());
        self.prints.push_str(&its);
    }

    /// The answer to a file that `lean` ends before its first command, or that nobody could check.
    fn ends(self, s: &Snippet, elapsed_ms: f64) -> Json {
        let its = json!({
            "id": s.id,
            "ok": false,
            "errors": self.errors.to_u64(),
            "sorry": false,
            "messages": self.messages,
            "elapsedMs": elapsed_ms,
        });
        with_prints(its, self.prints)
    }
}

/// `answer` with what's printed of its file.
fn with_prints(mut answer: Json, prints: String) -> Json {
    if asked().prints {
        answer["prints"] = prints.into();
    }
    answer
}

/// Where a file begins: line and column.
const BEGIN: [usize; 2] = [1, 0];

/// What `lean` says of an error.
fn said_of(e: lean_types::init::system::io_error::Error) -> String {
    let said = slean_init::system::init::system::io_error::to_string(e);
    said.as_str().to_string()
}

/// The options `lean` runs a file with: those of its command line (`-D`), and trimmed command-line snapshots and
/// asynchronous elaboration of proofs, as `runFrontend` has them. What it says of a wrong one.
fn options() -> Result<Options, String> {
    use slean_lean::lean_globals::lean;
    use slean_lean::meta_match::shell;
    let mut opts = lean::data::options::EMPTY.get().clone();
    for option in &asked().options {
        opts = shell::set_config_option(opts, LString::new(option)).map_err(said_of)?;
    }
    shell::keeps_to_limits(&opts);
    let on = [
        lean::core_m::CMDLINE_SNAPSHOTS.get(),
        lean::core_m::R_ASYNC.get(),
    ];
    Ok(on.into_iter().fold(opts, |opts, option| {
        slean_lean::data::data::options::option_set_if_not_set(
            lean::data::kv_map::INST_VALUE_BOOL.get().clone(),
            opts,
            option.clone(),
            lean_types::Boxed::new(true),
        )
    }))
}

/// spec 033 FR11: what the header's import took, which the memory limit leaves out (a pack's modules
/// are built in the worker's own memory, not mapped). In KiB.
fn says_what_was_imported() -> u64 {
    let imported_kb = slean_base::imported::own() >> 10;
    let said = json!({"imported": imported_kb});
    // (what the import wrote ends here: [`WorkerRun::of_import`])
    let _ = std::io::stderr().write_all(report(&said).as_bytes());
    emit(&said);
    imported_kb
}

/// The files checked at once, and the threads that all of them have: `--jobs`, else what the process has. (A worker's desks have so many from when its task manager begins, as `lean -j`'s.)
fn threads() -> usize {
    asked().jobs.unwrap_or_else(slean_base::concurrency::budget)
}

/// spec 010 FR77: the tasks of the bound session, or those of none, are a `lean`'s from now on. As many of them may have begun as the machine has processors, however few `threads` work here: one that
/// waits for the first of several, as `try?`'s does, gives its place to those.
fn has_a_leans_tasks() {
    slean_rt::task::keep_or_init_task_manager(threads() as u32, false);
}

/// The options of every file, or `None`: this worker has told its parent why they can't be, and checks nothing.
fn options_or_refuses() -> Option<Options> {
    let refuses = |why: String| emit(&json!({"refuses": why}));
    options().map_err(refuses).ok()
}

/// The Lean `main` of a worker with one file: its header imported, the file elaborated on the pool.
fn worker_main(s: &'static Snippet) -> Result<Obj, Obj> {
    has_a_leans_tasks();
    // (once `lean`'s own settings are made, which `run_lean_main` does)
    slean_os::leaves_nothing_when_it_crashes();
    let Some(opts) = options_or_refuses() else {
        return Ok(Obj::boxed(0));
    };
    let work = Read::of(s, None).map(|read| Work::of(&read, opts));
    says_what_was_imported();
    let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
        match &work {
            Ok(work) => work.run(s),
            Err(e) => emit(&json!({"result": failure(s, e, 0.0)})),
        }
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let task =
        slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    lean_types::Task::<Obj>::from_obj(task.into_obj()).get();
    Ok(Obj::boxed(0))
}

/// The worker of files that import the same, where the runtime has no sessions (Lean's own, which slean's tests link): it answers none.
#[cfg(not(feature = "slean-runtime"))]
fn run_together(_: Vec<Snippet>) -> Result<(), String> {
    Ok(())
}

/// spec 033 FR2: the worker of files that import the same. It imports that before it has sessions, then checks each file as one that begins with it ([`Together::check`]),
/// as many at a time as it has threads. Where that import fails each file is told so; one that leaves what sessions can't share (spec 044 FR61) has this process answer none.
#[cfg(feature = "slean-runtime")]
fn run_together(files: Vec<Snippet>) -> Result<(), String> {
    slean_os::leaves_nothing_when_it_crashes();
    let mut made = None;
    let set_up = || {
        // (an import's initializers may wait for tasks, which nobody runs without a manager)
        slean_rt::io::lean_io_mark_end_initialization();
        slean_rt::task::lean_init_task_manager_using(threads() as u32);
        has_a_leans_tasks();
        made = Some(slean_rt::session::made_for_all(|| {
            // (the quick parser has read all of them alike, and may have passed over what's wrong with one)
            let right = |s: &Snippet| Read::of(s, None).ok().filter(|r| !r.is_wrong());
            let opts = options_or_refuses()?;
            let work = Work::of(&files.iter().find_map(right)?, opts);
            if let Ok(env) = &work.env {
                // (once for all of them)
                let _ = know_imports(env.get(), work.opts.get());
            }
            Some(work)
        }));
    };
    crate::sessions::set_up_with(set_up)?;
    let work = match made.unwrap_or_default() {
        (Some(work), None) => work,
        (_, why) => {
            let why = why.map_or("none can be read".into(), |why| format!("it leaves {why}"));
            slean_base::logln!(
                "own-process",
                "all {} files of a header: {why}",
                files.len()
            );
            return Ok(());
        }
    };
    // (what it wrote may be in C's buffer still)
    slean_rt::io::flush_std_streams();
    let imported_kb = says_what_was_imported();
    // (for those that leave: the memory that's there beside this import)
    let gate = Gate::new(files.len());
    let known = std::collections::HashMap::from([(String::new(), imported_kb)]);
    gate.state.lock().unwrap_or_else(|e| e.into_inner()).known = known;
    let together = Arc::new(Together {
        files,
        work,
        gate,
        checked_now: AtomicUsize::new(0),
    });
    desks::each(together.files.len(), |at| {
        emit(&json!({"start": at}));
        together.checked_now.fetch_add(1, Ordering::Relaxed);
        let answer = together.check(at);
        together.checked_now.fetch_sub(1, Ordering::Relaxed);
        if let Some(r) = answer {
            emit(&json!({"at": at, "result": r}));
        }
    });
    Ok(())
}

#[cfg(feature = "slean-runtime")]
lean_obj::import! {
    /// slean-ir-capi's: finds what the modules of `env` are, for every session of the process.
    fn know_imports(env: &LeanEnvironment, opts: &Options) -> lean_obj::Obj = "slean_ir_know_imports";
}

/// spec 033 FR2: `env`, an import that several files begin with, for one of them: with a table of its own for what's derived from the imports, as empty as one that has just
/// been imported has it.
#[cfg(feature = "slean-runtime")]
fn as_just_imported(env: LeanEnvironment) -> LeanEnvironment {
    use lean_types::lean::environment::RealizationContextApi as _;
    let Some(ctx) = env.import_realization_ctx_q().get().cloned() else {
        return env;
    };
    let ctx = ctx.with_realize_map_ref(slean_lean::env::environment::realize_map_ref());
    env.with_import_realization_ctx_q(LOption::some(ctx))
}

/// The files of one worker that import the same, and what each begins with.
#[cfg(feature = "slean-runtime")]
struct Together {
    files: Vec<Snippet>,
    work: Work,
    /// Whether there's room for a process more, for a file that leaves.
    gate: Gate,
    /// How many of them are being checked.
    checked_now: AtomicUsize,
}

#[cfg(feature = "slean-runtime")]
impl Together {
    /// The answer to the file `at`, as a session of this process, or from a process of its own where it left for one ([`Session::only_imports_run`]) or
    /// ended its session: this one has another way to end than a process. `None` where nothing could be begun for it.
    fn check(self: &Arc<Self>, at: usize) -> Option<Json> {
        use slean_rt::session::Ended;
        let s = &self.files[at];
        let session = Session::new();
        session.only_imports_run();
        // (it reads nothing, and what it writes itself is no message of its commands': [`with_what_it_wrote`])
        let streams = [(); 3].map(|()| buffer());
        lean_obj::set_streams(&session, streams.each_ref().map(stream_of));
        let running = Running::begins(session.clone());
        let its = self.clone();
        let ended = crate::sessions::run_session(&session, move || {
            has_a_leans_tasks();
            let _batch = slean_lean::elab::info_tree::batch::enter_batch();
            slean_lean::session::ElabSession::run(|| its.work.begun(&its.files[at]))
        });
        let is_late = running.late.load(Ordering::Acquire);
        // (a thread of one that was stopped stays where it is, and may have a stream in its hands: nobody asks for that then)
        let is_stopped = matches!(ended, Ok(Err(Ended::Stopped(_))));
        let answers = |mut answer: Json| {
            if asked().prints && !is_stopped {
                let [_, out, beside] = &streams;
                answer = with_what_it_wrote(answer, &[written_to(out), written_to(beside)]);
                answer["is_beside_others"] = true.into();
            }
            Some(answer)
        };
        let why = match ended {
            Ok(_) if is_late => return answers(timeout_failure(s)),
            Ok(Ok(Some(r))) => return answers(r),
            Ok(Ok(None)) => "its header isn't the others'",
            Ok(Err(Ended::Left)) => session.left_for(),
            Ok(Err(_)) => "its session ended before it",
            Err(_) => "no thread could be started for it",
        };
        slean_base::logln!("own-process", "{}: {why}", s.id);
        // (This thread keeps the file's place and does nothing meanwhile: its process works there. It has as many threads as each of those that are checked now can have.)
        let _place = self.gate.enter("", 1);
        let now = self.checked_now.load(Ordering::Relaxed).max(1);
        alone(s, (threads() / now).max(1), |_| {}).ok()
    }
}

/// An empty buffer (`IO.Ref IO.FS.Stream.Buffer`), for a stream that has nothing to read and keeps what's written to it.
#[cfg(feature = "slean-runtime")]
fn buffer() -> Obj {
    use lean_types::init::system::io::BufferApi as _;
    let empty = slean_init::lean_globals::init::prelude::BYTE_ARRAY_EMPTY.get();
    let empty = lean_types::init::system::io::Buffer::mk(empty.clone(), Nat::small(0));
    slean_init::system::init::system::io::mk_ref(empty.into_obj())
}

#[cfg(feature = "slean-runtime")]
fn stream_of(buffer: &Obj) -> Obj {
    slean_init::system::init::system::io::of_buffer(buffer.clone()).into_obj()
}

/// What was written to the stream of `buffer` so far.
#[cfg(feature = "slean-runtime")]
fn written_to(buffer: &Obj) -> Vec<u8> {
    use lean_types::init::system::io::BufferApi as _;
    use lean_types::init::system::{io::Buffer, st::Ref};
    let its = Ref::<Obj, Buffer>::cast_ref(buffer);
    let its = lean_types::externs::init::system::st::r_ref_get_(its);
    lean_obj::LByteArray::cast_ref(its.data().as_obj())
        .as_slice()
        .to_vec()
}

/// `Task.Priority.max`: the file runs on one of the pool's threads.
const PRIO_MAX: usize = 8;

/// What a worker's files begin with: a header's import (`processHeaderCore`, as `lean` does it).
struct Work {
    imports: Shared<lean_obj::LArray<lean_types::lean::setup::Import>>,
    is_module: bool,
    /// The environment, or why there's none.
    env: Result<Shared<LeanEnvironment>, NotBegun>,
    opts: Shared<Options>,
}

/// Why no command of a file is looked at, and whether `lean` says so where the header begins, or else at the beginning of the file.
struct NotBegun {
    why: String,
    at_the_header: bool,
}

/// The module `_stdin`: what `lean` takes a file for that has no module's name.
fn nameless() -> Name {
    Name::str(Name::anonymous(), LString::new("_stdin"))
}

/// `env`, an import, as the module `module` begins with it.
fn named(env: LeanEnvironment, module: Name) -> LeanEnvironment {
    use slean_lean::env::environment::{main_module, set_main_module};
    match main_module(&env) == module {
        true => env,
        false => set_main_module(env, module),
    }
}

impl Work {
    fn of(read: &Read, opts: Options) -> Work {
        use slean_lean::elab::import::{header_is_module, header_to_imports, process_header_core};
        // (of a header that can't be read nobody asks what it imports: Lean's function panics there)
        let imports = match read.is_wrong() {
            true => lean_obj::LArray::new(),
            false => header_to_imports(read.header.clone(), true),
        };
        let is_module = header_is_module(&read.header);
        let work = |env: Result<LeanEnvironment, NotBegun>, opts| Work {
            imports: Shared::new(imports.clone()),
            is_module,
            env: env.map(Shared::new),
            opts: Shared::new(opts),
        };
        let not_begun = |why, at_the_header| NotBegun { why, at_the_header };
        if read.is_wrong() {
            // (`lean` ends before it imports anything, and an import can run code)
            let why = "its header can't be read".to_string();
            return work(Err(not_begun(why, true)), opts);
        }
        let imported = process_header_core(
            slean_lean::elab::import::header_start_pos(&read.header),
            imports.clone(),
            is_module,
            opts.clone(),
            no_messages(),
            read.input.clone(),
            1024,
            lean_obj::LArray::from_vec(vec![]),
            true,
            // (each file gets its own: `named`)
            nameless(),
            LOption::none(),
            Obj::boxed(0),
            LOption::none(),
            LOption::none(),
            slean_lean::env::fs_view::Whose::Sleans,
        );
        let imported = imported.map_err(said_of).and_then(|r| {
            // (what's said of a module that's deprecated goes by each file's header: `said_of_imports`)
            use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
            use slean_lean::data::vocab::{message, message_format};
            let said = message::to_array(r.snd());
            let error = said.iter().find(|m| m.severity() == MessageSeverity::Error);
            let text = |m: &Message| message_format::message_to_string(m.data().clone());
            error.map_or(Ok(r.fst().clone()), |m| Err(text(m).as_str().to_string()))
        });
        let env = match imported {
            Ok(env) => env,
            Err(why) => return work(Err(not_begun(why, true)), opts),
        };
        // (`lean` looks at its options again once the import's are there)
        let again = slean_lean::elab::language::lean::main::reparse_options_in;
        match again(Some(&env), opts.clone()) {
            Ok(opts) => work(Ok(env), opts),
            Err(e) => work(Err(not_begun(said_of(e), false)), opts),
        }
    }

    /// The answer to a file that begins with this import in the bound session; `None` where it imports something else.
    #[cfg(feature = "slean-runtime")]
    fn begun(&self, s: &Snippet) -> Option<Json> {
        let started = Instant::now();
        let env = self.env.as_ref().ok().map(|env| env.get());
        let read = match Read::of(s, env) {
            Ok(read) => read,
            Err(e) => return Some(failure(s, &e, ms(started))),
        };
        let begins = |env: &LeanEnvironment, module| {
            let env = named(as_just_imported(env.clone()), module);
            slean_lean::elab::import::noted(env, self.opts.get())
        };
        self.answer(s, &read, started, begins)
    }

    /// The answer to a file whose header is `read`, which `begins` with this import as that says; `None` where it imports something else.
    fn answer(
        &self,
        s: &Snippet,
        read: &Read,
        started: Instant,
        begins: impl FnOnce(&LeanEnvironment, Name) -> LeanEnvironment,
    ) -> Option<Json> {
        use slean_lean::elab::import::{header_is_module, header_to_imports, same_imports};
        let mut said = Said::nothing();
        if read.is_wrong() {
            said.log(&read.said, self.opts.get());
            return Some(said.ends(s, ms(started)));
        }
        let imports = header_to_imports(read.header.clone(), true);
        let is_its = same_imports(self.imports.get(), &imports);
        if !is_its || self.is_module != header_is_module(&read.header) {
            return None;
        }
        match &self.env {
            Err(e) => {
                let at = if e.at_the_header {
                    read.begins()
                } else {
                    BEGIN
                };
                said.error(s, at, &e.why);
                Some(said.ends(s, ms(started)))
            }
            Ok(env) => {
                let env = begins(env.get(), s.module());
                Some(self.check(s, read, env, said, started))
            }
        }
    }

    /// Checks the file, which has the process alone, and reports its result.
    fn run(&self, s: &Snippet) {
        emit(&json!({"start": 0}));
        // spec 033 FR7: the file in a session of its own, which the worker's watch interrupts (with the tasks
        // the file starts) once it runs past the limit.
        let session = Session::new();
        let running = Running::begins(session.clone());
        let started = running.started;
        // spec 006 FR13: in an elaboration session, as every file.
        let r = session
            .run(|| {
                has_a_leans_tasks();
                // (the batch elaboration's flag is the session's own: spec 017 FR48's hits and stores, as in the worker's own)
                let _batch = slean_lean::elab::info_tree::batch::enter_batch();
                slean_lean::session::ElabSession::run(|| {
                    let env = self.env.as_ref().ok().map(|env| env.get());
                    let begins = |env: &LeanEnvironment, module| named(env.clone(), module);
                    let answer =
                        Read::of(s, env).map(|read| self.answer(s, &read, started, begins));
                    let other = || failure(s, "its header is another each time", ms(started));
                    match answer {
                        Ok(answer) => answer.unwrap_or_else(other),
                        Err(e) => failure(s, &e, ms(started)),
                    }
                })
            })
            .unwrap_or_else(|_| failure(s, "internal error (panic)", 0.0));
        let r = if running.late.load(Ordering::Acquire) {
            emit(&json!({"result": timeout_failure(s)}));
            is_over();
            // Its tasks, interrupted with it, may go on: the worker ends without them.
            slean_rt::ending::process_exit(0);
        } else if let Some(code) = session.exit_code() {
            // spec 033 FR6: a file that ends its process (`IO.Process.exit` in `#eval`) fails as a crash.
            let text = format!("the checker crashed on this file (exit status: {code})");
            failure(s, &text, ms(started))
        } else {
            r
        };
        session.end();
        emit(&json!({"result": r}));
    }

    /// One file's commands, behind its header, elaborated on `env`, the import (`Lean.Elab.IO.processCommands`).
    fn check(
        &self,
        s: &Snippet,
        read: &Read,
        env: LeanEnvironment,
        mut said: Said,
        started: Instant,
    ) -> Json {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::elab::frontend::StateApi as _;
        let opts = self.opts.get();
        let module = slean_lean::env::environment::main_module(&env);
        let of_imports = read.said_of_imports(&env, opts, module);
        said.log(&of_imports, opts);
        if slean_lean::data::vocab::message::has_errors(&of_imports) {
            return said.ends(s, ms(started));
        }
        // spec 014 FR103: the text is at work until the answer is there, whose axioms go by what it asks for: each constant that
        // nobody checked is one. (With `--kernel-replay` the kernel checks them all.)
        let text = AtWork::file(|| asks_for_unchecked(&s.code, opts));
        let replay = asked().kernel_replay;
        let asks = text.as_ref().is_some_and(AtWork::asks);
        // spec 033 FR12: what the file declares, also what its last environment lacks
        let mut claims = Vec::new();
        let mut elaborates = |input: &InputContext, from: &ModuleParserState, state| {
            let declared = slean_lean::env::claims::Recording::of_all();
            let (input, from) = (input.clone(), from.clone());
            let ended = slean_lean::elab::frontend::io_process_commands(input, from, state);
            let ended = ended.map_err(said_of)?;
            said.log(ended.command_state().messages(), opts);
            claims.extend(declared.finish());
            Ok::<_, String>((ended.command_state().clone(), ended.parser_state().clone()))
        };
        let state = slean_lean::elab::command::mk_state(env.clone(), no_messages(), opts.clone());
        let ended = elaborates(&read.input, &read.behind, state).and_then(|(ended, parsed)| {
            let Some((expected, proof)) = s.expected.as_ref().zip(read.proof.as_ref()) else {
                return Ok((ended, None));
            };
            // spec 033 FR14: what's to be proved is understood before anything of the proof is read (and it's no declaration of the file's)
            let stated = expected.stated(&ended);
            let begins = read.input.end_pos().clone();
            let at = read.place(&begins);
            let begins = parsed.with_pos(begins).with_recovering(false);
            let (ended, _) = elaborates(proof, &begins, ended)?;
            Ok((ended, Some((expected, stated, at))))
        });
        let (ended, proves) = match ended {
            Ok(ended) => ended,
            Err(why) => return failure(s, &why, ms(started)),
        };
        let env_after = ended.env().clone();
        // spec 014 FR99, FR103, FR105: what `lean` asks at the end of a run, and that it's the batch's import still which the file's
        // declarations are judged over
        use slean_lean::env::module_data::{check_declared, check_goes_on};
        let end = check_goes_on(&env_after, &env)
            .and_then(|()| check_declared(&env_after, Some(&env), asks));
        if let Err(e) = end {
            said.error(s, BEGIN, &said_of(e));
        }
        let _text = text.filter(|_| !replay);
        // `--kernel-replay`: what the file declared checked again by the kernel, from the imported
        // environment (`Lean.Kernel.Environment.replay`, as `leanchecker` does), whatever options
        // or metaprograms added it (`debug.skipKernelTC`, `addDecl` from `run_cmd`).
        let judged = slean_lean::env::claims::judge(&env, &env_after, &claims, replay);
        if let Some(e) = judged.kernel {
            said.error(s, BEGIN, &format!("kernel replay: {e}"));
        }
        let (axioms, uses_sorry_ax) = (judged.axioms, judged.sorry);
        let mut declarations: Vec<String> = judged
            .declarations
            .iter()
            .map(|n| {
                slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                    .as_str()
                    .to_string()
            })
            .collect();
        declarations.sort();
        // A declaration resting on `sorryAx` without the warning, in a file without errors: its
        // messages were dropped (`#guard_msgs (drop all) in` around a failed proof, which the
        // elaborator added with `sorry`), so `lean` reports nothing (spec 033 FR10).
        let hidden_sorry = said.errors.is_zero() && !said.of_sorry && uses_sorry_ax;
        if hidden_sorry {
            said.error(s, BEGIN, "a declaration depends on `sorryAx`, through a declaration whose error or `sorry` warning no message reports");
        }
        let sorry = said.of_sorry || hidden_sorry;
        if let Some((expected, stated, at)) = proves {
            // (a proof with an error says that, and nobody asks further)
            let proved = match stated {
                Ok(stated) if said.errors.is_zero() => expected.is_proved(&stated, &ended),
                stated => stated.map(drop),
            };
            if let Err(why) = proved {
                said.error(s, at, &why);
            }
        }
        let too_many = asked().forbid_axioms && !axioms.is_empty();
        if too_many {
            let names = axioms.join("`, `");
            said.prints(s, BEGIN, &format!("what it declares depends on `{names}`"));
        }
        let its = json!({
            "id": s.id,
            "ok": said.errors.is_zero() && !sorry && !too_many,
            "errors": said.errors.to_u64(),
            "sorry": sorry,
            "declarations": declarations,
            "axioms": axioms,
            "messages": said.messages,
            "elapsedMs": ms(started),
        });
        with_prints(its, said.prints)
    }
}

/// The answer to a file that nobody could check to its end.
fn failure(s: &Snippet, error: &str, elapsed_ms: f64) -> Json {
    let mut said = Said::nothing();
    said.error(s, BEGIN, error);
    said.ends(s, elapsed_ms)
}

fn ms(started: Instant) -> f64 {
    (started.elapsed().as_secs_f64() * 1e6).round() / 1e3
}

fn no_messages() -> MessageLog {
    slean_lean::lean_globals::lean::message::EMPTY.get().clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 033 FR2: files with the same imports share a measure of their memory, whatever their headers'
    /// spelling; a comment hides no import and no `module` on its line.
    #[test]
    fn files_that_import_the_same_have_one_key() {
        let a = imports_of("import Mathlib\nimport Std\n\ntheorem t : True := trivial\n");
        let same = "/- a comment\n  more -/ import Mathlib\n-- note\nimport  Std\ndef x := 1\n";
        assert_eq!(a, imports_of(same));
        assert_ne!(a, imports_of("import Std\nimport Mathlib\n"));
        assert_ne!(a, imports_of("theorem t : True := trivial"));
        let commented = |rest: &str| imports_of(&format!("/- a comment -/ {rest}"));
        assert_ne!(commented("import A\n"), commented("import B\n"));
        assert_eq!(commented("import A\n"), imports_of("import A\n"));
        assert_ne!(commented("module\nimport A\n"), commented("import A\n"));
        assert_eq!(imports_of("/- no end\nimport A\n"), None);
    }
}
