//! `cargo xtask concurrency-check` (spec 010 FR58, FR116): work is shared out by slean-base's `desks` and by nothing else, and no crate names a number of threads.
//! Refused outside slean-base: a thread (`thread::spawn`, `Builder`, `sync::scope`), but for the places in [`THREADS`], which are to go or say why they stay; the
//! processor count (`std::thread::available_parallelism`), a thread pool of a crate's own (rayon's `ThreadPoolBuilder`), a `const …_THREADS`, a cap or a clamp on
//! the number of threads (`budget().min(…)`, `budget().clamp(…)`), a literal count of helpers asked (`acquire_for_work(8)`), and a bound by the memory that there
//! is at some moment (`Kind::until_the_purse_holds`). Pre-push runs it.
//!
//! xtask and slean-oracle, which start processes and no threads of slean's, go by the memory, too (spec 040 FR118): how many run at once
//! comes from slean-oracle's `room`. The processor count is refused there but for the places in [`BY_PROCESSORS`], each with its reason.
//!
//! Read from the crates' sources, comments left out, without their `tests/` and `benches/`
//! directories (a test may start the threads it tests with). Allowed: slean-os, which asks the
//! system for slean-base; and slean-oracle, which measures the machine rather than spreading work.
//!
//! And (spec 044 FR38, FR10) no crate whose code a session can run uses std's own `Mutex`,
//! `RwLock`, `OnceLock`, `LazyLock`, `Once` or `thread::scope`: slean-base's `sync` has them, noting
//! who waits for them and what a scope lends. Nor does what a session runs use std's `eprintln!` or its
//! backtraces, whose locks a thread that stops for good would keep: slean-base has both.
//!
//! And (spec 010 FR95) no crate starts a thread by std's `spawn` or `Builder`: slean-base's `thread` has them, whose threads let go of
//! themselves.
//!
//! And (spec 010 FR121) no crate starts a program by a method of std's `Command`: slean-base's `starts` does, one after the other where what a program inherits is a
//! matter of the whole process.

use std::path::{Path, PathBuf};

/// The crates left out: slean-base (the budget itself), slean-os (what the system says), the tools that measure
/// the machine, and what reads slean's own sources while it's built (lean-abi's `scan`, with a deep stack).
const LEFT_OUT_CRATES: &[&str] = &["lean-abi", "slean-base", "slean-oracle", "slean-os"];

/// The files that may use std's locks: slean-base's own over them, and the allocator, whose
/// settings are read as the process starts (noting a wait could allocate).
const ALLOWED_STD_LOCKS: &[&str] = &[
    "engines/slean-base/src/sync.rs",
    // (below slean-base: tests')
    "engines/slean-os/src/late/bytes.rs",
    "engines/slean-os/src/lend.rs",
    "engines/slean-os/src/room.rs",
    "engines/slean-rt-core/src/alloc.rs",
];

/// spec 010 FR116: the files that start threads by themselves, how many places in each, and why. This list only gets shorter: whatever is work goes onto
/// the desks (`slean_base::desks`, whose head says how), and what waits for something outside of the process for all its life is `desks::outside`. The word in capitals
/// says whose turn it is, or that it stays.
const THREADS: &[(&str, usize, &str)] = &[
    (
        "engines/slean-olean/src/leantar/cli.rs",
        1,
        "STAYS: leangz runs all of `leantar` on a stack of a gigabyte (this version's own: 4.36's has no such thread)",
    ),
    (
        "engines/slean-rt-core/src/init.rs",
        1,
        "STAYS: Lean's own threads (dedicated tasks, a run's)",
    ),
    (
        "engines/slean-rt-core/src/own_pid.rs",
        1,
        "STAYS: looks after another process",
    ),
    // (this version's own: Lean 4.37 can wait for a child in several places at once)
    (
        "engines/slean-rt-core/src/process.rs",
        1,
        "STAYS: waits for a child process's end",
    ),
    (
        "engines/slean-rt-core/src/runs/end.rs",
        1,
        "STAYS: ends a run whose process is over",
    ),
    (
        "engines/slean-rt-core/src/uv/system.rs",
        1,
        "STAYS: a thread's priority is asked on it",
    ),
    (
        "engines/slean-rt-core/src/stop.rs",
        2,
        "STAYS: they end the process where all others wait",
    ),
    (
        "ports/slean-lake/src/build/signals.rs",
        1,
        "STAYS: waits for Ctrl-C",
    ),
];

/// The crates that start threads by std: slean-base's `thread` is made of it, and slean-os is below that.
const STD_THREADS: &[&str] = &["engines/slean-base/src/thread.rs", "engines/slean-os/src/"];

/// spec 040 FR118: the files of xtask and slean-oracle that ask how many processors there are, how often, and why that's enough there.
const BY_PROCESSORS: &[(&str, usize, &str)] = &[
    (
        "engines/slean-oracle/src/corpus.rs",
        1,
        "how busy the machine is, by its processors",
    ),
    ("engines/slean-oracle/src/machine.rs", 1, "the count itself"),
    (
        "engines/slean-oracle/src/perf.rs",
        1,
        "a report says which machine it is of",
    ),
    ("xtask/src/catch_check.rs", 1, "threads that read sources"),
    (
        "xtask/src/checks.rs",
        1,
        "the lanes' shares of the processors; their memory is `HOLD`",
    ),
    ("xtask/src/global_state.rs", 1, "threads that read sources"),
    (
        "xtask/src/lake_slean_check/directories.rs",
        1,
        "how many builds' places the check takes, which hold nothing",
    ),
    (
        "xtask/src/lake_slean_check/left_tasks.rs",
        1,
        "as many tasks as one `lean` runs at once",
    ),
    (
        "xtask/src/one_answer.rs",
        1,
        "a word that `one-answer` counts elsewhere",
    ),
    (
        "xtask/src/release.rs",
        1,
        "a verdict says which machine it was reached on",
    ),
    (
        "xtask/src/small_modules.rs",
        1,
        "whether one `lake build` has the processors for the threads it's measured with",
    ),
    ("xtask/src/tcb.rs", 1, "threads of one `slean-kcheck`"),
    (
        "xtask/src/training.rs",
        1,
        "a floor on small runners, below `room`'s number elsewhere",
    ),
];

/// The places of xtask and slean-oracle that ask for the processors and aren't in [`BY_PROCESSORS`], or that it has and that are gone.
fn by_processors(root: &Path) -> Vec<String> {
    let mut files = vec![];
    for of in ["xtask", "engines/slean-oracle"] {
        crate::util::walk(&root.join(of).join("src"), &mut files);
    }
    let own = Path::new(file!()).file_name();
    let mut wrong = vec![];
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|x| x == "rs"))
    {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let text = std::fs::read_to_string(f).unwrap_or_default();
        let code =
            |l: &&str| !l.trim_start().starts_with("//") && l.contains("available_parallelism");
        let there = text.lines().filter(code).count();
        let listed = BY_PROCESSORS.iter().find(|(file, ..)| *file == rel);
        if f.file_name() != own && there != listed.map_or(0, |(_, n, _)| *n) {
            wrong.push(format!(
                "{rel}: {there} place(s) go by the number of processors alone: how many run at once is `slean_oracle::room`'s to say, or \
                 BY_PROCESSORS has the file, how often, and why (spec 040 FR118)"
            ));
        }
    }
    wrong
}

/// The crates no session runs the code of: tools, and what runs in the Rust compiler.
const NO_SESSION_CRATES: &[&str] = &[
    "lean-abi",
    "lean-obj-macros",
    "slean-fuzz",
    "slean-install",
    "slean-oracle",
];

/// The crates whose code runs while a module is elaborated, and may write to standard error there.
const SESSION_CRATES: &[&str] = &[
    "slean-ir",
    "slean-kernel",
    "slean-kernel-lean",
    "slean-lean",
    "slean-meta-arena",
    "slean-pack",
    "slean-record",
    "slean-reuse",
    "slean-rt-core",
];

/// Files and directories of [`SESSION_CRATES`] that are programs of their own.
const PROGRAMS: &[&str] = &["main.rs", "kcheck", "leanc"];

/// Each use in `text`'s code of what holds a lock inside std that nobody sees others wait for: its line
/// and what to use instead.
fn std_unseen(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        for (at, _) in code.match_indices("eprintln!(") {
            if !code[..at].ends_with("slean_base::") {
                out.push((i + 1, "std's eprintln!: use slean_base::eprintln!"));
            }
        }
        if code.contains("Backtrace::force_capture") || code.contains("Backtrace::capture") {
            let why = "std's backtrace: use slean_base::panic::backtrace";
            out.push((i + 1, why));
        }
    }
    out
}

/// Each use of std's threads in `text`'s code, but for what asks about the calling one: its line and its name.
fn std_threads(text: &str) -> Vec<(usize, &'static str)> {
    const STARTS: &[&str] = &[
        "spawn",
        "Builder",
        "JoinHandle",
        "ScopedJoinHandle",
        "Scope",
    ];
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        for (at, path) in code.match_indices("std::thread::") {
            // one name, or the names of an import's group
            let rest = code[at + path.len()..]
                .split([';', '}'])
                .next()
                .unwrap_or("");
            let mut names = rest.split(|c: char| !c.is_alphanumeric() && c != '_');
            let named: Vec<&str> = match rest.starts_with('{') {
                true => names.collect(),
                false => names.next().into_iter().collect(),
            };
            let started = STARTS.iter().filter(|s| named.contains(s));
            out.extend(started.map(|&name| (i + 1, name)));
        }
    }
    out
}

/// Who starts programs by std's `Command` itself, and why.
const STARTS: [(&str, &str); 4] = [
    (
        "engines/slean-base/src/starts.rs",
        "it's what the others call",
    ),
    (
        "engines/slean-oracle/",
        "a program of its own, which slean's code never runs in",
    ),
    ("engines/slean-test-env/", "tests"),
    ("xtask/", "a program of its own"),
];

/// The lines of `text` that start a program by a method of std's `Command`, but for its modules of tests.
fn std_starts(text: &str) -> Vec<usize> {
    let code = without_tests(text);
    // (a file that never says `Command::new` or takes a `Command` has none)
    if !code.contains("process::Command") {
        return Vec::new();
    }
    let is_start = |l: &str| {
        let l = l.split("//").next().unwrap_or("");
        [".spawn()", ".status()", ".output()"]
            .iter()
            .any(|s| l.contains(s))
    };
    let lines = code.lines().enumerate().filter(|(_, l)| is_start(l));
    lines.map(|(i, _)| i + 1).collect()
}

/// How many places in `text` start threads of slean's by themselves, but for its modules of tests.
fn own_threads(text: &str) -> usize {
    let code = without_tests(text);
    let starts = |l: &&str| {
        let l = l.split("//").next().unwrap_or("");
        [
            "thread::spawn(",
            "thread::Builder::new",
            "sync::scope(",
            "spawn_scoped(",
        ]
        .iter()
        .any(|s| l.contains(s))
    };
    code.lines().filter(starts).count()
}

/// `text` with nothing in the lines of its modules of tests.
fn without_tests(text: &str) -> String {
    let mut code = String::new();
    let mut lines = text.lines().peekable();
    // (a line that goes leaves an empty one, so that the others keep their numbers)
    let mut gone = 0;
    while let Some(line) = lines.next() {
        if line.starts_with("#[cfg(test)") || line.starts_with("#[cfg(all(test,") {
            while lines.next_if(|l| l.starts_with("#[")).is_some() {
                gone += 1;
            }
            // (a function for tests alone hides nothing, and code may come behind a module of tests, too)
            let is_a_module = |l: &&str| l.split(' ').take(2).any(|word| word == "mod");
            if let Some(first) = lines.next_if(is_a_module) {
                gone += 1;
                while !first.ends_with(['}', ';']) && lines.next_if(|l| *l != "}").is_some() {
                    gone += 1;
                }
            }
        }
        code.push_str(line);
        code.push('\n');
        code.extend(std::iter::repeat_n('\n', std::mem::take(&mut gone)));
    }
    code
}

/// Each use of std's locks and one-time initializers in `text`'s code: its line and its name.
fn std_locks(text: &str) -> Vec<(usize, String)> {
    const LOCKS: &[&str] = &[
        "LazyLock",
        "Mutex",
        "Once",
        "OnceLock",
        "ReentrantLock",
        "RwLock",
    ];
    let code: Vec<&str> = text
        .lines()
        .map(|l| l.split("//").next().unwrap_or(""))
        .collect();
    let code = code.join("\n");
    let in_name = |c: char| c.is_alphanumeric() || c == '_';
    let line = |at: usize| 1 + code[..at].matches('\n').count();
    let mut out: Vec<(usize, String)> = code
        .match_indices("std::thread::scope(")
        .map(|(at, _)| (line(at), "scope".to_string()))
        .collect();
    for (at, path) in code.match_indices("std::sync::") {
        let from = at + path.len();
        let rest = &code[from..];
        // one name, or the names of an import's group
        let mut depth = 0;
        let names = rest.char_indices().find(|&(_, c)| {
            match c {
                '{' => depth += 1,
                '}' => depth -= 1,
                _ => {}
            }
            depth == 0 && !in_name(c)
        });
        let end = names.map_or(rest.len(), |(end, _)| end);
        let mut start = 0;
        for (i, c) in rest[..end].char_indices().chain([(end, ' ')]) {
            if !in_name(c) {
                let name = &rest[start..i];
                if LOCKS.contains(&name) {
                    out.push((line(from + start), name.to_string()));
                }
                start = i + c.len_utf8();
            }
        }
    }
    out.sort();
    out
}

/// Each refused use in `text`'s code (comments left out): its line and what to do instead.
fn refused(text: &str) -> Vec<(usize, String)> {
    // The code's characters but whitespace, each with its line: so that a chain rustfmt cut over
    // lines (`budget()\n    .min(4)`) reads as one.
    let mut code: Vec<(char, usize)> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = match line.find("//") {
            Some(c) => &line[..c],
            None => line,
        };
        code.extend(
            line.chars()
                .filter(|c| !c.is_whitespace())
                .map(|c| (c, i + 1)),
        );
    }
    let s: String = code.iter().map(|&(c, _)| c).collect();
    let line_at = |byte: usize| {
        let k = s[..byte].chars().count();
        code.get(k).map_or(0, |&(_, l)| l)
    };
    let mut out = Vec::new();
    let mut find_all = |needle: &str, why: &str| {
        let mut from = 0;
        while let Some(at) = s[from..].find(needle) {
            out.push((line_at(from + at), format!("{needle}: {why}")));
            from += at + needle.len();
        }
    };
    find_all(
        "available_parallelism",
        "use slean_base::concurrency::budget() (processors() for the machine's own count)",
    );
    for asked in [
        "_SC_NPROCESSORS",
        "GetActiveProcessorCount(",
        "GetSystemInfo(",
        "var(\"LEAN_NUM_THREADS\")",
        "var_os(\"LEAN_NUM_THREADS\")",
    ] {
        find_all(
            asked,
            "use slean_base::concurrency (budget(), processors(), machine_processors(), lean_num_threads())",
        );
    }
    find_all(
        "ThreadPoolBuilder",
        "use slean_base::desks::{each, both, steps, later}",
    );
    find_all(
        "budget().min(",
        "hand the work in (desks::each(n, f)), without a cap",
    );
    find_all(
        "budget().clamp(",
        "hand the work in (desks::each(n, f)), without a clamp",
    );
    // A literal count of helpers asked.
    let mut from = 0;
    while let Some(at) = s[from..].find("acquire_for_work(") {
        let after = from + at + "acquire_for_work(".len();
        if s[after..].starts_with(|c: char| c.is_ascii_digit()) {
            out.push((
                line_at(from + at),
                "acquire_for_work(<literal>: pass the work's items (acquire_worker() for one thread)"
                    .to_string(),
            ));
        }
        from = after;
    }
    // `const …_THREADS:` (the code's whitespace is gone: `constFOO_THREADS:`).
    let mut from = 0;
    while let Some(at) = s[from..].find("const") {
        let name: String = s[from + at + 5..]
            .chars()
            .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == '_')
            .collect();
        if name.ends_with("THREADS") && s[from + at + 5 + name.len()..].starts_with(':') {
            out.push((
                line_at(from + at),
                format!("const {name}: a thread count of its own; say how much work there is"),
            ));
        }
        from += at + 5;
    }
    out.sort();
    out
}

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let n = check(&crate::util::repo_root())?;
    eprintln!(
        "concurrency-check: {n} files, every thread and thread count from slean-base, every lock its own"
    );
    Ok(())
}

/// The number of files read; an error naming each refused use.
pub fn check(root: &Path) -> Result<usize, String> {
    let mut errors = vec![];
    let mut files = vec![];
    for r in crate::util::crate_roots(root) {
        collect(&r, NO_SESSION_CRATES, &mut files);
    }
    files.sort();
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        if ALLOWED_STD_LOCKS.contains(&rel.as_str()) {
            continue;
        }
        let text = std::fs::read_to_string(f).unwrap_or_default();
        for (line, name) in std_locks(&text) {
            errors.push(format!(
                "{rel}:{line}: std's {name}: use slean_base::sync::{name} (spec 044 FR38, FR10)"
            ));
        }
        let mut path = rel.split('/');
        if path.any(|p| SESSION_CRATES.contains(&p)) && !path.any(|p| PROGRAMS.contains(&p)) {
            for (line, why) in std_unseen(&text) {
                errors.push(format!("{rel}:{line}: {why} (spec 044 FR10)"));
            }
        }
    }
    files.clear();
    for r in crate::util::crate_roots(root) {
        collect(&r, &[], &mut files);
    }
    files.sort();
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        if STD_THREADS.iter().any(|allowed| rel.starts_with(allowed)) {
            continue;
        }
        for (line, name) in std_threads(&std::fs::read_to_string(f).unwrap_or_default()) {
            errors.push(format!(
                "{rel}:{line}: std's thread::{name}: use slean_base::thread::{name} (spec 010 FR95)"
            ));
        }
    }
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        if STARTS.iter().any(|(at, _)| rel.starts_with(at)) || rel.ends_with("/build.rs") {
            continue;
        }
        for line in std_starts(&std::fs::read_to_string(f).unwrap_or_default()) {
            errors.push(format!(
                "{rel}:{line}: a program started by std's Command: use slean_base::starts (spec 010 FR121)"
            ));
        }
    }
    files.clear();
    for r in crate::util::crate_roots(root) {
        collect(&r, LEFT_OUT_CRATES, &mut files);
    }
    files.sort();
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (line, why) in refused(&text) {
            errors.push(format!("{rel}:{line}: {why}"));
        }
        let is_a_test = f.file_name().is_some_and(|n| n == "tests.rs");
        let there = if is_a_test { 0 } else { own_threads(&text) };
        let listed = THREADS.iter().find(|(f, ..)| *f == rel);
        let may = listed.map_or(0, |(_, n, _)| *n);
        if there != may && !rel.starts_with("xtask/") {
            errors.push(format!(
                "{rel}: starts threads in {there} place(s), and THREADS has {may}: hand the work in (slean_base::desks, spec 010 FR116); or, where one is gone, \
                 take it off the list"
            ));
        }
        if text.contains("until_the_purse_holds(") {
            errors.push(format!(
                "{rel}: Kind::until_the_purse_holds is a guess that nobody makes any more (spec 010 FR116)"
            ));
        }
    }
    errors.extend(by_processors(root));
    if errors.is_empty() {
        Ok(files.len())
    } else {
        Err(format!(
            "concurrency-check (spec 010 FR58, FR95, spec 044 FR38): threads, their number and locks outside slean-base:\n  {}",
            errors.join("\n  ")
        ))
    }
}

/// Every `.rs` file under `dir`, but its `tests/`, `benches/` and `target/` directories and the
/// crates `left_out`.
fn collect(dir: &Path, left_out: &[&str], out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().to_string();
        if p.is_dir() {
            if name == "tests" || name == "benches" || name == "target" || name.starts_with('.') {
                continue;
            }
            if left_out.contains(&name.as_str()) {
                continue;
            }
            collect(&p, left_out, out);
        } else if name.ends_with(".rs") {
            out.push(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR58: a thread count of a crate's own is refused in code, with what to do instead:
    /// the processor count, a pool of its own, a `const …_THREADS`, a cap or a clamp on the budget
    /// (a chain cut over lines included), a literal count of helpers; a comment naming them is
    /// not, nor the work's own counts.
    #[test]
    fn threads_sized_outside_the_budget_are_refused() {
        let text = "// available_parallelism in prose\n\
                    let n = std::thread::available_parallelism();\n\
                    let p = rayon::ThreadPoolBuilder::new(); // ok\n\
                    const DECODE_THREADS: usize = 32;\n\
                    let t = slean_base::concurrency::budget()\n    .min(4);\n\
                    let u = budget().clamp(1, 8);\n\
                    let p = acquire_for_work(64);\n";
        let r = refused(text);
        let lines: Vec<usize> = r.iter().map(|(l, _)| *l).collect();
        assert_eq!(lines, vec![2, 3, 4, 5, 7, 8], "{r:?}");
        assert!(r[0].1.starts_with("available_parallelism"));
        assert!(r[2].1.contains("DECODE_THREADS"));
        let text = "let n = unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) };\n\
                    let n = std::env::var_os(\"LEAN_NUM_THREADS\");\n";
        let lines: Vec<usize> = refused(text).iter().map(|(l, _)| *l).collect();
        assert_eq!(lines, vec![1, 2]);
        let fine = "let n = slean_base::concurrency::budget();\n\
                    let p = acquire_for_work(jobs.len() + 1);\n\
                    let v = each(chunks.len(), |k| k);\n\
                    const COMPRESSOR_BYTES: u64 = 100 << 20;\n";
        assert!(refused(fine).is_empty(), "{:?}", refused(fine));
    }

    /// spec 010 FR116: each place that starts a thread by itself is seen, but for a file's tests and its comments.
    #[test]
    fn a_thread_of_a_file_s_own_is_seen() {
        let text = "// slean_base::thread::spawn(f)\n\
                    let a = slean_base::thread::spawn(f);\n\
                    slean_base::sync::scope(|s| {\n\
                        slean_base::thread::Builder::new()\n\
                            .spawn_scoped(s, f);\n\
                    });\n\
                    #[cfg(test)]\n\
                    mod tests { fn t() { std::thread::spawn(f); } }\n";
        assert_eq!(own_threads(text), 4);
        assert_eq!(own_threads("slean_base::desks::each(4, f);\n"), 0);
        let further_down = "#[cfg(test)]\nfn f() {}\nfn g() {\n    slean_base::thread::spawn(h);\n}\n#[cfg(all(test, unix))]\n#[allow(unused)]\nmod tests {\n    slean_base::thread::spawn(h);\n}\nfn i() {\n    slean_base::thread::spawn(h);\n}\n";
        assert_eq!(own_threads(further_down), 2);
    }

    /// spec 040 FR118: a command of xtask's or of the oracle's that starts as many as there are processors is refused, and a place that was
    /// allowed to and is gone, too.
    #[test]
    fn a_command_goes_by_the_memory() {
        let dir = std::env::temp_dir().join(format!("slean-by-processors-{}", std::process::id()));
        let src = dir.join("xtask/src");
        std::fs::create_dir_all(&src).unwrap();
        let write = |name: &str, text: &str| std::fs::write(src.join(name), text).unwrap();
        let count = "let n = std::thread::available_parallelism();\n";
        write("training.rs", count);
        write("a.rs", "// available_parallelism in prose\n");
        assert_eq!(by_processors(&dir), Vec::<String>::new());
        write("a.rs", count);
        write("training.rs", "");
        let wrong = by_processors(&dir);
        assert_eq!(wrong.len(), 2, "{wrong:?}");
        assert!(
            wrong
                .iter()
                .any(|w| w.starts_with("xtask/src/a.rs: 1 place"))
        );
        assert!(
            wrong
                .iter()
                .any(|w| w.starts_with("xtask/src/training.rs: 0 place"))
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 044 FR38: std's locks and one-time initializers are refused, named in full or
    /// imported, on one line or several; what goes with them, slean-base's own and a comment are
    /// not.
    #[test]
    fn std_s_locks_are_refused() {
        let text = "use std::sync::Mutex; // yes\n\
                    use std::sync::{Arc, MutexGuard, atomic::{AtomicBool, Ordering}, OnceLock};\n\
                    use std::sync::{\n    Arc, Condvar,\n    RwLock,\n};\n\
                    static A: Lazy = std::sync::LazyLock::new(|| Once);\n\
                    let m = std::sync::Arc::new(slean_base::sync::Mutex::new(0));\n\
                    use slean_base::sync::{Mutex, Once}; // std::sync::Mutex\n\
                    use std::sync::{Barrier, Condvar, MutexGuard, OnceState};\n\
                    std::thread::scope(|s| slean_base::sync::scope(|t| ()));\n";
        let named: Vec<(usize, &str)> = vec![
            (1, "Mutex"),
            (2, "OnceLock"),
            (5, "RwLock"),
            (7, "LazyLock"),
            (11, "scope"),
        ];
        let found = std_locks(text);
        let found: Vec<(usize, &str)> = found.iter().map(|(l, n)| (*l, n.as_str())).collect();
        assert_eq!(found, named);
    }

    /// spec 010 FR95: threads that std starts are refused, and the types of their handles, named in full or imported; what asks about
    /// the calling thread, slean-base's own and a comment are not.
    #[test]
    fn std_s_threads_are_refused() {
        let text = "std::thread::spawn(|| ()); // std::thread::Builder\n\
                    let b = std::thread::Builder::new();\n\
                    use std::thread::{JoinHandle, LocalKey, sleep};\n\
                    slean_base::thread::spawn(|| std::thread::yield_now());\n\
                    // std::thread::spawn\n\
                    use std::thread::LocalKey;\n\
                    h: std::thread::ScopedJoinHandle<'_, ()>, t: std::thread::Thread,\n";
        let named = [
            (1, "spawn"),
            (2, "Builder"),
            (3, "JoinHandle"),
            (7, "ScopedJoinHandle"),
        ];
        assert_eq!(std_threads(text), named);
    }

    /// spec 010 FR121: a program that std's `Command` starts is refused, by the line, in a chain that's cut over lines as well; one that slean-base starts isn't, nor a
    /// comment, a test, or a method of that name in a file without a `Command`.
    #[test]
    fn a_program_that_std_starts_is_refused() {
        let text = "use std::process::Command;\n\
                    fn f(c: &mut Command) { c.spawn().unwrap(); } // c.output()\n\
                    #[cfg(test)]\nmod tests {\n    fn t() { Command::new(\"a\").status(); }\n}\n\
                    fn g() {\n    let out = Command::new(\"b\")\n        .arg(\"c\")\n        .output();\n    slean_base::starts::spawn(&mut c);\n}\n";
        assert_eq!(std_starts(text), [2, 10]);
        assert_eq!(std_starts("let o = info.output();\n"), [0; 0]);
    }

    /// spec 044 FR10: std's `eprintln!` and backtraces are refused, slean-base's and a comment are not.
    #[test]
    fn std_s_unseen_locks_are_refused() {
        let text = "eprintln!(\"a\");\n\
                    slean_base::eprintln!(\"b\"); // eprintln!(\n\
                    let b = std::backtrace::Backtrace::force_capture();\n\
                    let b = slean_base::panic::backtrace();\n";
        let lines: Vec<usize> = std_unseen(text).iter().map(|(l, _)| *l).collect();
        assert_eq!(lines, [1, 3]);
    }

    /// spec 010 FR58, spec 044 FR38: the workspace passes the check.
    #[test]
    fn the_workspace_sizes_its_threads_from_the_budget() {
        check(&crate::util::repo_root()).unwrap();
    }
}
