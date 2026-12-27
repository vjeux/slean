//! Comparing two builds of one prepared tree (spec 040 FR66–FR68): the files each wrote, their
//! messages as Lake prints them, and the verdict.

use super::untested;
use serde::{Deserialize, Serialize};
use slean_oracle::normalize::without_backtraces;
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

/// Content hash of a deleted file in an output listing.
pub const DELETED: &str = "deleted";

/// A file of a tree: size and modification time in nanoseconds.
pub type Stamp = (u64, i128);

/// Every file under `root` (relative paths, `/`-separated) with its stamp, `.git` directories
/// left out; symbolic links count as files (their own stamp).
pub fn listing(root: &Path) -> Result<BTreeMap<String, Stamp>, String> {
    let mut out = BTreeMap::new();
    walk(root, "", &mut out)?;
    Ok(out)
}

fn walk(dir: &Path, rel: &str, out: &mut BTreeMap<String, Stamp>) -> Result<(), String> {
    let rd = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in rd {
        let e = e.map_err(|e| e.to_string())?;
        let name = e.file_name().to_string_lossy().to_string();
        let r = if rel.is_empty() {
            name.clone()
        } else {
            format!("{rel}/{name}")
        };
        let md = std::fs::symlink_metadata(e.path()).map_err(|e| e.to_string())?;
        if md.is_dir() {
            if name != ".git" {
                walk(&e.path(), &r, out)?;
            }
        } else {
            let mtime = md
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_nanos() as i128)
                .unwrap_or(0);
            out.insert(r, (md.len(), mtime));
        }
    }
    Ok(())
}

/// Whether a file's contents are compared after replacing toolchain paths (FR3): Lake's traces
/// log the `lean` command line, its JSON files may name the toolchain, and the response files of
/// its links pass the toolchain's library directory.
fn normalized_kind(rel: &str) -> bool {
    rel.ends_with(".trace") || rel.ends_with(".json") || rel.ends_with(".rsp")
}

/// The content hash of a build's output file, with each replacement applied first to the files
/// [`normalized_kind`] names.
fn output_hash(
    path: &Path,
    rel: &str,
    replacements: &[(String, String)],
) -> Result<String, String> {
    let md = std::fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if md.file_type().is_symlink() {
        let t = std::fs::read_link(path).map_err(|e| e.to_string())?;
        return Ok(format!(
            "symlink:{}",
            replace_all(&t.to_string_lossy(), replacements)
        ));
    }
    if normalized_kind(rel) {
        let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if let Ok(text) = String::from_utf8(bytes) {
            let mut t = replace_all(&text, replacements);
            // A trace file keeps its build's log, whose heartbeat counts are not compared (spec
            // 001 FR5, DEC-4).
            if rel.ends_with(".trace") {
                t = mask_heartbeats(&t);
            }
            return Ok(slean_oracle::hash::bytes(t.as_bytes()).hex());
        }
    }
    Ok(slean_oracle::hash::file(path)?.hex())
}

/// What a build wrote: every file of `tree` absent from or restamped since the prepared tree's
/// `base` listing, with its content hash, and every file of the listing it deleted.
pub fn outputs(
    base: &BTreeMap<String, Stamp>,
    tree: &Path,
    replacements: &[(String, String)],
) -> Result<BTreeMap<String, String>, String> {
    let now = listing(tree)?;
    let mut out = BTreeMap::new();
    for (rel, st) in &now {
        if base.get(rel) != Some(st) {
            out.insert(
                rel.clone(),
                output_hash(&tree.join(rel), rel, replacements)?,
            );
        }
    }
    for rel in base.keys() {
        if !now.contains_key(rel) {
            out.insert(rel.clone(), DELETED.to_string());
        }
    }
    Ok(out)
}

/// Replaces each `from` by its `to`, longest `from` first.
pub fn replace_all(text: &str, replacements: &[(String, String)]) -> String {
    let mut r: Vec<&(String, String)> =
        replacements.iter().filter(|(f, _)| !f.is_empty()).collect();
    r.sort_by_key(|(f, _)| std::cmp::Reverse(f.len()));
    let mut s = text.to_string();
    for (f, t) in r {
        s = s.replace(f.as_str(), t);
    }
    s
}

/// A build log as the sides are compared on it (FR4).
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Default)]
pub struct NormalizedLog {
    /// Lake's job blocks (a job line, its counter and time dropped, with the message lines
    /// after it) and any lines before the first job, sorted: Lake prints jobs as they finish.
    pub blocks: Vec<String>,
    /// The closing lines (`Build completed successfully (N jobs).`, `error: build failed`, the
    /// failed jobs, sorted).
    pub summary: Vec<String>,
    /// The job count of `Build completed successfully (N jobs).`, without the job computation
    /// when Lake counted it ([`JOB_COMPUTATION`]).
    pub jobs: Option<u64>,
    /// Whether the log shows the job computation's line (a verbose build), so that `jobs` is
    /// known without it.
    #[serde(default)]
    pub computation_shown: bool,
    pub warnings: usize,
    pub errors: usize,
}

pub(super) const JOB_MARKS: &[char] = &['✔', '⚠', '✖', 'ℹ'];

/// A Lake job line (`✔ [3/12] Built Foo (1.2s)`) without its counter and time (`✔ Built Foo`),
/// with its index (3); `None` for other lines.
fn job_line(l: &str) -> Option<(String, Option<u64>)> {
    let mut chars = l.chars();
    let mark = chars.next()?;
    if !JOB_MARKS.contains(&mark) {
        return None;
    }
    let rest = chars.as_str().trim_start();
    let (index, rest) = match rest.strip_prefix('[') {
        Some(r) => {
            let (counter, text) = r.split_once("] ")?;
            (counter.split('/').next().and_then(|i| i.parse().ok()), text)
        }
        None => (None, rest),
    };
    Some((format!("{mark} {}", strip_time(rest)), index))
}

/// The caption of the job Lake runs to register a build's jobs. Lake counts it among the build's
/// jobs only when another job finished first (it is then not `[0/N]`), which depends on timing,
/// so the job count is compared without it.
const JOB_COMPUTATION: &str = "Ran job computation";

/// `Built Foo (1.2s)` → `Built Foo`: a trailing parenthesized duration (`123ms`, `1.2s`, `2m 3s`).
fn strip_time(s: &str) -> &str {
    split_time(s).0
}

/// `Built Foo (1.2s)`: `Built Foo`, and the duration between the parentheses.
fn split_time(s: &str) -> (&str, Option<&str>) {
    if let Some(open) = s.rfind(" (")
        && let Some(inner) = s[open + 2..].strip_suffix(')')
        && !inner.is_empty()
        && inner.ends_with('s')
        && inner
            .chars()
            .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'm' | 's' | ' ' | 'h'))
    {
        return (&s[..open], Some(inner));
    }
    (s, None)
}

/// The seconds of a duration as Lake prints it: `123ms`, `1.2s`, `75s`, `2m 3s`, `1h 2m 3s`.
fn seconds_of(duration: &str) -> Option<f64> {
    duration.split(' ').try_fold(0.0, |sum, part| {
        let units = [("ms", 0.001), ("s", 1.0), ("m", 60.0), ("h", 3600.0)];
        let (number, unit) = units
            .iter()
            .find_map(|(name, unit)| Some((part.strip_suffix(name)?, unit)))?;
        Some(sum + number.parse::<f64>().ok()? * unit)
    })
}

/// spec 040 FR104: the seconds Lake says each target took that it built (`✔ [3/12] Built Foo (1.2s)`).
pub fn seconds(log: &str) -> BTreeMap<String, f64> {
    let took = |l: &str| {
        let rest = l.strip_prefix(JOB_MARKS)?.trim_start();
        let (job, time) = split_time(rest.split_once("] ").map_or(rest, |(_, r)| r));
        Some((job.strip_prefix("Built ")?.to_string(), seconds_of(time?)?))
    };
    log.lines().filter_map(|l| took(l.trim_end())).collect()
}

pub fn normalize_log(text: &str, replacements: &[(String, String)]) -> NormalizedLog {
    let text = replace_all(text, replacements);
    let mut n = NormalizedLog::default();
    let mut blocks: Vec<String> = vec![];
    let mut current = String::new();
    let mut failures: Vec<String> = vec![];
    let mut in_failures = false;
    let mut computation_counted = false;
    for l in text.lines().map(str::trim_end) {
        if l.starts_with('⣿') || l.is_empty() {
            continue;
        }
        if let Some(rest) = l.strip_prefix("Build completed successfully (") {
            n.jobs = rest
                .split(' ')
                .next()
                .and_then(|x| x.replace(',', "").parse().ok());
            n.summary.push("Build completed successfully".to_string());
            in_failures = false;
            continue;
        }
        if l == "Some required targets logged failures:" {
            in_failures = true;
            n.summary.push(l.to_string());
            continue;
        }
        if in_failures && l.starts_with("- ") {
            failures.push(l.to_string());
            continue;
        }
        in_failures = false;
        if l.starts_with("error: build failed") {
            n.summary.push(l.to_string());
            continue;
        }
        if l.starts_with("warning:") || l.contains(": warning:") {
            n.warnings += 1;
        }
        if l.starts_with("error:") || l.contains(": error:") {
            n.errors += 1;
        }
        match job_line(l) {
            Some((j, index)) => {
                if j.ends_with(JOB_COMPUTATION) {
                    n.computation_shown = true;
                    if index.is_some_and(|i| i > 0) {
                        computation_counted = true;
                    }
                }
                if !current.is_empty() {
                    blocks.push(std::mem::take(&mut current));
                }
                current = j;
            }
            None => {
                if !current.is_empty() {
                    current.push('\n');
                }
                current.push_str(l);
            }
        }
    }
    if !current.is_empty() {
        blocks.push(current);
    }
    blocks.sort();
    failures.sort();
    n.summary.extend(failures);
    if computation_counted {
        n.jobs = n.jobs.map(|j| j.saturating_sub(1));
    }
    n.blocks = blocks;
    n
}

/// spec 040 FR129: `text` without the lines of Lean's profiler: `elaboration took 58.4ms`, with the place before it where Lake gives one, and its
/// table, `cumulative profiling times:` with a line for each category under it. Any other line stays, also one that only ends in a time, and one
/// that Lake marks as an error or a warning, whatever it ends in: the profiler's have no such mark.
pub fn without_the_profilers(text: &str) -> String {
    let is_time = |s: &str| {
        let number = s.strip_suffix("ms").or(s.strip_suffix('s'));
        number.is_some_and(|n| {
            n.starts_with(|c: char| c.is_ascii_digit()) && n.parse::<f64>().is_ok()
        })
    };
    let ends_in_a_time = |l: &str, before: &str| {
        let parts = l.rsplit_once(' ').filter(|(_, time)| is_time(time));
        parts.is_some_and(|(what, _)| {
            what.strip_suffix(before)
                .is_some_and(|what| !what.trim().is_empty())
        })
    };
    let is_marked = |l: &str| {
        ["error:", "warning:"]
            .iter()
            .any(|mark| l.starts_with(mark))
    };
    let mut in_table = false;
    let mut kept = String::new();
    for l in text.lines() {
        in_table = l == "cumulative profiling times:"
            || in_table && l.starts_with('\t') && ends_in_a_time(l, "");
        if !in_table && (is_marked(l) || !ends_in_a_time(l, " took")) {
            kept.push_str(l);
            kept.push('\n');
        }
    }
    kept
}

/// How the two builds of a package compare (FR5).
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "kebab-case")]
pub enum Verdict {
    /// Both succeeded with equal messages and outputs.
    Identical,
    /// Both failed the same way: equal exit codes, messages and outputs.
    SameFailure,
    /// They differ (the problems say how).
    Differs,
    /// A build timed out.
    Timeout,
    /// The package could not be fetched or prepared.
    NotPrepared,
    /// Only the reference was built (`--reference-only`).
    ReferenceOnly,
    /// FR122: the two builds agree, but the reference's own says nothing of some of the package, or of any: something that it
    /// needs isn't there (a download, a program, a library), or there was nothing to build.
    NotAllTested,
    /// `--out-of-the-box` (FR18): both succeeded and Lean's results match (exit status, failing
    /// targets, every module's messages, and every module the reference built built on slean,
    /// FR94); outputs are not compared.
    LeanMatch,
    /// `--out-of-the-box` (FR18): Lean's results differ (the problems say how).
    LeanDiffers,
    /// `--out-of-the-box` (FR18): Lean's results differ only where one side hit a deterministic
    /// heartbeat timeout the other did not (heartbeat parity, spec 001 FR5).
    HeartbeatTimeouts,
    /// `--out-of-the-box` (FR18): Lean's results differ only in metavariable numbers (`?m.93`
    /// against `?m.99`) in messages both sides print: the same results, reached through a
    /// different number of fresh metavariables.
    MvarNumbers,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Identical => "identical",
            Verdict::SameFailure => "same-failure",
            Verdict::Differs => "differs",
            Verdict::Timeout => "timeout",
            Verdict::NotPrepared => "not-prepared",
            Verdict::ReferenceOnly => "reference-only",
            Verdict::NotAllTested => "not-all-tested",
            Verdict::LeanMatch => "lean-results-match",
            Verdict::LeanDiffers => "lean-results-differ",
            Verdict::HeartbeatTimeouts => "lean-results-differ-heartbeat-timeouts",
            Verdict::MvarNumbers => "lean-results-differ-mvar-numbers",
        }
    }

    /// Whether the two builds agree: identical, the same failure, or (out of the box) Lean's
    /// results match.
    pub fn agrees(self) -> bool {
        matches!(
            self,
            Verdict::Identical | Verdict::SameFailure | Verdict::LeanMatch
        )
    }
}

/// Whether Lake begins with this line to say something of the workspace: of a `lakefile`, of the manifest, of a package's repository, or that there's
/// nothing to build. It does so on its standard error, which a log has behind everything else (or among it, as it comes): in no module's messages,
/// whichever module's come last.
fn is_of_the_workspace(l: &str) -> bool {
    let said = |mark: &&str| l.strip_prefix(*mark);
    let lakefile = |s: &str| {
        s.split_once(':').is_some_and(|(file, _)| {
            file.ends_with("lakefile.lean") || file.ends_with("lakefile.toml")
        })
    };
    // (`batteries: repository has local changes:`, its directory in the next line; until Lean 4.34.1 `batteries: repository '<dir>' has local changes`)
    // (and no `A.lean:1:0: repository has local changes`, which a module may say: a package's name has no `:`)
    let repository = |s: &str| {
        s.split_once(": repository ")
            .is_some_and(|(name, s)| !name.contains([' ', ':']) && s.contains("has local changes"))
    };
    ["warning: ", "error: ", "info: "]
        .iter()
        .filter_map(said)
        .any(|s| {
            lakefile(s)
                || repository(s)
                || s.starts_with("manifest out of date: ")
                || s.starts_with("no targets specified and no default targets configured")
        })
}

/// A block's lines: those of its job, and those in which Lake says something of the workspace, each with the indented ones behind it.
fn split_block(block: &str) -> (Vec<&str>, Vec<&str>) {
    let mut of_the_workspace = false;
    block.lines().partition(|l| {
        of_the_workspace = is_of_the_workspace(l) || of_the_workspace && l.starts_with("  ");
        !of_the_workspace
    })
}

/// The lines of a log in which Lake says something of the workspace, sorted.
fn said_of_the_workspace(log: &NormalizedLog) -> Vec<String> {
    let lines = log.blocks.iter().flat_map(|b| split_block(b).1);
    let mut all: Vec<String> = lines.map(str::to_string).collect();
    all.sort();
    all
}

/// A job block as Lean's result (FR18): its status mark and target without Lake's verb (`⚠ Built
/// M` and `⚠ Replayed M` are both `⚠ M`), and its message lines without Lake's command traces and without the native stack below a
/// panic's message; none for a block that succeeded without messages (a build step, a fetch, a facet).
pub fn lean_result(block: &str) -> Option<String> {
    let block = without_backtraces(block);
    let mut lines = split_block(&block).0.into_iter();
    let head = lines.next()?;
    let mark = head.chars().next()?;
    let target = head
        .split_once(' ')
        .map(|(_, rest)| rest)
        .unwrap_or("")
        .split_once(' ')
        .map(|(_, t)| t)
        .unwrap_or("");
    let messages: Vec<&str> = lines.filter(|l| !l.starts_with("trace: ")).collect();
    if mark == '✔' && messages.is_empty() {
        return None;
    }
    let mut out = format!("{mark} {target}");
    // A package's own target (`pkg/target`: a custom target, an external library, a C object)
    // logs what its tools print (cmake, make, a C compiler), in whatever order a parallel tool
    // prints it: not Lean's result. Its status stays compared, its output does not. A program and a shared library are
    // linked, with Lean by the linker that it brings, with slean by the machine's, whose words are others.
    if target.contains('/')
        || [":exe", ":shared", ":dynlib"]
            .iter()
            .any(|f| target.ends_with(f))
    {
        return (mark != '✔').then_some(out);
    }
    for m in messages {
        out.push('\n');
        out.push_str(m);
    }
    Some(mask_heartbeats(&out))
}

/// The items of `a` that `b` does not hold, each as often as it is missing there.
pub fn only<T: std::hash::Hash + Eq + Clone>(a: &[T], b: &[T]) -> Vec<T> {
    let mut left: HashMap<&T, usize> = HashMap::new();
    for x in b {
        *left.entry(x).or_default() += 1;
    }
    a.iter()
        .filter(|x| match left.get_mut(x) {
            Some(n) if *n > 0 => {
                *n -= 1;
                false
            }
            _ => true,
        })
        .cloned()
        .collect()
}
/// A job block on one line. Beside the other side's block of the same target, the message lines
/// both print are only counted, unless their order is all that differs.
fn shown(block: &str, other: Option<&String>) -> String {
    let whole = || block.lines().collect::<Vec<_>>().join(" ⏎ ");
    let Some(other) = other else { return whole() };
    let messages = |b: &'_ str| b.lines().skip(1).map(str::to_string).collect::<Vec<_>>();
    let (a, b) = (messages(block), messages(other));
    let own = only(&a, &b);
    if own.is_empty() && a.len() == b.len() && !a.is_empty() {
        return whole();
    }
    let mut s = block.lines().next().unwrap_or_default().to_string();
    for l in &own {
        s.push_str(" ⏎ ");
        s.push_str(l);
    }
    if a.len() > own.len() {
        let n = a.len() - own.len();
        s.push_str(&format!(" ⏎ (and {n} line(s) both sides print)"));
    }
    s
}

/// The blocks only one side has, as problems: the reference's (`only {r}: …`), then slean's.
fn one_sided(
    br: &[String],
    bs: &[String],
    (r, s): (&str, &str),
    target: fn(&str) -> &str,
) -> Vec<String> {
    // Blocks of one target are set against each other only when each side has one: two packages
    // may each have a `Main`.
    let mut by_target: HashMap<&str, (Vec<&String>, Vec<&String>)> = HashMap::new();
    for b in br {
        by_target.entry(target(b)).or_default().0.push(b);
    }
    for b in bs {
        by_target.entry(target(b)).or_default().1.push(b);
    }
    let pair = |b: &String| match by_target.get(target(b)) {
        Some((x, y)) if x.len() == 1 && y.len() == 1 => Some((x[0], y[0])),
        _ => None,
    };
    let on_r = br.iter().map(|b| (r, b, pair(b).map(|p| p.1)));
    let on_s = bs.iter().map(|b| (s, b, pair(b).map(|p| p.0)));
    on_r.chain(on_s)
        .map(|(who, b, other)| format!("only {who}: {}", shown(b, other)))
        .collect()
}

/// The verdict on two builds, which `rest` compares: those that ended by themselves, and of them, FR122, what the reference's build says
/// something of. A target that it lacked something for isn't compared, but one that only slean's lacks something for is.
fn of_what_was_built(
    r: &Side,
    s: &Side,
    rest: impl Fn(&Side, &Side) -> (Verdict, Vec<String>),
) -> (Verdict, Vec<String>) {
    if r.exit.limit() || s.exit.limit() {
        let ends = format!("reference: {}, slean: {}", r.exit, s.exit);
        return (Verdict::Timeout, vec![ends]);
    }
    if untested::nothing(r) && untested::nothing(s) {
        let why = "not tested, nothing to build: the package has no default target";
        return (Verdict::NotAllTested, vec![why.into()]);
    }
    let lacked = untested::of(r.log);
    if lacked.is_empty() {
        return rest(r, s);
    }
    let [(r_exit, r_log), (s_exit, s_log)] = [r, s].map(|side| untested::without(side, &lacked));
    let r = Side {
        exit: r_exit,
        log: &r_log,
        ..*r
    };
    let s = Side {
        exit: s_exit,
        log: &s_log,
        ..*s
    };
    let (verdict, mut problems) = rest(&r, &s);
    let verdict = if problems.is_empty() {
        Verdict::NotAllTested
    } else {
        verdict
    };
    problems.extend(untested::lines(&lacked));
    (verdict, problems)
}

/// FR18 (`--out-of-the-box`): the builds compared on Lean's results only: exit status, the failing
/// targets, every module's messages (heartbeat counts masked), and that every module the reference
/// built was built on slean too (FR94). Job counts, Lake's verbs and command traces, and outputs'
/// contents are slean's own business there (native `.slean` files, the CDN, the proof-term cache)
/// and are not compared. Every difference is listed.
pub fn compare_lean_results(r: &Side, s: &Side) -> (Verdict, Vec<String>) {
    of_what_was_built(r, s, lean_results)
}

fn lean_results(r: &Side, s: &Side) -> (Verdict, Vec<String>) {
    use slean_oracle::process::Exit;
    let mut problems = vec![];
    if r.exit != s.exit {
        problems.push(format!(
            "Lean's result differs: the reference's build ends with {}, slean's with {}",
            r.exit, s.exit
        ));
    }
    if r.log.summary != s.log.summary {
        problems.push(format!(
            "the failing targets differ: reference {:?}, slean {:?}",
            r.log.summary, s.log.summary
        ));
    }
    let results = |l: &NormalizedLog| {
        let mut v: Vec<String> = l.blocks.iter().filter_map(|b| lean_result(b)).collect();
        v.sort();
        v
    };
    let (rr, sr) = (results(r.log), results(s.log));
    let (br, bs) = (only(&rr, &sr), only(&sr, &rr));
    let who = ("the reference's Lean reported", "slean's Lean reported");
    problems.extend(one_sided(&br, &bs, who, result_target));
    let (rl, sl) = (said_of_the_workspace(r.log), said_of_the_workspace(s.log));
    if rl != sl {
        problems.push(format!(
            "Lake says something else of the workspace: reference {:?}, slean {:?}",
            only(&rl, &sl),
            only(&sl, &rl)
        ));
    }
    // A module slean did not build is a plain difference, even beside a timeout: nothing in the
    // logs says that it was behind it.
    let missing = super::modules::missing(r, s);
    let all_built = missing.is_empty();
    problems.extend(missing);
    let verdict = if !problems.is_empty() {
        if !all_built {
            Verdict::LeanDiffers
        } else if heartbeat_timeouts_only(r.log, s.log, &br, &bs) {
            Verdict::HeartbeatTimeouts
        } else if r.exit == s.exit && r.log.summary == s.log.summary && mvar_numbers_only(&br, &bs)
        {
            Verdict::MvarNumbers
        } else {
            Verdict::LeanDiffers
        }
    } else if r.exit == Exit::Code(0) {
        Verdict::LeanMatch
    } else {
        Verdict::SameFailure
    };
    (verdict, problems)
}

/// The text with every metavariable number masked: `?m.93` and `?u.12` read `?m.N` and `?u.N`
/// (named metavariables such as `?m` or `?a` stay as they are).
fn mask_mvar_numbers(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find('?') {
        out.push_str(&rest[..i]);
        let tail = &rest[i..];
        let prefix = ["?m.", "?u."].into_iter().find(|p| tail.starts_with(p));
        let digits = prefix.map_or(0, |p| {
            tail[p.len()..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count()
        });
        match prefix {
            Some(p) if digits > 0 => {
                out.push_str(p);
                out.push('N');
                rest = &tail[p.len() + digits..];
            }
            _ => {
                out.push('?');
                rest = &tail[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// FR18: whether the module results only one side reported pair up once metavariable numbers are
/// masked: the same messages, with `?m.93` on one side where the other printed `?m.99`.
fn mvar_numbers_only(only_r: &[String], only_s: &[String]) -> bool {
    if only_r.is_empty() || only_r.len() != only_s.len() {
        return false;
    }
    let masked = |v: &[String]| {
        let mut m: Vec<String> = v.iter().map(|b| mask_mvar_numbers(b)).collect();
        m.sort();
        m
    };
    masked(only_r) == masked(only_s)
}

/// The target of a [`lean_result`] (`⚠ M` and its message lines: `M`).
fn result_target(result: &str) -> &str {
    let head = result.lines().next().unwrap_or_default();
    head.split_once(' ').map_or("", |(_, target)| target)
}

/// A job block's status mark, Lake verb and target (`⚠ Ran M` is `('⚠', "Ran", "M")`; a target can
/// hold spaces, as `Notes.«Chapter 1»` does).
pub(super) fn block_head(block: &str) -> Option<(char, &str, &str)> {
    let head = block.lines().next()?;
    let mark = head.chars().next()?;
    let (verb, target) = head[mark.len_utf8()..].trim_start().split_once(' ')?;
    Some((mark, verb, target.trim()))
}

/// Whether a block reports a deterministic heartbeat timeout, the elaborator's
/// (`(deterministic) timeout at …`) or the kernel's (`(kernel) deterministic timeout`).
fn is_heartbeat_timeout(block: &str) -> bool {
    block.contains("(deterministic) timeout") || block.contains("(kernel) deterministic timeout")
}

/// FR18: whether Lean's results differ only because one side hit a deterministic heartbeat
/// timeout the other did not (heartbeat parity, spec 001 FR5): the failing targets differ, every
/// target only one side failed failed there with a `(deterministic) timeout`, and every module
/// result only one side reported belongs to such a target or to a module the other side only
/// ran its import check for (`Ran`: its build stopped behind the timeout).
fn heartbeat_timeouts_only(
    r: &NormalizedLog,
    s: &NormalizedLog,
    only_r: &[String],
    only_s: &[String],
) -> bool {
    let failing = |l: &NormalizedLog| -> std::collections::BTreeSet<String> {
        l.summary
            .iter()
            .filter_map(|x| x.strip_prefix("- "))
            .map(str::to_string)
            .collect()
    };
    let (rf, sf) = (failing(r), failing(s));
    let differ: Vec<(&NormalizedLog, &String)> = rf
        .difference(&sf)
        .map(|t| (r, t))
        .chain(sf.difference(&rf).map(|t| (s, t)))
        .collect();
    if differ.is_empty() {
        return false;
    }
    let timed_out = |l: &NormalizedLog, target: &str| {
        l.blocks.iter().any(|b| {
            block_head(b).is_some_and(|(m, _, t)| m == '✖' && t == target)
                && is_heartbeat_timeout(b)
        })
    };
    if !differ.iter().all(|(l, t)| timed_out(l, t)) {
        return false;
    }
    let differing: std::collections::BTreeSet<&str> =
        differ.iter().map(|(_, t)| t.as_str()).collect();
    let only_ran = |l: &NormalizedLog, target: &str| {
        l.blocks
            .iter()
            .filter_map(|b| block_head(b))
            .filter(|(_, _, t)| *t == target)
            .all(|(_, verb, _)| verb == "Ran")
    };
    // A module where either side hit a timeout: its messages diverge from there on.
    let timed_out_in = |l: &NormalizedLog, target: &str| {
        l.blocks
            .iter()
            .any(|b| block_head(b).is_some_and(|(_, _, t)| t == target) && is_heartbeat_timeout(b))
    };
    let explained = |result: &String| {
        let target = result_target(result);
        // A module's facet (`M:irArts`) follows its module.
        let module = target.split(':').next().unwrap_or(target);
        [target, module].iter().any(|t| {
            differing.contains(t)
                || only_ran(r, t)
                || only_ran(s, t)
                || timed_out_in(r, t)
                || timed_out_in(s, t)
        })
    };
    only_r.iter().chain(only_s).all(explained)
}

/// What one side's build gave, as compared.
pub struct Side<'a> {
    pub exit: slean_oracle::process::Exit,
    pub log: &'a NormalizedLog,
    pub outputs: &'a BTreeMap<String, String>,
    /// What the package packs among the outputs hold (FR94); none for a report older than their
    /// recording.
    pub packs: Option<&'a super::modules::Packs>,
}

/// The output differences between the sides: (differing, only in the reference's, only in
/// slean's) file lists.
pub fn output_differences(
    r: &BTreeMap<String, String>,
    s: &BTreeMap<String, String>,
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (mut differ, mut only_r, mut only_s) = (vec![], vec![], vec![]);
    for (k, h) in r {
        match s.get(k) {
            Some(g) if g == h => {}
            Some(_) => differ.push(k.clone()),
            None => only_r.push(k.clone()),
        }
    }
    for k in s.keys() {
        if !r.contains_key(k) {
            only_s.push(k.clone());
        }
    }
    (differ, only_r, only_s)
}

/// The verdict and the problems, each one line: every message difference, and each list of output
/// files cut at `max_files` with its length (the runs' outputs are in the JSON report).
pub fn compare(r: &Side, s: &Side, max_files: usize) -> (Verdict, Vec<String>) {
    of_what_was_built(r, s, |r, s| all_results(r, s, max_files))
}

fn all_results(r: &Side, s: &Side, max_files: usize) -> (Verdict, Vec<String>) {
    use slean_oracle::process::Exit;
    let mut problems = vec![];
    if r.exit != s.exit {
        problems.push(format!(
            "the reference's build ends with {}, slean's with {}",
            r.exit, s.exit
        ));
    }
    // A log that does not show the job computation (not verbose) cannot tell whether Lake counted
    // it, so totals one apart are its count, not a difference.
    let one_apart = matches!((r.log.jobs, s.log.jobs), (Some(a), Some(b)) if a.abs_diff(b) == 1);
    let hidden = !r.log.computation_shown || !s.log.computation_shown;
    if r.log.jobs != s.log.jobs && !(one_apart && hidden) {
        problems.push(format!(
            "job counts differ: reference {:?}, slean {:?}",
            r.log.jobs, s.log.jobs
        ));
    }
    if r.log.summary != s.log.summary {
        problems.push(format!(
            "closing lines differ: reference {:?}, slean {:?}",
            r.log.summary, s.log.summary
        ));
    }
    // Heartbeat counts are not compared until the heartbeat phase (spec 001 FR5, DEC-4).
    let masked = |v: &[String]| v.iter().map(|b| mask_heartbeats(b)).collect::<Vec<_>>();
    let (mr, ms) = (masked(&r.log.blocks), masked(&s.log.blocks));
    let (br, bs) = (only(&mr, &ms), only(&ms, &mr));
    let who = ("the reference printed", "slean printed");
    problems.extend(one_sided(&br, &bs, who, |b| {
        block_head(b).map_or(b, |(_, _, target)| target)
    }));
    let (differ, only_r, mut only_s) = output_differences(r.outputs, s.outputs);
    // spec 031 FR18 (spec 003 FR14): slean marks a downloaded build archive it unpacked (after
    // removing the archive's native code); the marker is slean's policy, not an output.
    only_s.retain(|f| !is_archive_marker(f));
    let list = |v: &[String]| {
        let mut s = v[..v.len().min(max_files)].join(", ");
        if v.len() > max_files {
            s.push_str(&format!(", … ({} in all)", v.len()));
        }
        s
    };
    if !differ.is_empty() {
        problems.push(format!(
            "{} output(s) differ: {}",
            differ.len(),
            list(&differ)
        ));
    }
    if !only_r.is_empty() {
        problems.push(format!(
            "{} output(s) only the reference wrote: {}",
            only_r.len(),
            list(&only_r)
        ));
    }
    if !only_s.is_empty() {
        problems.push(format!(
            "{} output(s) only slean wrote: {}",
            only_s.len(),
            list(&only_s)
        ));
    }
    let verdict = if !problems.is_empty() {
        Verdict::Differs
    } else if r.exit == Exit::Code(0) {
        Verdict::Identical
    } else {
        Verdict::SameFailure
    };
    (verdict, problems)
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_oracle::process::Exit;

    /// spec 040 FR129: of a package that turns the profiler on, a run with other times, and with other steps above the profiler's threshold, says the
    /// same; one line of anything else more, fewer or otherwise is a difference, as is every one of the profiler's where the manifest doesn't say so.
    #[test]
    fn a_profiler_s_times_are_no_difference_and_a_message_is() {
        let first = "ℹ [1/2] Built P.A (262ms)\ninfo: P/A.lean:23:0: elaboration took 2.95ms\ninfo: P/A.lean:30:4: compilation (LCNF base) took 13.5ms\n\
            compilation (IR) took 1.52ms\ninfo: P/A.lean:41:0: it took them 7 steps\ninfo: stderr:\nimport took 64.7ms\ncumulative profiling times:\n\
            \tblocked (unaccounted) 6.05e-05ms\n\telaboration 58.4ms\n\timport 1.2s\nℹ [2/2] Built P.B (1.1s)\ninfo: stderr:\nimport took 7ms\n\
            Build completed successfully (2 jobs).\n";
        let other = "ℹ [1/2] Built P.A (199ms)\ninfo: P/A.lean:28:0: interpretation of _aux_1._boxed took 1.1e+02ms\nelaboration took 3s\n\
            info: P/A.lean:41:0: it took them 7 steps\ninfo: stderr:\ncumulative profiling times:\n\telaboration 47.7ms\n\
            ℹ [2/2] Built P.B (900ms)\ninfo: stderr:\nimport took 9ms\nimport of P.A took 12ms\nBuild completed successfully (2 jobs).\n";
        let log = |text: &str| normalize_log(&without_the_profilers(text), &[]);
        assert_eq!(log(first), log(other));
        assert_ne!(normalize_log(first, &[]), normalize_log(other, &[]));
        // (worked out by hand: what's left of the first)
        let left = "ℹ [1/2] Built P.A (262ms)\ninfo: P/A.lean:41:0: it took them 7 steps\ninfo: stderr:\nℹ [2/2] Built P.B (1.1s)\ninfo: stderr:\n\
            Build completed successfully (2 jobs).\n";
        assert_eq!(without_the_profilers(first), left);
        for (from, to) in [
            ("7 steps", "8 steps"),
            ("info: P/A.lean:41:0: it took them 7 steps\n", ""),
            (
                "info: stderr:\ncumulative",
                "info: stderr:\nPANIC at f P.A:3:2\ncumulative",
            ),
            // a line that only looks like one of the profiler's: no time, nothing before it, or a table's outside of a table
            ("elaboration took 3s\n", "elaboration took 3 s\n"),
            ("elaboration took 3s\n", "elaboration took s\n"),
            ("elaboration took 3s\n", " took 3s\n"),
            ("elaboration took 3s\n", "\telaboration 3s\n"),
            (
                "elaboration took 3s\n",
                "warning: P/A.lean:9:0: this proof took 3s\n",
            ),
            (
                "elaboration took 3s\n",
                "error: P/A.lean:9:0: this proof took 3s\n",
            ),
            (
                "\telaboration 47.7ms\n",
                "\telaboration 47.7ms\n  goal 47.7ms\n",
            ),
        ] {
            let changed = other.replacen(from, to, 1);
            assert_ne!(changed, other, "{from:?}");
            assert_ne!(log(first), log(&changed), "{from:?} to {to:?}");
        }
    }

    /// spec 040 FR67: job counters, times and completion order, and the toolchain and workspace
    /// paths, are all that is normalized; the job blocks keep their messages.
    #[test]
    fn logs_are_compared_as_lake_prints_them() {
        let reps = vec![
            ("/tc/ref".to_string(), "<toolchain>".to_string()),
            ("/w/pkg".to_string(), "<work>".to_string()),
        ];
        let a = "✔ [1/4] Built A (1.2s)\n⚠ [3/5] Built B (312ms)\nwarning: /w/pkg/B.lean:3:4: unused variable `x`\n✔ [4/5] Built C:irArts (2m 3s)\nBuild completed successfully (5 jobs).\n";
        let b = "⚠ [2/4] Built B (1s)\nwarning: /w/pkg/B.lean:3:4: unused variable `x`\n✔ [3/5] Built C:irArts (0.1s)\n✔ [4/5] Built A (9ms)\nBuild completed successfully (5 jobs).\n";
        let (na, nb) = (normalize_log(a, &reps), normalize_log(b, &reps));
        assert_eq!(na, nb);
        assert_eq!(na.jobs, Some(5));
        assert_eq!(na.warnings, 1);
        assert!(
            na.blocks.contains(
                &"⚠ Built B\nwarning: <work>/B.lean:3:4: unused variable `x`".to_string()
            )
        );
        // A message moved to another job, or a different message, is a difference.
        let c = "⚠ [2/4] Built A (1s)\nwarning: /w/pkg/B.lean:3:4: unused variable `x`\n✔ Built B\n✔ Built C:irArts\nBuild completed successfully (5 jobs).\n";
        assert_ne!(normalize_log(c, &reps), na);
        let d = a.replace("unused variable", "unused  variable");
        assert_ne!(normalize_log(&d, &reps), na);
        // Failures are listed in the order jobs finished: sorted.
        let f1 = "✖ [2/3] Building A\nerror: A.lean:1:0: x\nSome required targets logged failures:\n- A\n- B\nerror: build failed\n";
        let f2 = "✖ [2/3] Building A\nerror: A.lean:1:0: x\nSome required targets logged failures:\n- B\n- A\nerror: build failed\n";
        assert_eq!(normalize_log(f1, &[]), normalize_log(f2, &[]));
        assert_eq!(normalize_log(f1, &[]).errors, 1);
        assert_eq!(strip_time("Built Foo (fast)"), "Built Foo (fast)");
        // Lake counts the job computation only when another job finished first.
        let lake = "✔ [0/7] Ran p:extraDep\n✔ [2/9] Ran job computation\n✔ [3/3] Built A\nBuild completed successfully (3 jobs).\n";
        let native = "✔ [0/2] Ran job computation\n✔ [1/2] Ran p:extraDep\n✔ [2/2] Built A\nBuild completed successfully (2 jobs).\n";
        assert_eq!(normalize_log(lake, &[]).jobs, Some(2));
        assert_eq!(normalize_log(lake, &[]), normalize_log(native, &[]));
    }

    /// spec 040 FR78: Lean's results that differ only in metavariable numbers (`?m.93` against
    /// `?m.99` in a message both sides print) are told apart from other differences; a message
    /// that differs in anything else stays a plain difference.
    #[test]
    fn mvar_number_differences_are_told_apart() {
        let log = |mvar: &str, extra: &str| {
            normalize_log(
                &format!(
                    "✖ [1/2] Building A (9s)\nerror: A.lean:233:2: Type mismatch\n  f x\nhas type\n  g (S x) = @OfNat.ofNat {mvar} 1 One.toOfNat1 ⊗ₜ[R] x{extra}\n✔ [2/2] Built C (1s)\nSome required targets logged failures:\n- A\nerror: build failed\n"
                ),
                &[],
            )
        };
        let none = BTreeMap::new();
        let side = |log| Side {
            exit: Exit::Code(1),
            log,
            outputs: &none,
            packs: None,
        };
        let (r, s) = (log("?m.93", ""), log("?m.99", ""));
        let (v, p) = compare_lean_results(&side(&r), &side(&s));
        assert_eq!(v, Verdict::MvarNumbers, "{p:?}");
        assert_eq!(v.as_str(), "lean-results-differ-mvar-numbers");
        assert!(!v.agrees());
        // Universe metavariables too; named metavariables are words, not numbers.
        assert_eq!(
            mask_mvar_numbers("?m.12 ?u.3 ?m ?a ?m.x ?"),
            "?m.N ?u.N ?m ?a ?m.x ?"
        );
        // A message that differs in more than its metavariable numbers is a plain difference.
        let other = log("?m.99", "\n  (extra)");
        let (v, _) = compare_lean_results(&side(&r), &side(&other));
        assert_eq!(v, Verdict::LeanDiffers);
    }

    /// spec 040 FR78: Lean's results that differ only where one side hit a deterministic heartbeat
    /// timeout (its dependents only import-checked, `Ran`) are told apart from other differences.
    #[test]
    fn heartbeat_timeout_differences_are_told_apart() {
        let timeout = "error: A.lean:5:2: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached";
        let r_log = normalize_log(
            &format!(
                "✖ [1/3] Building A (9s)\n{timeout}\n⚠ [2/3] Ran B\nwarning: B.lean: imports `M` from package `m`\n✔ [3/3] Built C (1s)\nSome required targets logged failures:\n- A\nerror: build failed\n"
            ),
            &[],
        );
        let s_log = normalize_log(
            "✔ [1/3] Built A (3s)\n⚠ [2/3] Built B (2s)\nwarning: B.lean: imports `M` from package `m`\nwarning: B.lean:7:1: `f` has been deprecated\n✔ [3/3] Built C (1s)\nBuild completed successfully (3 jobs).\n",
            &[],
        );
        let none = BTreeMap::new();
        let side = |exit, log| Side {
            exit,
            log,
            outputs: &none,
            packs: None,
        };
        let (v, p) =
            compare_lean_results(&side(Exit::Code(1), &r_log), &side(Exit::Code(0), &s_log));
        assert_eq!(v, Verdict::HeartbeatTimeouts, "{p:?}");
        assert_eq!(v.as_str(), "lean-results-differ-heartbeat-timeouts");
        assert!(!v.agrees());
        // The kernel's timeout counts too.
        let kernel = normalize_log(
            "✖ [1/3] Building A (9s)\nerror: A.lean:5:2: (kernel) deterministic timeout\n⚠ [2/3] Ran B\nwarning: B.lean: imports `M` from package `m`\n✔ [3/3] Built C (1s)\nSome required targets logged failures:\n- A\nerror: build failed\n",
            &[],
        );
        let (v, _) =
            compare_lean_results(&side(Exit::Code(1), &kernel), &side(Exit::Code(0), &s_log));
        assert_eq!(v, Verdict::HeartbeatTimeouts);
        // Another error in place of the timeout is a plain difference.
        let other = normalize_log(
            "✖ [1/3] Building A (9s)\nerror: A.lean:5:2: unknown identifier `x`\n⚠ [2/3] Ran B\nwarning: B.lean: imports `M` from package `m`\n✔ [3/3] Built C (1s)\nSome required targets logged failures:\n- A\nerror: build failed\n",
            &[],
        );
        let (v, _) =
            compare_lean_results(&side(Exit::Code(1), &other), &side(Exit::Code(0), &s_log));
        assert_eq!(v, Verdict::LeanDiffers);
    }

    /// spec 040 FR78: a package's own target (`pkg/target`) is compared on its status only: what
    /// its tools print (a parallel `make`'s lines, in any order) is not Lean's result, while its
    /// failure on one side still differs.
    #[test]
    fn package_targets_compare_on_status_only() {
        let r_log = normalize_log(
            "ℹ [1/2] Built Pkg/libct2 (9s)\ninfo: stdout:\n[ 1%] a.c.o\n[ 2%] b.c.o\n✔ [2/2] Built A (1s)\nBuild completed successfully (2 jobs).\n",
            &[],
        );
        let s_log = normalize_log(
            "ℹ [1/2] Built Pkg/libct2 (8s)\ninfo: stdout:\n[ 1%] b.c.o\n[ 2%] a.c.o\n✔ [2/2] Built A (1s)\nBuild completed successfully (2 jobs).\n",
            &[],
        );
        let none = BTreeMap::new();
        let side = |exit, log| Side {
            exit,
            log,
            outputs: &none,
            packs: None,
        };
        let r = side(Exit::Code(0), &r_log);
        let (v, p) = compare_lean_results(&r, &side(Exit::Code(0), &s_log));
        assert_eq!((v, p.len()), (Verdict::LeanMatch, 0), "{p:?}");
        let fail = normalize_log(
            "✖ [1/2] Building cvc5/ffi.o\nerror: 'cstdint' file not found\n✔ [2/2] Built A (1s)\nSome required targets logged failures:\n- cvc5/ffi.o\nerror: build failed\n",
            &[],
        );
        let (v, p) = compare_lean_results(&r, &side(Exit::Code(1), &fail));
        assert_eq!(v, Verdict::LeanDiffers);
        assert!(
            p.iter()
                .any(|l| l == "only slean's Lean reported: ✖ cvc5/ffi.o"),
            "{p:?}"
        );
    }

    /// spec 040 FR104: what each target took is read as Lake prints it.
    #[test]
    fn a_logs_times_are_read() {
        let log = "ℹ [2/9] Built A.B (75s)\ninfo: A.lean:1:0: Built X (3s)\n✔ [3/9] Built A.B:c.o (250ms)\n\
                   ✔ [4/9] Built C (1m 2s)\n✔ [5/9] Built D\n✔ [6/9] Replayed E (2s)\n✖ [7/9] Building F (9s)\n";
        let want = [("A.B", 75.0), ("A.B:c.o", 0.25), ("C", 62.0)];
        let want = want.map(|(n, s)| (n.to_string(), s));
        assert_eq!(seconds(log), BTreeMap::from(want));
    }

    /// spec 040 FR78: out of the box, the builds are compared on Lean's results only: equal
    /// messages with other outputs, verbs, traces and job counts match; a different message or exit
    /// status does not, and says so plainly.
    #[test]
    fn out_of_the_box_compares_lean_results() {
        let r_log = normalize_log(
            "✔ [1/3] Built A (1s)\n⚠ [2/3] Built B (2s)\nwarning: B.lean:1:0: unused\n✔ [3/3] Built A:c.o\nBuild completed successfully (3 jobs).\n",
            &[],
        );
        let s_log = normalize_log(
            "⚠ [1/2] Replayed B (0.1s)\nwarning: B.lean:1:0: unused\n✔ [2/2] Built A (0.5s)\nBuild completed successfully (2 jobs).\n",
            &[],
        );
        let (mut ro, mut so) = (BTreeMap::new(), BTreeMap::new());
        ro.insert("A.olean".to_string(), "h1".to_string());
        so.insert("A.slean".to_string(), "h2".to_string());
        let side = |exit, log, outputs| Side {
            exit,
            log,
            outputs,
            packs: None,
        };
        let r = side(Exit::Code(0), &r_log, &ro);
        let (v, p) = compare_lean_results(&r, &side(Exit::Code(0), &s_log, &so));
        assert_eq!((v, p.len()), (Verdict::LeanMatch, 0), "{p:?}");
        assert_eq!(v.as_str(), "lean-results-match");
        assert!(v.agrees());
        // The byte comparison of the same builds differs (outputs, job counts).
        assert_eq!(
            compare(&r, &side(Exit::Code(0), &s_log, &so), 5).0,
            Verdict::Differs
        );
        let other = normalize_log(
            "⚠ [1/2] Built B\nwarning: B.lean:1:0: unused variable\nBuild completed successfully (2 jobs).\n",
            &[],
        );
        let (v, p) = compare_lean_results(&r, &side(Exit::Code(0), &other, &so));
        assert_eq!(v, Verdict::LeanDiffers);
        assert!(!v.agrees());
        assert!(
            p.iter().any(|l| l.starts_with(
                "only slean's Lean reported: ⚠ B ⏎ warning: B.lean:1:0: unused variable"
            )),
            "{p:?}"
        );
        // The native stack below a panic's message is of the program that ran, another one on each side; the message isn't.
        let panics = |says: &str, frame: &str| {
            let log = format!(
                "ℹ [1/1] Built B\ninfo: stderr:\nPANIC at f M:3:2: {says}\nbacktrace:\n/tc/{frame} [0x14bb7]\nBuild completed successfully (1 job).\n"
            );
            normalize_log(&log, &[])
        };
        let (stock, ours) = (
            panics("no value", "lib/libleanshared.so(f+0x2)"),
            panics("no value", "bin/lean()"),
        );
        let r_panics = side(Exit::Code(0), &stock, &ro);
        assert!(
            compare_lean_results(&r_panics, &side(Exit::Code(0), &ours, &so))
                .0
                .agrees()
        );
        let ours = panics("another", "bin/lean()");
        assert!(
            !compare_lean_results(&r_panics, &side(Exit::Code(0), &ours, &so))
                .0
                .agrees()
        );
        let fail = normalize_log(
            "✖ [1/1] Building B\ntrace: .> lean B.lean -o B.slean\nerror: B.lean:2:0: unknown identifier\nSome required targets logged failures:\n- B\nerror: build failed\n",
            &[],
        );
        let (v, p) = compare_lean_results(&r, &side(Exit::Code(1), &fail, &so));
        assert_eq!(v, Verdict::LeanDiffers);
        assert!(
            p[0].starts_with("Lean's result differs: the reference's build ends with exit code 0"),
            "{p:?}"
        );
        let fail_r = normalize_log(
            "✖ [1/1] Building B\ntrace: .> lean B.lean -o B.olean\nerror: B.lean:2:0: unknown identifier\nSome required targets logged failures:\n- B\nerror: build failed\n",
            &[],
        );
        let rf = side(Exit::Code(1), &fail_r, &ro);
        assert_eq!(
            compare_lean_results(&rf, &side(Exit::Code(1), &fail, &so)).0,
            Verdict::SameFailure
        );
    }

    /// spec 040 FR68: one verdict per package; a failure on both sides with equal messages and
    /// outputs is a same-failure, not a slean failure.
    #[test]
    fn verdicts_tell_failures_apart() {
        let log = normalize_log(
            "✔ [1/1] Built A (1s)\nBuild completed successfully (1 jobs).\n",
            &[],
        );
        let mut o = BTreeMap::new();
        o.insert("x.olean".to_string(), "h1".to_string());
        let side = |exit, log, outputs| Side {
            exit,
            log,
            outputs,
            packs: None,
        };
        let r = side(Exit::Code(0), &log, &o);
        assert_eq!(
            compare(&r, &side(Exit::Code(0), &log, &o), 5).0,
            Verdict::Identical
        );
        let mut o2 = o.clone();
        o2.insert("x.olean".to_string(), "h2".to_string());
        let (v, p) = compare(&r, &side(Exit::Code(0), &log, &o2), 5);
        assert_eq!(v, Verdict::Differs);
        assert!(p[0].contains("x.olean"), "{p:?}");
        let fail = normalize_log("✖ [1/1] Building A\nerror: build failed\n", &[]);
        let rf = side(Exit::Code(1), &fail, &o);
        assert_eq!(
            compare(&rf, &side(Exit::Code(1), &fail, &o), 5).0,
            Verdict::SameFailure
        );
        let (v, p) = compare(&r, &side(Exit::Code(1), &fail, &o), 5);
        assert_eq!(v, Verdict::Differs);
        assert!(p.iter().any(|l| l.contains("exit code 1")), "{p:?}");
        assert_eq!(
            compare(&r, &side(Exit::Timeout, &log, &o), 5).0,
            Verdict::Timeout
        );
        // Without the job computation's line (not verbose), totals one apart are its count.
        let three = normalize_log(
            "✔ [1/2] Built A\nBuild completed successfully (3 jobs).\n",
            &[],
        );
        let two = normalize_log(
            "✔ [1/2] Built A\nBuild completed successfully (2 jobs).\n",
            &[],
        );
        let five = normalize_log(
            "✔ [1/2] Built A\nBuild completed successfully (5 jobs).\n",
            &[],
        );
        let (s3, s2, s5) = (
            side(Exit::Code(0), &three, &o),
            side(Exit::Code(0), &two, &o),
            side(Exit::Code(0), &five, &o),
        );
        assert_eq!(compare(&s3, &s2, 5).0, Verdict::Identical);
        assert_eq!(compare(&s3, &s5, 5).0, Verdict::Differs);
        // Heartbeat counts are not compared (spec 001 FR5, DEC-4).
        let hb = |n: u32| {
            normalize_log(
                &format!(
                    "ℹ [1/2] Built A\ninfo: A.lean:3:2: proof: {n} heartbeats\nBuild completed successfully (2 jobs).\n"
                ),
                &[],
            )
        };
        let (h1, h2) = (hb(755), hb(422));
        assert_eq!(
            compare(
                &side(Exit::Code(0), &h1, &o),
                &side(Exit::Code(0), &h2, &o),
                5
            )
            .0,
            Verdict::Identical
        );
        assert_eq!(heartbeat_only_blocks(&h1, &h2), 1);
        assert_eq!(heartbeat_only_blocks(&h1, &h1), 0);
    }

    /// spec 040 FR78: what Lake says of the workspace on its standard error (a `lakefile`, the manifest, a package's repository, that nothing is to be
    /// built) is no message of the module that happened to be built last, and a line that one side alone has of it is a difference.
    #[test]
    fn what_is_said_of_the_workspace_is_in_no_module() {
        let built = |first: &str, last: &str, behind: &str| {
            let done = "Build completed successfully (2 jobs).";
            normalize_log(
                &format!("✔ [1/2] Built {first}\n✔ [2/2] Built {last}\n{done}\n\n{behind}\n"),
                &[],
            )
        };
        let verdict = |a: &NormalizedLog, b: &NormalizedLog| {
            let none = BTreeMap::new();
            let side = |log| Side {
                exit: Exit::Code(0),
                log,
                outputs: &none,
                packs: None,
            };
            compare_lean_results(&side(a), &side(b))
        };
        for (said, part) in [
            (
                "warning: <work>/.lake/packages/p/lakefile.lean:274:19: `f` has been deprecated",
                "lakefile.lean:274:19",
            ),
            (
                "warning: manifest out of date: git revision of dependency 'mathlib' changed; use `lake update mathlib` to update it",
                "manifest out of date",
            ),
            (
                "warning: batteries: repository has local changes:\n  <work>/.lake/packages/batteries",
                "<work>/.lake/packages/batteries",
            ),
            (
                "warning: heights: repository '<work>/.lake/packages/heights' has local changes",
                "heights: repository",
            ),
            (
                "warning: no targets specified and no default targets configured\n  Note: This will be an error in a future version of Lake.",
                "Note: This will be",
            ),
        ] {
            let (a, b) = (built("A", "B", said), built("B", "A", said));
            assert_ne!(a.blocks, b.blocks);
            assert_eq!(verdict(&a, &b), (Verdict::LeanMatch, vec![]), "{said}");
            let (v, p) = verdict(&a, &built("A", "B", ""));
            assert_eq!(v, Verdict::LeanDiffers, "{said}");
            assert!(p[0].contains(part), "{p:?}");
        }
        // (a module's own warning stays the module's, with its indented lines)
        for own in [
            "warning: A.lean:1:0: unused variable `x`",
            "warning: A.lean:1:0: x\n  y",
            "info: A.lean:1:0: a: repository has local changes",
            "info: A.lean:1:0: repository has local changes",
        ] {
            assert_eq!(
                verdict(&built("A", "B", own), &built("B", "A", own)).0,
                Verdict::LeanDiffers,
                "{own}"
            );
            assert_eq!(
                said_of_the_workspace(&built("A", "B", own)),
                Vec::<String>::new()
            );
        }
        for other in [
            "warning: lakefile.leaner: x",
            "warning: a lakefile.lean",
            "lakefile.lean:1:0: x",
            "manifest out of date: x",
            "warning: a b: repository has local changes:",
        ] {
            assert!(!is_of_the_workspace(other), "{other}");
        }
    }

    /// spec 040 FR67: the time that a `#time` command says isn't compared, and what it says of anything else is.
    #[test]
    fn the_time_a_command_took_is_not_compared() {
        let same = |a: &str, b: &str| {
            let done = "Build completed successfully (2 jobs).";
            let log = |line| normalize_log(&format!("ℹ [1/2] Built A\n{line}\n{done}\n"), &[]);
            let (a, b, none) = (log(a), log(b), BTreeMap::new());
            let side = |log| Side {
                exit: Exit::Code(0),
                log,
                outputs: &none,
                packs: None,
            };
            let whole = compare(&side(&a), &side(&b), 5).0 == Verdict::Identical;
            let lean = compare_lean_results(&side(&a), &side(&b)).0 == Verdict::LeanMatch;
            assert_eq!(whole, lean);
            whole
        };
        let time = "info: A.lean:3:0: time: 7ms";
        assert!(same(time, "info: A.lean:3:0: time: 7546ms"));
        for other in [
            "info: A.lean:4:0: time: 7ms",
            "info: A.lean:3:0: time: ms",
            "info: A.lean:3:0: 7ms",
            "error: A.lean:3:0: time: 7ms",
        ] {
            assert!(!same(time, other), "{other}");
        }
        assert!(!same("info: A.lean:3:0: 7ms", "info: A.lean:3:0: 8ms"));
        assert!(!same("error: A: time: 7ms", "error: A: time: 8ms"));
    }

    /// spec 040 FR66: outputs are the files a build created, restamped or deleted; only traces
    /// and JSON files are compared with the toolchain path replaced.
    #[test]
    fn outputs_are_what_the_build_wrote() {
        let d = std::env::temp_dir().join(format!("slean-corpus-out-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join(".git")).unwrap();
        std::fs::write(d.join("kept.lean"), "x").unwrap();
        std::fs::write(d.join("gone.lean"), "y").unwrap();
        std::fs::write(d.join(".git").join("HEAD"), "z").unwrap();
        let base = listing(&d).unwrap();
        assert!(!base.contains_key(".git/HEAD"));
        std::fs::remove_file(d.join("gone.lean")).unwrap();
        std::fs::write(d.join("A.trace"), "{\"log\":\"/tc/a/bin/lean A.lean\"}").unwrap();
        std::fs::write(d.join("A.olean"), "/tc/a").unwrap();
        let reps_a = vec![("/tc/a".to_string(), "<toolchain>".to_string())];
        let out = outputs(&base, &d, &reps_a).unwrap();
        assert_eq!(out.len(), 3, "{out:?}");
        assert_eq!(out["gone.lean"], DELETED);
        std::fs::write(d.join("A.trace"), "{\"log\":\"/tc/b/bin/lean A.lean\"}").unwrap();
        std::fs::write(d.join("A.olean"), "/tc/b").unwrap();
        let reps_b = vec![("/tc/b".to_string(), "<toolchain>".to_string())];
        let out_b = outputs(&base, &d, &reps_b).unwrap();
        assert_eq!(out["A.trace"], out_b["A.trace"]);
        assert_ne!(out["A.olean"], out_b["A.olean"]);
        // A trace's logged heartbeat counts are not compared (spec 001 FR5, DEC-4).
        std::fs::write(
            d.join("A.trace"),
            "{\"log\":\"/tc/b/bin/lean A.lean\",\n\"m\":\"proof: 755 heartbeats\"}",
        )
        .unwrap();
        let hb_a = outputs(&base, &d, &reps_b).unwrap();
        std::fs::write(
            d.join("A.trace"),
            "{\"log\":\"/tc/b/bin/lean A.lean\",\n\"m\":\"proof: 422 heartbeats\"}",
        )
        .unwrap();
        let hb_b = outputs(&base, &d, &reps_b).unwrap();
        assert_eq!(hb_a["A.trace"], hb_b["A.trace"]);
        let _ = std::fs::remove_dir_all(&d);
    }
}

/// spec 001 FR5 (DEC-4): heartbeat counts are not compared until the heartbeat phase, so the
/// numbers of a line that mentions heartbeats are masked. So is the time that Lean's `#time` says.
pub fn mask_heartbeats(block: &str) -> String {
    block
        .lines()
        .map(|l| {
            if let Some(before) = before_a_time(l) {
                return format!("{before}#ms");
            }
            if !l.to_ascii_lowercase().contains("heartbeat") {
                return l.to_string();
            }
            let mut out = String::new();
            let mut digits = false;
            for c in l.chars() {
                if c.is_ascii_digit() {
                    if !digits {
                        out.push('#');
                    }
                    digits = true;
                } else {
                    out.push(c);
                    digits = false;
                }
            }
            out
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// spec 040 FR67: `line` up to its number, where it's the message of a `#time` command (`info: A.lean:3:0: time: 12ms`): how long that
/// command took, which no two runs of one Lean say alike.
fn before_a_time(line: &str) -> Option<&str> {
    let before = line
        .strip_suffix("ms")?
        .trim_end_matches(|c: char| c.is_ascii_digit());
    let said = before.len() < line.len() - 2 && line.starts_with("info: ");
    (said && before.ends_with(": time: ")).then_some(before)
}

/// The job blocks that differ between the logs only in heartbeat counts.
pub fn heartbeat_only_blocks(r: &NormalizedLog, s: &NormalizedLog) -> usize {
    let raw = r.blocks.iter().filter(|b| !s.blocks.contains(b)).count();
    let ms: Vec<String> = s.blocks.iter().map(|b| mask_heartbeats(b)).collect();
    let masked = r
        .blocks
        .iter()
        .filter(|b| !ms.contains(&mask_heartbeats(b)))
        .count();
    raw - masked
}

/// spec 031 FR18: the marker slean writes into a package's build directory once it unpacked a
/// downloaded build archive there (not an output Lake writes).
pub fn is_archive_marker(rel: &str) -> bool {
    rel == ".slean-archive" || rel.ends_with("/.slean-archive")
}

#[cfg(test)]
mod archive_marker_tests {
    /// spec 040 FR66 (spec 031 FR18): the marker of an unpacked build archive is not compared.
    #[test]
    fn archive_markers_are_not_outputs() {
        assert!(super::is_archive_marker(
            ".lake/packages/aesop/.lake/build/.slean-archive"
        ));
        assert!(!super::is_archive_marker(".lake/build/lib/lean/A.olean"));
    }
}
