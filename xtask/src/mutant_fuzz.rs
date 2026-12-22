//! `cargo xtask mutant-fuzz`: slean's messages on malformed input against stock Lean's (spec 040
//! FR103). Each case is one of Lean's own tests with a random edit (a token inserted, a span or a
//! word deleted, two lines swapped, a character inserted, deleted or doubled), run as a file by
//! the reference and by slean; their exit codes and outputs must agree once the run-dependent
//! parts are normalized the way Lean's test suite normalizes them (`?m.N`, `_uniq.N`, `_fvar.N`,
//! the toolchain's directory, backtraces). Cases are reproducible from the seed: case `k` of a
//! seed is always the same edit of the same file.

use crate::util::{Args, jobs, par_map, repo_root};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  mutant-fuzz [--slean BIN] [--reference BIN] [--src DIR] [--seed S] [--count N] [--jobs J]
              [--timeout SECS] [--keep DIR] [--show N]
      slean's messages on malformed input against stock Lean's (spec 040 FR103): N (1000) random
      edits of Lean's tests (the `.lean` files of DIR that have a `.out.expected` and import
      nothing beyond Lean: tokens inserted, spans, words and characters deleted or doubled,
      lines swapped), each run as a file by BIN and by the reference; their exit codes and
      outputs must agree up to Lean's test normalization (`?m.N`, `_uniq.N`, `_fvar.N`, toolchain
      directories, backtraces). Case k of seed S (1) is always the same edit. Runs them all;
      writes each differing case's file and both outputs under --keep DIR, prints the first
      --show (20) with the line they differ at, and fails if any case differs, naming each. A
      case either side does not finish within SECS (20), or whose output from the reference
      changes when it is run again, is counted apart. DIR is a checkout of Lean's sources, by
      default the oracle's, or a directory of tests; BIN defaults to
      target/slean-toolchain/bin/lean, the reference to the oracle's Lean.
";

/// The tokens an edit inserts.
const TOKENS: &[&str] = &[
    ")",
    "(",
    ":=",
    "fun",
    "by",
    "|",
    ",",
    "theorem",
    "=>",
    "⟨",
    "⟩",
    "where",
    "in",
    ";",
    "@[",
    "]",
    "#check",
    "$",
    "`(",
    "{",
    "}",
    ".",
    "::",
    "←",
    "let",
    "do",
    "match",
    "with",
    "if",
    "then",
    "else",
    "termination_by",
    "decreasing_by",
    "·",
    "<;>",
    "$(",
    "\"",
    "'",
    "/-",
    "-/",
    "--",
    "%[",
    "⦃",
    "⦄",
    "λ",
    "∀",
    "∃",
    "Sort",
    "@",
    "_",
    "?_",
    "!",
    "¬",
    "→",
    "↦",
    "open",
    "namespace",
    "end",
    "section",
    "variable",
    "instance",
    "structure",
    "inductive",
    "macro",
    "syntax",
    "notation",
    "infixl:65",
    "deriving",
    "set_option",
    "attribute",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "mutual",
    "example",
    "def",
    "abbrev",
    "calc",
    "show",
    "from",
    "have",
    "suffices",
    "at",
    "only",
    "simp",
    "rw [",
    "exact",
    "intro",
    "cases",
    "induction",
    "rfl",
    "omega",
    "decide",
    "sorry",
    "0x",
    "1.5e",
    "\"\\",
    "'\\",
    "ℕ",
    "«",
    "»",
    "`",
    "``",
    "$x",
    "#[",
    "#eval",
    "%",
    "^",
    "<|>",
    "<|",
    "|>",
    "|>.",
    "..",
];

/// The characters an edit inserts.
const CHARS: &[char] = &[
    '(', ')', '[', ']', '{', '}', '⟨', '⟩', '"', '\'', '`', '\\', '«', '»', '/', '-', '.', ':',
    ';', ',', '|', '$', '@', '#', '%', '←', '→', '↦', '·', '∀', 'λ', 'x', '0', '_', '?', '!', '\n',
    ' ', '\t', 'é', '𝔸', '∘',
];

/// SplitMix64: case `k` of seed `s` draws from the generator seeded with both.
struct Rng(u64);

impl Rng {
    fn new(seed: u64, case: u64) -> Rng {
        Rng(seed
            .wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .wrapping_add(case.wrapping_mul(0xBF58_476D_1CE4_E5B9)))
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// A number below `n` (which is positive).
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// One edit of `text`, and what it was.
fn mutate(text: &str, rng: &mut Rng) -> (String, String) {
    let chars: Vec<char> = text.chars().collect();
    let pos = rng.below(chars.len().max(1));
    let (head, tail): (String, String) =
        (chars[..pos].iter().collect(), chars[pos..].iter().collect());
    match rng.below(7) {
        0 => {
            let tok = TOKENS[rng.below(TOKENS.len())];
            let sep = [" ", "", " ", " \n"][rng.below(4)];
            (
                format!("{head}{sep}{tok}{sep}{tail}"),
                format!("`{tok}` inserted at {pos}"),
            )
        }
        1 => {
            let n = 1 + rng.below(7);
            let rest: String = chars[pos..].iter().skip(n).collect();
            (
                format!("{head}{rest}"),
                format!("{n} characters deleted at {pos}"),
            )
        }
        2 => {
            // The next word (a run of non-blanks) from `pos`, deleted.
            let start = (pos..chars.len()).find(|&i| !chars[i].is_whitespace());
            match start {
                Some(s) => {
                    let end = (s..chars.len())
                        .find(|&i| chars[i].is_whitespace())
                        .unwrap_or(chars.len());
                    let a: String = chars[..s].iter().collect();
                    let b: String = chars[end..].iter().collect();
                    (format!("{a}{b}"), format!("the word at {s} deleted"))
                }
                None => (head, format!("the end from {pos} deleted")),
            }
        }
        3 => {
            let mut lines: Vec<&str> = text.split('\n').collect();
            if lines.len() < 3 {
                return (format!("{text} )"), "` )` appended".into());
            }
            let i = rng.below(lines.len() - 1);
            lines.swap(i, i + 1);
            (
                lines.join("\n"),
                format!("lines {} and {} swapped", i + 1, i + 2),
            )
        }
        4 => {
            let c = CHARS[rng.below(CHARS.len())];
            (
                format!("{head}{c}{tail}"),
                format!("{c:?} inserted at {pos}"),
            )
        }
        5 => {
            let rest: String = chars.iter().skip(pos + 1).collect();
            (
                format!("{head}{rest}"),
                format!("the character at {pos} deleted"),
            )
        }
        _ => {
            let c: String = chars.get(pos).map(|c| c.to_string()).unwrap_or_default();
            (
                format!("{head}{c}{tail}"),
                format!("the character at {pos} doubled"),
            )
        }
    }
}

/// What a run printed (output and error), normalized as Lean's test suite does, and its exit
/// code; `None` when it did not finish in time.
fn run(bin: &Path, dir: &Path, file: &str, timeout: Duration) -> Option<(Option<i32>, String)> {
    let mut child = Command::new(bin)
        .arg(file)
        .current_dir(dir)
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .env("LEAN_BACKTRACE", "0")
        .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
        // Its proofs are neither served from this user's proof-term cache nor stored in it.
        .env("SLEAN_PROOF_CACHE", "0")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    let deadline = Instant::now() + timeout;
    let (out, err) = (child.stdout.take()?, child.stderr.take()?);
    let read = |mut r: Box<dyn std::io::Read + Send>| {
        std::thread::spawn(move || {
            let mut b = Vec::new();
            let _ = r.read_to_end(&mut b);
            b
        })
    };
    let (o, e) = (read(Box::new(out)), read(Box::new(err)));
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s,
            Ok(None) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(20)),
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    };
    let mut text = o.join().unwrap_or_default();
    text.extend(e.join().unwrap_or_default());
    let sysroot = bin
        .parent()
        .and_then(Path::parent)
        .map(|d| d.display().to_string());
    Some((
        status.code(),
        normalize(&String::from_utf8_lossy(&text), sysroot.as_deref()),
    ))
}

/// `out` normalized: the numbers of `?x.N`, `?_x.N` (Lean's `normalize_mvar_suffixes`),
/// `_uniq.N` and `_fvar.N` dropped, the toolchain's directory written `SYSROOT`, backtrace lines
/// (addresses in the toolchain's binaries) dropped.
fn normalize(out: &str, sysroot: Option<&str>) -> String {
    let mut lines = Vec::new();
    for line in out.lines() {
        if line.contains("libleanshared") || line.contains("/bin/lean(") {
            continue;
        }
        let line = match sysroot {
            Some(s) => line.replace(&format!("{s}/"), "SYSROOT/"),
            None => line.to_string(),
        };
        lines.push(drop_suffixes(&line));
    }
    lines.join("\n")
}

/// `?x.12` → `?x`, `?_x.3` → `?_x`, `_uniq.4.5` → `_uniq`, `_fvar.7` → `_fvar`.
fn drop_suffixes(s: &str) -> String {
    let c: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < c.len() {
        // A name the suffix may follow: `?` and a word, or `_uniq` / `_fvar`.
        let start = i;
        let word_end = |mut j: usize| {
            while j < c.len() && (c[j].is_alphanumeric() || c[j] == '_') {
                j += 1;
            }
            j
        };
        let name_end =
            if c[i] == '?' && i + 1 < c.len() && (c[i + 1].is_alphanumeric() || c[i + 1] == '_') {
                Some(word_end(i + 1))
            } else if c[i] == '_' && (i == 0 || !(c[i - 1].is_alphanumeric() || c[i - 1] == '_')) {
                let j = word_end(i + 1);
                let w: String = c[i..j].iter().collect();
                (w == "_uniq" || w == "_fvar").then_some(j)
            } else {
                None
            };
        if let Some(j) = name_end
            && j + 1 < c.len()
            && c[j] == '.'
            && c[j + 1].is_ascii_digit()
        {
            out.extend(&c[start..j]);
            let mut k = j;
            while k + 1 < c.len() && c[k] == '.' && c[k + 1].is_ascii_digit() {
                k += 1;
                while k < c.len() && c[k].is_ascii_digit() {
                    k += 1;
                }
            }
            i = k;
            continue;
        }
        out.push(c[i]);
        i += 1;
    }
    out
}

/// A test file is a case's source when its expected output is checked and it imports nothing
/// beyond Lean (a case runs alone, without a package).
fn candidates(src: &Path) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    let mut entries: Vec<PathBuf> = std::fs::read_dir(src)
        .map_err(|e| format!("{}: {e}", src.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    entries.sort();
    for p in entries {
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let expected = p.with_extension("lean.out.expected");
        let imports_ok = text
            .lines()
            .take(40)
            .all(|l| !l.starts_with("import ") || l.starts_with("import Lean"));
        if text.len() <= 6000 && expected.is_file() && imports_ok {
            let name = p
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            out.push((name, text));
        }
    }
    Ok(out)
}

enum Verdict {
    Same,
    Timeout,
    /// The reference run again on the case gave another output.
    Varies,
    Different {
        file: String,
        edit: String,
        reference: String,
        slean: String,
        dir: Option<PathBuf>,
    },
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = [
        "slean",
        "reference",
        "src",
        "seed",
        "count",
        "jobs",
        "timeout",
        "keep",
        "show",
    ];
    let args = Args::parse(args, &valued)?;
    args.check(&valued)?;
    let num = |name: &str, default: u64| -> Result<u64, String> {
        args.value(name)
            .map(|v| v.parse::<u64>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let canonical =
        |p: PathBuf| std::fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()));
    let slean = canonical(
        args.value("slean")
            .map(PathBuf::from)
            .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lean")),
    )?;
    let reference = match args.value("reference") {
        Some(r) => canonical(PathBuf::from(r))?,
        None => {
            let logs = std::env::temp_dir().join("slean-mutant-fuzz-logs");
            slean_oracle::toolchain::Reference::locate(None, false, &logs)?.bin("lean")
        }
    };
    let src = match args.value("src") {
        Some(s) => canonical(PathBuf::from(s))?,
        None => {
            let cache = std::env::var_os("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    PathBuf::from(std::env::var_os("HOME").unwrap_or_default()).join(".cache")
                });
            canonical(cache.join("slean-oracle/src/lean4"))
                .map_err(|e| format!("{e} (run the oracle's lean-tests once, or pass --src)"))?
        }
    };
    let src = Some(src.join("tests/elab"))
        .filter(|d| d.is_dir())
        .unwrap_or(src);
    let seed = num("seed", 1)?;
    let count = num("count", 1000)?;
    let timeout = Duration::from_secs(num("timeout", 20)?);
    let show = num("show", 20)? as usize;
    let keep = args.value("keep").map(PathBuf::from);
    let sources = candidates(&src)?;
    if sources.is_empty() {
        return Err(format!(
            "{}: no test with an expected output",
            src.display()
        ));
    }
    let scratch = std::env::temp_dir().join(format!("slean-mutant-fuzz-{}", std::process::id()));
    let cases: Vec<u64> = (0..count).collect();
    let verdicts = par_map(&cases, jobs(&args), |&k| {
        let mut rng = Rng::new(seed, k);
        let (name, text) = &sources[rng.below(sources.len())];
        let (mut mutant, mut edit) = mutate(text, &mut rng);
        if rng.below(10) < 3 {
            let (m2, e2) = mutate(&mutant, &mut rng);
            mutant = m2;
            edit = format!("{edit}; {e2}");
        }
        let dir = scratch.join(format!("{k}"));
        if std::fs::create_dir_all(&dir).is_err()
            || std::fs::write(dir.join(name), &mutant).is_err()
        {
            return Verdict::Timeout;
        }
        let a = run(&reference, &dir, name, timeout);
        let b = run(&slean, &dir, name, timeout);
        let verdict = match (a, b) {
            (Some(a), Some(b)) if a == b => Verdict::Same,
            (Some(a), Some(_)) if run(&reference, &dir, name, timeout) != Some(a.clone()) => {
                Verdict::Varies
            }
            (Some((ca, oa)), Some((cb, ob))) => {
                let kept = keep.as_ref().map(|keep| {
                    let d = keep.join(format!("{seed}-{k}"));
                    let _ = std::fs::create_dir_all(&d);
                    let _ = std::fs::write(d.join(name), &mutant);
                    let _ = std::fs::write(d.join("reference.out"), format!("exit {ca:?}\n{oa}\n"));
                    let _ = std::fs::write(d.join("slean.out"), format!("exit {cb:?}\n{ob}\n"));
                    d
                });
                Verdict::Different {
                    file: name.clone(),
                    edit,
                    reference: format!("exit {ca:?}\n{oa}"),
                    slean: format!("exit {cb:?}\n{ob}"),
                    dir: kept,
                }
            }
            _ => Verdict::Timeout,
        };
        let _ = std::fs::remove_dir_all(&dir);
        verdict
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let (mut same, mut timeouts, mut varying) = (0usize, 0usize, 0usize);
    let mut differing = Vec::new();
    for (k, v) in verdicts.into_iter().enumerate() {
        match v {
            Verdict::Same => same += 1,
            Verdict::Timeout => timeouts += 1,
            Verdict::Varies => varying += 1,
            Verdict::Different {
                file,
                edit,
                reference,
                slean,
                dir,
            } => differing.push((k, file, edit, reference, slean, dir)),
        }
    }
    for (k, file, edit, reference, slean, dir) in differing.iter().take(show) {
        let (r, s): (Vec<&str>, Vec<&str>) = (reference.lines().collect(), slean.lines().collect());
        let first = r.iter().zip(&s).take_while(|(a, b)| a == b).count();
        println!(
            "DIFFERENT: case {k}, {file}, {edit}{}\n  reference: {}\n  slean:     {}",
            dir.as_ref()
                .map(|d| format!(" (kept in {})", d.display()))
                .unwrap_or_default(),
            r.get(first).copied().unwrap_or("<end>"),
            s.get(first).copied().unwrap_or("<end>")
        );
    }
    println!(
        "mutant-fuzz: seed {seed}, {count} cases from {} tests: {same} agree, {} differ; the \
         reference's own output varies on {varying}, {timeouts} did not finish",
        sources.len(),
        differing.len()
    );
    if differing.is_empty() {
        return Ok(());
    }
    let named = differing
        .iter()
        .map(|(k, file, ..)| format!("{k} ({file})"));
    Err(format!(
        "mutant-fuzz: slean's output differs from the reference's in {} case(s) of seed {seed}: {}",
        differing.len(),
        named.collect::<Vec<_>>().join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR103: outputs compare up to the numbers of generated names, the toolchain's
    /// directory and backtraces, as Lean's test suite normalizes them, and not up to anything else.
    #[test]
    fn outputs_compare_up_to_lean_s_test_normalization() {
        let a = "f.lean:1:0: error: ?m.12 =?= ?_uniq.3 at _fvar.7 in /r/lib/lean/X.olean\n/r/bin/lean(+0x1) [0x2]";
        let b = "f.lean:1:0: error: ?m.5 =?= ?_uniq.40 at _fvar.2 in /s/lib/lean/X.olean";
        assert_eq!(normalize(a, Some("/r")), normalize(b, Some("/s")));
        assert_ne!(normalize("x.1 y", None), normalize("x.2 y", None));
        assert_eq!(
            drop_suffixes("a_uniq.3 _uniq.4.5 ?x.1"),
            "a_uniq.3 _uniq ?x"
        );
    }

    /// spec 040 FR103: case `k` of a seed is always the same edit.
    #[test]
    fn cases_are_reproducible_from_the_seed() {
        let text = "theorem t : True := by\n  trivial\n\nexample : 1 = 1 := rfl\n";
        let (a, b) = (
            mutate(text, &mut Rng::new(7, 3)),
            mutate(text, &mut Rng::new(7, 3)),
        );
        assert_eq!(a, b);
        let others: Vec<_> = (0..20)
            .map(|k| mutate(text, &mut Rng::new(7, k)).0)
            .collect();
        assert!(
            others.iter().any(|m| *m != a.0),
            "different cases, different edits"
        );
    }
}
