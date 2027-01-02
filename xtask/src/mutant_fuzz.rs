//! `cargo xtask mutant-fuzz`: slean's messages on malformed input against stock Lean's (spec 040
//! FR125). Each case is one of Lean's own tests with a random mistake, or two ([`mutate`]). It is run
//! as a file by the reference and by slean, or, with `--typed`, the test is opened in a language server
//! of each, the mistake typed into it and taken back. Exit codes and messages must agree once the
//! run-dependent parts are normalized the way Lean's test suite normalizes them (the numbers of
//! `?m.N`, `_uniq.N` and `_fvar.N`, the toolchain's directory, backtraces). Cases are reproducible from
//! the seed: case `k` of a seed is always the same mistake in the same file.

use crate::lsp_replay::{Lsp, file_uri};
use crate::util::{Args, jobs, par_map, repo_root};
use serde_json::Value;
use slean_base::random::Random;
use slean_oracle::asked::Cases;
use slean_oracle::process::{Exit, Spec};
use slean_oracle::room::{GIB, MIB};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  mutant-fuzz [--typed] [--slean BIN] [--reference BIN] [--src DIR] [--seed S] [--count N] [--jobs J]
              [--timeout SECS] [--keep DIR] [--show N]
      slean's messages on malformed input against stock Lean's (spec 040 FR125): N (1000) of Lean's
      tests (the `.lean` files of DIR that have a `.out.expected` and import nothing beyond Lean)
      with a random mistake: a token, a character or a command of another test inserted, spans,
      words, characters, lines or the end deleted, a character or a command doubled, lines
      swapped, a name or a number replaced, a line indented otherwise, a command given an
      attribute, a modifier or a block of its own. Each is run as a file by BIN and by the
      reference; with --typed the test is opened in a language server of both, the mistake typed
      into it and taken back. Exit codes and messages must agree up to Lean's test normalization
      (`?m.N`, `_uniq.N`, `_fvar.N`, toolchain directories, backtraces). Case k of seed S (1) is
      always the same mistake. Runs them all; writes each differing case's file and both outputs
      under --keep DIR, prints the first --show (20) with the line they differ at, and fails if any
      case differs, naming each, or if fewer than nine in ten were compared. One that only slean
      does not finish differs, and so does one where slean alone crashes, whatever the reference does.
      A case that the reference does not finish within five times SECS (20) and 3 GiB, on which it crashes, whose
      output from it changes when it is run again, or where a limit of heartbeats is reached at another
      place, is counted apart, and named. DIR is a checkout of Lean's sources, by default the oracle's,
      or a directory of tests; BIN defaults to target/slean-toolchain/bin/lean, the reference to stock
      Lean's.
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

/// What an edit puts behind a name: the names that the compiler, `match`, equations and proofs make of it.
const SUFFIXES: &[&str] = &[
    "._redArg",
    "._boxed",
    "._lam_0",
    "._closed_0",
    "._unsafe_rec",
    "._rarg",
    "._override",
    "._proof_1",
    "._sunfold",
    ".match_1",
    ".eq_1",
    ".eq_def",
    ".induct",
    ".rec",
    ".casesOn",
    ".noConfusion",
    ".mk",
];

/// The numbers an edit writes in place of another.
const NUMBERS: &[&str] = &[
    "0",
    "1",
    "4294967296",
    "9223372036854775808",
    "18446744073709551616",
    "18446744073709551617",
];

/// What an edit puts before a command and behind it.
const AROUND: &[(&str, &str)] = &[
    ("private ", ""),
    ("protected ", ""),
    ("noncomputable ", ""),
    ("partial ", ""),
    ("unsafe ", ""),
    ("meta ", ""),
    ("public ", ""),
    ("local ", ""),
    ("scoped ", ""),
    ("mutual\n", "\nend\n"),
    ("section\n", "\nend\n"),
    ("noncomputable section\n", "\nend\n"),
    ("namespace Foo\n", "\nend Foo\n"),
    ("open Nat in\n", ""),
    ("variable (n : Nat) in\n", ""),
    ("set_option pp.all true in\n", ""),
    ("set_option autoImplicit true in\n", ""),
    ("#guard_msgs in\n", ""),
    ("/-- text -/\n", ""),
    ("@[simp] ", ""),
    ("@[ext] ", ""),
    ("@[grind] ", ""),
    ("@[inline] ", ""),
    ("@[noinline] ", ""),
    ("@[macro_inline] ", ""),
    ("@[specialize] ", ""),
    ("@[reducible] ", ""),
    ("@[irreducible] ", ""),
    ("@[instance] ", ""),
    ("@[default_instance] ", ""),
    ("@[csimp] ", ""),
    ("@[elab_as_elim] ", ""),
    ("@[match_pattern] ", ""),
    ("@[export foo] ", ""),
    ("@[extern \"foo\"] ", ""),
    ("@[implemented_by foo] ", ""),
    ("@[deprecated foo (since := \"2026-01-01\")] ", ""),
];

/// Where the commands of `text` begin, by their look: at a line that starts with a letter, `@`, `#` or a comment.
fn commands(text: &str) -> Vec<usize> {
    let mut at = 0;
    let mut out = Vec::new();
    let mut in_comment = false;
    for line in text.split_inclusive('\n') {
        let first = line.chars().next();
        if !in_comment && first.is_some_and(|c| c.is_alphabetic() || "@#/".contains(c)) {
            out.push(at);
        }
        // (a comment's own lines are no commands; where it ends one begins or not, and either makes a mistake)
        in_comment = (in_comment || line.starts_with("/-")) && !line.contains("-/");
        at += line.len();
    }
    out
}

/// The names of `text` (`true`), or its numbers, as they lie in it.
fn words(text: &str, names: bool) -> Vec<std::ops::Range<usize>> {
    let part = |c: char| c.is_alphanumeric() || "_'.!?".contains(c);
    let mut out = Vec::new();
    let mut from = None;
    for (at, c) in text.char_indices().chain([(text.len(), ' ')]) {
        match (from, part(c)) {
            (None, true) => from = Some(at),
            (Some(start), false) => {
                let end = start + text[start..at].trim_end_matches(['.', '!', '?']).len();
                let digits = text[start..end].bytes().all(|b| b.is_ascii_digit());
                let name = text[start..].starts_with(|c: char| c.is_alphabetic());
                if end > start && if names { name } else { digits } {
                    out.push(start..end);
                }
                from = None;
            }
            _ => {}
        }
    }
    out
}

/// One of `all`, if there is one.
fn one<'a, T>(all: &'a [T], rng: &mut Random) -> Option<&'a T> {
    (!all.is_empty()).then(|| rng.pick(all))
}

/// `text` with a mistake in it, and what the mistake was. `other` is another of the tests.
pub(crate) fn mutate(text: &str, other: &str, rng: &mut Random) -> (String, String) {
    loop {
        // (two lines that are the same change nothing by changing places)
        if let Some(edit) = try_mutate(text, other, rng).filter(|(edited, _)| edited != text) {
            return edit;
        }
    }
}

/// [`mutate`]'s next try: none where `text` has nothing of what this kind of mistake is made in.
fn try_mutate(text: &str, other: &str, rng: &mut Random) -> Option<(String, String)> {
    // The place that an edit is made at: a character's, or the end.
    let places: Vec<usize> = text
        .char_indices()
        .map(|(at, _)| at)
        .chain([text.len()])
        .collect();
    let nth = rng.below(places.len());
    let pos = places[nth];
    let after = |n: usize| places[(nth + n).min(places.len() - 1)];
    // `text` with `new` in place of what's from `a` to `b`
    let with = |a: usize, b: usize, new: &str| format!("{}{new}{}", &text[..a], &text[b..]);
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let line = rng.below(lines.len().max(1));
    let line_at: usize = lines[..line].iter().map(|l| l.len()).sum();
    let commands_at = commands(text);
    // (a command with all up to the next one)
    let command = |at: &[usize], k: usize, text: &str| -> std::ops::Range<usize> {
        at[k]..at.get(k + 1).copied().unwrap_or(text.len())
    };
    Some(match rng.below(17) {
        0 => {
            let tok = one(TOKENS, rng)?;
            let sep = one(&[" ", "", " ", " \n"], rng)?;
            let new = format!("{sep}{tok}{sep}");
            (with(pos, pos, &new), format!("`{tok}` inserted at {pos}"))
        }
        1 => {
            let n = 1 + rng.below(7);
            (
                with(pos, after(n), ""),
                format!("{n} characters deleted at {pos}"),
            )
        }
        2 => {
            // The next word (a run of non-blanks) from `pos`.
            let start = pos + text[pos..].find(|c: char| !c.is_whitespace())?;
            let len = text[start..].find(char::is_whitespace);
            let end = len.map_or(text.len(), |n| start + n);
            (with(start, end, ""), format!("the word at {start} deleted"))
        }
        3 => {
            let (a, b) = (lines.get(line)?, lines.get(line + 1)?);
            let new = format!("{b}{a}");
            let what = format!("lines {} and {} swapped", line + 1, line + 2);
            (with(line_at, line_at + new.len(), &new), what)
        }
        4 => {
            let c = one(CHARS, rng)?;
            (
                with(pos, pos, &c.to_string()),
                format!("{c:?} inserted at {pos}"),
            )
        }
        5 => (
            with(pos, after(1), ""),
            format!("the character at {pos} deleted"),
        ),
        6 => {
            let c = &text[pos..after(1)];
            (with(pos, pos, c), format!("the character at {pos} doubled"))
        }
        7 => {
            let theirs = commands(other);
            let piece = command(
                &theirs,
                rng.below(theirs.len().max(1))
                    .min(theirs.len().checked_sub(1)?),
                other,
            );
            let at = *one(&commands_at, rng)?;
            (
                with(at, at, &other[piece]),
                format!("a command of another test put before {at}"),
            )
        }
        8 => {
            let k = rng.below(commands_at.len().max(1));
            let it = (k < commands_at.len()).then(|| command(&commands_at, k, text))?;
            let at = *one(&commands_at, rng)?;
            let what = format!("the command at {} written again at {at}", it.start);
            (with(at, at, &text[it]), what)
        }
        9 => {
            let names = words(text, true);
            let (a, b) = (one(&names, rng)?.clone(), one(&names, rng)?.clone());
            let what = format!(
                "`{}` written for `{}` at {}",
                &text[b.clone()],
                &text[a.clone()],
                a.start
            );
            (with(a.start, a.end, &text[b]), what)
        }
        10 => {
            let (a, suffix) = (one(&words(text, true), rng)?.clone(), one(SUFFIXES, rng)?);
            (
                with(a.end, a.end, suffix),
                format!(
                    "`{suffix}` put behind `{}` at {}",
                    &text[a.clone()],
                    a.start
                ),
            )
        }
        11 => {
            let (a, n) = (one(&words(text, false), rng)?.clone(), one(NUMBERS, rng)?);
            (
                with(a.start, a.end, n),
                format!("{n} written for {} at {}", &text[a.clone()], a.start),
            )
        }
        12 => {
            let l = lines.get(line)?;
            (
                with(line_at, line_at + l.len(), ""),
                format!("line {} deleted", line + 1),
            )
        }
        13 => (
            text[..pos].to_string(),
            format!("the end from {pos} deleted"),
        ),
        14 => {
            let l = lines.get(line).filter(|l| !l.trim().is_empty())?;
            let less = l.starts_with(' ') && rng.below(2) == 0;
            let what = if less { "less" } else { "more" };
            let new = if less { "" } else { " " };
            (
                with(line_at, line_at + usize::from(less), new),
                format!("line {} indented one {what}", line + 1),
            )
        }
        _ => {
            let k = rng.below(commands_at.len().max(1));
            let it = (k < commands_at.len()).then(|| command(&commands_at, k, text))?;
            let (before, behind) = one(AROUND, rng)?;
            let new = format!("{before}{}{behind}", &text[it.clone()]);
            (
                with(it.start, it.end, &new),
                format!("`{}` put to the command at {}", before.trim(), it.start),
            )
        }
    })
}

/// `out` normalized: the numbers of generated names by their first use ([`Names`]), the toolchain's directory written `SYSROOT`,
/// and without the stacks of panics.
fn normalize(out: &str, sysroot: Option<&str>) -> String {
    let mut lines = Vec::new();
    let mut names = Names::default();
    for line in slean_oracle::normalize::without_backtraces(out).lines() {
        let line = match sysroot {
            Some(s) => line.replace(&format!("{s}/"), "SYSROOT/"),
            None => line.to_string(),
        };
        // (`F.lean:3:4: error: …`)
        let begins = line.split_once(".lean:");
        if begins.is_some_and(|(_, at)| at.starts_with(|c: char| c.is_ascii_digit())) {
            names = Names::default();
        }
        lines.push(names.renumber(&line));
    }
    lines.join("\n")
}

/// The generated names of one message or answer, in the order of their first use. What number `?m.12` or `_uniq.4.5` has isn't Lean's to
/// say (its test suite drops them), but whether two places have the same one is.
#[derive(Default)]
pub struct Names(Vec<String>);

impl Names {
    /// `s` with `?x.12`, `?_x.3`, `_uniq.4.5` and `_fvar.7` as `?x.K`, … where the name is the message's `K`th. (`_uniq` behind a letter,
    /// too: an item of a completion list names a variable `x_uniq.52`.)
    pub fn renumber(&mut self, s: &str) -> String {
        let c: Vec<char> = s.chars().collect();
        let mut out = String::with_capacity(s.len());
        let mut i = 0;
        while i < c.len() {
            // A name that a number may follow: `?` and a word, or `_uniq` / `_fvar`.
            let start = i;
            let is_word = |c: char| c.is_alphanumeric() || c == '_';
            let word_end = |mut j: usize| {
                while j < c.len() && is_word(c[j]) {
                    j += 1;
                }
                j
            };
            let name_end = if c[i] == '?' && i + 1 < c.len() && is_word(c[i + 1]) {
                Some(word_end(i + 1))
            } else if c[i] == '_' {
                let j = word_end(i + 1);
                let w: String = c[i..j].iter().collect();
                let begins = i == 0 || !is_word(c[i - 1]);
                (w == "_uniq" || begins && w == "_fvar").then_some(j)
            } else {
                None
            };
            if let Some(j) = name_end
                && j + 1 < c.len()
                && c[j] == '.'
                && c[j + 1].is_ascii_digit()
            {
                let mut k = j;
                while k + 1 < c.len() && c[k] == '.' && c[k + 1].is_ascii_digit() {
                    k += 1;
                    while k < c.len() && c[k].is_ascii_digit() {
                        k += 1;
                    }
                }
                let name: String = c[start..k].iter().collect();
                let at = self.0.iter().position(|n| *n == name);
                let at = at.unwrap_or_else(|| {
                    self.0.push(name);
                    self.0.len() - 1
                });
                out.extend(&c[start..j]);
                out += &format!(".{}", at + 1);
                i = k;
                continue;
            }
            out.push(c[i]);
            i += 1;
        }
        out
    }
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
            let text = slean_oracle::differences::without_what_it_shows(&name, &text);
            out.push((name, text));
        }
    }
    Ok(out)
}

/// How a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    /// By itself, with this exit code; a server's file, once nothing is left to do.
    Code(i32),
    /// By a crash: a signal, a panic that ends the process, or, in the server, the end of the process that has the file.
    Crash,
    /// Not: the time was over, or it held more memory than it may.
    Never,
}

/// What a run says: how it ended, and its messages.
type Ran = (End, String);

fn never() -> Ran {
    (End::Never, "it did not finish".to_string())
}

/// What a run says that was ended for the memory it held.
fn too_much() -> Ran {
    (End::Never, "it held more memory than it may".to_string())
}

/// A `lean`, and the memory in KiB that one run of it may hold: a mistake in a number asks for a list of 2^32 elements.
struct Side {
    bin: PathBuf,
    memory: u64,
}

impl Side {
    fn sysroot(&self) -> Option<String> {
        let dir = self.bin.parent().and_then(Path::parent);
        dir.map(|d| d.display().to_string())
    }

    /// What it says of `file` in `dir` with these options, on its output and its standard error.
    fn run(
        &self,
        dir: &Path,
        file: &str,
        options: &[String],
        timeout: Duration,
    ) -> Result<Ran, String> {
        let mut spec = slean_oracle::toolchain::clean_env(Spec::new(&self.bin, dir))
            .args(options)
            .arg(file)
            .env("LEAN_BACKTRACE", "0")
            .env("SLEAN_INTERNAL_NO_SESSION_SERVER", "1")
            // Its proofs are neither served from this user's proof-term cache nor stored in it.
            .env("SLEAN_PROOF_CACHE", "0")
            .timeout(timeout);
        spec.max_rss_kb = self.memory;
        let files = ["out", "err"].map(|name| dir.join(name));
        let ran = slean_oracle::process::run_split(&spec, &files[0], &files[1])?;
        let mut text = Vec::new();
        for file in &files {
            text.extend(std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?);
        }
        let text = String::from_utf8_lossy(&text);
        let panicked = text.contains("INTERNAL PANIC") || text.contains("slean: Rust panic");
        let end = match ran.exit {
            // (Nobody kills itself: the machine had no memory left.)
            Exit::Timeout | Exit::Deadlock | Exit::Signal(9) => return Ok(never()),
            Exit::Memory => return Ok(too_much()),
            Exit::Code(code) if !panicked && !ran.crashed => End::Code(code),
            Exit::Code(_) | Exit::Signal(_) => End::Crash,
        };
        Ok((end, normalize(&text, self.sysroot().as_deref())))
    }

    /// What its language server says of `file` in `dir` as `versions` of it are typed one after the other: of each, once nothing is
    /// left to do; the first is only waited for if `waits`, else the second comes while it's worked on.
    fn typed(
        &self,
        dir: &Path,
        file: &str,
        options: &[String],
        (versions, waits): (&[&str], bool),
        timeout: Duration,
    ) -> Result<Ran, String> {
        let uri = file_uri(&dir.join(file));
        let env = [("SLEAN_PROOF_CACHE", "0"), ("LEAN_BACKTRACE", "0")];
        let env = env.map(|(k, v)| (k.to_string(), v.to_string()));
        // (What its processes say as they end: the server itself tells a client only that the file's process has ended.)
        let log = dir.join("server.err");
        let mut lsp = Lsp::start(&self.bin, options, dir, &env, Some(&log))?;
        let (sysroot, mut said) = (self.sysroot(), String::new());
        let mut go = |lsp: &mut Lsp| {
            lsp.initialize(dir, timeout)?;
            for (n, text) in (1..).zip(versions) {
                lsp.send_version(&uri, n, text)?;
                if n > 1 || waits {
                    let (_, all) = lsp.processed(&uri, n, Instant::now(), timeout)?;
                    said += &messages(n, &all, sysroot.as_deref());
                }
            }
            Ok::<(), String>(())
        };
        let (ended, held_too_much) = self.within_memory(lsp.id(), || go(&mut lsp));
        Ok(match ended {
            Ok(()) => {
                lsp.stop();
                (End::Code(0), said)
            }
            Err(why) => {
                end(lsp);
                match why == Lsp::TIMED_OUT {
                    _ if held_too_much => too_much(),
                    true => never(),
                    false => {
                        let last = std::fs::read(&log).unwrap_or_default();
                        let last = String::from_utf8_lossy(&last);
                        let none_left = last.lines().find(|l| l.starts_with(OUT_OF_MEMORY));
                        (End::Crash, said + &why + none_left.unwrap_or_default())
                    }
                }
            }
        })
    }

    /// `f`'s result, and whether the server `pid` or a process that it started was ended meanwhile for the memory it held.
    fn within_memory<R>(&self, pid: u32, f: impl FnOnce() -> R) -> (R, bool) {
        let (done, too_much) = (AtomicBool::new(false), AtomicBool::new(false));
        let r = slean_base::sync::scope(|s| {
            s.spawn(|| {
                while !done.load(Relaxed) {
                    let held = slean_oracle::workers::family_rss_kb(pid as i32);
                    if held.is_some_and(|kib| kib > self.memory) && !too_much.swap(true, Relaxed) {
                        started_by(pid).into_iter().for_each(kill);
                    }
                    std::thread::sleep(Duration::from_millis(200));
                }
            });
            let r = f();
            done.store(true, Relaxed);
            r
        });
        (r, too_much.into_inner())
    }
}

/// The processes that `pid` started.
fn started_by(pid: u32) -> Vec<i32> {
    let mut all = slean_oracle::tree::children_by_parent();
    all.remove(&(pid as i32)).unwrap_or_default()
}

fn kill(pid: i32) {
    #[cfg(unix)]
    {
        let pid = nix::unistd::Pid::from_raw(pid);
        let _ = nix::sys::signal::kill(pid, nix::sys::signal::Signal::SIGKILL);
    }
}

/// Ends a server and what it started, which may never come to read that it's asked to.
fn end(mut lsp: Lsp) {
    let started = started_by(lsp.id());
    lsp.kill();
    started.into_iter().for_each(kill);
}

/// The messages that a server published of version `n`, in the order of their places: in which order it finds them is as the tasks end.
fn messages(n: u64, all: &Value, sysroot: Option<&str>) -> String {
    let severity = |m: &Value| match m["severity"].as_u64() {
        Some(1) => "error",
        Some(2) => "warning",
        _ => "information",
    };
    let place = |m: &Value| {
        let at = |end: &str, what: &str| m["range"][end][what].as_u64().unwrap_or(u64::MAX);
        let (start, stop) = ("start", "end");
        let start = (at(start, "line"), at(start, "character"));
        (start, (at(stop, "line"), at(stop, "character")))
    };
    let of = |m: &Value| {
        let text = normalize(m["message"].as_str().unwrap_or_default(), sysroot);
        (place(m), format!("{}: {text}", severity(m)))
    };
    let mut all: Vec<_> = all.as_array().into_iter().flatten().map(of).collect();
    all.sort();
    let shown = all
        .iter()
        .map(|(((l, c), (m, d)), text)| format!("{l}:{c}-{m}:{d}: {text}\n"));
    format!("version {n}:\n{}", shown.collect::<String>())
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Same,
    /// The reference did not finish it, and slean didn't crash on it, or said that there's no memory for what the reference held too much for.
    Unfinished,
    /// The reference crashed on it, so that it has no answer: whatever slean did. With the last that was heard of it.
    Crashed(String),
    /// The reference run again on the case gave another output.
    Varies,
    /// One of them came to a limit of heartbeats where the other didn't, or elsewhere (spec 001 FR5: they aren't counted alike).
    Heartbeats {
        only_slean: bool,
    },
    Different {
        reference: Ran,
        slean: Ran,
    },
    /// They differ in what is [`KNOWN`] of this file, or by the [`KNOWN_LINES`] of this edit, and in nothing else.
    Known,
}

/// Whether a message begins with this line: its place, then what it is.
fn begins_a_message(line: &str) -> bool {
    let mut parts = line.split(": ");
    let place = parts.next().unwrap_or_default();
    let kind = parts.next().unwrap_or_default();
    place.ends_with(|c: char| c.is_ascii_digit())
        && ["error", "warning", "info"]
            .iter()
            .any(|k| kind.starts_with(k))
}

/// Whether what a server says of another version of the file begins with this line.
fn begins_a_version(line: &str) -> bool {
    let n = line
        .strip_prefix("version ")
        .and_then(|l| l.strip_suffix(':'));
    n.is_some_and(|n| n.parse::<u64>().is_ok())
}

/// The messages of a run, each with all its lines, and the line that a version begins with by itself.
fn whole_messages(said: &str) -> Vec<Vec<&str>> {
    let mut all: Vec<Vec<&str>> = Vec::new();
    for line in said.lines() {
        match all.last_mut() {
            Some(last)
                if !begins_a_message(line)
                    && !begins_a_version(line)
                    && !begins_a_version(last[0]) =>
            {
                last.push(line)
            }
            _ => all.push(vec![line]),
        }
    }
    all
}

/// Whether a server said it, of a version of the file.
fn said_by_a_server(ran: &Ran) -> bool {
    ran.1.lines().next().is_some_and(begins_a_version)
}

/// Whether `reference` and `slean` say the same, but for how much of a limit of heartbeats was used up: where they differ first, one side
/// comes to a limit and the other to none there, or both to one, each in its own words. What comes behind a limit may differ then, too:
/// a declaration is there on one side alone. But where both sides come to a limit at one place, a message more or less above it is a
/// difference like any other. A panic is no such thing.
fn a_limit_apart(reference: &Ran, slean: &Ran) -> bool {
    if slean.1.contains("PANIC") {
        return false;
    }
    let [mut a, mut b] = [&reference.1, &slean.1].map(|said| whole_messages(said));
    let alike =
        |a: &[Vec<&str>], b: &[Vec<&str>]| a.iter().zip(b).take_while(|(a, b)| a == b).count();
    let mut first = alike(&a, &b);
    // (What `#eval` and `#reduce` say has no place, so it's among the lines of the message before: it's one by itself where the other side ends. A server
    // says the place of each.)
    if !said_by_a_server(reference)
        && let (Some(x), Some(y)) = (a.get(first), b.get(first))
    {
        let same = x.iter().zip(y).take_while(|(x, y)| x == y).count();
        if same > 0 && same == x.len().min(y.len()) {
            for all in [&mut a, &mut b] {
                let rest = all[first].split_off(same);
                if !rest.is_empty() {
                    all.insert(first + 1, rest);
                }
            }
            first = alike(&a, &b);
        }
    }
    let place = |m: &Vec<&str>| m[0].split(": ").next().unwrap_or_default().to_string();
    let is_a_limit = |m: &Vec<&str>| {
        m.iter()
            .any(|l| slean_oracle::deferred::is_a_limit_reached(l))
    };
    // How many messages one side has above a limit, all at its place. (A term that a tactic had to find is told of, then what ended the tactic.)
    let above = |all: &[Vec<&str>]| {
        let here = all
            .iter()
            .skip(first)
            .take_while(|m| place(m) == place(&all[first]));
        here.enumerate()
            .find(|(_, m)| is_a_limit(m))
            .map(|(n, _)| n)
    };
    // Whether the other side comes to a limit at that place, too, if it's further down.
    let as_well = |all: &[Vec<&str>], other: &[Vec<&str>]| {
        let mut below = other.iter().skip(first);
        below.any(|m| is_a_limit(m) && place(m) == place(&all[first]))
    };
    match (above(&a), above(&b)) {
        (Some(m), Some(n)) => m == 0 && n == 0,
        (Some(_), None) => !as_well(&a, &b),
        (None, Some(_)) => !as_well(&b, &a),
        (None, None) => false,
    }
}

/// `line` of what `diagnostics` tells, without its numbers: how often something was unfolded, or tried.
fn without_counts(line: &str) -> String {
    let counts = ["↦ ", "succeeded: ", "(max: ", "num: "];
    let mut out = line.to_string();
    for before in counts
        .iter()
        .filter(|_| line.contains("[") && line.contains("]"))
    {
        if let Some((a, b)) = line.split_once(before) {
            let after = b.trim_start_matches(|c: char| c.is_ascii_digit());
            let old = &line[a.len()..line.len() - after.len()];
            out = out.replacen(old, &format!("{before}N"), 1);
        }
    }
    out
}

/// Whether `reference` and `slean` say the same, but for how far each came before a limit of heartbeats that ended both: `diagnostics` tells how
/// often something was unfolded until then. Each message that differs does so in those numbers alone, and tells of the limit itself, or the one
/// right behind it does.
fn counted_up_to_a_limit(reference: &Ran, slean: &Ran) -> bool {
    if reference.0 != slean.0 || reference.1 == slean.1 {
        return false;
    }
    let [a, b] = [&reference.1, &slean.1].map(|said| whole_messages(said));
    let limit = |all: &[Vec<&str>], i: usize| {
        let mut lines = all.iter().skip(i).take(2).flatten();
        lines.any(|l| slean_oracle::deferred::is_a_limit_reached(l))
    };
    let same = |(i, (x, y)): (usize, (&Vec<&str>, &Vec<&str>))| {
        let but_for_counts = |(x, y): (&&str, &&str)| without_counts(x) == without_counts(y);
        x == y
            || x.len() == y.len()
                && x.iter().zip(y).all(but_for_counts)
                && limit(&a, i)
                && limit(&b, i)
    };
    a.len() == b.len() && a.iter().zip(&b).enumerate().all(same)
}

/// Whether `reference` and `slean` say the same, but for limits of heartbeats, in the file's one version or in each that a server was given: what
/// comes behind a limit doesn't count in that version, but in the next it does.
fn limits_apart(reference: &Ran, slean: &Ran) -> bool {
    let versions = |(end, said): &Ran| {
        let mut all: Vec<Ran> = vec![(*end, String::new())];
        for line in said.split_inclusive('\n') {
            if begins_a_version(line.trim_end()) && !all[all.len() - 1].1.is_empty() {
                all.push((*end, String::new()));
            }
            all.last_mut().unwrap().1 += line;
        }
        all
    };
    let (a, b) = (versions(reference), versions(slean));
    let apart = |(a, b): (&Ran, &Ran)| a == b || a_limit_apart(a, b) || counted_up_to_a_limit(a, b);
    a.len() == b.len() && a.iter().zip(&b).all(apart)
}

/// The last line of what a run says that isn't empty.
fn last_line(said: &str) -> String {
    let last = said.lines().rfind(|l| !l.trim().is_empty());
    last.unwrap_or("nothing was heard of it").to_string()
}

/// How a process of either side ends that finds no memory.
const OUT_OF_MEMORY: &str = "INTERNAL PANIC: out of memory";

/// The mistakes in a test's file that slean is known not to come to the end of in five times the time in which the reference does. Any other file or mistake is not excused, nor anything else
/// that slean does with this one.
const KNOWN: &[(&str, &str)] = &[
    // Difference-Approved: coordinator, Dec 26 2026. 2^32 steps in an `#eval`: as a file 18 s where stock Lean takes 13, but in the editor's server
    // many times that (as in 1.22.0). The entry goes with the repair.
    ("string_imp.lean", "4294967296 written for 10 at 114"),
    // Difference-Approved: coordinator, Dec 28 2026. The same, of `Substring.Raw.dropRight`: each step reads a text, and in the editor each read is told
    // to the server (0.08 µs a step). Stock Lean is through after 8.6 s; as a file both take 8.
    (
        "string_imp2.lean",
        "4294967296 written for 4 at 1849; '\\t' inserted at 176",
    ),
    // Difference-Approved: coordinator, Dec 28 2026. A definition by recursion on a number of 100,000 or more, unfolded until the heartbeats end it: since
    // `b70aff832e` most of the time goes into reading the local context's variables again for each question (perf-meta). Stock Lean and 1.25.0 end after 20 s.
    // The entries go with the repair.
    ("4673.lean", "18446744073709551617 written for 0 at 337"),
    ("4673.lean", "4294967296 written for 0 at 337"),
];

/// Lines that slean says beyond the reference's on one edit of one test, and that are known: the test's file, a part of its text that only that edit
/// has, each line and how often it's there. Another edit of the file is not excused, nor any other line, nor one of these more or less often. In an
/// editor's server a message begins with its range and no file, a line higher: ` error: …` stands for both.
const KNOWN_LINES: &[(&str, &str, &[(&str, usize)])] = &[
    // Difference-Approved: coordinator, Dec 26 2026. A `match` that isn't ended leaves metavariables in a definition's equation: Lean 4.33.1 to 4.36.0
    // panic for each question about one, twelve times here, and slean sixteen times. The messages are the same. (As in 1.20.0.)
    (
        "james1.lean",
        "match h:Q.F.force with.eq_def",
        &[(
            "PANIC at Lean.MetavarContext.getDecl Lean.MetavarContext:482:17: unknown metavariable _uniq.1",
            4,
        )],
    ),
    // Difference-Approved: coordinator, Dec 26 2026. Where an instance has a universe level of its own, `grind` fails here with an error of its own on a
    // goal that Lean 4.33.1 to 4.35.0 prove. (As in 1.20.0; tactics has it.) The entry goes with the repair.
    (
        "grind_ground_pat_issue.lean",
        "class LinearOrder (α : Tpe) extends",
        &[
            (
                " error: internal `grind` error, term has not been internalized",
                1,
            ),
            ("  abs a", 1),
        ],
    ),
];

/// Whether slean says what the reference does, line for line, and beyond that only the lines that are known of this edit, `text`, of `file`.
fn has_known_lines(file: &str, text: &str, reference: &Ran, slean: &Ran) -> bool {
    let known = |(f, part, more): &(&str, &str, &[(&str, usize)])| {
        let mut left: Vec<(&str, usize)> = more.to_vec();
        let mut expected = reference.1.lines().peekable();
        for line in slean.1.lines() {
            if expected.peek() == Some(&line) {
                expected.next();
                continue;
            }
            let is = |says: &str| match says.starts_with(" error: ") {
                true => begins_a_message(line) && line.ends_with(says),
                false => line == says,
            };
            match left.iter_mut().find(|(says, n)| *n > 0 && is(says)) {
                Some((_, n)) => *n -= 1,
                None => return false,
            }
        }
        *f == file
            && text.contains(part)
            && reference.0 == slean.0
            && matches!(slean.0, End::Code(_))
            && expected.next().is_none()
            && left.iter().all(|(_, n)| *n == 0)
    };
    KNOWN_LINES.iter().any(known)
}

/// Whether slean's answer to the mistake `edit` in `file` differs from the reference's in what is [`KNOWN`] of it, and in nothing else.
fn is_known(file: &str, edit: &str, reference: &Ran, slean: &Ran) -> bool {
    KNOWN.contains(&(file, edit)) && matches!(reference.0, End::Code(_)) && *slean == never()
}

/// The verdict on a case, `timeout` what a run usually needs at most. The reference has five times that, as on a busy machine, and what it finishes slean
/// has to finish, in five times what it took the reference (or `timeout`, if that's more). Nothing excuses a crash of slean's but the reference's own, or
/// that it was ended for its memory where slean finds none.
///
/// (Until Dec 28 only slean was asked again with more time. Two cases that take the reference some 20 s had been wrong with a release's random number;
/// with the repair they were left out in every second run, so that no run could say that they were right, spec 004 FR93.)
fn compare(
    timeout: Duration,
    reference: impl Fn(Duration) -> Result<Ran, String>,
    slean: impl Fn(Duration) -> Result<Ran, String>,
) -> Result<Verdict, String> {
    let started = Instant::now();
    let mut a = reference(timeout * 5)?;
    let b = match a.0 {
        // (whether it crashes there)
        End::Never => slean(timeout)?,
        _ => slean(started.elapsed().max(timeout) * 5)?,
    };
    // A crash of slean's where the reference didn't finish: the reference is asked once more, for its server can stand still where it ends by the same panic (once in 30,000 cases, Jan 1,
    // 2027). (And 2^64 spaces of an indentation take its memory at 6 MB a second.)
    if a == never() && b.0 == End::Crash {
        let more = if b.1.contains(OUT_OF_MEMORY) { 30 } else { 5 };
        a = reference(timeout * more)?;
    }
    if a == b && a.0 != End::Never {
        return Ok(Verdict::Same);
    }
    let excused = match (a.0, b.0) {
        // (A list of 2^64 elements: slean says so before it makes the first, where stock Lean goes on until it's out of memory.)
        (End::Never, End::Crash) if a == too_much() && b.1.contains(OUT_OF_MEMORY) => {
            Some(Verdict::Unfinished)
        }
        (End::Never, End::Crash) | (End::Code(_), End::Crash | End::Never) => None,
        (End::Never, _) => Some(Verdict::Unfinished),
        (End::Crash, _) => Some(Verdict::Crashed(last_line(&a.1))),
        _ => match reference(timeout * 5)? {
            // (What it said the first time is its answer where it doesn't come to its end now: it's only slower.)
            other if other.0 != End::Never && other != a => Some(Verdict::Varies),
            _ if matches!(b.0, End::Code(_)) && limits_apart(&a, &b) => {
                let limit =
                    |said: &str| said.lines().any(slean_oracle::deferred::is_a_limit_reached);
                let only_slean = limit(&b.1) && !limit(&a.1);
                Some(Verdict::Heartbeats { only_slean })
            }
            _ => None,
        },
    };
    Ok(excused.unwrap_or(Verdict::Different {
        reference: a,
        slean: b,
    }))
}

/// One case: the test, the mistake in it, and what the mistake is.
struct Case {
    file: String,
    text: String,
    mutant: String,
    edit: String,
    /// Whether an editor's server is done with the test before the mistake comes.
    waits: bool,
}

/// Whether something in `text` sleeps, so that what's said may go by who wakes first. (Lean's `task_test_io.lean` has three tasks that sleep one,
/// two and three milliseconds, and says which was first. Dec 26: beside 170 others stock Lean itself named another one in 5 runs of 200,
/// and slean in 40.) Such a case is asked again where the two differ, five times in all.
fn goes_by_the_clock(text: &str) -> bool {
    ["dbgSleep", "IO.sleep"].iter().any(|s| text.contains(s))
}

/// `first`, what comparing the two on `text` came to; but where they said something else, both to their end, and it may go by the clock, they're
/// asked again, up to four times, until they agree. (Nothing excuses a crash of slean's, nor that it doesn't come to an end: one that comes now
/// and then is one all the same.)
fn again_by_the_clock(
    text: &str,
    first: Verdict,
    ask: impl Fn() -> Result<Verdict, String>,
) -> Result<Verdict, String> {
    let mut answer = first;
    for _ in 0..4 {
        let both_ended =
            matches!(&answer, Verdict::Different { slean, .. } if matches!(slean.0, End::Code(_)));
        if !both_ended || !goes_by_the_clock(text) {
            break;
        }
        answer = match ask()? {
            Verdict::Same => Verdict::Varies,
            other => other,
        };
    }
    Ok(answer)
}

/// How many heartbeats both sides are given to say it once more ([`again_with_more_heartbeats`]): twenty times as many as they have by themselves.
const MANY_HEARTBEATS: u64 = 20 * 200_000;

/// `first`, what comparing the two came to; but where they said something else, both to their end, `with_many` compares them with [`MANY_HEARTBEATS`]. If
/// they say the same then, a limit of heartbeats alone was in the way: it ends stock Lean's search, say, before that comes to `simp`'s limit of steps, and
/// slean's behind it (spec 001 FR5: they aren't counted alike). Any other answer leaves the first one as it is. (A command that says itself how many it wants
/// has as many as before.)
///
/// Not everybody says that a limit was reached: Lean 4.35's `grind?` gives up on what it was about to suggest, and that's all. So where neither side tells
/// of one, they're compared `as_it_is` once more first, and what they say has to be the same as before on each side. (Else a difference that only comes now
/// and then would be taken for a limit's.)
fn again_with_more_heartbeats(
    first: Verdict,
    as_it_is: impl FnOnce() -> Result<Verdict, String>,
    with_many: impl FnOnce() -> Result<Verdict, String>,
) -> Result<Verdict, String> {
    let Verdict::Different { reference, slean } = &first else {
        return Ok(first);
    };
    let limit = |said: &Ran| {
        let mut lines = said.1.lines();
        lines.any(slean_oracle::deferred::is_a_limit_reached)
    };
    let ended = |said: &Ran| matches!(said.0, End::Code(_));
    if !ended(reference) || !ended(slean) || slean.1.contains("PANIC") {
        return Ok(first);
    }
    let only_slean = !limit(reference) && limit(slean);
    let is_told_of = limit(reference) || only_slean;
    Ok(
        match (is_told_of || as_it_is()? == first) && with_many()? == Verdict::Same {
            true => Verdict::Heartbeats { only_slean },
            false => first,
        },
    )
}

/// Case `k` of `seed`.
fn case(sources: &[(String, String)], seed: u64, k: u64) -> Case {
    let mut rng = Random::of_case(seed, k);
    let (file, text) = &sources[rng.below(sources.len())];
    let (_, other) = &sources[rng.below(sources.len())];
    let (mut mutant, mut edit) = mutate(text, other, &mut rng);
    if rng.below(10) < 3 {
        let (m, e) = mutate(&mutant, other, &mut rng);
        (mutant, edit) = (m, format!("{edit}; {e}"));
    }
    Case {
        file: file.clone(),
        text: text.clone(),
        mutant,
        edit,
        waits: rng.below(2) == 0,
    }
}

impl Case {
    /// What it's called in each run with the same numbers (spec 004 FR93), as case `k`.
    fn name(&self, k: usize) -> String {
        format!("{} {k}", self.file)
    }
}

/// What `cases` ask, of `lean` or `typed` into the editor's server.
fn asked(cases: &[Case], typed: bool) -> Cases {
    let mut key = slean_oracle::hash::KeyBuilder::new("mutant-fuzz");
    key.u64(typed.into());
    for c in cases {
        key.str(&c.file).str(&c.mutant);
        if typed {
            key.str(&c.text).u64(c.waits.into());
        }
    }
    Cases::new(key.finish())
}

/// A case that differs, with what each side said, and where it is kept.
struct Differs {
    said: [String; 2],
    kept: Option<PathBuf>,
}

/// Fails where too little was `compared`, of `all` that there are of `what`: a check that compares nothing finds nothing.
pub(crate) fn enough(compared: usize, all: usize, what: &str) -> Result<(), String> {
    if compared * 10 >= all * 9 {
        return Ok(());
    }
    Err(format!(
        "only {compared} of {all} {what} were compared: fewer than nine in ten"
    ))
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
    args.check(&[&valued[..], &["typed"]].concat())?;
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
    let reference = crate::util::stock_program(args.value("reference"), "lean")?;
    let sides = [(reference, 3 * GIB), (slean, 6 * GIB)].map(|(bin, memory)| Side {
        bin,
        memory: memory >> 10,
    });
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
    let (seed, count) = (num("seed", 1)?, num("count", 1000)?);
    let timeout = Duration::from_secs(num("timeout", 20)?);
    let show = num("show", 20)? as usize;
    let keep = args.value("keep").map(PathBuf::from);
    let typed = args.has("typed");
    let sources = candidates(&src)?;
    if sources.is_empty() {
        return Err(format!(
            "{}: no test with an expected output",
            src.display()
        ));
    }
    let scratch = std::env::temp_dir().join(format!("slean-mutant-fuzz-{}", std::process::id()));
    let cases: Vec<Case> = (0..count).map(|k| case(&sources, seed, k)).collect();
    let numbered: Vec<(usize, &Case)> = cases.iter().enumerate().collect();
    let mut said = asked(&cases, typed);
    // (a server and its process for the file beside each other)
    let each = if typed { 1800 * MIB } else { 1200 * MIB };
    let verdicts = par_map(&numbered, jobs(&args, each), |&(k, c)| {
        let dir = scratch.join(format!("{k}"));
        let on_disk = if typed { &c.text } else { &c.mutant };
        let written =
            std::fs::create_dir_all(&dir).and_then(|()| std::fs::write(dir.join(&c.file), on_disk));
        written.map_err(|e| format!("{}: {e}", dir.join(&c.file).display()))?;
        let says = |side: &Side, options: &[String], t: Duration| match typed {
            true => {
                let versions = [&*c.text, &*c.mutant, &*c.text];
                side.typed(&dir, &c.file, options, (&versions, c.waits), t)
            }
            false => side.run(&dir, &c.file, options, t),
        };
        let ask = |options: &[String], timeout: Duration| {
            let [reference, slean] = &sides;
            let by = |side, t| says(side, options, t);
            compare(timeout, |t| by(reference, t), |t| by(slean, t))
        };
        let as_it_is = || ask(&[], timeout);
        let more = [format!("-DmaxHeartbeats={MANY_HEARTBEATS}")];
        // (they take their time, and hardly any case comes so far)
        let with_many = || ask(&more, timeout * 10);
        let first = again_by_the_clock(&c.mutant, as_it_is()?, as_it_is)?;
        let verdict = match again_with_more_heartbeats(first, as_it_is, with_many)? {
            Verdict::Different { reference, slean }
                if is_known(&c.file, &c.edit, &reference, &slean)
                    || has_known_lines(&c.file, &c.mutant, &reference, &slean) =>
            {
                Verdict::Known
            }
            v => v,
        };
        let _ = std::fs::remove_dir_all(&dir);
        let Verdict::Different { reference, slean } = &verdict else {
            return Ok((verdict, None));
        };
        let said = [reference, slean].map(|(end, out)| format!("{end:?}\n{out}\n"));
        let kept = keep.as_ref().map(|keep| keep.join(format!("{seed}-{k}")));
        if let Some(d) = &kept {
            let files = [c.file.as_str(), "reference.out", "slean.out"];
            let texts = [&c.mutant, &said[0], &said[1]];
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            for (f, text) in files.into_iter().zip(texts) {
                std::fs::write(d.join(f), text).map_err(|e| format!("{}: {e}", d.display()))?;
            }
        }
        Ok((verdict, Some(Differs { said, kept })))
    });
    let _ = std::fs::remove_dir_all(&scratch);
    let verdicts = verdicts.into_iter().collect::<Result<Vec<_>, String>>()?;
    let count_of = |is: fn(&Verdict) -> bool| verdicts.iter().filter(|(v, _)| is(v)).count();
    let same = count_of(|v| *v == Verdict::Same);
    let varying = count_of(|v| *v == Verdict::Varies);
    let unfinished = count_of(|v| *v == Verdict::Unfinished);
    let crashed = count_of(|v| matches!(v, Verdict::Crashed(_)));
    let limits = count_of(|v| matches!(v, Verdict::Heartbeats { .. }));
    let of_case = numbered.iter().zip(&verdicts);
    for ((k, c), (verdict, _)) in of_case.clone() {
        let why = match verdict {
            Verdict::Same | Verdict::Different { .. } => continue,
            Verdict::Unfinished => "the reference did not finish it",
            Verdict::Crashed(last) => &format!("the reference crashed: {last}"),
            Verdict::Varies => {
                "the reference says something else each time, or who comes first goes by the clock"
            }
            Verdict::Heartbeats { only_slean: true } => "only slean comes to a limit of heartbeats",
            Verdict::Heartbeats { .. } => "a limit of heartbeats is reached elsewhere",
            Verdict::Known => {
                "slean does something else, which is known of this file (`KNOWN`, `KNOWN_LINES`)"
            }
        };
        println!("not compared: case {k}, {}, {}: {why}", c.file, c.edit);
        if *verdict != Verdict::Known {
            said.left_out.insert(c.name(*k), why.to_string());
        }
    }
    let differing = of_case.filter_map(|((k, c), (_, d))| Some((k, c, d.as_ref()?)));
    let differing: Vec<(&usize, &&Case, &Differs)> = differing.collect();
    (said.wrong).extend(differing.iter().map(|(k, c, _)| c.name(**k)));
    for (k, c, d) in differing.iter().take(show) {
        let [r, s] = d.said.each_ref().map(|s| s.lines().collect::<Vec<_>>());
        let first = r.iter().zip(&s).take_while(|(a, b)| a == b).count();
        let kept = d
            .kept
            .as_ref()
            .map(|d| format!(" (kept in {})", d.display()));
        println!(
            "DIFFERENT: case {k}, {}, {}{}\n  reference: {}\n  slean:     {}",
            c.file,
            c.edit,
            kept.unwrap_or_default(),
            r.get(first).copied().unwrap_or("<end>"),
            s.get(first).copied().unwrap_or("<end>")
        );
    }
    println!("{}", said.line());
    println!(
        "mutant-fuzz: seed {seed}, {count} cases from {} tests{}: {same} agree, {} differ, {limits} \
         come to a limit of heartbeats at another place; the reference's own output varies on \
         {varying}, {unfinished} it did not finish, and on {crashed} it crashed",
        sources.len(),
        if typed {
            ", typed into the editor's server"
        } else {
            ""
        },
        differing.len()
    );
    if differing.is_empty() {
        return enough(same, cases.len(), "cases").map_err(|e| format!("mutant-fuzz: {e}"));
    }
    let named = differing
        .iter()
        .map(|(k, c, _)| format!("{k} ({})", c.file));
    Err(format!(
        "mutant-fuzz: slean's output differs from the reference's in {} case(s) of seed {seed}: {}",
        differing.len(),
        named.collect::<Vec<_>>().join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn says(code: i32, what: &str) -> Ran {
        (End::Code(code), what.to_string())
    }

    fn told(a: Ran, b: Ran) -> Verdict {
        compare(Duration::ZERO, |_| Ok(a.clone()), |_| Ok(b.clone())).unwrap()
    }

    fn differs(v: Verdict) -> bool {
        matches!(v, Verdict::Different { .. })
    }

    /// spec 040 FR125: outputs compare up to the numbers of generated names, the toolchain's
    /// directory and backtraces, as Lean's test suite normalizes them, and not up to anything else:
    /// where one message has the same name twice, the other has to.
    #[test]
    fn outputs_compare_up_to_lean_s_test_normalization() {
        let a = "f.lean:1:0: error: ?m.12 =?= ?_uniq.3 at _fvar.7 in /r/lib/lean/X.olean\nbacktrace:\n/r/bin/lean(+0x1) [0x2]";
        let b = "f.lean:1:0: error: ?m.5 =?= ?_uniq.40 at _fvar.2 in /s/lib/lean/X.olean";
        assert_eq!(normalize(a, Some("/r")), normalize(b, Some("/s")));
        assert_ne!(normalize("x.1 y", None), normalize("x.2 y", None));
        assert_eq!(
            normalize("a_uniq.3 _uniq.4.5 ?x.1 a_fvar.3 _uniq.3", None),
            "a_uniq.1 _uniq.2 ?x.3 a_fvar.3 _uniq.1"
        );
        // A message about the toolchain's library stays.
        let about = "f.lean:1:0: error: no such file: libleanshared.so";
        assert_eq!(normalize(about, None), about);
        let same = |a: &str, b: &str| normalize(a, None) == normalize(b, None);
        assert!(same("?m.7 =?= ?m.7", "?m.1 =?= ?m.1"));
        assert!(!same("?m.7 =?= ?m.7", "?m.1 =?= ?m.2"));
        // Two messages may each have a `?m.3` of their own.
        let two = |n: u64, m: u64| format!("f.lean:1:0: error: ?m.{n}\nf.lean:2:0: error: ?m.{m}");
        assert!(same(&two(3, 3), &two(3, 4)));
    }

    /// spec 040 FR125: what stock Lean finishes slean has to finish, too; what it doesn't finish, or answers otherwise when it is asked again,
    /// is neither a difference nor an agreement.
    #[test]
    fn a_case_that_only_slean_does_not_finish_differs() {
        let second = Duration::from_secs(1);
        assert_eq!(told(says(1, "a"), says(1, "a")), Verdict::Same);
        assert_eq!(told(never(), says(1, "a")), Verdict::Unfinished);
        assert_eq!(told(never(), never()), Verdict::Unfinished);
        assert!(differs(told(says(1, "a"), says(1, "b"))));
        assert!(differs(told(says(1, "a"), says(0, "a"))));
        assert!(differs(told(says(1, "a"), never())));
        let slow = |t: Duration| match t > second {
            true => Ok(says(1, "a")),
            false => Ok(never()),
        };
        let slowly = compare(second, |_| Ok(says(1, "a")), slow);
        assert_eq!(slowly, Ok(Verdict::Same));
        // The reference is waited for as long: what takes it about `second` is compared in each run.
        let compared = compare(second, slow, |_| Ok(says(1, "a")));
        assert_eq!(compared, Ok(Verdict::Same));
        let another = compare(second, slow, |_| Ok(says(1, "b")));
        assert!(differs(another.unwrap()));
        assert!(differs(compare(second, slow, |_| Ok(never())).unwrap()));
        // And slean has five times what that took it.
        let ms = Duration::from_millis;
        let takes = |_| {
            std::thread::sleep(ms(5));
            Ok(says(1, "a"))
        };
        for (needs, is_right) in [(25, true), (60_000, false)] {
            let slean = |t: Duration| match t >= ms(needs) {
                true => Ok(says(1, "a")),
                false => Ok(never()),
            };
            let said = compare(ms(1), takes, slean).unwrap();
            assert_eq!(said == Verdict::Same, is_right, "{said:?}");
        }
        let asked = std::cell::Cell::new(0);
        let varies = |_| {
            asked.set(asked.get() + 1);
            Ok(says(1, &format!("{}", asked.get())))
        };
        let other = compare(second, varies, |_| Ok(says(1, "b")));
        assert_eq!(other, Ok(Verdict::Varies));
        // It says something, and is too slow for a second time: slean's other answer is a difference all the same.
        let asked = std::cell::Cell::new(0);
        let slower = |_| {
            asked.set(asked.get() + 1);
            Ok(match asked.get() {
                1 => says(1, "a"),
                _ => never(),
            })
        };
        let other = compare(second, slower, |_| Ok(says(1, "b")));
        assert!(differs(other.unwrap()));
    }

    /// spec 040 FR125: a crash of slean's is a difference where stock Lean says something, says something else each time, comes to a limit of
    /// heartbeats or doesn't end; the same crash on both sides is none.
    #[test]
    fn nothing_excuses_a_crash() {
        let second = Duration::from_secs(1);
        let crash = |what: &str| (End::Crash, what.to_string());
        let limit = "f.lean:1:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (1000) has been reached";
        for reference in [says(1, "a"), says(1, limit), never()] {
            assert!(differs(told(reference, crash("a"))));
        }
        assert!(differs(told(says(1, limit), never())));
        let panic = format!("{limit}\nPANIC at f M:1:2: no");
        assert!(differs(told(says(1, "a"), says(1, &panic))));
        let asked = std::cell::Cell::new(0);
        let varies = |_| {
            asked.set(asked.get() + 1);
            Ok(says(1, &format!("{}", asked.get())))
        };
        let v = compare(Duration::ZERO, varies, |_| Ok(crash("b")));
        assert!(differs(v.unwrap()));
        // One that the reference comes to as well, only later, is its own.
        let late = |t: Duration| match t > second {
            true => Ok(crash("Stack overflow detected")),
            false => Ok(never()),
        };
        let v = compare(second, late, |_| Ok(crash("deep recursion")));
        assert!(matches!(v, Ok(Verdict::Crashed(_))));
        // One that it stood still at the first time, and ends by the second, is its own, too.
        let asked = std::cell::Cell::new(0);
        let stood_still = |_| {
            asked.set(asked.get() + 1);
            Ok(if asked.get() == 1 {
                never()
            } else {
                crash("INTERNAL PANIC: Nat.pow exponent is too big")
            })
        };
        let v = compare(second, stood_still, |_| {
            Ok(crash("INTERNAL PANIC: Nat.pow exponent is too big"))
        });
        assert_eq!((v.unwrap(), asked.get()), (Verdict::Same, 2));
        // One that was ended for what it held had no memory left for it either.
        let out_of_memory = crash(OUT_OF_MEMORY);
        assert_eq!(told(too_much(), out_of_memory.clone()), Verdict::Unfinished);
        assert!(differs(told(never(), out_of_memory.clone())));
        // (it's waited for until it holds that much, where slean says that there's no memory)
        let slow = |t: Duration| Ok(if t > second * 5 { too_much() } else { never() });
        let v = compare(second, slow, |_| Ok(out_of_memory.clone()));
        assert_eq!(v.unwrap(), Verdict::Unfinished);
        let v = compare(second, slow, |_| Ok(crash("deep recursion")));
        assert!(differs(v.unwrap()));
        assert!(differs(told(too_much(), crash("Stack overflow detected"))));
        // (from the editor's server: behind what it said of the file)
        let of_a_server = crash(&format!(
            "1:0-1:5: information: ok\nthe server exited{OUT_OF_MEMORY}"
        ));
        assert_eq!(told(too_much(), of_a_server.clone()), Verdict::Unfinished);
        assert!(differs(told(never(), of_a_server)));
        // The reference's own is no answer.
        assert_eq!(
            told(out_of_memory.clone(), out_of_memory.clone()),
            Verdict::Same
        );
        for slean in [crash("Stack overflow detected"), says(0, "a"), never()] {
            let why = Verdict::Crashed(OUT_OF_MEMORY.to_string());
            assert_eq!(told(out_of_memory.clone(), slean), why);
        }
    }

    /// spec 040 FR125: lines that are known of one edit of one test excuse nothing else: another edit or file, one of them more or less often, another
    /// line, or one of the reference's that's missing.
    #[test]
    fn known_lines_excuse_themselves_alone() {
        let edit = "def deq :=\n  match h:Q.F.force with.eq_def\n  | none => none\n";
        let panics = |n: usize| {
            "PANIC at Lean.MetavarContext.getDecl Lean.MetavarContext:482:17: unknown metavariable _uniq.1\n".repeat(n)
        };
        let (before, behind) = ("f.lean:1:0: error: a\n", "f.lean:9:0: warning: b\n");
        let said = |n: usize, behind: &str| says(1, &format!("{before}{}{behind}", panics(n)));
        let (reference, file) = (said(9, behind), "james1.lean");
        assert!(has_known_lines(file, edit, &reference, &said(13, behind)));
        for slean in [
            said(12, behind),
            said(14, behind),
            said(9, behind),
            said(13, ""),
            said(13, &format!("{behind}more\n")),
            (End::Code(0), said(13, behind).1),
            (End::Crash, said(13, behind).1),
        ] {
            assert!(
                !has_known_lines(file, edit, &reference, &slean),
                "{slean:?}"
            );
        }
        assert!(!has_known_lines(
            "coe.lean",
            edit,
            &reference,
            &said(13, behind)
        ));
        assert!(!has_known_lines(
            file,
            "def deq := 0",
            &reference,
            &said(13, behind)
        ));

        // (a file's run, and an editor's server's)
        let edit = "class LinearOrder (α : Tpe) extends Max α where\n";
        let file = "grind_ground_pat_issue.lean";
        for (place, last) in [("f.lean:43:2:", ""), ("42:2-42:7:", "version 3:\n")] {
            let reference = says(1, &format!("{before}{last}"));
            let with = |what: &str| says(1, &format!("{before}{what}{last}"));
            let known = format!(
                "{place} error: internal `grind` error, term has not been internalized\n  abs a\n"
            );
            assert!(has_known_lines(file, edit, &reference, &with(&known)));
            let other = known.replace("abs a", "abs b");
            assert!(!has_known_lines(file, edit, &reference, &with(&other)));
            assert!(!has_known_lines(
                file,
                edit,
                &reference,
                &with(&known.repeat(2))
            ));
            let no_message = known.replace(&format!("{place} error"), "error");
            assert!(!has_known_lines(file, edit, &reference, &with(&no_message)));
        }
    }

    /// spec 040 FR125: where the two differ, they're asked once more with many heartbeats. What they say alike then is counted apart; all else stays the
    /// difference that it was. Where neither tells of a limit, they have to say the same twice before that. A crash or a panic of slean's isn't asked again.
    #[test]
    fn a_limit_that_was_in_the_way_is_found_by_more_heartbeats() {
        let limit = "f.lean:9:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached";
        let steps = "f.lean:9:2: error: `simp` failed: maximum number of steps exceeded";
        let warning = "f.lean:8:2: warning: declaration uses `sorry`";
        let theirs = says(1, &[warning, limit].join("\n"));
        let ours = says(1, &[steps, warning].join("\n"));
        // (what comes of it, and which of the two questions were asked)
        let again = |a: &Ran, b: &Ran, as_before: Verdict, with_many: Verdict| {
            let asked = std::cell::Cell::new((false, false));
            let first = told(a.clone(), b.clone());
            assert!(differs(told(a.clone(), b.clone())), "{a:?} {b:?}");
            let v = again_with_more_heartbeats(
                first,
                || {
                    asked.set((true, false));
                    Ok(as_before)
                },
                || {
                    asked.set((asked.get().0, true));
                    Ok(with_many)
                },
            );
            (v.unwrap(), asked.get())
        };
        let apart = |only_slean, asked| (Verdict::Heartbeats { only_slean }, asked);
        let same = || Verdict::Same;
        assert_eq!(
            again(&theirs, &ours, same(), same()),
            apart(false, (false, true))
        );
        assert_eq!(
            again(&ours, &theirs, same(), same()),
            apart(true, (false, true))
        );
        let others = || {
            [
                Verdict::Unfinished,
                Verdict::Varies,
                Verdict::Heartbeats { only_slean: true },
                told(says(1, "a"), says(1, "b")),
            ]
        };
        for other in others() {
            let (v, asked) = again(&theirs, &ours, same(), other);
            assert!(differs(v) && asked == (false, true));
        }
        // Nobody tells of a limit.
        let silent = says(1, warning);
        let as_before = || told(ours.clone(), silent.clone());
        let first = again(&ours, &silent, as_before(), same());
        assert_eq!(first, apart(false, (true, true)));
        for other in others() {
            let (v, asked) = again(&ours, &silent, as_before(), other);
            assert!(differs(v) && asked == (true, true));
        }
        for other in others().into_iter().chain([Verdict::Same]) {
            let (v, asked) = again(&ours, &silent, other, same());
            assert!(differs(v) && asked == (true, false));
        }
        let panics = says(1, &format!("{}\nPANIC at f M:1:2: no", ours.1));
        let crash = (End::Crash, ours.1.clone());
        for b in [&panics, &crash, &never()] {
            let (v, asked) = again(&theirs, b, same(), same());
            assert!(differs(v) && asked == (false, false), "{b:?}");
        }
        let never_asked = || unreachable!();
        assert_eq!(
            again_with_more_heartbeats(Verdict::Same, never_asked, never_asked),
            Ok(Verdict::Same)
        );
    }

    /// spec 040 FR125: a mistake that slean is known not to come to the end of is that one alone, in that file, and only where the reference does.
    #[test]
    fn a_known_slow_mistake_excuses_itself_alone() {
        let (file, edit) = ("string_imp.lean", "4294967296 written for 10 at 114");
        let done = says(0, "version 1:");
        assert!(is_known(file, edit, &done, &never()));
        assert!(!is_known(
            file,
            "4294967296 written for 2 at 63",
            &done,
            &never()
        ));
        assert!(!is_known("string_imp2.lean", edit, &done, &never()));
        assert!(!is_known(file, edit, &done, &too_much()));
        assert!(!is_known(file, edit, &done, &says(0, "version 2:")));
        assert!(!is_known(file, edit, &done, &(End::Crash, String::new())));
        assert!(!is_known(file, edit, &never(), &never()));
    }

    /// spec 040 FR125: a limit of heartbeats that is reached elsewhere is no difference, and what differs above it is one.
    #[test]
    fn a_limit_of_heartbeats_that_is_reached_elsewhere_is_counted_apart() {
        let told = |a: &[&str], b: &[&str]| told(says(1, &a.join("\n")), says(1, &b.join("\n")));
        let at = |place: &str| {
            format!(
                "f.lean:9:0: error: (deterministic) timeout at `{place}`, maximum number of heartbeats (1000) has been reached"
            )
        };
        let (one, other) = (at("isDefEq"), at("whnf"));
        let above = "f.lean:5:80: error: unexpected token";
        let apart = |only_slean: bool| Verdict::Heartbeats { only_slean };
        assert_eq!(told(&[above, &one], &[above, &other]), apart(false));
        let more = [above, &one, "Unknown identifier `a`"];
        assert_eq!(told(&more, &[above]), apart(false));
        assert_eq!(told(&[above], &more), apart(true));
        let differ = told(&[above, &one], &["f.lean:5:80: error: expected term", &one]);
        assert!(differs(differ));
        // An error that one side loses, or has too many, above a limit that both come to.
        for (a, b) in [
            (&[above, &one][..], &[one.as_str()][..]),
            (&[&one], &[above, &one]),
        ] {
            assert!(differs(told(a, b)));
        }
        // One error for what ended there, and the limit that ended it, where the other side goes on.
        let ended =
            "f.lean:9:0: error: could not synthesize default value for parameter 'h' using tactics";
        let further = "f.lean:12:0: warning: declaration uses `sorry`";
        assert_eq!(told(&[above, ended, &one], &[above, further]), apart(false));
        assert!(differs(told(
            &[above, ended, &one],
            &[above, &one, further]
        )));
        assert!(differs(told(&[above, ended], &[above, further])));
        // An option's name is no limit.
        let option = "f.lean:9:0: error: Unknown option `maxHeartbeats._boxed`";
        assert!(differs(told(&[above, option], &[above])));
        // It's told of further down in the message, and not in the next one.
        let nested = "8:0-9:0: error: Tactic `simp` failed with a nested error:";
        let limit = "(deterministic) timeout at `whnf`, maximum number of heartbeats (1000) has been reached";
        let another = "16:6-16:41: error: failed to prove termination";
        assert_eq!(told(&[nested, limit], &[another, "x"]), apart(false));
        assert!(differs(told(&[nested, "no", &one], &[another, "x"])));
        // (a server says a place with each message: a line more is that message's)
        let of =
            |more: &[&'static str]| [&["version 2:", "5:0-5:3: error: one"][..], more].concat();
        let there = "9:0-9:5: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (1000) has been reached";
        assert!(differs(told(
            &of(&["lost", "9:0-9:5: error: x"]),
            &of(&[there])
        )));
        // What `#reduce` says has no place, and stands behind what `#eval` said before.
        assert_eq!(
            told(&["4", "9", &one], &["4", "9", "fun n =>"]),
            apart(false)
        );
        assert_eq!(
            told(&["4", "9", "fun n =>"], &["4", "9", &one]),
            apart(true)
        );
        assert!(differs(told(&["4", "9", further], &["4", "9", "fun n =>"])));
        assert!(differs(told(&["4", "8", &one], &["4", "9", "fun n =>"])));
        assert!(differs(told(&["4", "9", &one], &["4", "9", "7", &one])));
        // The last message of a version that was typed, behind one that both sides have; the next version comes to that limit on both.
        let versions = |second: &[&str], third: &[&str]| {
            let all = [&["version 2:", above][..], second, &["version 3:"], third].concat();
            all.join("\n") + "\n"
        };
        let typed = |a: &[&str], b: &[&str], third: [&[&str]; 2]| {
            let (a, b) = (versions(a, third[0]), versions(b, third[1]));
            super::tests::told(says(0, &a), says(0, &b))
        };
        let limit = [one.as_str()];
        let both = [&limit[..]; 2];
        assert_eq!(typed(&[&one], &[], both), apart(false));
        assert_eq!(typed(&[], &[&one], both), apart(false));
        assert!(differs(typed(&[further], &[], both)));
        assert!(differs(typed(&[further, &one], &[&one], both)));
        // What comes in the version after a limit counts: the mistake is taken back there.
        assert!(differs(typed(&[&one], &[], [&[further], &[]])));
        assert!(differs(typed(&[], &[&one], [&[], &[further]])));
        assert_eq!(typed(&[&one], &[], [&[further], &[further]]), apart(false));
        assert_eq!(typed(&[&one], &[], [&[], &[&one]]), apart(false));
    }

    /// spec 040 FR125: how much was unfolded before a limit of heartbeats ended both sides is no difference; anything else in what `diagnostics`
    /// tells is one, and so are its numbers where nothing came to a limit.
    #[test]
    fn what_was_counted_up_to_a_limit_is_counted_apart() {
        let told = |a: &str, b: &str| told(says(1, a), says(1, b));
        let run = |n: &str, what: &str, end: &str| {
            let diag = format!(
                "[diag] Diagnostics\n  [reduction] unfolded declarations (max: {n}, num: 1):\n    [reduction] {what} ↦ {n}"
            );
            format!(
                "f.lean:1:0: info: a\n{diag}\n{end}\nf.lean:9:0: error: it isn't that:\n+ {diag}\n+ {end}"
            )
        };
        let limit = "f.lean:5:2: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (1000) has been reached";
        let other = "f.lean:5:2: error: `simp` made no progress";
        let apart = Verdict::Heartbeats { only_slean: false };
        let one = run("722809", "Nat.rec", limit);
        assert_eq!(told(&one, &run("3389757", "Nat.rec", limit)), apart);
        assert!(differs(told(&one, &run("3389757", "Nat.casesOn", limit))));
        let (a, b) = (run("7", "Nat.rec", other), run("8", "Nat.rec", other));
        assert!(differs(told(&a, &b)));
        let ended = |code: i32, n: &str| says(code, &run(n, "Nat.rec", limit));
        assert!(!counted_up_to_a_limit(&ended(1, "7"), &ended(0, "8")));
        // (one that no limit comes behind)
        let further = |n: &str| format!("{one}\nf.lean:20:0: info: b\n  [reduction] h ↦ {n}");
        assert!(differs(told(&further("7"), &further("8"))));
        let line = "    [simp] ack.eq_3 ↦ 1705, succeeded: 1193";
        assert_eq!(
            without_counts(line),
            "    [simp] ack.eq_3 ↦ N, succeeded: N"
        );
        assert_eq!(without_counts("  a (max: 7) b ↦ 8"), "  a (max: 7) b ↦ 8");
    }

    /// spec 040 FR125: a run that compared little is red.
    #[test]
    fn a_run_that_compared_little_fails() {
        assert_eq!(enough(9, 10, "cases"), Ok(()));
        assert!(enough(89, 100, "cases").is_err());
        assert!(enough(0, 600, "cases").is_err());
    }

    const TEXT: &str = "import Lean\n/-! text\nin two lines -/\ntheorem t : 1 = 1 := by\n  rfl\n\ndef f (α : Type) : Nat → Nat\n  | 0 => 12\n  | n + 1 => f α n\n#eval f Nat 3\n";

    /// spec 040 FR125: what goes by who wakes first is asked again; nothing else is.
    #[test]
    fn what_sleeps_goes_by_the_clock() {
        let race = "#eval IO.waitAny [Task.spawn fun _ => dbgSleep 1 fun _ => \"C\"]";
        assert!(super::goes_by_the_clock(race));
        assert!(super::goes_by_the_clock("#eval IO.sleep 10"));
        assert!(!super::goes_by_the_clock("theorem sleep : True := trivial"));
        let apart = |slean: Ran| Verdict::Different {
            reference: says(0, "C"),
            slean,
        };
        let asked = std::cell::Cell::new(0);
        let then = |answers: &'static [bool]| {
            asked.set(0);
            let asked = &asked;
            move || {
                asked.set(asked.get() + 1);
                Ok(match answers[asked.get() - 1] {
                    true => Verdict::Same,
                    false => apart(says(0, "B")),
                })
            }
        };
        let again = |text, first, answers| again_by_the_clock(text, first, then(answers)).unwrap();
        let late = again(race, apart(says(0, "B")), &[false, false, true]);
        assert_eq!((late, asked.get()), (Verdict::Varies, 3));
        assert!(differs(again(race, apart(says(0, "B")), &[false; 4])));
        assert_eq!(asked.get(), 4);
        // (a crash, or a run without an end, is one however often the next is right; and so is what nothing sleeps in)
        for ended in [(End::Crash, "x".to_string()), never()] {
            assert!(differs(again(race, apart(ended), &[true; 4])));
            assert_eq!(asked.get(), 0);
        }
        assert!(differs(again("#eval 1", apart(says(0, "B")), &[true; 4])));
        assert_eq!(asked.get(), 0);
    }

    /// spec 040 FR125: case `k` of a seed is always the same edit, and each kind of edit is made.
    #[test]
    fn cases_are_reproducible_from_the_seed() {
        let sources = [("a.lean", TEXT), ("b.lean", "example : True := trivial\n")];
        let sources = sources.map(|(f, t)| (f.to_string(), t.to_string()));
        let of = |k: u64| {
            let c = case(&sources, 7, k);
            (c.file, c.mutant, c.edit, c.waits)
        };
        let all: Vec<_> = (0..2000).map(of).collect();
        assert_eq!(all, (0..2000).map(of).collect::<Vec<_>>());
        let edits: String = all.iter().map(|(_, _, edit, _)| edit.as_str()).collect();
        let kinds = [
            "` inserted at",
            "characters deleted",
            "the word at",
            "swapped",
            "the character at",
            "doubled",
            "of another test",
            "written again",
            "` written for `",
            "put behind",
            "written for 12",
            "line 4 deleted",
            "the end from",
            "indented one more",
            "indented one less",
            "put to the command",
        ];
        for kind in kinds {
            assert!(edits.contains(kind), "no edit says `{kind}`");
        }
    }

    /// spec 040 FR125: an edit is made in any text, whatever is missing there.
    #[test]
    fn a_text_with_little_in_it_gets_an_edit() {
        for text in ["", "\n", "α", "  \n  x", "/- a comment without an end"] {
            for k in 0..300 {
                let (edited, what) = mutate(text, "", &mut Random::of_case(1, k));
                assert!(edited != text && !what.is_empty(), "{what}");
            }
        }
    }

    /// spec 040 FR125: where a command begins, and what's a name or a number of the text.
    #[test]
    fn commands_names_and_numbers_are_found_by_their_look() {
        let begin: Vec<&str> = commands(TEXT).iter().map(|&at| &TEXT[at..at + 4]).collect();
        assert_eq!(begin, ["impo", "/-! ", "theo", "def ", "#eva"]);
        let of = |names: bool| -> Vec<&str> {
            words(TEXT, names).into_iter().map(|w| &TEXT[w]).collect()
        };
        assert_eq!(of(false), ["1", "1", "0", "12", "1", "3"]);
        assert!(of(true).contains(&"theorem") && of(true).contains(&"α"));
        assert!(!of(true).contains(&"12"));
    }

    /// spec 040 FR125: a server's messages compare in the order of their places, with their ends and kinds.
    #[test]
    fn a_server_s_messages_compare_by_their_places() {
        let at = |line: u64, text: &str| {
            json!({"severity": 1, "message": text,
                "range": {"start": {"line": line, "character": 0}, "end": {"line": line, "character": 5}}})
        };
        let said = |all: Value| messages(2, &all, Some("/r"));
        let (a, b) = (at(3, "?m.4"), at(1, "in /r/lib/lean"));
        assert_eq!(said(json!([a, b])), said(json!([b, at(3, "?m.9")])));
        assert_eq!(
            said(json!([a, b])),
            "version 2:\n1:0-1:5: error: in SYSROOT/lib/lean\n3:0-3:5: error: ?m.1\n"
        );
        assert_ne!(said(json!([a])), said(json!([a, a])));
    }
}
