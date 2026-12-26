//! What somebody waits for in an editor, by what they do (spec 042 FR13): a file opened, a proof edited, a name typed, a click. Each
//! file goes through the same session in stock Lean's language server and in slean's, one after the other, and the time is from the
//! message that asks to the one that answers.
//!
//! The builds' benchmarks say how long a whole file takes. An editor asks for less than that, and first: what stands on the screen, not
//! what stands at the file's end.

use crate::edit_replay::{median, proof_near_the_end};
use crate::lsp_replay::{Lsp, file_uri, hover_positions, position};
use crate::util::Args;
use serde_json::json;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  lsp-wait [--slean BIN] [--reference BIN] [--root DIR] [--lean-path PATH] [--rounds N] [--positions N]
           [--edits N] [--timeout SECS] <file>...
      What somebody waits for in an editor, slean's server beside stock Lean's (spec 042 FR13): each file is opened in either, one
      server at a time, by turns, N rounds (default 3). Asked for: the file's header and its end; a tactic added to a proof near the
      end, until the goal there is shown, and another until that proof is done and until the file is; and at N words spread over the
      file (default 20) hover, definition, goal, expected type, completion at the word's end and all uses, the first of each apart.
      Prints for each the median and the worst on both sides, of each file and of all. The servers get their modules from LEAN_PATH
      (--lean-path); none is built. Measures; says nothing about the answers (`lsp-diff`, `lsp-replay --reference`).
";

/// What's asked at a word, with what an editor calls it: the first of a session, for which a server may have to collect something, and
/// those behind it.
const AT_A_WORD: [(&str, &str, &str); 6] = [
    ("the first hover", "hover", "textDocument/hover"),
    (
        "the first go to definition",
        "go to definition",
        "textDocument/definition",
    ),
    ("the first goal", "goal", "$/lean/plainGoal"),
    (
        "the first expected type",
        "expected type",
        "$/lean/plainTermGoal",
    ),
    (
        "the first completion",
        "completion",
        "textDocument/completion",
    ),
    ("the first all uses", "all uses", "textDocument/references"),
];

/// Milliseconds, by what was waited for, in the order that they're shown in.
type Waits = BTreeMap<(usize, &'static str), Vec<f64>>;

struct Options {
    root: PathBuf,
    env: Vec<(String, String)>,
    positions: usize,
    edits: usize,
    timeout: Duration,
}

/// `cargo xtask lsp-wait` ([`USAGE`]).
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let valued = [
        "slean",
        "reference",
        "root",
        "lean-path",
        "rounds",
        "positions",
        "edits",
        "timeout",
    ];
    let args = Args::parse(args, &valued)?;
    args.check(&valued).map_err(|e| format!("{e}\n{USAGE}"))?;
    let num = |name: &str, default: usize| -> Result<usize, String> {
        args.value(name).map_or(Ok(default), |v| {
            v.parse().map_err(|_| format!("--{name}: {v}"))
        })
    };
    let canonical =
        |p: PathBuf| std::fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()));
    let slean = args.value("slean").map(PathBuf::from);
    let slean =
        slean.unwrap_or_else(|| crate::util::repo_root().join("target/slean-toolchain/bin/lean"));
    let sides = [
        (
            "stock",
            crate::util::stock_program(args.value("reference"), "lean")?,
        ),
        ("slean", canonical(slean)?),
    ];
    let env = args.value("lean-path");
    let options = Options {
        root: canonical(PathBuf::from(args.value("root").unwrap_or(".")))?,
        env: env
            .map(|p| ("LEAN_PATH".to_string(), p.to_string()))
            .into_iter()
            .collect(),
        positions: num("positions", 20)?,
        edits: num("edits", 5)?,
        timeout: Duration::from_secs(num("timeout", 600)? as u64),
    };
    if args.positional.is_empty() {
        return Err(format!("no files\n{USAGE}"));
    }
    let mut all: [Waits; 2] = Default::default();
    for file in &args.positional {
        let mut of_file: [Waits; 2] = Default::default();
        for round in 0..num("rounds", 3)? {
            // (whose turn is first changes: the second one finds the files read)
            for side in [round % 2, (round + 1) % 2] {
                let waits = session(&sides[side].1, file, &options)
                    .map_err(|e| format!("{file}, {}: {e}", sides[side].0))?;
                for (what, took) in waits {
                    of_file[side].entry(what).or_default().extend(took);
                }
            }
        }
        println!("{file}\n{}", table(&of_file));
        for (side, waits) in of_file.into_iter().enumerate() {
            for (what, took) in waits {
                all[side].entry(what).or_default().extend(took);
            }
        }
    }
    println!("lsp-wait: {} files\n{}", args.positional.len(), table(&all));
    Ok(())
}

/// The waits of both sides, stock Lean's first: the medians, slean's as a part of stock Lean's, and the worst of each.
fn table([stock, slean]: &[Waits; 2]) -> String {
    let mut out = format!(
        "  {:<34}{:>12}{:>12}{:>8}{:>14}{:>14}{:>8}\n",
        "milliseconds, medians",
        "stock",
        "slean",
        "times",
        "stock's worst",
        "slean's worst",
        "asked"
    );
    for (what, a) in stock {
        let b = slean.get(what).cloned().unwrap_or_default();
        let worst = |v: &[f64]| v.iter().copied().fold(f64::NAN, f64::max);
        let (x, y) = (median(a.clone()), median(b.clone()));
        let shown = |v: Option<f64>| v.map_or("-".to_string(), |v| format!("{v:.1}"));
        let times = x
            .zip(y)
            .map_or("-".to_string(), |(x, y)| format!("{:.2}", y / x));
        out.push_str(&format!(
            "  {:<34}{:>12}{:>12}{:>8}{:>14.1}{:>14.1}{:>8}\n",
            what.1,
            shown(x),
            shown(y),
            times,
            worst(a),
            worst(&b),
            a.len()
        ));
    }
    out
}

/// One session of `bin`'s server with `file`.
fn session(bin: &Path, file: &str, o: &Options) -> Result<Waits, String> {
    let path = o.root.join(file);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let uri = file_uri(&path);
    let mut out = Waits::new();
    let mut put = |at: usize, what: &'static str, took: Duration| {
        let ms = took.as_secs_f64() * 1000.0;
        out.entry((at, what)).or_default().push(ms);
    };
    let started = Instant::now();
    let mut lsp = Lsp::start(bin, &[], &o.root, &o.env, None)?;
    lsp.initialize(&o.root, o.timeout)?;
    put(0, "the server starts", started.elapsed());
    let sent = Instant::now();
    lsp.send_version(&uri, 1, &text)?;
    let opened = lsp.progress((&uri, 1), None, sent, o.timeout)?;
    put(1, "a file opens: its header is done", opened.first);
    put(2, "a file opens: all of it is done", opened.end);
    let mut version = 1;
    let mut last = text.clone();
    if let Some(at) = proof_near_the_end(&text) {
        for k in 1..=o.edits {
            // (each edit is another text: one that comes back is found, not made)
            let mut lines: Vec<String> = text.split('\n').map(str::to_string).collect();
            let skips = vec!["skip"; k].join("; ");
            lines.insert(at.tactic, format!("{}{skips}", at.indent));
            last = lines.join("\n");
            version += 1;
            let sent = Instant::now();
            lsp.send_version(&uri, version, &last)?;
            let goal = json!({"textDocument": {"uri": uri}, "position": position(at.tactic as u64, at.indent.len() as u64)});
            lsp.ask("$/lean/plainGoal", goal, o.timeout)?;
            put(3, "an edit in a proof: its goal", sent.elapsed());
            version += 1;
            lines[at.tactic] = format!("{}skip; {skips}; skip", at.indent);
            last = lines.join("\n");
            let sent = Instant::now();
            lsp.send_version(&uri, version, &last)?;
            // (the line that went in moved the proof's last one down)
            let end = Some(at.end as u64 + 1);
            let done = lsp.progress((&uri, version), end, sent, o.timeout)?;
            put(4, "an edit in a proof: the proof is done", done.past);
            put(5, "an edit in a proof: the file is done", done.end);
        }
    }
    let words = hover_positions(&last);
    let n = words.len().min(o.positions);
    for k in 0..n {
        let (line, character) = words[k * words.len() / n];
        let end = end_of_word(&last, line, character);
        for (i, (first, what, method)) in AT_A_WORD.into_iter().enumerate() {
            let column = if what == "completion" { end } else { character };
            let mut params =
                json!({"textDocument": {"uri": uri}, "position": position(line, column)});
            if what == "all uses" {
                params["context"] = json!({"includeDeclaration": true});
            }
            let sent = Instant::now();
            lsp.ask(method, params, o.timeout)?;
            let took = sent.elapsed();
            match k {
                0 => put(6 + 2 * i, first, took),
                _ => put(7 + 2 * i, what, took),
            }
        }
    }
    lsp.stop();
    Ok(out)
}

/// The column behind the word that begins at `character` of the line `line`, in UTF-16 units.
fn end_of_word(text: &str, line: u64, character: u64) -> u64 {
    let line = text.lines().nth(line as usize).unwrap_or_default();
    let mut column = 0;
    for c in line.chars() {
        let within = c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
        if column >= character && !within {
            break;
        }
        column += c.len_utf16() as u64;
    }
    column
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 042 FR13: a completion is asked for behind the whole name, dots and marks included, in UTF-16 units.
    #[test]
    fn a_word_ends_where_its_name_does() {
        let text = "import A\n  exact 𝔸.map_add' x.1)\n";
        assert_eq!(end_of_word(text, 1, 2), 7);
        // (`𝔸` is two units long)
        assert_eq!(end_of_word(text, 1, 8), 19);
        assert_eq!(end_of_word(text, 1, 20), 23);
        assert_eq!(end_of_word(text, 7, 3), 0);
    }

    /// spec 042 FR13: the tactic goes into the first proof by tactics of the text's last tenth, or into the last one before it; a text
    /// without one is only opened and read.
    #[test]
    fn an_edit_goes_into_a_proof_near_the_end() {
        let proof = |n: usize| format!("theorem t{n} : True := by\n  trivial\n\n");
        let before = "import A\n\ndef a := 1\n\n".to_string();
        assert!(proof_near_the_end(&before).is_none());
        let text = before.clone() + &(0..30).map(proof).collect::<String>() + "def last := 2\n";
        let at = proof_near_the_end(&text).expect("a proof");
        let lines: Vec<&str> = text.split('\n').collect();
        assert_eq!((lines[at.tactic], at.indent.as_str()), ("  trivial", "  "));
        assert_eq!(at.end, at.tactic);
        assert!(at.tactic * 10 >= lines.len() * 9 && at.tactic * 10 < lines.len() * 9 + 40);
        let one = before + &proof(0) + &"def b := 1\n".repeat(50);
        let at = proof_near_the_end(&one).expect("a proof");
        assert_eq!(one.split('\n').nth(at.tactic), Some("  trivial"));
    }
}
