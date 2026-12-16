//! Editing sessions on real files (spec 030 FR21, INCREMENTAL.md section 10), for `cargo xtask
//! lsp-replay` (FR23): seeded, reproducible edits of a file's commands, each applied to the last
//! version (a tactic proof given a `skip`, a failing tactic or `sorry`; a theorem renamed or
//! restated; a definition's body replaced by `sorry`; a theorem, an instance or an `open` added;
//! a theorem deleted or swapped with the next; blank lines; two imports swapped; the original text
//! back).

use std::path::Path;

/// splitmix64: the sessions' random draws, reproducible from their seed.
pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next() % n as u64) as usize
        }
    }
}

/// FNV-1a, to give each file its own edits under one seed.
fn fnv1a(b: &[u8]) -> u64 {
    slean_hash::fnv1a(slean_hash::FNV1A_OFFSET, b)
}

/// A kind of edit, its name and its weight in the draw.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum EditKind {
    ProofNoop,
    ProofFail,
    ProofSorry,
    Rename,
    Restate,
    DefBody,
    AddTheorem,
    AddInstance,
    AddOpen,
    Delete,
    Swap,
    BlankLines,
    Imports,
    Revert,
}

const KINDS: [(EditKind, &str, u64); 14] = [
    (EditKind::ProofNoop, "proof-noop", 18),
    (EditKind::ProofFail, "proof-fail", 8),
    (EditKind::ProofSorry, "proof-sorry", 8),
    (EditKind::Rename, "rename", 6),
    (EditKind::Restate, "restate", 6),
    (EditKind::DefBody, "def-body", 6),
    (EditKind::AddTheorem, "add-theorem", 8),
    (EditKind::AddInstance, "add-instance", 5),
    (EditKind::AddOpen, "add-open", 5),
    (EditKind::Delete, "delete", 6),
    (EditKind::Swap, "swap", 5),
    (EditKind::BlankLines, "blank-lines", 8),
    (EditKind::Imports, "imports", 2),
    (EditKind::Revert, "revert", 4),
];

fn kind_name(k: EditKind) -> &'static str {
    KINDS
        .iter()
        .find(|(x, _, _)| *x == k)
        .map_or("?", |(_, n, _)| n)
}

/// What a top-level command declares, as far as the edits care.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Decl {
    Theorem,
    Def,
    Instance,
    Import,
    Other,
}

/// A top-level command of a file, as a range of lines: from a line starting at column 0 outside
/// comments to the line before the next one; a docstring or a line of attributes alone joins the
/// command after it.
#[derive(Clone, Debug, PartialEq)]
struct Block {
    start: usize,
    end: usize,
    /// The line holding the command's keyword (after its docstring and attribute lines).
    head: usize,
    decl: Decl,
    name: Option<String>,
    /// A theorem proved by tactics: the line ending with `by`.
    by_line: Option<usize>,
    /// Its tactic lines: the indented lines after `by_line`, comments left out.
    tactics: Vec<usize>,
    /// The last line of the block that is not blank.
    last: usize,
}

/// The block-comment depth after `line`, from `depth` before it: `/-` opens a comment and `-/`
/// closes one; outside comments, `--` ends the line and string literals are skipped.
fn comment_depth(line: &str, mut depth: usize) -> usize {
    let b = line.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    while i < b.len() {
        if depth == 0 && in_str {
            match b[i] {
                b'\\' => i += 2,
                b'"' => {
                    in_str = false;
                    i += 1
                }
                _ => i += 1,
            }
            continue;
        }
        let next = b.get(i + 1).copied();
        if depth == 0 && b[i] == b'"' {
            in_str = true;
            i += 1;
        } else if depth == 0 && b[i] == b'-' && next == Some(b'-') {
            break;
        } else if b[i] == b'/' && next == Some(b'-') {
            depth += 1;
            i += 2;
        } else if depth > 0 && b[i] == b'-' && next == Some(b'/') {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    depth
}

fn indent(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

/// The command keyword of a head line and the text after it, past attributes and modifiers.
fn keyword(line: &str) -> (&str, &str) {
    let mut rest = line.trim_start();
    loop {
        if let Some(r) = rest.strip_prefix("@[") {
            // `@[simp, grind =] theorem …`: past the attribute list's closing bracket.
            let mut depth = 1usize;
            let mut end = None;
            for (i, c) in r.char_indices() {
                match c {
                    '[' => depth += 1,
                    ']' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            match end {
                Some(i) => rest = r[i + 1..].trim_start(),
                None => return ("", ""),
            }
            continue;
        }
        let word_end = rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len());
        let (word, after) = rest.split_at(word_end);
        match word {
            "private" | "protected" | "noncomputable" | "nonrec" | "partial" | "unsafe"
            | "scoped" | "local" | "public" => rest = after.trim_start(),
            _ => return (word, after.trim_start()),
        }
    }
}

/// The declared name at the start of `after` (what follows the keyword), if any.
fn decl_name(after: &str) -> Option<String> {
    let end = after
        .find(|c: char| c.is_whitespace() || "({[:⦃".contains(c))
        .unwrap_or(after.len());
    let name = &after[..end];
    (!name.is_empty()
        && name
            .chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_'))
    .then(|| name.to_string())
}

fn blocks(lines: &[&str]) -> Vec<Block> {
    // The lines starting a command.
    let mut starts = Vec::new();
    let mut depth = 0;
    for (i, l) in lines.iter().enumerate() {
        if depth == 0
            && !l.is_empty()
            && !l.starts_with(char::is_whitespace)
            && !l.starts_with("--")
        {
            starts.push(i);
        }
        depth = comment_depth(l, depth);
    }
    let mut out: Vec<Block> = Vec::new();
    let mut group_start: Option<usize> = None;
    for (j, &s) in starts.iter().enumerate() {
        let end = starts.get(j + 1).copied().unwrap_or(lines.len());
        let line = lines[s];
        let attrs_only = line.starts_with("@[") && keyword(line).0.is_empty();
        let prefix = line.starts_with("/--") || attrs_only;
        if prefix && end < lines.len() {
            group_start.get_or_insert(s);
            continue;
        }
        let start = group_start.take().unwrap_or(s);
        let (kw, after) = keyword(line);
        let decl = match kw {
            "theorem" | "lemma" => Decl::Theorem,
            "def" | "abbrev" => Decl::Def,
            "instance" => Decl::Instance,
            "import" => Decl::Import,
            _ => Decl::Other,
        };
        let name = match decl {
            Decl::Theorem | Decl::Def | Decl::Instance => decl_name(after),
            _ => None,
        };
        let last = (s..end)
            .rev()
            .find(|&i| !lines[i].trim().is_empty())
            .unwrap_or(s);
        let mut by_line = None;
        let mut tactics = Vec::new();
        if decl == Decl::Theorem {
            by_line = (s..=last).find(|&i| {
                let t = lines[i].trim_end();
                t == "by" || t.ends_with(" by") || t.ends_with(":=by")
            });
            if let Some(b) = by_line {
                tactics = (b + 1..=last)
                    .filter(|&i| {
                        let l = lines[i];
                        !l.trim().is_empty()
                            && l.starts_with(char::is_whitespace)
                            && !l.trim_start().starts_with("--")
                    })
                    .collect();
            }
        }
        out.push(Block {
            start,
            end,
            head: s,
            decl,
            name,
            by_line,
            tactics,
            last,
        });
    }
    out
}

fn pick<'a, T>(v: &'a [T], rng: &mut Rng) -> Option<&'a T> {
    (!v.is_empty()).then(|| &v[rng.below(v.len())])
}

/// Applies one edit of `kind` to `text`: the new text and its description, or `None` when the
/// text has nothing that edit applies to (or the edit would change nothing).
fn apply(
    kind: EditKind,
    text: &str,
    original: &str,
    k: usize,
    target: Option<&str>,
    rng: &mut Rng,
) -> Option<(String, String)> {
    let lines: Vec<&str> = text.split('\n').collect();
    let bs = blocks(&lines);
    let mut out: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
    let name_of = |b: &Block| {
        b.name
            .clone()
            .unwrap_or_else(|| format!("line {}", b.head + 1))
    };
    // Commands after the header: where new commands may go.
    let after_header: Vec<&Block> = {
        let first = bs
            .iter()
            .rposition(|b| b.decl == Decl::Import)
            .map_or(0, |i| i + 1);
        bs[first..].iter().collect()
    };
    // With a target, the proof being typed in (`--same-proof`).
    let tactic_proofs: Vec<&Block> = bs
        .iter()
        .filter(|b| !b.tactics.is_empty() && target.is_none_or(|t| b.name.as_deref() == Some(t)))
        .collect();
    let named_theorems: Vec<&Block> = bs
        .iter()
        .filter(|b| b.decl == Decl::Theorem && b.name.is_some())
        .collect();
    let desc = match kind {
        EditKind::ProofNoop | EditKind::ProofFail => {
            let b = pick(&tactic_proofs, rng)?;
            // A top-level tactic of the proof: one at the first tactic's indentation.
            let ind = indent(lines[b.tactics[0]]);
            let top: Vec<usize> = b
                .tactics
                .iter()
                .copied()
                .filter(|&i| indent(lines[i]) == ind)
                .collect();
            let t = *pick(&top, rng)?;
            let tactic = if kind == EditKind::ProofNoop {
                "skip".to_string()
            } else {
                format!("fail \"edit-replay {k}\"")
            };
            out.insert(t, format!("{ind}{tactic}"));
            format!("`{tactic}` before line {} in {}", t + 1, name_of(b))
        }
        EditKind::ProofSorry => {
            let b = pick(&tactic_proofs, rng)?;
            let ind = indent(lines[b.tactics[0]]).to_string();
            let by = b.by_line?;
            out.splice(by + 1..=b.last, [format!("{ind}sorry")]);
            format!("the proof of {} replaced by `sorry`", name_of(b))
        }
        EditKind::Rename => {
            let b = pick(&named_theorems, rng)?;
            let name = b.name.as_ref()?;
            let (kw, _) = keyword(lines[b.head]);
            let from = format!("{kw} {name}");
            let at = lines[b.head].find(&from)?;
            out[b.head].insert_str(at + from.len(), &format!("_er{k}"));
            format!("{name} renamed to {name}_er{k}")
        }
        EditKind::Restate => {
            let b = pick(&named_theorems, rng)?;
            let name = b.name.as_ref()?;
            let (kw, _) = keyword(lines[b.head]);
            let from = format!("{kw} {name}");
            let at = lines[b.head].find(&from)?;
            out[b.head].insert_str(at + from.len(), &format!(" (edit_replay_{k} : True)"));
            format!("{name} given a hypothesis `edit_replay_{k} : True`")
        }
        EditKind::DefBody => {
            // A definition whose body follows its `:=`: on the next lines, or alone on the line.
            let defs: Vec<(&Block, usize)> = bs
                .iter()
                .filter(|b| b.decl == Decl::Def)
                .filter_map(|b| {
                    let l = (b.head..=b.last).find(|&i| lines[i].contains(":="))?;
                    let pattern = (l + 1..=b.last).any(|i| {
                        let t = lines[i].trim_start();
                        t.starts_with('|')
                            || t.starts_with("where")
                            || t.starts_with("decreasing_by")
                            || t.starts_with("termination_by")
                    });
                    let ends = lines[l].trim_end().ends_with(":=");
                    (!pattern && (ends || l == b.last)).then_some((b, l))
                })
                .collect();
            let &(b, l) = pick(&defs, rng)?;
            if lines[l].trim_end().ends_with(":=") {
                if l == b.last {
                    return None;
                }
                out.splice(l + 1..=b.last, ["  sorry".to_string()]);
            } else {
                let at = lines[l].find(":=")?;
                out[l] = format!("{}:= sorry", &lines[l][..at]);
            }
            format!("the body of {} replaced by `sorry`", name_of(b))
        }
        EditKind::AddTheorem | EditKind::AddInstance | EditKind::AddOpen => {
            let b = pick(&after_header, rng)?;
            let new = match kind {
                EditKind::AddTheorem => format!("theorem edit_replay_{k} : True := trivial"),
                EditKind::AddInstance => {
                    format!("instance edit_replay_inst_{k} : Inhabited (Fin 1) := ⟨0⟩")
                }
                _ => "open Function".to_string(),
            };
            out.splice(b.start..b.start, [new.clone(), String::new()]);
            format!("`{new}` before line {}", b.start + 1)
        }
        EditKind::Delete => {
            let b = pick(&named_theorems, rng)?;
            out.drain(b.start..b.end);
            format!("{} deleted", name_of(b))
        }
        EditKind::Swap => {
            let pairs: Vec<(&Block, &Block)> = bs
                .windows(2)
                .filter(|w| w[0].decl == Decl::Theorem && w[1].decl == Decl::Theorem)
                .map(|w| (&w[0], &w[1]))
                .collect();
            let &(a, b) = pick(&pairs, rng)?;
            let mut swapped: Vec<String> = out[b.start..b.end].to_vec();
            swapped.extend_from_slice(&out[a.start..a.end]);
            out.splice(a.start..b.end, swapped);
            format!("{} and {} swapped", name_of(a), name_of(b))
        }
        EditKind::BlankLines => {
            let b = pick(&after_header, rng)?;
            let n = 1 + rng.below(3);
            out.splice(b.start..b.start, std::iter::repeat_n(String::new(), n));
            format!("{n} blank lines before line {}", b.start + 1)
        }
        EditKind::Imports => {
            let pairs: Vec<(&Block, &Block)> = bs
                .windows(2)
                .filter(|w| w[0].decl == Decl::Import && w[1].decl == Decl::Import)
                .map(|w| (&w[0], &w[1]))
                .collect();
            let &(a, b) = pick(&pairs, rng)?;
            out.swap(a.head, b.head);
            format!("imports on lines {} and {} swapped", a.head + 1, b.head + 1)
        }
        EditKind::Revert => {
            if text == original {
                return None;
            }
            return Some((original.to_string(), "the original text back".into()));
        }
    };
    let new = out.join("\n");
    (new != text).then_some((new, desc))
}

/// One random edit of `text` among `kinds` (their weights): its kind, the new text and its
/// description; the original text back when no kind applies.
fn edit(
    text: &str,
    original: &str,
    k: usize,
    kinds: &[(EditKind, &'static str, u64)],
    target: Option<&str>,
    rng: &mut Rng,
) -> (EditKind, String, String) {
    let total: u64 = kinds.iter().map(|(_, _, w)| w).sum();
    for _ in 0..32 {
        let mut r = rng.next() % total.max(1);
        let kind = kinds
            .iter()
            .find(|(_, _, w)| {
                if r < *w {
                    true
                } else {
                    r -= w;
                    false
                }
            })
            .map_or(EditKind::Revert, |(kd, _, _)| *kd);
        if let Some((t, d)) = apply(kind, text, original, k, target, rng) {
            return (kind, t, d);
        }
    }
    (
        EditKind::Revert,
        original.to_string(),
        "the original text back".into(),
    )
}

/// The kinds `--kinds` names (comma-separated), or all of them.
pub(crate) fn kinds_arg(list: Option<&str>) -> Result<Vec<(EditKind, &'static str, u64)>, String> {
    let Some(list) = list else {
        return Ok(KINDS.to_vec());
    };
    list.split(',')
        .map(|n| {
            KINDS
                .iter()
                .find(|(_, name, _)| *name == n)
                .copied()
                .ok_or_else(|| {
                    let names: Vec<&str> = KINDS.iter().map(|(_, n, _)| *n).collect();
                    format!("--kinds: {n} is not one of {}", names.join(", "))
                })
        })
        .collect()
}

/// An editing session of the file `rel` (its text `original`): the original text, then `edits`
/// edits each of the last version, as (kind, description, text), reproducible from `seed` and
/// `rel`. With `same_proof` K > 0, every K edits pick a theorem proved by tactics and each edit
/// adds a `skip` or a failing tactic to its proof; otherwise the edits are drawn among `kinds`.
pub(crate) fn session(
    original: &str,
    rel: &Path,
    seed: u64,
    edits: usize,
    same_proof: usize,
    kinds: &[(EditKind, &'static str, u64)],
) -> Vec<(&'static str, String, String)> {
    let mut rng = Rng(seed ^ fnv1a(rel.to_string_lossy().as_bytes()));
    let mut texts: Vec<(&'static str, String, String)> = vec![(
        "original",
        "the original text".to_string(),
        original.to_string(),
    )];
    // `--same-proof`: the proof being typed in.
    let mut target: Option<String> = None;
    let typing = [
        (EditKind::ProofNoop, "proof-noop", 3),
        (EditKind::ProofFail, "proof-fail", 1),
    ];
    for k in 1..=edits {
        if same_proof > 0 && (k - 1).is_multiple_of(same_proof) {
            let lines: Vec<&str> = texts[k - 1].2.split('\n').collect();
            let named: Vec<String> = blocks(&lines)
                .into_iter()
                .filter(|b| !b.tactics.is_empty())
                .filter_map(|b| b.name)
                .collect();
            target = pick(&named, &mut rng).cloned();
        }
        let (kd, t, d) = match &target {
            Some(name) => edit(&texts[k - 1].2, original, k, &typing, Some(name), &mut rng),
            None => edit(&texts[k - 1].2, original, k, kinds, None, &mut rng),
        };
        texts.push((kind_name(kd), d, t));
    }
    texts
}

pub(crate) fn median(mut v: Vec<f64>) -> Option<f64> {
    if v.is_empty() {
        return None;
    }
    v.sort_by(|a, b| a.total_cmp(b));
    Some(v[v.len() / 2])
}

pub(crate) fn fmt_ms(v: Option<f64>) -> String {
    v.map_or("-".into(), |x| format!("{x:.0}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "import Mathlib.Order.Basic
import Mathlib.Logic.Basic

/-! # A module doc
with `theorem fake : True` inside -/

namespace Foo

/-- A docstring. -/
@[simp]
theorem one_add (n : Nat) : 1 + n = n + 1 := by
  rw [Nat.add_comm]
  -- a comment
  · rfl

lemma two : 2 = 2 := rfl

def five : Nat :=
  5

private def six : Nat := 6

@[simp] protected theorem three (h : True) : 3 = 3 := by
  trivial

end Foo
";

    fn split(text: &str) -> Vec<&str> {
        text.split('\n').collect()
    }

    /// spec 030 FR21: the edits see a file's commands: docstrings and attributes join the
    /// declaration after them, and a comment's text starts nothing.
    #[test]
    fn edit_replay_finds_the_commands() {
        let lines = split(FILE);
        let bs = blocks(&lines);
        let summary: Vec<(Decl, Option<&str>, usize)> = bs
            .iter()
            .map(|b| (b.decl, b.name.as_deref(), b.start + 1))
            .collect();
        assert_eq!(
            summary,
            vec![
                (Decl::Import, None, 1),
                (Decl::Import, None, 2),
                (Decl::Other, None, 4),
                (Decl::Other, None, 7),
                (Decl::Theorem, Some("one_add"), 9),
                (Decl::Theorem, Some("two"), 16),
                (Decl::Def, Some("five"), 18),
                (Decl::Def, Some("six"), 21),
                (Decl::Theorem, Some("three"), 23),
                (Decl::Other, None, 26),
            ]
        );
        let one_add = &bs[4];
        assert_eq!(one_add.head + 1, 11);
        assert_eq!(one_add.by_line.map(|l| l + 1), Some(11));
        // The comment line is not a tactic.
        let tactics: Vec<usize> = one_add.tactics.iter().map(|l| l + 1).collect();
        assert_eq!(tactics, vec![12, 14]);
        assert!(bs[5].tactics.is_empty());
    }

    fn edited(kind: EditKind, seed: u64) -> Option<String> {
        let mut rng = Rng(seed);
        apply(kind, FILE, FILE, 7, None, &mut rng).map(|(t, _)| t)
    }

    /// spec 030 FR21: each kind of edit makes the change it names.
    #[test]
    fn edit_replay_edits_do_what_they_say() {
        for seed in 0..16 {
            let t = edited(EditKind::ProofNoop, seed).unwrap();
            assert!(t.contains("\n  skip\n"), "{t}");
            let t = edited(EditKind::ProofFail, seed).unwrap();
            assert!(t.contains("\n  fail \"edit-replay 7\"\n"), "{t}");
            let t = edited(EditKind::ProofSorry, seed).unwrap();
            assert!(t.contains(":= by\n  sorry\n"), "{t}");
            assert!(
                !t.contains("rw [Nat.add_comm]") || !t.contains("  trivial"),
                "{t}"
            );
            let t = edited(EditKind::Rename, seed).unwrap();
            assert!(
                t.contains("theorem one_add_er7 (n")
                    || t.contains("lemma two_er7 :")
                    || t.contains("theorem three_er7 (h"),
                "{t}"
            );
            let t = edited(EditKind::Restate, seed).unwrap();
            assert!(t.contains(" (edit_replay_7 : True)"), "{t}");
            let t = edited(EditKind::DefBody, seed).unwrap();
            assert!(
                t.contains("def five : Nat :=\n  sorry\n")
                    || t.contains("def six : Nat := sorry\n"),
                "{t}"
            );
            for (kind, new) in [
                (
                    EditKind::AddTheorem,
                    "theorem edit_replay_7 : True := trivial\n\n",
                ),
                (EditKind::AddInstance, "instance edit_replay_inst_7"),
                (EditKind::AddOpen, "open Function\n\n"),
            ] {
                let t = edited(kind, seed).unwrap();
                let at = t.find(new).unwrap_or_else(|| panic!("{t}"));
                // Never above the imports.
                assert!(at > FILE.find("import Mathlib.Logic.Basic").unwrap(), "{t}");
            }
            let t = edited(EditKind::Delete, seed).unwrap();
            assert_eq!(
                ["one_add", "lemma two", "three"]
                    .iter()
                    .filter(|n| !t.contains(*n))
                    .count(),
                1,
                "{t}"
            );
            let t = edited(EditKind::BlankLines, seed).unwrap();
            assert!(t.len() > FILE.len() && t.replace('\n', "") == FILE.replace('\n', ""));
            let t = edited(EditKind::Imports, seed).unwrap();
            assert!(t.starts_with("import Mathlib.Logic.Basic\nimport Mathlib.Order.Basic\n"));
        }
        // `one_add` and `two` are the only adjacent theorems.
        let t = edited(EditKind::Swap, 1).unwrap();
        assert!(
            t.find("lemma two").unwrap() < t.find("theorem one_add").unwrap(),
            "{t}"
        );
        // The original text has nothing to revert.
        assert!(edited(EditKind::Revert, 1).is_none());
        // `--same-proof`: a target keeps the edits in that proof.
        for seed in 0..8 {
            let mut rng = Rng(seed);
            let (t, _) =
                apply(EditKind::ProofNoop, FILE, FILE, 7, Some("three"), &mut rng).unwrap();
            assert!(t.contains(":= by\n  skip\n  trivial\n"), "{t}");
        }
    }

    /// spec 030 FR21: a session is reproducible from its seed, and every kind shows up.
    #[test]
    fn edit_replay_sessions_are_reproducible() {
        let session = |seed: u64| {
            let mut rng = Rng(seed);
            let mut text = FILE.to_string();
            let mut kinds = Vec::new();
            for k in 1..=200 {
                let (kind, t, _) = edit(&text, FILE, k, &KINDS, None, &mut rng);
                text = t;
                kinds.push(kind);
            }
            (kinds, text)
        };
        assert_eq!(session(3), session(3));
        let (kinds, _) = session(3);
        for (kind, name, _) in KINDS {
            assert!(kinds.contains(&kind), "{name} never drawn");
        }
    }

    /// spec 030 FR21: comments nest, `--` ends a line outside them, strings hide both.
    #[test]
    fn comment_depth_follows_lean() {
        assert_eq!(comment_depth("/- a /- b -/", 0), 1);
        assert_eq!(comment_depth("-/", 1), 0);
        assert_eq!(comment_depth("x -- /- not a comment", 0), 0);
        assert_eq!(comment_depth("\"/-\" x", 0), 0);
        assert_eq!(comment_depth("/-- doc -/ theorem x", 0), 0);
    }
}
