//! `cargo xtask spec-check`: the checks of specs/README.md ("The check"). It fails when a spec
//! directory or header is malformed or a status isn't allowed; when requirement or decision
//! numbers repeat, or a number of the previous commit's specs disappears instead of being
//! retired; when an Active spec has a live requirement without a Verification row, or an entry
//! that doesn't resolve (a Rust test or doctest by name, an xtask subcommand, an oracle corpus,
//! a CI step); when code cites `spec NNN FR<n>` for a missing or retired requirement; when a
//! "Builds on" or "Supersedes" reference points at a missing spec. It prints a coverage table,
//! and `--json` the same data for the oracle's scoreboard.

use crate::util::{Args, repo_root, walk};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  spec-check [--json] [--base REV]
      Check specs/ as specs/README.md says (\"The check\"): directories, headers, statuses,
      requirement and decision numbers (and, against REV, default HEAD^, that none disappears
      instead of being retired), Active specs' Verification entries resolving to Rust tests or
      doctests, xtask subcommands, oracle corpora and CI steps, code citations `spec NNN FR<n>`,
      and Builds on / Supersedes links. Prints a coverage table (--json: machine-readable).
";

/// One requirement.
#[derive(Clone, Debug, PartialEq)]
pub struct Req {
    pub n: u32,
    pub title: String,
    pub review: bool,
    pub retired: bool,
    /// `Supersedes spec NNN FRm` references in its text: (spec, requirement).
    pub supersedes: Vec<(u32, Option<u32>)>,
}

/// One row of a Verification plan.
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    pub req: u32,
    pub cell: String,
    pub level: String,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Status {
    Draft,
    Active,
    SupersededBy(u32),
}

/// A parsed spec.md.
#[derive(Clone, Debug)]
pub struct Spec {
    pub number: u32,
    pub slug: String,
    pub status: Status,
    pub owner: String,
    pub created: String,
    pub builds_on: Vec<u32>,
    pub reqs: Vec<Req>,
    pub rows: Vec<Row>,
    pub decisions: Vec<u32>,
    pub questions: Vec<u32>,
}

impl Spec {
    pub fn id(&self) -> String {
        format!("{:03}-{}", self.number, self.slug)
    }
}

/// `NNN-slug` → (NNN, slug).
pub fn parse_dir_name(name: &str) -> Option<(u32, String)> {
    let (num, slug) = name.split_once('-')?;
    if num.len() != 3 || !num.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let ok = !slug.is_empty()
        && slug
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        && !slug.starts_with('-')
        && !slug.ends_with('-');
    ok.then(|| (num.parse().unwrap(), slug.to_string()))
}

/// The numbers of `spec NNN` mentions in `text` (with the requirement when `FR<n>` follows).
pub fn spec_refs(text: &str) -> Vec<(u32, Option<u32>)> {
    let mut out = vec![];
    let mut rest = text;
    while let Some(i) = rest.find("spec ") {
        let after = &rest[i + 5..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        // A word ending in "spec" (e.g. "respec ") is not a reference.
        let starts = i == 0
            || !rest[..i]
                .chars()
                .last()
                .is_some_and(|c| c.is_ascii_alphanumeric());
        if starts && digits.len() == 3 {
            let tail = &after[3..];
            let fr = tail
                .strip_prefix(" FR")
                .map(|t| {
                    t.chars()
                        .take_while(|c| c.is_ascii_digit())
                        .collect::<String>()
                })
                .filter(|d| !d.is_empty())
                .map(|d| d.parse().unwrap());
            out.push((digits.parse().unwrap(), fr));
        }
        rest = &rest[i + 5..];
    }
    out
}

/// The sections of a spec, in the order they must appear (`true`: required).
const SECTIONS: &[(&str, bool)] = &[
    ("Intent", true),
    ("Terms", false),
    ("Requirements", true),
    ("Verification plan", true),
    ("Decision log", true),
    ("Open questions", false),
];

/// Parses spec.md text for the directory `dir_name`; errors are listed, not fatal, so one run
/// reports them all.
pub fn parse_spec(dir_name: &str, text: &str, errors: &mut Vec<String>) -> Option<Spec> {
    let ctx = |m: String| format!("specs/{dir_name}/spec.md: {m}");
    let Some((number, slug)) = parse_dir_name(dir_name) else {
        errors.push(format!(
            "specs/{dir_name}: a spec directory is named NNN-slug (3 digits, lowercase slug)"
        ));
        return None;
    };
    let header = text.lines().find(|l| !l.trim().is_empty()).unwrap_or("");
    let mut fields: BTreeMap<&str, String> = BTreeMap::new();
    let mut order = vec![];
    for part in header.split(" · ") {
        let Some(rest) = part.trim().strip_prefix("**") else {
            continue;
        };
        let Some((key, value)) = rest.split_once("**:") else {
            continue;
        };
        order.push(key.to_string());
        fields.insert(
            match key {
                "ID" => "ID",
                "Created" => "Created",
                "Status" => "Status",
                "Decider" => "Decider",
                "Owner" => "Owner",
                "Builds on" => "Builds on",
                _ => {
                    errors.push(ctx(format!("unknown header field {key:?}")));
                    continue;
                }
            },
            value.trim().to_string(),
        );
    }
    let want = ["ID", "Created", "Status", "Decider", "Owner", "Builds on"];
    if order != want {
        errors.push(ctx(format!(
            "the header line must be `**ID**: ... · **Created**: ... · **Status**: ... · **Decider**: ... · **Owner**: ... · **Builds on**: ...` (found fields {order:?})"
        )));
    }
    let id = fields.get("ID").cloned().unwrap_or_default();
    if id.trim_matches('`') != dir_name || !id.starts_with('`') {
        errors.push(ctx(format!("the ID {id} is not `{dir_name}`")));
    }
    let created = fields.get("Created").cloned().unwrap_or_default();
    let date_ok = created.len() == 10
        && created.bytes().enumerate().all(|(i, b)| {
            if i == 4 || i == 7 {
                b == b'-'
            } else {
                b.is_ascii_digit()
            }
        });
    if !date_ok {
        errors.push(ctx(format!("Created {created:?} is not YYYY-MM-DD")));
    }
    let status_text = fields.get("Status").cloned().unwrap_or_default();
    let status = match status_text.as_str() {
        "Draft" => Status::Draft,
        "Active" => Status::Active,
        s => match s
            .strip_prefix("Superseded by ")
            .map(|n| n.trim_start_matches("spec ").trim())
            .filter(|n| n.len() == 3 && n.bytes().all(|b| b.is_ascii_digit()))
        {
            Some(n) => Status::SupersededBy(n.parse().unwrap()),
            None => {
                errors.push(ctx(format!(
                    "Status {s:?} is not Draft, Active or Superseded by NNN"
                )));
                Status::Draft
            }
        },
    };
    let builds_on_text = fields.get("Builds on").cloned().unwrap_or_default();
    let builds_on: Vec<u32> = if builds_on_text == "—" || builds_on_text == "-" {
        vec![]
    } else {
        let refs = spec_refs(&builds_on_text);
        if refs.is_empty() {
            errors.push(ctx(format!(
                "Builds on {builds_on_text:?}: expected `spec NNN, …` or `—`"
            )));
        }
        refs.into_iter().map(|(n, _)| n).collect()
    };
    // Sections.
    let mut sections: Vec<(String, Vec<&str>)> = vec![];
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("## ") {
            sections.push((name.trim().to_string(), vec![]));
        } else if let Some(last) = sections.last_mut() {
            last.1.push(line);
        }
    }
    let names: Vec<&str> = sections.iter().map(|(n, _)| n.as_str()).collect();
    let mut pos = 0;
    for n in &names {
        match SECTIONS[pos..].iter().position(|(s, _)| s == n) {
            Some(k) => {
                for (s, required) in &SECTIONS[pos..pos + k] {
                    if *required {
                        errors.push(ctx(format!("section `## {s}` is missing")));
                    }
                }
                pos += k + 1;
            }
            None => errors.push(ctx(format!(
                "section `## {n}` is unknown or out of order (order: {})",
                SECTIONS
                    .iter()
                    .map(|(s, _)| *s)
                    .collect::<Vec<_>>()
                    .join(", ")
            ))),
        }
    }
    for (s, required) in &SECTIONS[pos.min(SECTIONS.len())..] {
        if *required {
            errors.push(ctx(format!("section `## {s}` is missing")));
        }
    }
    let section = |name: &str| -> Vec<&str> {
        sections
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, l)| l.clone())
            .unwrap_or_default()
    };
    // Requirements.
    let mut reqs = vec![];
    for line in section("Requirements") {
        let Some(rest) = line.strip_prefix("- **FR") else {
            if line.trim_start().starts_with("- **") {
                errors.push(ctx(format!(
                    "a requirement line must start `- **FR<n> — `: {line}"
                )));
            }
            continue;
        };
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        let after = &rest[digits.len()..];
        let Some(title_rest) = after.strip_prefix(" — ") else {
            errors.push(ctx(format!(
                "a requirement line must be `- **FR<n> — <title>.** …`: {line}"
            )));
            continue;
        };
        let Some((title, body)) = title_rest.split_once("**") else {
            errors.push(ctx(format!(
                "a requirement's title must end with `.**`: {line}"
            )));
            continue;
        };
        if digits.is_empty() {
            errors.push(ctx(format!("a requirement without a number: {line}")));
            continue;
        }
        let title = title.trim_end_matches('.').to_string();
        reqs.push(Req {
            n: digits.parse().unwrap(),
            retired: title.starts_with("Retired"),
            review: body.trim_start().starts_with("*(review)*"),
            supersedes: body
                .match_indices("Supersedes ")
                .flat_map(|(i, _)| {
                    spec_refs(&body[i + "Supersedes ".len()..])
                        .into_iter()
                        .take(1)
                })
                .collect(),
            title,
        });
    }
    let mut seen = BTreeSet::new();
    for r in &reqs {
        if !seen.insert(r.n) {
            errors.push(ctx(format!("FR{} is used twice", r.n)));
        }
    }
    // Verification plan.
    let mut rows = vec![];
    for line in section("Verification plan") {
        let line = line.trim();
        if !line.starts_with('|') {
            continue;
        }
        let cells: Vec<&str> = line
            .trim_matches('|')
            .split('|')
            .map(|c| c.trim())
            .collect();
        let Some(req) = cells.first().and_then(|c| c.strip_prefix("FR")) else {
            continue; // the header and the separator
        };
        let Ok(n) = req.parse::<u32>() else {
            errors.push(ctx(format!("a Verification row names {:?}", cells[0])));
            continue;
        };
        if cells.len() != 3 {
            errors.push(ctx(format!(
                "FR{n}'s Verification row needs 3 cells: {line}"
            )));
            continue;
        }
        rows.push(Row {
            req: n,
            cell: cells[1].to_string(),
            level: cells[2].to_string(),
        });
    }
    // Decisions and questions.
    let numbered = |lines: Vec<&str>, prefix: &str| -> Vec<u32> {
        lines
            .iter()
            .filter_map(|l| l.strip_prefix(prefix))
            .filter_map(|r| {
                let d: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
                d.parse().ok()
            })
            .collect()
    };
    let decisions = numbered(section("Decision log"), "### DEC-");
    let questions = numbered(section("Open questions"), "- **OQ");
    for (what, list) in [("DEC", &decisions), ("OQ", &questions)] {
        let mut seen = BTreeSet::new();
        for n in list {
            if !seen.insert(*n) {
                errors.push(ctx(format!("{what}-{n} is used twice")));
            }
        }
    }
    Some(Spec {
        number,
        slug,
        status,
        owner: fields.get("Owner").cloned().unwrap_or_default(),
        created,
        builds_on,
        reqs,
        rows,
        decisions,
        questions,
    })
}

/// The entries of a Verification cell: the backticked parts, plus `TODO` when the cell says it
/// outside backticks.
pub fn cell_entries(cell: &str) -> Vec<String> {
    let mut out = vec![];
    let mut inside = false;
    let mut cur = String::new();
    let mut outside = String::new();
    for c in cell.chars() {
        if c == '`' {
            if inside {
                out.push(cur.trim().to_string());
                cur.clear();
            }
            inside = !inside;
        } else if inside {
            cur.push(c);
        } else {
            outside.push(c);
        }
    }
    if outside.contains("TODO") {
        out.insert(0, "TODO".to_string());
    }
    out
}

/// What entries can resolve to.
#[derive(Default)]
pub struct Resolver {
    pub tests: BTreeSet<String>,
    pub xtask: BTreeSet<String>,
    pub corpora: BTreeSet<String>,
    pub ci: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Resolution {
    Resolved,
    Todo,
    Review,
    Missing(String),
}

impl Resolver {
    pub fn resolve(&self, entry: &str, review_allowed: bool) -> Resolution {
        if entry.starts_with("TODO") {
            return Resolution::Todo;
        }
        if let Some(what) = entry.strip_prefix("review:") {
            return if review_allowed && !what.trim().is_empty() {
                Resolution::Review
            } else {
                Resolution::Missing(format!(
                    "`{entry}`: a review entry needs a requirement marked *(review)*"
                ))
            };
        }
        if let Some(rest) = entry.strip_prefix("xtask ") {
            let cmd = rest.split_whitespace().next().unwrap_or("");
            return if self.xtask.contains(cmd) {
                Resolution::Resolved
            } else {
                Resolution::Missing(format!("`{entry}`: no xtask subcommand {cmd:?}"))
            };
        }
        if let Some(rest) = entry.strip_prefix("oracle ") {
            let c = rest.split_whitespace().next().unwrap_or("");
            return if self.corpora.contains(c) {
                Resolution::Resolved
            } else {
                Resolution::Missing(format!("`{entry}`: no oracle corpus or mode {c:?}"))
            };
        }
        if let Some(rest) = entry.strip_prefix("ci ") {
            return if self.ci.contains(rest.trim()) {
                Resolution::Resolved
            } else {
                Resolution::Missing(format!(
                    "`{entry}`: no CI job or step named or running {:?}",
                    rest.trim()
                ))
            };
        }
        let name = entry.trim_end_matches("()");
        if !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':')
        {
            let short = name.rsplit("::").next().unwrap_or(name);
            return if self.tests.contains(short) {
                Resolution::Resolved
            } else {
                Resolution::Missing(format!(
                    "`{entry}`: no #[test] function or doctest named {short:?}"
                ))
            };
        }
        Resolution::Missing(format!(
            "`{entry}`: not a test name, `xtask …`, `oracle …`, `ci …` or `review: …`"
        ))
    }
}

/// The Rust sources of the repository (crates/ and xtask/, no build output).
fn rust_files(root: &Path) -> Vec<PathBuf> {
    let mut files = vec![];
    for d in ["crates", "xtask"] {
        walk(&root.join(d), &mut files);
    }
    files.retain(|p| {
        p.extension().is_some_and(|e| e == "rs")
            && !p.components().any(|c| c.as_os_str() == "target")
    });
    files.sort();
    files
}

/// `#[test]` functions and items with a doctest (a fenced code block in their doc comment), by
/// name.
pub fn test_names(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut pending_test = false;
    let mut doc_fence = false;
    for line in &lines {
        let t = line.trim_start();
        if t.starts_with("///") || t.starts_with("//!") {
            if t.contains("```") {
                doc_fence = true;
            }
            continue;
        }
        if t.starts_with("#[test]") || t.starts_with("#[tokio::test") {
            pending_test = true;
            continue;
        }
        if t.starts_with("#[") || t.is_empty() || t.starts_with("//") {
            continue;
        }
        if pending_test || doc_fence {
            if let Some(name) = item_name(t) {
                out.insert(name);
            }
        }
        pending_test = false;
        doc_fence = false;
    }
    out
}

/// The name of the item a line declares (`pub fn foo(`, `struct Foo`, `mod foo`, …).
fn item_name(line: &str) -> Option<String> {
    let mut words = line.split(|c: char| {
        c.is_whitespace() || c == '(' || c == '<' || c == '{' || c == ';' || c == ':'
    });
    let mut prev = "";
    for w in words.by_ref() {
        if matches!(
            prev,
            "fn" | "struct"
                | "enum"
                | "trait"
                | "mod"
                | "macro_rules!"
                | "type"
                | "const"
                | "static"
        ) && !w.is_empty()
        {
            return Some(w.trim_end_matches('!').to_string());
        }
        if !w.is_empty() {
            prev = w;
        }
    }
    None
}

/// `Some("name") =>` arms of xtask's main.
fn xtask_commands(root: &Path) -> BTreeSet<String> {
    let text = std::fs::read_to_string(root.join("xtask/src/main.rs")).unwrap_or_default();
    let mut out = BTreeSet::new();
    for part in text.split("Some(\"").skip(1) {
        if let Some((name, rest)) = part.split_once('"') {
            if rest.trim_start().starts_with(')') {
                out.insert(name.to_string());
            }
        }
    }
    out
}

/// Every job id, job or step `name:` and step `run:` command of the CI workflows.
fn ci_steps(root: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(entries) = std::fs::read_dir(root.join(".github/workflows")) else {
        return out;
    };
    for e in entries.flatten() {
        let Ok(text) = std::fs::read_to_string(e.path()) else {
            continue;
        };
        let mut in_jobs = false;
        for line in text.lines() {
            let t = line.trim_start();
            let indent = line.len() - t.len();
            if line.starts_with("jobs:") {
                in_jobs = true;
                continue;
            }
            if in_jobs && indent == 2 && t.ends_with(':') && !t.starts_with('-') {
                out.insert(t.trim_end_matches(':').to_string());
            }
            let t = t.strip_prefix("- ").unwrap_or(t);
            for key in ["run: ", "name: "] {
                if let Some(v) = t.strip_prefix(key) {
                    out.insert(v.trim().trim_matches('"').to_string());
                }
            }
        }
    }
    out
}

/// The spec directories and texts at `rev` (`git show`), or `None` when git has no such
/// revision (a shallow clone).
fn specs_at(root: &Path, rev: &str) -> Option<BTreeMap<String, String>> {
    let o = Command::new("git")
        .args(["ls-tree", "--name-only", &format!("{rev}:specs")])
        .current_dir(root)
        .output()
        .ok()?;
    if !o.status.success() {
        return None;
    }
    let mut out = BTreeMap::new();
    for dir in String::from_utf8_lossy(&o.stdout).lines() {
        if parse_dir_name(dir).is_none() {
            continue;
        }
        let o = Command::new("git")
            .args(["show", &format!("{rev}:specs/{dir}/spec.md")])
            .current_dir(root)
            .output()
            .ok()?;
        if o.status.success() {
            out.insert(
                dir.to_string(),
                String::from_utf8_lossy(&o.stdout).to_string(),
            );
        }
    }
    Some(out)
}

/// One spec's coverage line.
#[derive(Debug)]
pub struct Coverage {
    pub id: String,
    pub status: String,
    pub owner: String,
    pub live: usize,
    pub retired: usize,
    /// Live requirements with at least one resolving test, command, corpus or CI entry.
    pub verified: usize,
    /// Live requirements covered by review only.
    pub review_only: usize,
    /// Live requirements still marked TODO, or without any entry that resolves.
    pub open: usize,
    /// `spec NNN FR<n>` citations of this spec in the code.
    pub citations: usize,
    pub created: String,
    /// Open questions.
    pub questions: usize,
}

/// Checks every spec against the repository; returns the coverage and the errors.
pub fn check(
    specs: &[Spec],
    previous: Option<&BTreeMap<String, Vec<Spec>>>,
    resolver: &Resolver,
    citations: &[(String, u32, Option<u32>)],
    errors: &mut Vec<String>,
) -> Vec<Coverage> {
    let by_number: BTreeMap<u32, &Spec> = specs.iter().map(|s| (s.number, s)).collect();
    // Numbers never reused, nothing disappears.
    if let Some(prev) = previous {
        for (dir, old) in prev {
            for o in old {
                match by_number.get(&o.number) {
                    None => errors.push(format!(
                        "spec {} ({dir}) disappeared: a spec is superseded or retired, never removed",
                        o.id()
                    )),
                    Some(s) if s.slug != o.slug => errors.push(format!(
                        "spec number {:03} was {} and is now {}: numbers are never reused",
                        o.number,
                        o.id(),
                        s.id()
                    )),
                    Some(s) => {
                        for r in &o.reqs {
                            if !s.reqs.iter().any(|x| x.n == r.n) {
                                errors.push(format!(
                                    "spec {} FR{} disappeared: list it as `- **FR{} — Retired (date).** <why>`",
                                    s.id(),
                                    r.n,
                                    r.n
                                ));
                            }
                        }
                        for d in &o.decisions {
                            if !s.decisions.contains(d) {
                                errors.push(format!("spec {} DEC-{d} disappeared", s.id()));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut out = vec![];
    for s in specs {
        let id = s.id();
        for b in &s.builds_on {
            if !by_number.contains_key(b) {
                errors.push(format!(
                    "spec {id}: Builds on spec {b:03}, which doesn't exist"
                ));
            }
        }
        if let Status::SupersededBy(n) = s.status {
            if !by_number.contains_key(&n) {
                errors.push(format!(
                    "spec {id}: superseded by spec {n:03}, which doesn't exist"
                ));
            }
        }
        for r in &s.reqs {
            for (sn, fr) in &r.supersedes {
                match by_number.get(sn) {
                    None => errors.push(format!(
                        "spec {id} FR{}: supersedes spec {sn:03}, which doesn't exist",
                        r.n
                    )),
                    Some(t) => {
                        if let Some(f) = fr {
                            if !t.reqs.iter().any(|x| x.n == *f) {
                                errors.push(format!(
                                    "spec {id} FR{}: supersedes spec {sn:03} FR{f}, which doesn't exist",
                                    r.n
                                ));
                            }
                        }
                    }
                }
            }
        }
        for row in &s.rows {
            if !s.reqs.iter().any(|r| r.n == row.req) {
                errors.push(format!(
                    "spec {id}: a Verification row for FR{}, which isn't a requirement",
                    row.req
                ));
            }
        }
        let (mut live, mut retired, mut verified, mut review_only, mut open) = (0, 0, 0, 0, 0);
        for r in &s.reqs {
            if r.retired {
                retired += 1;
                continue;
            }
            live += 1;
            let rows: Vec<&Row> = s.rows.iter().filter(|x| x.req == r.n).collect();
            let entries: Vec<String> = rows.iter().flat_map(|x| cell_entries(&x.cell)).collect();
            let mut any = false;
            let mut review = false;
            let mut todo = false;
            for e in &entries {
                match resolver.resolve(e, r.review) {
                    Resolution::Resolved => any = true,
                    Resolution::Review => review = true,
                    Resolution::Todo => todo = true,
                    Resolution::Missing(why) => {
                        if s.status == Status::Active {
                            errors.push(format!("spec {id} FR{}: {why}", r.n));
                        }
                    }
                }
            }
            if s.status == Status::Active {
                if rows.is_empty() {
                    errors.push(format!("spec {id} FR{}: an Active spec's live requirement needs a Verification row", r.n));
                } else if todo {
                    errors.push(format!(
                        "spec {id} FR{}: an Active spec may not have TODO",
                        r.n
                    ));
                } else if !any && !review {
                    errors.push(format!(
                        "spec {id} FR{}: no Verification entry resolves",
                        r.n
                    ));
                }
            }
            if any && !todo {
                verified += 1;
            } else if review && !todo {
                review_only += 1;
            } else {
                open += 1;
            }
        }
        out.push(Coverage {
            id: id.clone(),
            status: match s.status {
                Status::Draft => "Draft".into(),
                Status::Active => "Active".into(),
                Status::SupersededBy(n) => format!("Superseded by {n:03}"),
            },
            owner: s.owner.clone(),
            live,
            retired,
            verified,
            review_only,
            open,
            citations: citations.iter().filter(|(_, n, _)| *n == s.number).count(),
            created: s.created.clone(),
            questions: s.questions.len(),
        });
    }
    // Citations in code: `spec NNN FR<n>` (a bare `spec NNN` is a mention, e.g. of a spec still
    // to be written, and is only counted).
    for (file, n, fr) in citations {
        let Some(f) = fr else {
            continue;
        };
        match by_number.get(n) {
            None => errors.push(format!(
                "{file}: cites spec {n:03} FR{f}, but spec {n:03} doesn't exist"
            )),
            Some(s) => match s.reqs.iter().find(|r| r.n == *f) {
                None => errors.push(format!(
                    "{file}: cites spec {n:03} FR{f}, which doesn't exist"
                )),
                Some(r) if r.retired => {
                    errors.push(format!("{file}: cites spec {n:03} FR{f}, which is retired"))
                }
                _ => {}
            },
        }
    }
    out
}

/// Reads the specs under `<root>/specs`.
fn read_specs(root: &Path, errors: &mut Vec<String>) -> Vec<Spec> {
    let mut specs = vec![];
    let dir = root.join("specs");
    let Ok(entries) = std::fs::read_dir(&dir) else {
        errors.push(format!("{}: no specs directory", dir.display()));
        return specs;
    };
    let mut names: Vec<String> = entries
        .flatten()
        .filter(|e| e.path().is_dir())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .collect();
    names.sort();
    for name in names {
        let p = dir.join(&name).join("spec.md");
        match std::fs::read_to_string(&p) {
            Ok(text) => {
                if let Some(s) = parse_spec(&name, &text, errors) {
                    specs.push(s);
                }
            }
            Err(_) => errors.push(format!("specs/{name}: no spec.md")),
        }
    }
    let mut seen = BTreeMap::new();
    for s in &specs {
        if let Some(other) = seen.insert(s.number, s.id()) {
            errors.push(format!(
                "spec number {:03} is used by {other} and {}",
                s.number,
                s.id()
            ));
        }
    }
    specs
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["base"])?;
    args.check(&["json", "base"])?;
    let root = repo_root();
    let mut errors = vec![];
    let specs = read_specs(&root, &mut errors);
    // The previous commit's specs.
    let base = args.value("base").unwrap_or("HEAD^").to_string();
    let mut notes = vec![];
    let previous = match specs_at(&root, &base) {
        Some(texts) => {
            let mut prev: BTreeMap<String, Vec<Spec>> = BTreeMap::new();
            let mut ignored = vec![];
            for (dir, text) in texts {
                if let Some(s) = parse_spec(&dir, &text, &mut ignored) {
                    prev.entry(dir).or_default().push(s);
                }
            }
            Some(prev)
        }
        None => {
            notes.push(format!(
                "no {base} to compare numbers against (a shallow clone?): retirements unchecked"
            ));
            None
        }
    };
    // What entries resolve to.
    let mut resolver = Resolver::default();
    let mut citations = vec![];
    for f in rust_files(&root) {
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        resolver.tests.extend(test_names(&text));
        let rel = f.strip_prefix(&root).unwrap_or(&f).display().to_string();
        for (n, fr) in spec_refs(&text) {
            citations.push((rel.clone(), n, fr));
        }
    }
    resolver.xtask = xtask_commands(&root);
    resolver.corpora = slean_oracle::corpora::all()
        .iter()
        .map(|c| c.name().to_string())
        .chain(
            ["coverage", "port-progress", "list", "diff", "diff-builds"]
                .into_iter()
                .map(String::from),
        )
        .collect();
    resolver.ci = ci_steps(&root);
    let coverage = check(
        &specs,
        previous.as_ref(),
        &resolver,
        &citations,
        &mut errors,
    );
    if args.has("json") {
        let v = json!({
            "specs": coverage.iter().map(|c| json!({
                "id": c.id, "status": c.status, "owner": c.owner, "live": c.live,
                "retired": c.retired, "verified": c.verified, "review_only": c.review_only,
                "open": c.open, "citations": c.citations, "created": c.created,
                "open_questions": c.questions,
            })).collect::<Vec<_>>(),
            "errors": errors,
            "notes": notes,
        });
        println!("{}", serde_json::to_string_pretty(&v).unwrap());
    } else {
        println!(
            "| spec | status | owner | live requirements | verified | review only | open | retired | cited in code |"
        );
        println!("|---|---|---|--:|--:|--:|--:|--:|--:|");
        for c in &coverage {
            println!(
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} |",
                c.id,
                c.status,
                c.owner,
                c.live,
                c.verified,
                c.review_only,
                c.open,
                c.retired,
                c.citations
            );
        }
        for n in &notes {
            println!("note: {n}");
        }
        for e in &errors {
            println!("error: {e}");
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(format!("spec-check: {} error(s)", errors.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "**ID**: `004-gates` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001

# Gates

## Intent

x

## Requirements

- **FR1 — Main builds.** It MUST build.
- **FR2 — Retired (2026-12-09).** No longer applies.
- **FR3 — Reviewed.** *(review)* Someone checks. Supersedes spec 001 FR2.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask pre-push`; `ci cargo fmt --all --check`; `some_test` | CI |
| FR3 | `review: by hand` | review |

## Decision log

### DEC-1 — Why

y
";

    fn resolver() -> Resolver {
        let mut r = Resolver::default();
        r.tests.insert("some_test".into());
        r.xtask.insert("pre-push".into());
        r.corpora.insert("lean-tests".into());
        r.ci.insert("cargo fmt --all --check".into());
        r
    }

    fn base() -> Spec {
        let mut e = vec![];
        let t = GOOD
            .replace("`004-gates`", "`001-compatibility`")
            .replace("**Builds on**: spec 001", "**Builds on**: —");
        parse_spec("001-compatibility", &t, &mut e).unwrap()
    }

    /// spec 004 FR10: the spec check parses a well-formed spec and finds its parts.
    #[test]
    fn spec_check_parses_a_spec() {
        let mut e = vec![];
        let s = parse_spec("004-gates", GOOD, &mut e).unwrap();
        assert!(e.is_empty(), "{e:?}");
        assert_eq!(
            (s.number, s.status.clone(), s.builds_on.clone()),
            (4, Status::Active, vec![1])
        );
        assert_eq!(s.reqs.len(), 3);
        assert!(s.reqs[1].retired && s.reqs[2].review);
        assert_eq!(s.reqs[2].supersedes, vec![(1, Some(2))]);
        assert_eq!((s.rows.len(), s.decisions.clone()), (2, vec![1]));
        let mut e = vec![];
        let cov = check(&[s, base()], None, &resolver(), &[], &mut e);
        assert!(e.is_empty(), "{e:?}");
        assert_eq!(
            (
                cov[0].live,
                cov[0].verified,
                cov[0].review_only,
                cov[0].retired
            ),
            (2, 1, 1, 1)
        );
    }

    /// spec 004 FR10: the spec check rejects bad headers, unresolved entries, TODO in Active
    /// specs, reused numbers, vanished requirements and bad citations.
    #[test]
    fn spec_check_rejects_what_the_rules_forbid() {
        let mut e = vec![];
        let bad = GOOD.replace("**Status**: Active", "**Status**: Done");
        parse_spec("004-gates", &bad, &mut e);
        assert!(e.iter().any(|x| x.contains("Status \"Done\"")), "{e:?}");
        let mut e = vec![];
        parse_spec("4-gates", GOOD, &mut e);
        assert!(e[0].contains("NNN-slug"), "{e:?}");
        // An unresolved test name and a TODO in an Active spec.
        let t = GOOD.replace("`some_test`", "`no_such_test`; TODO: more");
        let mut e = vec![];
        let s = parse_spec("004-gates", &t, &mut e).unwrap();
        check(&[s, base()], None, &resolver(), &[], &mut e);
        assert!(e.iter().any(|x| x.contains("no_such_test")), "{e:?}");
        assert!(e.iter().any(|x| x.contains("may not have TODO")), "{e:?}");
        // A requirement that vanished since the previous commit, a reused spec number.
        let mut e = vec![];
        let now = parse_spec(
            "004-gates",
            &GOOD.replace(
                "- **FR3 — Reviewed.** *(review)* Someone checks. Supersedes spec 001 FR2.\n",
                "",
            ),
            &mut e,
        )
        .unwrap();
        let prev = BTreeMap::from([
            (
                "004-gates".to_string(),
                vec![parse_spec("004-gates", GOOD, &mut e).unwrap()],
            ),
            (
                "001-old".to_string(),
                vec![
                    parse_spec("001-old", &GOOD.replace("`004-gates`", "`001-old`"), &mut e)
                        .unwrap(),
                ],
            ),
        ]);
        let mut e = vec![];
        check(&[now, base()], Some(&prev), &resolver(), &[], &mut e);
        assert!(e.iter().any(|x| x.contains("FR3 disappeared")), "{e:?}");
        assert!(e.iter().any(|x| x.contains("never reused")), "{e:?}");
        // Citations of a retired or missing requirement.
        let mut e = vec![];
        let s = parse_spec("004-gates", GOOD, &mut e).unwrap();
        let cites = vec![
            ("a.rs".to_string(), 4, Some(2)),
            ("b.rs".to_string(), 4, Some(9)),
            ("c.rs".to_string(), 7, Some(1)),
            ("d.rs".to_string(), 8, None),
        ];
        check(&[s, base()], None, &resolver(), &cites, &mut e);
        // A bare mention of a spec still to be written is not a citation.
        assert!(!e.iter().any(|x| x.contains("d.rs")), "{e:?}");
        assert!(
            e.iter()
                .any(|x| x.contains("a.rs") && x.contains("retired")),
            "{e:?}"
        );
        assert!(
            e.iter().any(|x| x.contains("b.rs") && x.contains("FR9")),
            "{e:?}"
        );
        assert!(
            e.iter().any(|x| x.contains("c.rs") && x.contains("007")),
            "{e:?}"
        );
    }

    /// spec 004 FR10: tests and doctests are found by name; citations are found in text.
    #[test]
    fn spec_check_finds_tests_and_citations() {
        let src = "#[test]\n#[ignore]\nfn plain_test() {}\n/// ```\n/// assert!(true);\n/// ```\npub fn documented() {}\nfn helper() {}\n";
        let names = test_names(src);
        assert!(
            names.contains("plain_test") && names.contains("documented"),
            "{names:?}"
        );
        assert!(!names.contains("helper"));
        assert_eq!(
            spec_refs("/// spec 003 FR4: constructors; also spec 001 and respec 002"),
            vec![(3, Some(4)), (1, None)]
        );
        assert_eq!(
            cell_entries("`a`; TODO: more; `xtask b`"),
            vec!["TODO", "a", "xtask b"]
        );
    }
}
