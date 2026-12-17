//! `cargo xtask consolidate specs`: the spec consolidation of `xtask/src/consolidate/plans/specs/*.toml`
//! (format and rules: xtask/src/consolidate/plans/README.md).
//!
//! Each plan file describes one spec of the consolidated set: its number and slug, the old specs
//! merged into it (`sources`), the requirements, decisions and questions dropped as dead, text
//! edits, new requirements and decisions. The tool reads the old specs, writes the new ones
//! (header, Intent, Terms, Requirements, Verification plan, Decision log, Open questions), deletes
//! the merged and retired directories, and rewrites every citation in the repository: `spec NNN
//! FR<n>` (and lists `FR<a>, FR<b>`, `FR<a>/FR<b>`, `DEC-<n>`, `OQ<n>`), bare `spec NNN` mentions,
//! `specs/NNN-slug` paths, and the "Builds on" headers. It writes `spec-map.tsv`, the old → new
//! table. Without `--apply` it prints what it would do.
//!
//! Numbering (specs/README.md: numbers don't move): when the new spec's number is one of its
//! sources' and `renumber` is false, that source keeps its numbers and the others' kept entries
//! are appended after the highest number it used; otherwise every entry is renumbered from 1.

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// One plan file.
#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct SpecFile {
    pub spec: NewSpec,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct NewSpec {
    pub number: u32,
    pub slug: String,
    pub title: Option<String>,
    pub owner: Option<String>,
    pub status: Option<String>,
    pub sources: Vec<u32>,
    #[serde(default)]
    pub renumber: bool,
    pub builds_on: Option<Vec<u32>>,
    pub intent: Option<String>,
    pub terms: Option<String>,
    #[serde(default)]
    pub drop: Vec<DropEntry>,
    #[serde(default)]
    pub edit: Vec<EditEntry>,
    #[serde(default)]
    pub add: Vec<AddEntry>,
    #[serde(default)]
    pub add_decision: Vec<AddDecision>,
    /// `"drop"`: the sources' plan.md files are history and go (default: kept, concatenated).
    pub plans: Option<String>,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct DropEntry {
    pub id: String,
    #[serde(default)]
    pub why: String,
    pub redirect: Option<String>,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct EditEntry {
    pub id: String,
    pub find: String,
    pub replace: String,
    #[serde(default)]
    pub why: String,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct AddEntry {
    pub title: String,
    pub text: String,
    pub verification: String,
    pub level: String,
    #[serde(default)]
    pub review: bool,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct AddDecision {
    pub title: String,
    pub text: String,
}

#[derive(Deserialize, Debug, Clone, Default)]
#[serde(deny_unknown_fields)]
pub struct RetiredFile {
    #[serde(default)]
    pub retire: Vec<Retire>,
}

#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct Retire {
    pub number: u32,
    #[serde(default)]
    pub why: String,
    pub redirect: Option<u32>,
    #[serde(default)]
    pub pending: bool,
}

/// The kinds of numbered entries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    Fr,
    Dec,
    Oq,
}

impl Kind {
    fn label(self, n: u32) -> String {
        match self {
            Kind::Fr => format!("FR{n}"),
            Kind::Dec => format!("DEC-{n}"),
            Kind::Oq => format!("OQ{n}"),
        }
    }
}

/// `"013 FR4"` → (13, Fr, 4); `"014 DEC-3"`; `"027 OQ2"`.
pub fn parse_id(id: &str) -> Option<(u32, Kind, u32)> {
    let (spec, rest) = id.trim().split_once(' ')?;
    let spec: u32 = spec.parse().ok()?;
    let rest = rest.trim();
    let (kind, n) = if let Some(n) = rest.strip_prefix("DEC-") {
        (Kind::Dec, n)
    } else if let Some(n) = rest.strip_prefix("FR") {
        (Kind::Fr, n)
    } else if let Some(n) = rest.strip_prefix("OQ") {
        (Kind::Oq, n)
    } else {
        return None;
    };
    Some((spec, kind, n.parse().ok()?))
}

/// One numbered entry of a spec: its number and its whole text (first line included).
#[derive(Debug, Clone, PartialEq)]
pub struct Entry {
    pub n: u32,
    pub text: String,
}

/// A spec.md, kept as text by part.
#[derive(Debug, Clone, Default)]
pub struct Doc {
    pub number: u32,
    pub slug: String,
    /// The lines between the title and the first section (the RFC 2119 key words line).
    pub preamble: String,
    pub created: String,
    pub status: String,
    pub owner: String,
    pub builds_on: Vec<u32>,
    pub title: String,
    pub intent: String,
    pub terms: Option<String>,
    pub req_preamble: String,
    pub reqs: Vec<Entry>,
    /// Verification rows: (requirement, the whole row line).
    pub rows: Vec<(u32, String)>,
    pub dec_preamble: String,
    pub decisions: Vec<Entry>,
    pub questions: Vec<Entry>,
    /// Sections the format doesn't name, kept (name, text).
    pub other: Vec<(String, String)>,
}

/// The value of `**Field**: value` in the header line.
fn header_field(header: &str, field: &str) -> String {
    let key = format!("**{field}**:");
    header
        .split(" · ")
        .find_map(|p| p.trim().strip_prefix(&key).map(|v| v.trim().to_string()))
        .unwrap_or_default()
}

/// The spec numbers a "Builds on" value lists.
fn builds_on_numbers(v: &str) -> Vec<u32> {
    let mut out = vec![];
    for part in v.split(',') {
        let digits: String = part
            .trim()
            .trim_start_matches("spec ")
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        if let Ok(n) = digits.parse() {
            out.push(n);
        }
    }
    out
}

/// Parses a spec.md (`dir`: its `NNN-slug`).
pub fn parse_doc(dir: &str, text: &str) -> Result<Doc, String> {
    let (num, slug) = dir
        .split_once('-')
        .ok_or_else(|| format!("{dir}: not NNN-slug"))?;
    let mut d = Doc {
        number: num.parse().map_err(|_| format!("{dir}: not NNN-slug"))?,
        slug: slug.to_string(),
        ..Default::default()
    };
    let mut section = String::new();
    let mut buf: BTreeMap<String, String> = BTreeMap::new();
    let mut order: Vec<String> = vec![];
    for line in text.lines() {
        if line.starts_with("**ID**:") && d.created.is_empty() {
            d.created = header_field(line, "Created");
            d.status = header_field(line, "Status");
            d.owner = header_field(line, "Owner");
            d.builds_on = builds_on_numbers(&header_field(line, "Builds on"));
            continue;
        }
        if let Some(t) = line.strip_prefix("# ") {
            if section.is_empty() && d.title.is_empty() {
                d.title = t.trim().to_string();
                continue;
            }
        }
        if let Some(s) = line.strip_prefix("## ") {
            section = s.trim().to_string();
            order.push(section.clone());
            buf.entry(section.clone()).or_default();
            continue;
        }
        if section.is_empty() {
            if !d.title.is_empty() && !line.trim().is_empty() {
                d.preamble.push_str(line);
                d.preamble.push('\n');
            }
            continue;
        }
        let b = buf.entry(section.clone()).or_default();
        b.push_str(line);
        b.push('\n');
    }
    for s in &order {
        let body = buf.get(s).cloned().unwrap_or_default();
        match s.as_str() {
            "Intent" => d.intent = body.trim().to_string(),
            "Terms" => d.terms = Some(body.trim().to_string()),
            "Requirements" => {
                let (pre, entries) = split_entries(&body, |l| entry_start(l, "- **FR"));
                d.req_preamble = pre;
                d.reqs = entries;
            }
            "Verification plan" => {
                for l in body.lines() {
                    let t = l.trim();
                    if let Some(rest) = t.strip_prefix("| FR") {
                        let n: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                        if let Ok(n) = n.parse() {
                            d.rows.push((n, t.to_string()));
                        }
                    }
                }
            }
            "Decision log" => {
                let (pre, entries) = split_entries(&body, |l| entry_start(l, "### DEC-"));
                d.dec_preamble = pre;
                d.decisions = entries;
            }
            "Open questions" => {
                // Decisions filed below the questions (a misplaced section) join the log.
                let mut oq = String::new();
                let mut dec = String::new();
                let mut in_dec = false;
                for l in body.lines() {
                    if entry_start(l, "### DEC-").is_some() {
                        in_dec = true;
                    } else if entry_start(l, "- **OQ").is_some() {
                        in_dec = false;
                    }
                    let b = if in_dec { &mut dec } else { &mut oq };
                    b.push_str(l);
                    b.push('\n');
                }
                let (_, entries) = split_entries(&oq, |l| entry_start(l, "- **OQ"));
                d.questions = entries;
                let (_, decs) = split_entries(&dec, |l| entry_start(l, "### DEC-"));
                d.decisions.extend(decs);
                d.decisions.sort_by_key(|e| e.n);
            }
            other => d.other.push((other.to_string(), body.trim().to_string())),
        }
    }
    Ok(d)
}

/// The number an entry line starts (`- **FR12 — …`, `### DEC-3 — …`, `- **OQ2 — …`).
fn entry_start(line: &str, prefix: &str) -> Option<u32> {
    let rest = line.strip_prefix(prefix)?;
    let n: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    n.parse().ok()
}

/// A section body split into its preamble and its numbered entries (each runs to the next).
fn split_entries(body: &str, start: impl Fn(&str) -> Option<u32>) -> (String, Vec<Entry>) {
    let mut pre = String::new();
    let mut out: Vec<Entry> = vec![];
    for line in body.lines() {
        if let Some(n) = start(line) {
            out.push(Entry {
                n,
                text: format!("{line}\n"),
            });
        } else if let Some(last) = out.last_mut() {
            last.text.push_str(line);
            last.text.push('\n');
        } else {
            pre.push_str(line);
            pre.push('\n');
        }
    }
    for e in &mut out {
        e.text = e.text.trim_end().to_string();
    }
    (pre.trim().to_string(), out)
}

/// Where an old entry goes.
#[derive(Debug, Clone, PartialEq)]
pub enum Target {
    /// The new spec and number.
    Kept(u32, u32),
    /// Dropped: citations become a bare mention of this spec (`None`: no spec takes them).
    Dropped(Option<u32>),
}

/// The whole old → new mapping.
#[derive(Debug, Clone, Default)]
pub struct Map {
    /// Old spec → new spec (`None`: retired without a redirect).
    pub spec: BTreeMap<u32, Option<u32>>,
    /// Old entry → its target; entries of unmapped specs keep their numbers.
    pub entry: BTreeMap<(u32, Kind, u32), Target>,
    /// New spec → its directory name.
    pub dir: BTreeMap<u32, String>,
    /// Old spec → its directory name.
    pub old_dir: BTreeMap<u32, String>,
}

impl Map {
    /// Where `spec NNN` (bare) goes; `None` when the spec is retired without a redirect.
    pub fn spec_of(&self, old: u32) -> Option<u32> {
        match self.spec.get(&old) {
            Some(x) => *x,
            None => Some(old),
        }
    }

    /// Where an entry goes.
    pub fn target(&self, spec: u32, kind: Kind, n: u32) -> Target {
        match self.entry.get(&(spec, kind, n)) {
            Some(t) => t.clone(),
            None => match self.spec.get(&spec) {
                None => Target::Kept(spec, n),
                // A merged spec's entry the plan doesn't place: unknown here (the build of the
                // map places every entry of every source).
                Some(s) => Target::Dropped(*s),
            },
        }
    }
}

/// The plan: every new spec and the retired ones.
#[derive(Debug, Clone, Default)]
pub struct Plan {
    pub specs: Vec<NewSpec>,
    pub retired: Vec<Retire>,
}

/// Reads the plan directory.
pub fn read_plan(dir: &Path, include_pending: bool) -> Result<Plan, String> {
    let mut plan = Plan::default();
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "toml"))
        .collect();
    files.sort();
    for f in files {
        let text = std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
        if f.file_name().is_some_and(|n| n == "retired.toml") {
            let r: RetiredFile =
                toml::from_str(&text).map_err(|e| format!("{}: {e}", f.display()))?;
            plan.retired.extend(
                r.retire
                    .into_iter()
                    .filter(|x| include_pending || !x.pending),
            );
        } else {
            let s: SpecFile = toml::from_str(&text).map_err(|e| format!("{}: {e}", f.display()))?;
            plan.specs.push(s.spec);
        }
    }
    plan.specs.sort_by_key(|s| s.number);
    Ok(plan)
}

/// One new spec, built: its text and how its sources' entries map.
#[derive(Debug, Clone)]
pub struct Built {
    pub number: u32,
    pub dir: String,
    pub text: String,
    pub plan_md: Option<String>,
    pub kept: usize,
    pub dropped: usize,
    pub added: usize,
}

/// Builds the map and the new specs from the plan and the old specs (`docs`, by number).
pub fn build(
    plan: &Plan,
    docs: &BTreeMap<u32, Doc>,
    plan_mds: &BTreeMap<u32, String>,
    errors: &mut Vec<String>,
) -> (Map, Vec<Built>) {
    let mut map = Map::default();
    for (n, d) in docs {
        map.old_dir.insert(*n, format!("{n:03}-{}", d.slug));
    }
    // Which new spec each old one goes to.
    let mut owner: BTreeMap<u32, u32> = BTreeMap::new();
    for s in &plan.specs {
        map.dir
            .insert(s.number, format!("{:03}-{}", s.number, s.slug));
        for src in &s.sources {
            if let Some(prev) = owner.insert(*src, s.number) {
                errors.push(format!(
                    "spec {src:03} is a source of both {prev:03} and {:03}",
                    s.number
                ));
            }
            if !docs.contains_key(src) {
                errors.push(format!(
                    "{:03}-{}: source spec {src:03} doesn't exist",
                    s.number, s.slug
                ));
            }
            map.spec.insert(*src, Some(s.number));
        }
        if !s.sources.contains(&s.number)
            && docs.contains_key(&s.number)
            && !owner.contains_key(&s.number)
        {
            errors.push(format!(
                "{:03}-{}: spec {:03} exists but isn't one of its sources",
                s.number, s.slug, s.number
            ));
        }
    }
    for r in &plan.retired {
        if owner.contains_key(&r.number) {
            errors.push(format!("spec {:03} is both retired and a source", r.number));
        }
        map.spec.insert(r.number, r.redirect);
    }
    // Number every entry.
    struct Pending<'a> {
        spec: &'a NewSpec,
        order: Vec<(u32, Kind, u32, u32)>, // (source, kind, old, new)
        dropped: BTreeMap<(u32, Kind, u32), Option<String>>,
        next: BTreeMap<Kind, u32>,
    }
    let mut pendings: Vec<Pending<'_>> = vec![];
    for s in &plan.specs {
        let mut dropped = BTreeMap::new();
        for dr in &s.drop {
            match parse_id(&dr.id) {
                Some((src, kind, n)) if s.sources.contains(&src) => {
                    let exists = docs
                        .get(&src)
                        .is_some_and(|d| entries_of(d, kind).iter().any(|e| e.n == n));
                    if !exists {
                        // Already gone from main: what the drop wanted holds.
                        errors.push(format!(
                            "note: {:03}-{}: drop `{}`: no such entry (already gone)",
                            s.number, s.slug, dr.id
                        ));
                    }
                    dropped.insert((src, kind, n), dr.redirect.clone());
                }
                _ => errors.push(format!(
                    "{:03}-{}: drop `{}`: not an entry of its sources",
                    s.number, s.slug, dr.id
                )),
            }
        }
        let survivor = !s.renumber && s.sources.contains(&s.number);
        let mut next: BTreeMap<Kind, u32> = BTreeMap::new();
        let mut order = vec![];
        if survivor {
            if let Some(d) = docs.get(&s.number) {
                for kind in [Kind::Fr, Kind::Dec, Kind::Oq] {
                    let mut hi = 0;
                    for e in entries_of(d, kind) {
                        hi = hi.max(e.n);
                        if !dropped.contains_key(&(s.number, kind, e.n)) {
                            order.push((s.number, kind, e.n, e.n));
                        }
                    }
                    next.insert(kind, hi + 1);
                }
            }
        } else {
            for kind in [Kind::Fr, Kind::Dec, Kind::Oq] {
                next.insert(kind, 1);
            }
        }
        for src in &s.sources {
            if survivor && *src == s.number {
                continue;
            }
            let Some(d) = docs.get(src) else { continue };
            for kind in [Kind::Fr, Kind::Dec, Kind::Oq] {
                for e in entries_of(d, kind) {
                    if dropped.contains_key(&(*src, kind, e.n)) {
                        continue;
                    }
                    let n = next.get_mut(&kind).unwrap();
                    order.push((*src, kind, e.n, *n));
                    *n += 1;
                }
            }
        }
        for (src, kind, old, new) in &order {
            map.entry
                .insert((*src, *kind, *old), Target::Kept(s.number, *new));
        }
        // Added entries, so that citations of their new numbers (written before the run) stay.
        for (kind, count) in [(Kind::Fr, s.add.len()), (Kind::Dec, s.add_decision.len())] {
            let first_new = order
                .iter()
                .filter(|x| x.1 == kind)
                .map(|x| x.3 + 1)
                .max()
                .unwrap_or(1)
                .max(next.get(&kind).copied().unwrap_or(1));
            for n in first_new..first_new + count as u32 {
                map.entry
                    .entry((s.number, kind, n))
                    .or_insert(Target::Kept(s.number, n));
            }
        }
        pendings.push(Pending {
            spec: s,
            order,
            dropped,
            next,
        });
    }
    // Drops: their redirects, followed through the map once every kept entry is placed.
    let mut redirects: BTreeMap<(u32, Kind, u32), Option<(u32, Kind, u32)>> = BTreeMap::new();
    for p in &pendings {
        for (key, redirect) in &p.dropped {
            let r = redirect.as_deref().and_then(parse_id);
            if redirect.is_some() && r.is_none() {
                errors.push(format!(
                    "{:03}-{}: redirect `{}` is not an entry id",
                    p.spec.number,
                    p.spec.slug,
                    redirect.as_deref().unwrap_or_default()
                ));
            }
            redirects.insert(*key, r);
        }
    }
    for (key, r) in &redirects {
        let mut target = Target::Dropped(Some(map.spec_of(key.0).unwrap_or(key.0)));
        let mut cur = *r;
        for _ in 0..8 {
            let Some(c) = cur else { break };
            match map.entry.get(&c) {
                Some(Target::Kept(s, n)) => {
                    target = Target::Kept(*s, *n);
                    break;
                }
                _ => {
                    if map.spec.contains_key(&c.0) {
                        cur = redirects.get(&c).copied().flatten();
                    } else {
                        // A redirect into a spec the plan leaves alone: same number.
                        target = Target::Kept(c.0, c.2);
                        break;
                    }
                }
            }
        }
        if let (Some(c), Target::Dropped(_)) = (r, &target) {
            errors.push(format!(
                "redirect of {:03} {} to {:03} {}: the target is dropped too",
                key.0,
                key.1.label(key.2),
                c.0,
                c.1.label(c.2)
            ));
        }
        map.entry.insert(*key, target);
    }
    // Retired specs' entries.
    for r in &plan.retired {
        if let Some(d) = docs.get(&r.number) {
            for kind in [Kind::Fr, Kind::Dec, Kind::Oq] {
                for e in entries_of(d, kind) {
                    map.entry
                        .insert((r.number, kind, e.n), Target::Dropped(r.redirect));
                }
            }
        }
    }
    // Write each new spec.
    let mut built = vec![];
    for p in &pendings {
        let s = p.spec;
        let srcs: Vec<&Doc> = s.sources.iter().filter_map(|n| docs.get(n)).collect();
        let Some(first) = srcs
            .iter()
            .find(|d| d.number == s.number)
            .or_else(|| srcs.first())
        else {
            continue;
        };
        // Edits, by entry.
        let mut edits: BTreeMap<String, Vec<(&str, &str)>> = BTreeMap::new();
        for e in &s.edit {
            edits
                .entry(normalize_id(&e.id))
                .or_default()
                .push((&e.find, &e.replace));
        }
        let mut used_edits: BTreeSet<String> = BTreeSet::new();
        let apply_edits = |key: &str, text: String, used: &mut BTreeSet<String>| -> String {
            let mut t = text;
            if let Some(list) = edits.get(key) {
                for (f, r) in list {
                    if t.contains(f) {
                        used.insert(format!("{key}|{f}"));
                        t = t.replace(f, r);
                    }
                }
            }
            t
        };
        let created = srcs
            .iter()
            .map(|d| d.created.clone())
            .filter(|c| !c.is_empty())
            .min()
            .unwrap_or_default();
        let status = s.status.clone().unwrap_or_else(|| {
            if srcs.iter().all(|d| d.status == "Active") {
                "Active".into()
            } else {
                "Draft".into()
            }
        });
        let owner = s.owner.clone().unwrap_or_else(|| first.owner.clone());
        let builds_on: BTreeSet<u32> = match &s.builds_on {
            Some(b) => b.iter().filter_map(|n| map.spec_of(*n)).collect(),
            None => srcs
                .iter()
                .flat_map(|d| d.builds_on.iter())
                .filter_map(|n| map.spec_of(*n))
                .collect(),
        };
        let builds_on: Vec<u32> = builds_on.into_iter().filter(|n| *n != s.number).collect();
        let mut out = format!(
            "**ID**: `{:03}-{}` · **Created**: {created} · **Status**: {status} · **Decider**: vjeux · **Owner**: {owner}",
            s.number, s.slug
        );
        out.push_str(&format!(
            " · **Builds on**: {}",
            if builds_on.is_empty() {
                "—".to_string()
            } else {
                builds_on
                    .iter()
                    .map(|n| format!("spec {n:03}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        ));
        let title = s.title.clone().unwrap_or_else(|| first.title.clone());
        out.push_str(&format!("\n\n# {title}\n\n"));
        if !first.preamble.trim().is_empty() {
            out.push_str(first.preamble.trim());
            out.push_str("\n\n");
        }
        out.push_str("## Intent\n\n");
        let intent = match &s.intent {
            Some(i) => rewrite_citations(i.trim(), &map).0,
            None => {
                let t = apply_edits(
                    &format!("{:03} intent", first.number),
                    first.intent.clone(),
                    &mut used_edits,
                );
                local_rewrite(&t, first.number, &map)
            }
        };
        out.push_str(&intent);
        out.push_str("\n\n");
        let terms = match &s.terms {
            Some(t) => Some(rewrite_citations(t.trim(), &map).0),
            None => {
                let parts: Vec<String> = srcs
                    .iter()
                    .filter_map(|d| {
                        d.terms.as_ref().filter(|t| !t.is_empty()).map(|t| {
                            let t = apply_edits(
                                &format!("{:03} terms", d.number),
                                t.clone(),
                                &mut used_edits,
                            );
                            local_rewrite(&t, d.number, &map)
                        })
                    })
                    .collect();
                (!parts.is_empty()).then(|| parts.join("\n"))
            }
        };
        if let Some(t) = terms {
            out.push_str("## Terms\n\n");
            out.push_str(&t);
            out.push_str("\n\n");
        }
        out.push_str("## Requirements\n\n");
        if !first.req_preamble.is_empty() {
            out.push_str(&local_rewrite(&first.req_preamble, first.number, &map));
            out.push_str("\n\n");
        }
        let mut rows: Vec<(u32, String)> = vec![];
        let mut kept = 0;
        for (src, kind, old, new) in p.order.iter().filter(|x| x.1 == Kind::Fr) {
            let Some(d) = docs.get(src) else { continue };
            let Some(e) = d.reqs.iter().find(|e| e.n == *old) else {
                continue;
            };
            let key = format!("{src:03} {}", kind.label(*old));
            let text = apply_edits(&key, e.text.clone(), &mut used_edits);
            let text = local_rewrite(&text, *src, &map);
            let text = renumber_head(&text, "- **FR", *new);
            out.push_str(&text);
            out.push('\n');
            kept += 1;
            for (fr, row) in d.rows.iter().filter(|(fr, _)| fr == old) {
                let _ = fr;
                let row = apply_edits(&key, row.clone(), &mut used_edits);
                let row = local_rewrite(&row, *src, &map);
                let row = renumber_head(&row, "| FR", *new);
                rows.push((*new, row));
            }
        }
        let mut next_fr = p.next.get(&Kind::Fr).copied().unwrap_or(1).max(
            p.order
                .iter()
                .filter(|x| x.1 == Kind::Fr)
                .map(|x| x.3 + 1)
                .max()
                .unwrap_or(1),
        );
        for a in &s.add {
            let review = if a.review { " *(review)*" } else { "" };
            let title = a.title.trim().trim_end_matches('.');
            out.push_str(&format!(
                "- **FR{next_fr} — {title}.**{review} {}\n",
                rewrite_citations(&a.text.trim().replace('\n', " "), &map).0
            ));
            rows.push((
                next_fr,
                format!(
                    "| FR{next_fr} | {} | {} |",
                    a.verification.trim(),
                    a.level.trim()
                ),
            ));
            next_fr += 1;
        }
        out.push_str("\n## Verification plan\n\n| Req | Verification | Level |\n|---|---|---|\n");
        rows.sort_by_key(|r| r.0);
        for (_, row) in &rows {
            out.push_str(row);
            out.push('\n');
        }
        out.push_str("\n## Decision log\n\n");
        let mut next_dec = p
            .order
            .iter()
            .filter(|x| x.1 == Kind::Dec)
            .map(|x| x.3 + 1)
            .max()
            .unwrap_or(1)
            .max(p.next.get(&Kind::Dec).copied().unwrap_or(1));
        let mut any_dec = false;
        for (src, kind, old, new) in p.order.iter().filter(|x| x.1 == Kind::Dec) {
            let Some(d) = docs.get(src) else { continue };
            let Some(e) = d.decisions.iter().find(|e| e.n == *old) else {
                continue;
            };
            let key = format!("{src:03} {}", kind.label(*old));
            let text = apply_edits(&key, e.text.clone(), &mut used_edits);
            let text = local_rewrite(&text, *src, &map);
            let text = renumber_head(&text, "### DEC-", *new);
            out.push_str(&text);
            out.push_str("\n\n");
            any_dec = true;
        }
        for a in &s.add_decision {
            let title = a.title.trim().trim_end_matches('.');
            out.push_str(&format!(
                "### DEC-{next_dec} — {title}\n\n{}\n\n",
                rewrite_citations(a.text.trim(), &map).0
            ));
            next_dec += 1;
            any_dec = true;
        }
        if !any_dec {
            out.push_str("No decisions yet.\n\n");
        }
        let oqs: Vec<&(u32, Kind, u32, u32)> = p.order.iter().filter(|x| x.1 == Kind::Oq).collect();
        if !oqs.is_empty() {
            out.push_str("## Open questions\n\n");
            for (src, kind, old, new) in oqs {
                let Some(d) = docs.get(src) else { continue };
                let Some(e) = d.questions.iter().find(|e| e.n == *old) else {
                    continue;
                };
                let key = format!("{src:03} {}", kind.label(*old));
                let text = apply_edits(&key, e.text.clone(), &mut used_edits);
                let text = local_rewrite(&text, *src, &map);
                let text = renumber_head(&text, "- **OQ", *new);
                out.push_str(&text);
                out.push('\n');
            }
            out.push('\n');
        }
        for d in &srcs {
            for (name, body) in &d.other {
                errors.push(format!(
                    "{:03}-{}: section `{name}` of spec {:03} has no place in the format; left out ({} bytes)",
                    s.number, s.slug, d.number, body.len()
                ));
            }
        }
        for e in &s.edit {
            let key = normalize_id(&e.id);
            let replaced_intent = key.ends_with("intent") && s.intent.is_some();
            if !replaced_intent && !used_edits.contains(&format!("{key}|{}", e.find)) {
                // Already done on main: the replacement is there (or, for a deletion, the text is gone).
                let current: String = parse_id(&e.id)
                    .and_then(|(src, kind, n)| {
                        let d = docs.get(&src)?;
                        let mut t = entries_of(d, kind).iter().find(|x| x.n == n)?.text.clone();
                        if kind == Kind::Fr {
                            for (_, row) in d.rows.iter().filter(|(r, _)| *r == n) {
                                t.push('\n');
                                t.push_str(row);
                            }
                        }
                        Some(t)
                    })
                    .unwrap_or_default();
                if !current.is_empty()
                    && (e.replace.is_empty() || current.contains(e.replace.as_str()))
                {
                    errors.push(format!(
                        "note: {:03}-{}: edit `{}`: already applied on main",
                        s.number, s.slug, e.id
                    ));
                    continue;
                }
                errors.push(format!(
                    "{:03}-{}: edit `{}`: `{}` not found",
                    s.number, s.slug, e.id, e.find
                ));
            }
        }
        let plan_md: Vec<String> = s
            .sources
            .iter()
            .filter(|_| s.plans.as_deref() != Some("drop"))
            .filter_map(|n| {
                plan_mds.get(n).map(|t| {
                    format!(
                        "<!-- from spec {n:03} -->\n\n{}",
                        local_rewrite(t, *n, &map)
                    )
                })
            })
            .collect();
        built.push(Built {
            number: s.number,
            dir: format!("{:03}-{}", s.number, s.slug),
            text: out.trim_end().to_string() + "\n",
            plan_md: (!plan_md.is_empty()).then(|| plan_md.join("\n\n")),
            kept,
            dropped: p.dropped.keys().filter(|k| k.1 == Kind::Fr).count(),
            added: s.add.len(),
        });
    }
    (map, built)
}

fn normalize_id(id: &str) -> String {
    match parse_id(id) {
        Some((s, k, n)) => format!("{s:03} {}", k.label(n)),
        None => {
            let (s, rest) = id.trim().split_once(' ').unwrap_or((id, ""));
            let s: u32 = s.parse().unwrap_or(0);
            format!("{s:03} {}", rest.trim())
        }
    }
}

fn entries_of(d: &Doc, kind: Kind) -> &[Entry] {
    match kind {
        Kind::Fr => &d.reqs,
        Kind::Dec => &d.decisions,
        Kind::Oq => &d.questions,
    }
}

/// The entry's head number replaced (`- **FR12 — …` → `- **FR3 — …`).
fn renumber_head(text: &str, prefix: &str, new: u32) -> String {
    let Some(rest) = text.strip_prefix(prefix) else {
        return text.to_string();
    };
    let digits = rest.chars().take_while(|c| c.is_ascii_digit()).count();
    format!("{prefix}{new}{}", &rest[digits..])
}

/// References inside one source's text to its own entries (`FR7`, `DEC-3`, `OQ2` outside a
/// `spec NNN …` citation), renumbered as their entries are, together with every citation
/// ([`rewrite_citations`]) in one pass. A reference to a dropped entry is left as it is.
pub fn local_rewrite(text: &str, src: u32, map: &Map) -> String {
    rewrite_in(text, Some(src), map).0
}

/// Rewrites every citation in `text`: `spec NNN` with its list of entries, and `specs/NNN-slug`
/// paths. Returns the text and the number of citations changed.
pub fn rewrite_citations(text: &str, map: &Map) -> (String, usize) {
    rewrite_in(text, None, map)
}

/// [`rewrite_citations`], and with `local`, the bare references to that spec's own entries.
fn rewrite_in(text: &str, local: Option<u32>, map: &Map) -> (String, usize) {
    let mut out = String::with_capacity(text.len());
    let mut changed = 0;
    let mut i = 0;
    while i < text.len() {
        let rest = &text[i..];
        let prev = text[..i].chars().last();
        let boundary = !prev.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if boundary && rest.starts_with("specs/") {
            let after = &rest[6..];
            let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
            if digits.len() == 3 && after[3..].starts_with('-') {
                let n: u32 = digits.parse().unwrap();
                let slug_len = after[4..]
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '-')
                    .count();
                let old = &after[..4 + slug_len];
                let new = map.spec_of(n).and_then(|s| {
                    map.dir
                        .get(&s)
                        .cloned()
                        .or_else(|| map.old_dir.get(&s).cloned())
                });
                if let (true, Some(new)) = (map.spec.contains_key(&n), new) {
                    if new != old {
                        changed += 1;
                    }
                    out.push_str("specs/");
                    out.push_str(&new);
                    i += 6 + old.len();
                    continue;
                }
            }
        }
        if boundary && rest.starts_with("spec ") {
            let after = &rest[5..];
            let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
            let next_is_digit = after[digits.len()..]
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_digit());
            if digits.len() == 3 && !next_is_digit {
                let n: u32 = digits.parse().unwrap();
                let (tokens, consumed) = scan_list(&after[3..]);
                let original = &rest[..5 + 3 + consumed];
                let rendered = render_citation(n, &tokens, map);
                if rendered != original {
                    changed += 1;
                }
                out.push_str(&rendered);
                i += original.len();
                continue;
            }
        }
        if let (Some(src), true) = (local, boundary && prev != Some('-')) {
            let found = [("FR", Kind::Fr), ("DEC-", Kind::Dec), ("OQ", Kind::Oq)]
                .iter()
                .find_map(|(p, k)| rest.strip_prefix(p).map(|r| (*p, *k, r)));
            if let Some((p, kind, r)) = found {
                let digits: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
                let ends = !r[digits.len()..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
                if !digits.is_empty() && ends {
                    let n: u32 = digits.parse().unwrap();
                    if let Target::Kept(s, m) = map.target(src, kind, n) {
                        if s == map.spec_of(src).unwrap_or(src) {
                            out.push_str(&kind.label(m));
                        } else {
                            // Moved to another spec than the one this text lands in.
                            out.push_str(&format!("spec {s:03} {}", kind.label(m)));
                        }
                        i += p.len() + digits.len();
                        continue;
                    }
                }
            }
        }
        let c = rest.chars().next().unwrap();
        out.push(c);
        i += c.len_utf8();
    }
    (out, changed)
}

/// The entries listed after `spec NNN`: each with the separator before it.
fn scan_list(s: &str) -> (Vec<(String, Kind, u32)>, usize) {
    let mut out = vec![];
    let mut i = 0;
    loop {
        let rest = &s[i..];
        let seps: &[&str] = if out.is_empty() {
            &[" "]
        } else {
            &[", and ", " and ", ", ", "/", "–", " "]
        };
        let mut matched = None;
        for sep in seps {
            if let Some(r) = rest.strip_prefix(sep) {
                for (p, k) in [("FR", Kind::Fr), ("DEC-", Kind::Dec), ("OQ", Kind::Oq)] {
                    if let Some(r2) = r.strip_prefix(p) {
                        let digits: String =
                            r2.chars().take_while(|c| c.is_ascii_digit()).collect();
                        let after = &r2[digits.len()..];
                        let ends = !after
                            .chars()
                            .next()
                            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
                        if !digits.is_empty() && ends {
                            matched = Some((
                                sep.to_string(),
                                k,
                                digits.parse::<u32>().unwrap(),
                                sep.len() + p.len() + digits.len(),
                            ));
                            break;
                        }
                    }
                }
                if matched.is_some() {
                    break;
                }
            }
        }
        match matched {
            Some((sep, k, n, len)) => {
                out.push((sep, k, n));
                i += len;
            }
            None => break,
        }
    }
    (out, i)
}

/// A `spec NNN` citation with its entries, rendered through the map.
fn render_citation(old: u32, tokens: &[(String, Kind, u32)], map: &Map) -> String {
    let home = map.spec_of(old);
    let mut parts: Vec<(String, u32, String)> = vec![]; // (separator, new spec, label)
    for (sep, kind, n) in tokens {
        match map.target(old, *kind, *n) {
            Target::Kept(s, m) => parts.push((sep.clone(), s, kind.label(m))),
            Target::Dropped(_) => {}
        }
    }
    if parts.is_empty() {
        return match home {
            Some(h) => format!("spec {h:03}"),
            None => format!("spec {old:03}"),
        };
    }
    let mut out = String::new();
    let mut cur: Option<u32> = None;
    for (i, (sep, s, label)) in parts.iter().enumerate() {
        if cur != Some(*s) {
            if i > 0 {
                out.push_str(if sep == " " { ", " } else { sep });
            }
            out.push_str(&format!("spec {s:03} {label}"));
            cur = Some(*s);
        } else {
            out.push_str(if i == 0 { " " } else { sep });
            out.push_str(label);
        }
    }
    out
}

/// The "Builds on" field of a spec.md header deduplicated, without the spec itself.
pub fn fix_builds_on(text: &str, own: u32) -> String {
    let mut out = String::with_capacity(text.len());
    for (i, line) in text.split_inclusive('\n').enumerate() {
        if i == 0 && line.starts_with("**ID**:") {
            let parts: Vec<&str> = line.trim_end_matches('\n').split(" · ").collect();
            let mut rebuilt: Vec<String> = vec![];
            for p in parts {
                if let Some(v) = p.strip_prefix("**Builds on**:") {
                    let mut seen = BTreeSet::new();
                    let list: Vec<String> = builds_on_numbers(v)
                        .into_iter()
                        .filter(|n| *n != own && seen.insert(*n))
                        .map(|n| format!("spec {n:03}"))
                        .collect();
                    if list.is_empty() {
                        rebuilt.push("**Builds on**: —".to_string());
                    } else {
                        rebuilt.push(format!("**Builds on**: {}", list.join(", ")));
                    }
                } else {
                    rebuilt.push(p.to_string());
                }
            }
            out.push_str(&rebuilt.join(" · "));
            if line.ends_with('\n') {
                out.push('\n');
            }
        } else {
            out.push_str(line);
        }
    }
    out
}

/// The files the citation rewrite visits: tracked and untracked text files, minus the plan.
fn text_files(root: &Path) -> Vec<PathBuf> {
    let out = std::process::Command::new("git")
        .args(["ls-files", "--cached", "--others", "--exclude-standard"])
        .current_dir(root)
        .output();
    let Ok(out) = out else { return vec![] };
    let exts = [
        "rs", "md", "toml", "tsv", "txt", "yml", "yaml", "json", "lean",
    ];
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.starts_with("xtask/src/consolidate/plans/"))
        .filter(|l| !l.starts_with("xtask/src/consolidate/"))
        .filter(|l| !l.starts_with("specs/"))
        .filter(|l| {
            Path::new(l)
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| exts.contains(&e))
        })
        .map(|l| root.join(l))
        .collect()
}

pub fn run(root: &Path, plan_dir: &Path, apply: bool, include_pending: bool) -> Result<(), String> {
    let plan = read_plan(plan_dir, include_pending)?;
    let specs_dir = root.join("specs");
    let mut docs: BTreeMap<u32, Doc> = BTreeMap::new();
    let mut plan_mds: BTreeMap<u32, String> = BTreeMap::new();
    let mut errors = vec![];
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(&specs_dir)
        .map_err(|e| format!("{}: {e}", specs_dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for d in &dirs {
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let Ok(text) = std::fs::read_to_string(d.join("spec.md")) else {
            continue;
        };
        match parse_doc(&name, &text) {
            Ok(doc) => {
                if let Ok(p) = std::fs::read_to_string(d.join("plan.md")) {
                    plan_mds.insert(doc.number, p);
                }
                docs.insert(doc.number, doc);
            }
            Err(e) => errors.push(e),
        }
    }
    let (map, built) = build(&plan, &docs, &plan_mds, &mut errors);
    let merged: BTreeSet<u32> = plan
        .specs
        .iter()
        .flat_map(|s| s.sources.iter().copied())
        .chain(plan.retired.iter().map(|r| r.number))
        .collect();
    let untouched: Vec<u32> = docs
        .keys()
        .copied()
        .filter(|n| !merged.contains(n))
        .collect();
    println!(
        "consolidate specs: {} specs → {} ({} built from the plan, {} unchanged, {} retired)",
        docs.len(),
        built.len() + untouched.len(),
        built.len(),
        untouched.len(),
        plan.retired.len()
    );
    println!();
    println!("| new spec | sources | FRs kept | dropped | added |");
    println!("|---|---|---|---|---|");
    for (b, s) in built.iter().zip(&plan.specs) {
        println!(
            "| {} | {} | {} | {} | {} |",
            b.dir,
            s.sources
                .iter()
                .map(|n| map.old_dir.get(n).cloned().unwrap_or(format!("{n:03}")))
                .collect::<Vec<_>>()
                .join(", "),
            b.kept,
            b.dropped,
            b.added
        );
    }
    for r in &plan.retired {
        println!(
            "| – | {} (retired{}) | 0 | all | 0 |",
            map.old_dir.get(&r.number).cloned().unwrap_or_default(),
            r.redirect
                .map(|n| format!(", citations → spec {n:03}"))
                .unwrap_or_default()
        );
    }
    // The citation rewrite over the repository and the untouched specs.
    let mut file_changes: Vec<(PathBuf, String, usize)> = vec![];
    for f in text_files(root) {
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        let (new, n) = rewrite_citations(&text, &map);
        if n > 0 {
            file_changes.push((f, new, n));
        }
    }
    let mut spec_changes: Vec<(PathBuf, String)> = vec![];
    for n in &untouched {
        let d = specs_dir.join(map.old_dir[n].clone());
        for file in ["spec.md", "plan.md"] {
            let p = d.join(file);
            let Ok(text) = std::fs::read_to_string(&p) else {
                continue;
            };
            let (new, _) = rewrite_citations(&text, &map);
            let new = if file == "spec.md" {
                fix_builds_on(&new, *n)
            } else {
                new
            };
            if new != text {
                spec_changes.push((p, new));
            }
        }
    }
    let sites: usize = file_changes.iter().map(|x| x.2).sum();
    println!();
    println!(
        "citations: {sites} rewritten in {} files; {} unchanged specs' headers or citations updated",
        file_changes.len(),
        spec_changes.len()
    );
    // Code citations of dropped entries (they become bare mentions).
    let mut bare = 0;
    for (k, t) in &map.entry {
        if let Target::Dropped(_) = t {
            let needle = format!("spec {:03} {}", k.0, k.1.label(k.2));
            for f in text_files(root)
                .iter()
                .filter(|p| p.extension().is_some_and(|e| e == "rs"))
            {
                if let Ok(s) = std::fs::read_to_string(f) {
                    let hits = s
                        .match_indices(&needle)
                        .filter(|(i, _)| {
                            !s[i + needle.len()..]
                                .chars()
                                .next()
                                .is_some_and(|c| c.is_ascii_digit())
                        })
                        .count();
                    if hits > 0 {
                        bare += hits;
                        if bare <= 40 {
                            println!(
                                "  note: {} cites {needle} ({hits}×), dropped: it becomes a bare mention",
                                f.strip_prefix(root).unwrap_or(f).display()
                            );
                        }
                    }
                }
            }
        }
    }
    if bare > 40 {
        println!("  … {} more citations of dropped entries", bare - 40);
    }
    // The map.
    let mut tsv = String::from("# old\tnew\n");
    for (k, t) in &map.entry {
        let old = format!("{:03} {}", k.0, k.1.label(k.2));
        let new = match t {
            Target::Kept(s, n) => format!("{s:03} {}", k.1.label(*n)),
            Target::Dropped(Some(s)) => format!("dropped (spec {s:03})"),
            Target::Dropped(None) => "dropped".to_string(),
        };
        if old != new {
            tsv.push_str(&format!("{old}\t{new}\n"));
        }
    }
    let (notes, errors): (Vec<String>, Vec<String>) =
        errors.into_iter().partition(|e| e.starts_with("note: "));
    if !notes.is_empty() {
        println!();
        println!("plan entries main already carried out:");
        for n in &notes {
            println!("  - {}", n.trim_start_matches("note: "));
        }
    }
    if !errors.is_empty() {
        println!();
        println!("errors:");
        for e in &errors {
            println!("  - {e}");
        }
        return Err(format!("the plan has {} error(s)", errors.len()));
    }
    if !apply {
        println!();
        println!("dry run: nothing written (--apply writes)");
        return Ok(());
    }
    for n in &merged {
        if let Some(d) = map.old_dir.get(n) {
            let p = specs_dir.join(d);
            std::fs::remove_dir_all(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    for b in &built {
        let d = specs_dir.join(&b.dir);
        std::fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        std::fs::write(d.join("spec.md"), &b.text).map_err(|e| e.to_string())?;
        if let Some(p) = &b.plan_md {
            std::fs::write(d.join("plan.md"), p).map_err(|e| e.to_string())?;
        }
    }
    for (p, text) in spec_changes.iter().map(|(p, t)| (p, t)) {
        std::fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    for (p, text, _) in &file_changes {
        std::fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    let map_path = root.join("xtask/src/consolidate/plans/spec-map.tsv");
    if let Some(p) = map_path.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    std::fs::write(&map_path, tsv).map_err(|e| format!("{}: {e}", map_path.display()))?;
    println!();
    println!(
        "written: {} specs, {} files rewritten, {}",
        built.len(),
        file_changes.len() + spec_changes.len(),
        map_path.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Test text with `SPEC` for `spec`, so that spec-check doesn't read the fixtures as citations.
    fn sp(t: &str) -> String {
        t.replace("SPEC ", "spec ")
    }

    fn doc(n: u32, slug: &str, frs: &[u32], decs: &[u32]) -> Doc {
        Doc {
            number: n,
            slug: slug.into(),
            created: "2026-12-01".into(),
            status: "Active".into(),
            owner: "o".into(),
            title: slug.into(),
            intent: "i".into(),
            reqs: frs
                .iter()
                .map(|f| Entry {
                    n: *f,
                    text: format!("- **FR{f} — T{f}.** text of {n}.{f}, see FR1."),
                })
                .collect(),
            rows: frs
                .iter()
                .map(|f| (*f, format!("| FR{f} | `t_{n}_{f}` | unit |")))
                .collect(),
            decisions: decs
                .iter()
                .map(|d| Entry {
                    n: *d,
                    text: format!("### DEC-{d} — D{d}\n\nbody"),
                })
                .collect(),
            ..Default::default()
        }
    }

    fn spec(number: u32, slug: &str, sources: &[u32]) -> NewSpec {
        NewSpec {
            number,
            slug: slug.into(),
            title: None,
            owner: None,
            status: None,
            sources: sources.to_vec(),
            renumber: false,
            builds_on: None,
            intent: None,
            terms: None,
            drop: vec![],
            edit: vec![],
            add: vec![],
            add_decision: vec![],
            plans: None,
        }
    }

    /// A merged spec keeps the surviving source's numbers, appends the others'
    /// kept entries after its highest number, and every citation follows its entry: lists,
    /// dropped entries (bare mentions), redirects and retired specs.
    #[test]
    fn consolidation_keeps_survivor_numbers_and_rewrites_citations() {
        let docs: BTreeMap<u32, Doc> = [
            (13, doc(13, "exact-kernel", &[1, 2, 3], &[1])),
            (14, doc(14, "fast-kernel", &[1, 2, 5], &[1, 2])),
            (39, doc(39, "parallel", &[1], &[])),
        ]
        .into_iter()
        .collect();
        let mut s = spec(14, "kernel", &[14, 13]);
        s.drop.push(DropEntry {
            id: "013 FR1".into(),
            why: "retired".into(),
            redirect: Some("014 FR2".into()),
        });
        s.drop.push(DropEntry {
            id: "014 FR5".into(),
            why: "gone".into(),
            redirect: None,
        });
        let plan = Plan {
            specs: vec![s],
            retired: vec![Retire {
                number: 39,
                why: String::new(),
                redirect: Some(14),
                pending: false,
            }],
        };
        let mut errors = vec![];
        let (map, built) = build(&plan, &docs, &BTreeMap::new(), &mut errors);
        assert!(errors.is_empty(), "{errors:?}");
        // 014 keeps FR1, FR2; its highest was FR5, so 013's FR2, FR3 become FR6, FR7.
        assert_eq!(map.target(14, Kind::Fr, 2), Target::Kept(14, 2));
        assert_eq!(map.target(13, Kind::Fr, 2), Target::Kept(14, 6));
        assert_eq!(map.target(13, Kind::Fr, 3), Target::Kept(14, 7));
        assert_eq!(map.target(13, Kind::Fr, 1), Target::Kept(14, 2));
        assert_eq!(map.target(13, Kind::Dec, 1), Target::Kept(14, 3));
        let (t, n) = rewrite_citations(
            &sp(
                "/// SPEC 013 FR2, FR3: x. SPEC 014 FR5/FR1. (SPEC 039 FR1) specs/013-exact-kernel/spec.md SPEC 001 FR4",
            ),
            &map,
        );
        assert_eq!(
            t,
            sp(
                "/// SPEC 014 FR6, FR7: x. SPEC 014 FR1. (SPEC 014) specs/014-kernel/spec.md SPEC 001 FR4"
            )
        );
        assert_eq!(n, 4);
        let text = &built[0].text;
        assert!(text.contains("**ID**: `014-kernel`"), "{text}");
        assert!(text.contains("- **FR6 — T2.** text of 13.2"), "{text}");
        assert!(text.contains("| FR7 | `t_13_3` | unit |"), "{text}");
        assert!(text.contains("### DEC-3 — D1"), "{text}");
        assert!(!text.contains("T5"), "{text}");
        // 013's "see FR1" pointed at its FR1, redirected to 014 FR2.
        assert!(text.contains("text of 13.2, see FR2."), "{text}");
    }

    /// A split list cites each new spec; "Builds on" loses duplicates and itself.
    #[test]
    fn consolidation_splits_lists_and_fixes_builds_on() {
        let docs: BTreeMap<u32, Doc> = [
            (19, doc(19, "compiler", &[1, 2], &[])),
            (20, doc(20, "classes", &[1], &[])),
            (27, doc(27, "meta", &[1], &[])),
        ]
        .into_iter()
        .collect();
        let mut a = spec(20, "slean-lean", &[20, 19]);
        a.drop.push(DropEntry {
            id: "019 FR2".into(),
            why: String::new(),
            redirect: Some("027 FR1".into()),
        });
        let b = spec(27, "meta-arena", &[27]);
        let plan = Plan {
            specs: vec![a, b],
            retired: vec![],
        };
        let mut errors = vec![];
        let (map, _) = build(&plan, &docs, &BTreeMap::new(), &mut errors);
        assert!(errors.is_empty(), "{errors:?}");
        let (t, _) = rewrite_citations(&sp("SPEC 019 FR1, FR2"), &map);
        assert_eq!(t, sp("SPEC 020 FR2, SPEC 027 FR1"));
        let h = "**ID**: `031-lake` · **Status**: Active · **Builds on**: spec 031, spec 002, spec 002\n# x\n";
        assert_eq!(
            fix_builds_on(h, 31),
            "**ID**: `031-lake` · **Status**: Active · **Builds on**: spec 002\n# x\n"
        );
    }

    /// spec.md parses into its parts and back.
    #[test]
    fn consolidation_parses_spec_documents() {
        let text = "**ID**: `041-corpus` · **Created**: 2026-12-11 · **Status**: Active · **Decider**: vjeux · **Owner**: perf · **Builds on**: spec 001, spec 040\n\n# Corpus\n\n## Intent\n\nWhy.\n\n## Requirements\n\n- **FR1 — A.** a.\n- **FR2 — B.** b\n  more b.\n\n## Verification plan\n\n| Req | Verification | Level |\n|---|---|---|\n| FR1 | `t1` | unit |\n| FR2 | `t2` | unit |\n\n## Decision log\n\n### DEC-1 — D\n\nBody.\n\n## Open questions\n\n- **OQ1 — Q?** q.\n";
        let d = parse_doc("041-corpus", text).unwrap();
        assert_eq!(d.builds_on, [1, 40]);
        assert_eq!(d.reqs.len(), 2);
        assert_eq!(d.reqs[1].text, "- **FR2 — B.** b\n  more b.");
        assert_eq!(d.rows.len(), 2);
        assert_eq!(d.decisions[0].text, "### DEC-1 — D\n\nBody.");
        assert_eq!(d.questions[0].n, 1);
    }
}
