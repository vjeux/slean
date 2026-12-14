#![forbid(unsafe_code)]
mod parse;
#[cfg(test)]
mod tests;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{ErrorKind, Write},
    path::{Path, PathBuf},
};
const INPUTS: [&str; 2] = ["GLOSSARY.md", "GLOSSARY-B.md"];
const FILES: [&str; 4] = ["glossary.json", "body.html", "toc.html", "receipt.json"];
fn sha(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn slug(term: &str) -> Result<String> {
    // Keep identifiers distinguishable (incl. Lean's _, ?, ! and primes). NFC and
    // case variants are not silently rewritten in the displayed term or alias.
    let mut s = String::new();
    let mut sep = false;
    for c in term.chars().flat_map(char::to_lowercase) {
        if c.is_whitespace() || matches!(c, '-' | '.') {
            sep = true;
            continue;
        }
        if sep && !s.is_empty() {
            s.push('-')
        }
        sep = false;
        if c.is_ascii_alphanumeric() || c == '_' {
            s.push(c)
        } else {
            s.push_str(&format!("~{:x}~", c as u32));
        }
    }
    ensure!(!s.is_empty(), "term {term:?} has no anchor characters");
    Ok(s)
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
struct Term {
    term: String,
    slug: String,
    definition: String,
    aliases: Vec<String>,
}
#[derive(Debug, Clone, Serialize)]
struct Entry {
    source: String,
    line_start: usize,
    line_end: usize,
    sha256: String,
    #[serde(flatten)]
    term: Term,
}
#[derive(Serialize)]
struct Inspection {
    schema: u32,
    sources: BTreeMap<String, String>,
    missing_sources: Vec<String>,
    terms: Vec<Entry>,
}
fn inspect(root: &Path) -> Result<Inspection> {
    let mut a = Inspection {
        schema: 1,
        sources: BTreeMap::new(),
        missing_sources: vec![],
        terms: vec![],
    };
    for source in INPUTS {
        let p = root.join(source);
        match fs::symlink_metadata(&p) {
            Err(e) if e.kind() == ErrorKind::NotFound => {
                a.missing_sources.push(source.into());
                continue;
            }
            Ok(m) => ensure!(
                m.file_type().is_file(),
                "{source} must be a regular source file"
            ),
            Err(e) => return Err(e.into()),
        }
        let bytes = fs::read(&p)?;
        a.sources.insert(source.into(), sha(&bytes));
        a.terms
            .extend(parse::parse(source, std::str::from_utf8(&bytes)?)?);
    }
    // Collision checks also cover unapproved entries. Never let authoring order
    // disambiguate an anchor or decide which definition a tooltip would show.
    let mut by_source = BTreeSet::new();
    let mut by_slug = BTreeMap::<&str, &Entry>::new();
    let mut labels = BTreeMap::<String, &Entry>::new();
    for e in &a.terms {
        ensure!(
            by_source.insert((&e.source, &e.term.slug)),
            "{}:{}: repeated source anchor {}",
            e.source,
            e.line_start,
            e.term.slug
        );
        if let Some(prev) = by_slug.insert(&e.term.slug, e) {
            ensure!(
                prev.term == e.term,
                "conflicting term or slug {:?}: {}:{} and {}:{}",
                e.term.slug,
                prev.source,
                prev.line_start,
                e.source,
                e.line_start
            );
        }
        for label in std::iter::once(&e.term.term).chain(e.term.aliases.iter()) {
            if let Some(prev) = labels.insert(label.to_lowercase(), e) {
                ensure!(
                    prev.term == e.term,
                    "term/alias {label:?} names both {:?} and {:?} ({}:{}, {}:{})",
                    prev.term.term,
                    e.term.term,
                    prev.source,
                    prev.line_start,
                    e.source,
                    e.line_start
                );
            }
        }
    }
    Ok(a)
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    schema: u32,
    terms: Vec<Pin>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pin {
    source: String,
    slug: String,
    sha256: String,
}
fn resolve<'a>(inspect: &'a Inspection, r: &Registry) -> Result<Vec<&'a Entry>> {
    ensure!(
        r.schema == 1 && !r.terms.is_empty(),
        "expected a nonempty schema-1 approved glossary registry"
    );
    let candidates: BTreeMap<_, _> = inspect
        .terms
        .iter()
        .map(|e| ((e.source.as_str(), e.term.slug.as_str()), e))
        .collect();
    let mut selected = vec![];
    let mut seen = BTreeSet::new();
    for pin in &r.terms {
        ensure!(
            INPUTS.contains(&pin.source.as_str()),
            "unknown registry source: {}",
            pin.source
        );
        let key = (pin.source.as_str(), pin.slug.as_str());
        ensure!(seen.insert(key), "duplicate pin {} / {}", key.0, key.1);
        let e = *candidates.get(&key).with_context(|| {
            format!(
                "approved entry deleted or renamed: {} / {}",
                pin.source, pin.slug
            )
        })?;
        ensure!(
            pin.sha256 == e.sha256,
            "approved entry changed: {}:{} {} (expected {}, got {})",
            e.source,
            e.line_start,
            e.term.term,
            pin.sha256,
            e.sha256
        );
        selected.push(e);
    }
    selected.sort_by_cached_key(|e| {
        (
            e.term.term.to_lowercase(),
            e.term.term.clone(),
            e.source.as_str(),
        )
    });
    Ok(selected)
}
fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}
fn dump<T: Serialize>(v: &T) -> Result<Vec<u8>> {
    let mut b = serde_json::to_vec_pretty(v)?;
    b.push(b'\n');
    Ok(b)
}
fn group_key(t: &Term) -> String {
    let c = t.term.chars().next().unwrap();
    if c.is_ascii_alphabetic() {
        c.to_ascii_uppercase().to_string()
    } else {
        "#".into()
    }
}
fn group_id(k: &str) -> String {
    format!("glossary:group:{}", if k == "#" { "other" } else { k })
}
fn render(unique: &[&Term]) -> (String, String) {
    let mut groups = BTreeMap::<String, Vec<&Term>>::new();
    for t in unique {
        groups.entry(group_key(t)).or_default().push(t);
    }
    let mut toc = String::from("<nav aria-label=\"Glossary index\"><ul>\n");
    for k in groups.keys() {
        toc += &format!(
            "<li><a href=\"#{}\">{}</a></li>\n",
            group_id(k),
            if k == "#" {
                "Symbols and other letters"
            } else {
                k
            }
        );
    }
    toc += "</ul></nav>\n";
    let mut body = format!("<h1>Glossary</h1>\n{toc}");
    for (k, terms) in groups {
        body += &format!(
            "<h2 id=\"{}\">{}</h2>\n<dl>\n",
            group_id(&k),
            if k == "#" {
                "Symbols and other letters"
            } else {
                &k
            }
        );
        for t in terms {
            body += &format!("<dt id=\"{}\">{}</dt>\n<dd>", esc(&t.slug), esc(&t.term));
            for p in t.definition.split("\n\n") {
                body += &format!("<p>{}</p>", esc(p));
            }
            if !t.aliases.is_empty() {
                body += &format!("<p>Aliases: {}</p>", esc(&t.aliases.join(", ")));
            }
            body += "</dd>\n";
        }
        body += "</dl>\n";
    }
    (body, toc)
}
fn outputs(root: &Path, i: &Inspection) -> Result<BTreeMap<String, Vec<u8>>> {
    let registry_path = root.join("book-tools/glossary/approved.json");
    ensure!(
        fs::symlink_metadata(&registry_path)
            .with_context(|| format!("missing reviewer registry {}", registry_path.display()))?
            .is_file(),
        "registry must be a regular file"
    );
    let registry = fs::read(registry_path)?;
    let pins = resolve(
        i,
        &serde_json::from_slice(&registry).context("invalid reviewer registry")?,
    )?;
    let mut slugs = BTreeSet::new();
    let unique: Vec<_> = pins
        .iter()
        .filter(|e| slugs.insert(&e.term.slug))
        .map(|e| &e.term)
        .collect();
    let (body, toc) = render(&unique);
    let mut files = BTreeMap::from([
        ("glossary.json".into(), dump(&unique)?),
        ("body.html".into(), body.into_bytes()),
        ("toc.html".into(), toc.into_bytes()),
    ]);
    let hashes: BTreeMap<&String, String> = files.iter().map(|(p, b)| (p, sha(b))).collect();
    let receipt = json!({"schema":1,"term_count":unique.len(),"sources":i.sources,"registry_sha256":sha(&registry),"sha256s":hashes,"terms":pins});
    files.insert("receipt.json".into(), dump(&receipt)?);
    Ok(files)
}
fn check_dir(dir: &Path) -> Result<()> {
    ensure!(
        fs::symlink_metadata(dir)?.is_dir(),
        "output is not a real directory"
    );
    for f in fs::read_dir(dir)? {
        let f = f?;
        ensure!(
            f.file_type()?.is_file() && f.file_name().to_str().is_some_and(|s| FILES.contains(&s)),
            "output directory contains an unexpected file or symlink"
        );
    }
    Ok(())
}
fn verify(dir: &Path, target: &BTreeMap<String, Vec<u8>>) -> Result<()> {
    check_dir(dir)?;
    for (n, b) in target {
        ensure!(
            &fs::read(dir.join(n)).with_context(|| format!("missing output {n}"))? == b,
            "output mismatch: {n}"
        );
    }
    Ok(())
}
fn emit(dir: &Path, target: &BTreeMap<String, Vec<u8>>) -> Result<()> {
    fs::create_dir_all(dir)?;
    check_dir(dir)?;
    if fs::read_dir(dir)?.next().is_some() {
        // Never replace arbitrary files someone happened to name body.html.
        let p = dir.join("receipt.json");
        let old: Value = serde_json::from_slice(
            &fs::read(&p).context("nonempty output has no generated receipt")?,
        )?;
        ensure!(old["schema"] == 1, "unrecognized previous receipt");
        for n in &FILES[..3] {
            ensure!(
                old["sha256s"][n] == sha(&fs::read(dir.join(n))?),
                "existing output {n} does not match its receipt"
            );
        }
    }
    let mut staged = vec![];
    for n in FILES {
        let mut f = tempfile::NamedTempFile::new_in(dir)?;
        f.write_all(&target[n])?;
        staged.push((n, f));
    }
    // Publish the receipt last. A mixed generation will fail --verify.
    for (n, f) in staged {
        f.persist(dir.join(n))?;
    }
    verify(dir, target)
}
fn main() -> Result<()> {
    let usage = "usage: book-glossary --root ROOT (--inspect | --out DIR | --verify DIR)";
    let mut args = env::args_os().skip(1);
    let mut root = None;
    let mut mode = None;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--root") if root.is_none() => {
                root = Some(PathBuf::from(args.next().context(usage)?))
            }
            Some("--inspect") if mode.is_none() => mode = Some(("inspect", None)),
            Some(flag @ ("--out" | "--verify")) if mode.is_none() => {
                mode = Some((
                    if flag == "--out" { "out" } else { "verify" },
                    Some(PathBuf::from(args.next().context(usage)?)),
                ))
            }
            _ => bail!(usage),
        }
    }
    let root = root.context(usage)?.canonicalize()?;
    ensure!(root.is_dir(), "root is not a directory");
    let (mode, dir) = mode.context(usage)?;
    let i = inspect(&root)?;
    if mode == "inspect" {
        std::io::stdout().lock().write_all(&dump(&i)?)?;
    } else {
        let files = outputs(&root, &i)?;
        let dir = dir.unwrap();
        if mode == "out" {
            emit(&dir, &files)?
        } else {
            verify(&dir, &files)?
        }
    }
    Ok(())
}
