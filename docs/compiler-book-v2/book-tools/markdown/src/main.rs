#![forbid(unsafe_code)]
mod comment_specs;
mod link;
mod oracle;
mod render;
mod semantic;
#[cfg(test)]
mod semantic_tests;
#[cfg(test)]
mod tests;
mod verify;
mod visual;
#[cfg(test)]
mod visual_tests;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    ffi::OsStr,
    fs,
    path::{Component, Path, PathBuf},
};

#[derive(Deserialize)]
struct Manifest {
    chapter: u32,
    id: String,
    source_dir: String,
    verdict: String,
    review: String,
    sources_receipt: String,
    pages: Vec<Input>,
}
#[derive(Deserialize)]
struct Input {
    slug: String,
    sha256: String,
}
#[derive(Serialize)]
struct Chapter {
    chapter: u32,
    id: String,
    pages: Vec<Page>,
}
#[derive(Serialize)]
struct Page {
    slug: String,
    title: String,
    sha256: String,
    figures: Vec<Figure>,
}
#[derive(Serialize)]
struct Figure {
    id: String,
    title: String,
}
struct Product {
    files: BTreeMap<String, Vec<u8>>,
    chapter: Chapter,
    blocks: usize,
}
fn sha(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}
fn sources_heading(text: &str) -> bool {
    let s = text.trim().to_lowercase();
    s == "sources"
        || s.strip_prefix("sources")
            .is_some_and(|s| s.starts_with([' ', ':', '—']))
}
fn json<T: Serialize>(v: &T) -> Result<Vec<u8>> {
    let mut bytes = serde_json::to_vec_pretty(v)?;
    bytes.push(b'\n');
    Ok(bytes)
}
fn check_manifest(m: &Manifest) -> Result<()> {
    ensure!(m.verdict == "PASS", "manifest verdict is not PASS");
    ensure!(
        link::chapter_id(&m.id)
            && link::canonical(&m.id) == m.id
            && m.id.starts_with(&format!("{:02}-", m.chapter)),
        "invalid canonical chapter id: {}",
        m.id
    );
    ensure!(link::component(&m.source_dir), "invalid source directory");
    if link::canonical(&m.source_dir) != m.source_dir {
        ensure!(
            link::canonical(&m.source_dir) == m.id,
            "wrong alias for canonical chapter"
        );
    }
    ensure!(!m.pages.is_empty(), "empty approval manifest");
    let mut names = BTreeSet::new();
    for p in &m.pages {
        ensure!(
            link::component(&p.slug) && names.insert(&p.slug),
            "invalid or duplicate slug {}",
            p.slug
        );
        ensure!(
            p.sha256.len() == 64
                && p.sha256
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
            "invalid SHA-256 for {}",
            p.slug
        );
    }
    Ok(())
}
fn read_page(dir: &Path, p: &Input) -> Result<String> {
    let path = dir.join(format!("{}.md", p.slug));
    ensure!(
        path.symlink_metadata()?.is_file(),
        "not an ordinary file: {}",
        path.display()
    );
    let bytes = fs::read(&path)?;
    ensure!(
        sha(&bytes) == p.sha256,
        "source SHA-256 mismatch: {}.md",
        p.slug
    );
    Ok(String::from_utf8(bytes)?)
}
fn generate(
    dir: &Path,
    m: &Manifest,
    descriptors: &visual::Descriptors,
    callouts: &semantic::Rules,
) -> Result<Product> {
    check_manifest(m)?;
    let mut chapter = Chapter {
        chapter: m.chapter,
        id: m.id.clone(),
        pages: vec![],
    };
    let mut ids = BTreeMap::new();
    let mut all_figures = BTreeSet::new();
    let mut files = BTreeMap::new();
    let mut blocks = 0;
    let mut links = vec![];
    for p in &m.pages {
        let slug = &p.slug;
        let path = format!("chapters/{}/{slug}.md", m.source_dir);
        let source = read_page(dir, p).with_context(|| path.clone())?;
        let rules = callouts.get(slug).map(Vec::as_slice).unwrap_or_default();
        let normalized = comment_specs::Prepared::parse(&source).with_context(|| path.clone())?;
        let (body, toc) =
            render::render_page(&normalized.text, m.chapter, &m.id, descriptors, rules)
                .with_context(|| path.clone())?;
        let mut e = oracle::expected(&path, &p.sha256, &normalized.text, &m.id, descriptors)
            .with_context(|| path.clone())?;
        normalized.restore(&mut e)?;
        e.paragraph_callouts(rules).with_context(|| path.clone())?;
        let h = e
            .blocks
            .iter()
            .filter(|b| b.content.path == "h1")
            .collect::<Vec<_>>();
        ensure!(
            h.len() == 1 && !h[0].content.text.trim().is_empty(),
            "{path}: need exactly one nonempty article H1"
        );
        let mut figures = vec![];
        for spec in &e.figure_specs {
            let num = spec.id.as_str();
            let seq = num
                .strip_prefix(&format!("{}.", m.chapter))
                .and_then(|s| s.parse::<u32>().ok())
                .context("figure number does not belong to this chapter")?;
            ensure!(
                seq > 0
                    && num == format!("{}.{seq}", m.chapter)
                    && all_figures.insert(num.to_owned()),
                "invalid/duplicate figure number {num}"
            );
            let name = &spec.visible.title;
            figures.push(Figure {
                id: num.into(),
                title: name.into(),
            });
        }
        let nums = figures.iter().map(|f| f.id.as_str()).collect::<Vec<_>>();
        let page_ids = verify::verify(&body, &toc, &e, &nums).with_context(|| path.clone())?;
        ids.insert(format!("{}/{slug}", m.id), page_ids);
        for (href, route) in e
            .blocks
            .iter()
            .flat_map(|b| &b.content.marks)
            .filter_map(|mark| {
                mark.attrs
                    .href
                    .as_ref()
                    .map(|h| (h.clone(), mark.attrs.book_page.clone()))
            })
        {
            links.push((slug.clone(), href, route));
        }
        chapter.pages.push(Page {
            slug: slug.clone(),
            title: h[0].content.text.clone(),
            sha256: p.sha256.clone(),
            figures,
        });
        blocks += e.blocks.len();
        files.insert(format!("{slug}.body.html"), body.into_bytes());
        files.insert(format!("{slug}.toc.html"), toc.into_bytes());
        files.insert(format!("{slug}.expected.json"), json(&e)?);
    }
    for (slug, href, page) in links {
        let dest = match page {
            Some(p) if p.starts_with(&format!("{}/", m.id)) => p,
            None if href.starts_with('#') => format!("{}/{slug}", m.id),
            _ => continue,
        };
        let targets = ids
            .get(&dest)
            .with_context(|| format!("{slug}: link to nonmanifest page {dest}"))?;
        if let Some((_, frag)) = href.split_once('#')
            && !frag.is_empty()
        {
            let decoded = percent_encoding::percent_decode_str(frag).decode_utf8()?;
            ensure!(
                targets.contains(decoded.as_ref()),
                "{slug}: missing anchor {href}"
            );
        }
    }
    for p in &m.pages {
        read_page(dir, p)?;
    }
    for id in descriptors.keys() {
        ensure!(
            all_figures.contains(id),
            "unknown figure {id} in captions.json"
        );
    }
    files.insert("chapter.json".into(), json(&chapter)?);
    Ok(Product {
        files,
        chapter,
        blocks,
    })
}
fn receipt_path(book: &Path, r: &str, ext: &str) -> Result<()> {
    let path = Path::new(r);
    ensure!(
        path.starts_with("review")
            && path.extension() == Some(OsStr::new(ext))
            && path.components().all(|p| matches!(p, Component::Normal(_))),
        "invalid review pointer: {r}"
    );
    let file = book
        .join(path)
        .canonicalize()
        .with_context(|| format!("missing review evidence: {r}"))?;
    ensure!(
        file.is_file() && file.starts_with(book.join("review")),
        "review evidence outside book: {r}"
    );
    Ok(())
}
fn run(manifest: &Path, out: &Path, check: bool) -> Result<()> {
    let manifest = manifest.canonicalize()?;
    let parent = manifest.parent().context("manifest directory")?;
    ensure!(
        parent.ends_with("book-tools/approved"),
        "manifest must be in book-tools/approved/"
    );
    let book = parent.parent().unwrap().parent().context("book root")?;
    let bytes = fs::read(&manifest)?;
    let m: Manifest = serde_json::from_slice(&bytes)?;
    check_manifest(&m)?;
    ensure!(
        manifest.file_name() == Some(OsStr::new(&format!("{}.json", m.id))),
        "manifest name does not match canonical id"
    );
    receipt_path(book, &m.review, "md")?;
    receipt_path(book, &m.sources_receipt, "json")?;
    let dir = book.join("chapters").join(&m.source_dir);
    ensure!(
        dir.canonicalize()? == dir,
        "source directory must not be a symlink"
    );
    let captions = visual::read(book, &m.id, "captions.json")?;
    let callouts = visual::read(book, &m.id, "callouts.json")?;
    let rules = semantic::rules(
        callouts.as_deref(),
        &m.pages.iter().map(|p| p.slug.as_str()).collect(),
    )?;
    let prod = generate(&dir, &m, &visual::descriptors(captions.as_deref())?, &rules)?;
    ensure!(
        visual::read(book, &m.id, "callouts.json")? == callouts,
        "callouts.json changed during build"
    );
    ensure!(
        visual::read(book, &m.id, "captions.json")? == captions,
        "captions.json changed during build"
    );
    ensure!(
        fs::read(&manifest)? == bytes,
        "approval changed during build"
    );
    let path = std::path::absolute(out)?;
    let mut ancestor = path.as_path();
    while !ancestor.exists() {
        ancestor = ancestor
            .parent()
            .context("output directory has no existing ancestor")?;
    }
    ensure!(
        !path.components().any(|c| c == Component::ParentDir),
        "output path contains '..'"
    );
    let out = ancestor.canonicalize()?.join(path.strip_prefix(ancestor)?);
    for protected in [
        "chapters",
        "review",
        "book-tools/approved",
        ".preview-build",
        "book-tools/baseline",
    ] {
        ensure!(
            !out.starts_with(book.join(protected)),
            "refusing to write to inputs or historical preview: {}",
            out.display()
        );
    }
    if out.exists() {
        for entry in fs::read_dir(&out)? {
            let e = entry?;
            let name = e.file_name();
            let Some(s) = name.to_str() else {
                continue;
            };
            if s == "chapter.json"
                || [".body.html", ".toc.html", ".expected.json"]
                    .iter()
                    .any(|ext| s.ends_with(ext))
            {
                ensure!(
                    prod.files.contains_key(s),
                    "stale page output {s}; choose a fresh directory"
                );
                ensure!(e.file_type()?.is_file(), "not an ordinary output file: {s}");
            }
        }
    }
    if !check {
        fs::create_dir_all(&out)?;
    }
    for (name, data) in &prod.files {
        let dst = out.join(name);
        if check {
            ensure!(fs::read(&dst)? == *data, "stale output: {}", dst.display());
        } else if fs::read(&dst).ok().as_ref() != Some(data) {
            use std::io::Write;
            let tmp = dst.with_added_extension(format!("tmp-{}", std::process::id()));
            let mut f = fs::File::create_new(&tmp)?;
            f.write_all(data)?;
            drop(f);
            fs::rename(tmp, dst)?;
        }
    }
    println!(
        "Verified {}: {} hash-pinned pages, {} source blocks, {} figures, {} files in {}",
        m.id,
        prod.chapter.pages.len(),
        prod.blocks,
        prod.chapter
            .pages
            .iter()
            .map(|p| p.figures.len())
            .sum::<usize>(),
        prod.files.len(),
        out.display()
    );
    Ok(())
}
fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let (mut manifest, mut out, mut check) = (None, None, false);
    while let Some(flag) = args.next() {
        match flag.to_str() {
            Some("--manifest") if manifest.is_none() => {
                manifest = Some(PathBuf::from(args.next().context("missing manifest path")?))
            }
            Some("--out") if out.is_none() => {
                out = Some(PathBuf::from(args.next().context("missing output path")?))
            }
            Some("--check") if !check => check = true,
            _ => bail!(
                "usage: book-markdown --manifest <book-tools/approved/ID.json> --out DIR [--check]"
            ),
        }
    }
    run(
        &manifest.context("--manifest is required")?,
        &out.context("--out is required")?,
        check,
    )
}
