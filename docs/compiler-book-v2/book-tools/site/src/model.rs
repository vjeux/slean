use anyhow::{Context, Result, ensure};
use scraper::{Html, Selector};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
    process::Command,
};

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct ChapterSlot {
    pub chapter: u8,
    pub id: String,
    pub topic: String,
}
#[derive(Debug, Deserialize, Serialize)]
pub struct Approval {
    pub chapter: u8,
    pub id: String,
    pub source_dir: String,
    pub verdict: String,
    pub literal_headings: String,
    pub timeless_prose: String,
    pub paragraph_review: String,
    pub engineering_endings: String,
    pub technical_prose: String,
    pub review: String,
    pub review_sha256: String,
    pub sources_receipt: String,
    pub link_receipt_sha256: String,
    pub source_revision: String,
    pub pages: Vec<ApprovedPage>,
}
#[derive(Debug, Deserialize, Serialize)]
pub struct ApprovedPage {
    pub slug: String,
    pub sha256: String,
}
#[derive(Debug, Deserialize)]
pub struct SourceReceipt {
    pub slean_pin: String,
    pub lean_pin: String,
    pub schema: u32,
    pub chapter: String,
    pub status: String,
    pub source_hashes: BTreeMap<String, String>,
    pub occurrences: usize,
    pub unique_urls: usize,
}
#[derive(Debug, Deserialize)]
struct RenderedChapter {
    chapter: u8,
    id: String,
    pages: Vec<RenderedPage>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Figure {
    pub id: String,
    pub title: String,
}
#[derive(Debug, Deserialize)]
struct RenderedPage {
    slug: String,
    title: String,
    sha256: String,
    figures: Vec<Figure>,
}
#[derive(Debug, Deserialize)]
struct FigurePack {
    ids: Vec<String>,
    #[serde(default)]
    shared_modules: Vec<String>,
    modules: Vec<String>,
    styles: Vec<String>,
    frames: String,
}
#[derive(Debug, Clone, Serialize)]
pub struct Route {
    pub chapter: u8,
    pub chapter_id: String,
    pub key: String,
    pub slug: String,
    pub href: String,
    pub title: String,
    pub label: String,
    pub sha256: String,
    pub figures: Vec<Figure>,
    pub sections: Vec<String>,
}
#[derive(Debug, Clone)]
pub struct Leaf {
    pub route: Route,
    pub article: String,
    pub toc: String,
    pub targets: BTreeSet<String>,
    pub links: Vec<(String, Option<String>)>,
}
pub struct Content {
    pub chapters: Vec<ChapterSlot>,
    pub leaves: Vec<Leaf>,
    pub fig_js: String,
    pub fig_css: String,
    pub receipts: BTreeMap<String, String>,
    pub figure_sources: BTreeMap<String, String>,
}

pub fn file(p: &Path) -> Result<String> {
    fs::read_to_string(p).with_context(|| p.display().to_string())
}
pub fn json<T: DeserializeOwned>(p: &Path) -> Result<T> {
    serde_json::from_str(&file(p)?).with_context(|| p.display().to_string())
}
pub fn sha(b: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(b.as_ref()))
}
pub fn part(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 110
        && s.as_bytes()[0].is_ascii_alphanumeric()
        && s.bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
}
pub fn rel(s: &str) -> Result<&Path> {
    let p = Path::new(s);
    ensure!(
        !s.is_empty()
            && !s.contains(['\\', '%', '\0'])
            && p.components().all(|c| matches!(c, Component::Normal(_))),
        "not a canonical relative path: {s:?}"
    );
    Ok(p)
}
fn read_member(root: &Path, s: &str) -> Result<String> {
    let p = root.join(rel(s)?);
    ensure!(
        p.canonicalize()?.starts_with(root.canonicalize()?),
        "file outside input root: {}",
        p.display()
    );
    file(&p)
}
pub fn check_digest(x: &str) -> bool {
    x.len() == 64
        && x.bytes()
            .all(|n| n.is_ascii_digit() || (b'a'..=b'f').contains(&n))
}
fn sel(q: &str) -> Selector {
    Selector::parse(q).expect("static selector")
}
fn exact_text(el: scraper::ElementRef<'_>) -> String {
    el.text().collect::<String>()
}
fn normalize(s: &str) -> String {
    s.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}
// This list fails historical regressions. It is never a substitute for a signed human-language judgment.
pub fn heading_ok(s: &str) -> bool {
    let x = normalize(s);
    !x.is_empty()
        && ![
            "when a freed address comes back",
            "two boxes",
            "frees that nobody collects",
            "a heap outlives its thread",
            "cycles without instructions",
            "the job before the judge",
            "what to take from it",
            "the common thread",
            "summary",
            "conclusion",
        ]
        .iter()
        .any(|b| x == *b || x.ends_with(&format!("— {b}")))
}
fn has_dev_date(s: &str) -> bool {
    let n = normalize(s);
    let words = n
        .split(|c: char| !c.is_alphanumeric())
        .filter(|t| !t.is_empty())
        .collect::<Vec<_>>();
    let months = [
        "jan",
        "january",
        "feb",
        "february",
        "mar",
        "march",
        "apr",
        "april",
        "may",
        "jun",
        "june",
        "jul",
        "july",
        "aug",
        "august",
        "sep",
        "sept",
        "september",
        "oct",
        "october",
        "nov",
        "november",
        "dec",
        "december",
    ];
    words
        .windows(2)
        .any(|w| months.contains(&w[0]) && w[1].parse::<u8>().is_ok_and(|d| (1..=31).contains(&d)))
        || [
            "earlier the same evening",
            "that day,",
            "on that day",
            "the following week",
            "status: fixed on",
            "the day before",
            "the next commit",
        ]
        .iter()
        .any(|s| n.contains(s))
}
fn checked_sources(root: &Path, a: &Approval) -> Result<(String, SourceReceipt)> {
    ensure!(
        a.verdict == "PASS"
            && a.literal_headings == "PASS"
            && a.timeless_prose == "PASS"
            && a.paragraph_review == "PASS"
            && a.engineering_endings == "PASS"
            && a.technical_prose == "PASS",
        "{} missing PASS for technical review, literal headings, timeless prose, paragraphs or engineering endings",
        a.id
    );
    ensure!(
        !a.source_revision.is_empty() && part(&a.source_dir),
        "invalid source snapshot for {}",
        a.id
    );
    ensure!(
        a.review.starts_with("review/") && a.sources_receipt.starts_with("review/"),
        "evidence paths must be below review/"
    );
    let review = read_member(root, &a.review)?;
    ensure!(
        sha(&review) == a.review_sha256 && review.trim_end().ends_with("**Verdict: PASS**"),
        "{} review is missing, stale or is not PASS",
        a.id
    );
    let bytes = read_member(root, &a.sources_receipt)?;
    ensure!(
        sha(&bytes) == a.link_receipt_sha256,
        "{} link receipt changed",
        a.id
    );
    let src: SourceReceipt = serde_json::from_str(&bytes)?;
    ensure!(
        src.schema == 1
            && src.slean_pin == a.source_revision
            && src.lean_pin.len() == 40
            && src.lean_pin.bytes().all(|b| b.is_ascii_hexdigit())
            && src.chapter == a.id
            && src.status == "pass"
            && src.unique_urls > 0
            && src.occurrences >= src.unique_urls,
        "{}: resolving sources did not pass",
        a.id
    );
    let mut hashes = BTreeMap::new();
    for p in &a.pages {
        ensure!(
            part(&p.slug) && check_digest(&p.sha256) && review.contains(&p.sha256),
            "{}: missing digest in signed review for {}",
            a.id,
            p.slug
        );
        let filename = format!("chapters/{}/{}.md", a.source_dir, p.slug);
        let text = read_member(root, &filename)?;
        crate::prose::enforce(&text, &filename)?;
        ensure!(sha(text) == p.sha256, "source changed: {filename}");
        ensure!(
            hashes.insert(p.slug.clone(), p.sha256.clone()).is_none(),
            "duplicate approved page {}",
            p.slug
        )
    }
    ensure!(
        hashes == src.source_hashes,
        "source-link evidence belongs to different manuscript bytes"
    );
    ensure!(
        a.pages.first().is_some_and(|p| p.slug == "index"),
        "backbone must be first"
    );
    crate::prose::check_repetition(root, &a.source_dir, &a.pages)?;
    Ok((bytes, src))
}
fn run_renderer(tools: &Path, approval: &Path, out: &Path) -> Result<()> {
    let status = Command::new("cargo")
        .args(["run", "--quiet", "--locked", "--offline", "--manifest-path"])
        .arg(tools.join("markdown/Cargo.toml"))
        .args(["--", "--manifest"])
        .arg(approval)
        .arg("--out")
        .arg(out)
        .env("CARGO_INCREMENTAL", "0")
        .status()?;
    ensure!(
        status.success(),
        "Markdown/independent golden check failed: {}",
        approval.display()
    );
    Ok(())
}
fn figure_assets(
    tools: &Path,
    id: &str,
    ids: &BTreeSet<String>,
    pages: &[ApprovedPage],
    release: bool,
) -> Result<(String, String, PathBuf, String)> {
    let dir = tools.join("figures").join(id);
    let pack: FigurePack = json(&dir.join("figures.json"))?;
    ensure!(
        pack.ids.len() == ids.len() && pack.ids.iter().cloned().collect::<BTreeSet<_>>() == *ids,
        "{id}: registry and manuscript figures differ"
    );
    ensure!(
        !ids.is_empty() && !pack.modules.is_empty(),
        "{id}: no registered figure implementation"
    );
    let mut js = String::new();
    let shared = tools.join("figures/shared");
    for (base, m) in pack
        .shared_modules
        .iter()
        .map(|m| (&shared, m))
        .chain(pack.modules.iter().map(|m| (&dir, m)))
    {
        let x = read_member(base, m)?;
        ensure!(
            m.ends_with(".js") && x.len() > 100 && !x.to_lowercase().contains("</script"),
            "{id}: bad inlined JS {m}"
        );
        js.push_str("\n;\n");
        js.push_str(&x);
        js.push_str("\n;")
    }
    let fp = dir.join(rel(&pack.frames)?);
    let mut css = String::new();
    for m in &pack.styles {
        ensure!(m.ends_with(".css"), "bad figure stylesheet");
        css.push_str(&read_member(&dir, m)?);
        css.push('\n')
    }
    let caption_text = read_member(&dir, "captions.json")?;
    let captions: BTreeMap<String, serde_json::Value> = serde_json::from_str(&caption_text)?;
    ensure!(
        captions.keys().cloned().collect::<BTreeSet<_>>() == *ids,
        "{id}: every reviewed figure needs a descriptor"
    );
    for (k, v) in &captions {
        let format = v["format"].as_str().context("figure format")?;
        let max = v["max_controls"].as_u64().context("control limit")?;
        let cap = v["caption"].as_str().context("missing figure caption")?;
        ensure!(
            (format == "static" && max == 0) || (format == "interactive" && max <= 2),
            "{k}: unsupported visual contract"
        );
        ensure!(
            cap.split_whitespace().count() <= 32 && cap.ends_with('.') && !cap.contains('\n'),
            "{k}: caption must be one short sentence"
        );
    }
    let source = sha(serde_json::to_vec(&(
        id,
        sha(&js),
        sha(&css),
        sha(&caption_text),
        pages,
    ))?);
    if release {
        let rr: serde_json::Value = json(&fp.join("capture-receipt.json"))
            .context("missing first-frame capture receipt for these figure implementations")?;
        ensure!(
            rr["schema"] == 1 && rr["chapter_id"] == id && rr["figure_source"] == source,
            "{id}: stale visual capture; rebuild the candidate and recapture frames"
        );
        let mut wanted = BTreeSet::from(["fallback.css".to_string()]);
        for f in ids {
            for w in [390, 1440] {
                wanted.insert(format!("{f}-{w}.html"));
            }
        }
        let files = rr["files"]
            .as_object()
            .context("capture receipt file table")?;
        ensure!(
            files.keys().cloned().collect::<BTreeSet<_>>() == wanted,
            "{id}: capture inventory mismatch"
        );
        for (name, digest) in files {
            ensure!(
                digest.as_str() == Some(&sha(read_member(&fp, name)?)),
                "{id}: modified static frame {name}"
            );
        }
        css.push_str(&file(&fp.join("fallback.css"))?)
    }
    Ok((js, css, fp, source))
}
fn inject_first_frames(mut body: String, figs: &[Figure], dir: &Path) -> Result<String> {
    for f in figs {
        let mut view = String::new();
        for (w, cl) in [(1440, "ssr-wide"), (390, "ssr-narrow")] {
            let h = file(&dir.join(format!("{}-{w}.html", f.id)))?;
            ensure!(
                h.contains("<svg") && h.contains("</svg>") && !h.to_lowercase().contains("<script"),
                "missing or invalid static diagram {}@{w}",
                f.id
            );
            view.push_str(&format!("<div class=\"{cl}\">{h}</div>"));
        }
        let from = body
            .find(&format!("data-figure=\"{}\"", f.id))
            .context("missing figure")?;
        let at = from + body[from..].find("data-stage").context("missing stage")?;
        let split = at + body[at..].find('>').context("malformed stage")? + 1;
        body.insert_str(split, &view)
    }
    Ok(body)
}
struct ArticleInfo {
    sections: Vec<String>,
    targets: BTreeSet<String>,
    links: Vec<(String, Option<String>)>,
    external: usize,
}
fn inspect(body: &str, p: &RenderedPage, key: &str, chapter: u8) -> Result<ArticleInfo> {
    let h = Html::parse_fragment(body);
    let titles = h.select(&sel("h1")).map(exact_text).collect::<Vec<_>>();
    ensure!(
        titles == [p.title.clone()],
        "{key}: H1 disagrees with rendered title: {titles:?}"
    );
    let mut targets = BTreeSet::new();
    for e in h.select(&sel("[id]")) {
        let id = e.value().attr("id").unwrap();
        ensure!(
            targets.insert(id.to_owned()),
            "{key}: duplicate anchor {id}"
        )
    }
    let mut sections = Vec::new();
    for e in h.select(&sel("h1,h2,h3")) {
        let s = exact_text(e);
        ensure!(heading_ok(&s), "{key}: rejected nonliteral heading {s:?}");
        if e.value().name() != "h1" {
            sections.push(
                e.value()
                    .attr("id")
                    .context("heading missing anchor")?
                    .to_string(),
            );
        }
    }
    for e in h.select(&sel("h1,h2,h3,p,li,th,td,figcaption")) {
        let t = exact_text(e);
        ensure!(
            !has_dev_date(&t),
            "{key}: development diary/date requires referee revision: {}",
            t.chars().take(180).collect::<String>()
        );
    }
    let f = h
        .select(&sel("figure[data-figure]"))
        .map(|e| e.value().attr("data-figure").unwrap().to_string())
        .collect::<Vec<_>>();
    ensure!(
        p.figures.iter().map(|v| &v.id).eq(f.iter()),
        "{key}: missing/extra figure"
    );
    ensure!(
        f.iter().all(|n| n.starts_with(&format!("{chapter}."))),
        "{key}: wrong chapter's figure"
    );
    let mut links = Vec::new();
    let mut external = 0;
    for e in h.select(&sel("a[href]")) {
        let href = e.attr("href").unwrap();
        if href.starts_with("https://") {
            ensure!(
                e.attr("target") == Some("_blank")
                    && e.attr("rel")
                        .is_some_and(|s| s.split_ascii_whitespace().any(|x| x == "noopener")),
                "{key}: external source link is not a native safe new-tab link: {href}"
            );
            external += 1;
        } else if let Some(frag) = href.strip_prefix('#') {
            links.push((key.to_string(), Some(frag.into())))
        } else {
            let route = e
                .attr("data-book-page")
                .with_context(|| format!("{key}: noncanonical internal href: {href}"))?;
            let canonical = href
                .strip_prefix("__BOOK_ROOT__")
                .context("internal href missing book root")?;
            let (path, frag) = canonical
                .split_once('#')
                .map_or((canonical, None), |(a, b)| (a, Some(b.to_string())));
            ensure!(
                path == format!("{route}.html"),
                "{key}: chapter route and href differ"
            );
            links.push((route.to_string(), frag));
        }
    }
    ensure!(
        external > 0
            && h.select(&sel("h2"))
                .any(|e| exact_text(e).trim() == "Sources"),
        "{key}: chapter page needs linked Sources"
    );
    Ok(ArticleInfo {
        sections,
        targets,
        links,
        external,
    })
}

impl Content {
    pub fn load(root: &Path, release: bool) -> Result<Self> {
        let tools = root.join("book-tools");
        let chapters: Vec<ChapterSlot> = json(&tools.join("catalog.json"))?;
        ensure!(
            chapters.len() == 10
                && chapters
                    .iter()
                    .enumerate()
                    .all(|(i, c)| i == c.chapter as usize
                        && part(&c.id)
                        && c.id.starts_with(&format!("{i:02}-"))),
            "book catalog must define 00–09 with canonical IDs"
        );
        let approvals = tools.join("approved");
        let mut leaves = Vec::new();
        let mut fig_js = String::new();
        let mut fig_css = String::new();
        let mut receipts = BTreeMap::new();
        let mut figure_sources = BTreeMap::new();
        for entry in fs::read_dir(&approvals)? {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "json") {
                ensure!(
                    chapters
                        .iter()
                        .any(|c| path.file_stem() == Some(c.id.as_ref())),
                    "approval outside catalog: {}",
                    path.display()
                );
            }
        }
        for c in &chapters {
            let manifest = approvals.join(format!("{}.json", c.id));
            if !manifest.exists() {
                continue;
            }
            let a: Approval = json(&manifest)?;
            ensure!(
                a.chapter == c.chapter && a.id == c.id,
                "approval route mismatch"
            );
            let (_, src) = checked_sources(root, &a)?;
            let dir = tools.join(".build/fragments").join(&c.id);
            run_renderer(&tools, &manifest, &dir)?;
            let rendered: RenderedChapter = json(&dir.join("chapter.json"))?;
            ensure!(
                rendered.chapter == c.chapter
                    && rendered.id == c.id
                    && a.pages.len() == rendered.pages.len(),
                "{0}: incomplete rendered metadata",
                c.id
            );
            let ids = rendered
                .pages
                .iter()
                .flat_map(|p| p.figures.iter().map(|f| f.id.clone()))
                .collect::<BTreeSet<_>>();
            ensure!(
                ids.len()
                    == rendered
                        .pages
                        .iter()
                        .map(|p| p.figures.len())
                        .sum::<usize>()
                    && (1..=ids.len()).all(|i| ids.contains(&format!("{}.{i}", c.chapter))),
                "{}: missing/duplicate figure number",
                c.id
            );
            let (js, css, frames, source) = figure_assets(&tools, &c.id, &ids, &a.pages, release)?;
            figure_sources.insert(c.id.clone(), source);
            fig_js.push_str(&js);
            fig_css.push_str(&css);
            let mut external = 0;
            for (i, (p, d)) in rendered.pages.into_iter().zip(&a.pages).enumerate() {
                ensure!(
                    p.slug == d.slug && p.sha256 == d.sha256,
                    "unapproved page or order for {}",
                    c.id
                );
                let key = format!("{}/{}", c.id, p.slug);
                let mut body = file(&dir.join(format!("{}.body.html", p.slug)))?;
                let toc = file(&dir.join(format!("{}.toc.html", p.slug)))?;
                let info = inspect(&body, &p, &key, c.chapter)?;
                external += info.external;
                if release {
                    body = inject_first_frames(body, &p.figures, &frames)?
                }
                let label = if i == 0 {
                    format!("Chapter {}  /  Overview", c.chapter)
                } else {
                    format!("Chapter {}  /  Deep dive {}", c.chapter, i)
                };
                leaves.push(Leaf {
                    route: Route {
                        chapter: c.chapter,
                        chapter_id: c.id.clone(),
                        key: key.clone(),
                        href: format!("{key}.html"),
                        slug: p.slug,
                        title: p.title,
                        label,
                        sha256: p.sha256,
                        figures: p.figures,
                        sections: info.sections,
                    },
                    article: body,
                    toc,
                    targets: info.targets,
                    links: info.links,
                });
            }
            ensure!(
                external == src.occurrences,
                "{} rendered {external} external links, receipt verifies {}",
                c.id,
                src.occurrences
            );
            receipts.insert(c.id.clone(), a.link_receipt_sha256);
        }
        ensure!(
            !leaves.is_empty(),
            "no chapter has a complete PASS and source-link receipt; nothing generated or published"
        );
        let keys = leaves
            .iter()
            .map(|l| (&l.route.key, &l.targets))
            .collect::<BTreeMap<_, _>>();
        for leaf in &leaves {
            for (key, anchor) in &leaf.links {
                let target = keys
                    .get(key)
                    .with_context(|| format!("{} links to unpublished {key}", leaf.route.key))?;
                if let Some(fragment) = anchor
                    && !fragment.is_empty()
                {
                    ensure!(
                        target.contains(fragment),
                        "{}: unknown {key}#{fragment}",
                        leaf.route.key
                    )
                }
            }
        }
        Ok(Self {
            chapters,
            leaves,
            fig_js,
            fig_css,
            receipts,
            figure_sources,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn visual_words_are_not_a_title_oracle() {
        assert!(!heading_ok("Chapter 4 — When a freed address comes back"));
        assert!(!heading_ok("Cycles without instructions"));
        assert!(heading_ok("Shared reference counts and cache coherence"));
        assert!(has_dev_date("That day, the build was slower."));
        assert!(has_dev_date("Dec 13, 2026"));
        assert!(!has_dev_date("A 5-second delay. APLAS 2019."))
    }
    #[test]
    fn path_inputs() {
        assert!(rel("review/pass.md").is_ok());
        assert!(rel("../x").is_err());
        assert!(!part("../x"));
        assert!(part("01-objects"))
    }
}
