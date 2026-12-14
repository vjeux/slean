//! Trusted expectations are derived outside the site. Never infer an expected title
//! or a reference label from its URL, the page under test, or a sibling nav link.
use super::*;
use pulldown_cmark::{Event, Parser, Tag, TagEnd};
use std::collections::BTreeSet;
#[derive(Clone, Debug)]
pub struct Page {
    pub key: String,
    pub href: String,
    pub title: String,
    pub chapter: u32,
    pub figs: Vec<String>,
    pub heads: Vec<(u8, String)>,
    pub md_sha: String,
    pub html_sha: String,
    pub sources: Vec<(String, String)>,
    pub golden: Value,
    pub source_lines: Vec<String>,
}
pub struct Book {
    pub pages: Vec<Page>,
    pub entry: usize,
    pub site: PathBuf,
    pub intents: BTreeMap<String, Value>,
    pub reviewed_terms: Value,
    pub glossary_title: String,
    pub glossary_hash: String,
    pub manifest_hash: String,
}
pub fn norm(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}
fn data(path: &Path) -> R<Value> {
    Ok(serde_json::from_slice(
        &fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?,
    )?)
}
fn safe_key(k: &str) -> bool {
    !k.is_empty()
        && k.split('/').all(|a| {
            !a.is_empty()
                && a.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        })
}
type ManuscriptIndex = (Vec<(u8, String)>, Vec<(String, String)>, Vec<String>);
fn manuscript(bytes: &[u8]) -> R<ManuscriptIndex> {
    let mut headings = vec![];
    let mut links = vec![];
    let mut lines = vec![];
    let mut head = None;
    let mut in_sources = false;
    let mut curr = String::new();
    let mut link = None;
    let mut item_stack: Vec<usize> = Vec::new();
    for e in Parser::new(std::str::from_utf8(bytes)?) {
        match e {
            Event::Start(Tag::Heading { level, .. }) => {
                head = Some(level as u8);
                curr.clear()
            }
            Event::End(TagEnd::Heading(_)) => {
                let level = head.take().unwrap();
                let h = norm(&curr);
                if level <= 2 {
                    in_sources = h.eq_ignore_ascii_case("Sources")
                }
                headings.push((level, h))
            }
            Event::Start(Tag::Item) if in_sources => {
                item_stack.push(lines.len());
                lines.push(String::new());
            }
            Event::End(TagEnd::Item) if in_sources => {
                let i = item_stack.pop().ok_or("unmatched source-list item")?;
                lines[i] = norm(&lines[i]);
            }
            Event::Start(Tag::Link { dest_url, .. }) if in_sources => {
                link = Some((dest_url.into_string(), String::new()))
            }
            Event::End(TagEnd::Link) if in_sources => {
                let (u, t) = link.take().ok_or("unmatched source link")?;
                links.push((u, norm(&t)))
            }
            Event::Text(s) | Event::Code(s) => {
                if head.is_some() {
                    curr.push_str(&s)
                }
                if let Some((_, v)) = &mut link {
                    v.push_str(&s)
                }
                if let Some(&i) = item_stack.last() {
                    lines[i].push_str(&s)
                }
            }
            Event::SoftBreak | Event::HardBreak => {
                curr.push(' ');
                if let Some((_, s)) = &mut link {
                    s.push(' ')
                }
                if let Some(&i) = item_stack.last() {
                    lines[i].push(' ')
                }
            }
            _ => (),
        }
    }
    Ok((headings, links, lines))
}
pub fn href_from(from: &str, to: &str) -> String {
    let mut a: Vec<&str> = from.split('/').collect();
    a.pop();
    let b: Vec<&str> = to.split('/').collect();
    let same = a.iter().zip(&b).take_while(|(a, b)| a == b).count();
    format!("{}{}", "../".repeat(a.len() - same), b[same..].join("/"))
}
fn source_links(v: &Value) -> R<Vec<(String, String)>> {
    v.as_array()
        .ok_or("expected array of source links")?
        .iter()
        .map(|x| {
            Ok((
                text(
                    x.get("href")
                        .or(x.get("url"))
                        .ok_or("source href missing")?,
                )?,
                norm(&text(
                    x.get("text")
                        .or(x.get("label"))
                        .ok_or("source text missing")?,
                )?),
            ))
        })
        .collect()
}
impl Book {
    pub fn load(site: &Path, manifest: &Path) -> R<Self> {
        let site = site.canonicalize()?;
        let manifest = manifest.canonicalize()?;
        let build = manifest.parent().unwrap();
        let root = build
            .parent()
            .and_then(Path::parent)
            .ok_or("manifest must live under book-tools/.build")?;
        let raw = fs::read(&manifest)?;
        let m: Value = serde_json::from_slice(&raw)?;
        let mut pages = vec![];
        let mut keys = BTreeSet::new();
        let mut hrefs = BTreeSet::new();
        let mut figs = BTreeSet::new();
        for p in m["pages"].as_array().ok_or("pages array missing")? {
            let key = text(&p["key"])?;
            let href = text(&p["href"])?;
            ensure(
                safe_key(&key) && href == format!("{key}.html"),
                format!("noncanonical key/href: {key} {href}"),
            )?;
            ensure(
                keys.insert(key.clone()) && hrefs.insert(href.clone()),
                format!("duplicate key/href {key}"),
            )?;
            let chapter = u32::try_from(p["chapter"].as_u64().ok_or("non-numeric chapter")?)?;
            ensure(
                key.rsplit('/').next() == p["slug"].as_str(),
                format!("slug not leaf of {key}"),
            )?;
            let chapter_id = key.split('/').next().ok_or("missing chapter id")?;
            let approval_path = build
                .parent()
                .unwrap()
                .join("approved")
                .join(format!("{chapter_id}.json"));
            let approval = if approval_path.is_file() {
                Some(data(&approval_path)?)
            } else {
                None
            };
            if m.get("source_receipts").is_some() {
                if let Some(a) = approval.as_ref() {
                    ensure(
                        a["verdict"] == "PASS" && a["id"] == chapter_id,
                        format!("{key}: route has no existing chapter PASS"),
                    )?;
                }
                ensure(
                    approval.is_some(),
                    format!("{key}: missing approval pointer to the source receipt"),
                )?;
            }
            let source_dir = approval
                .as_ref()
                .and_then(|a| a["source_dir"].as_str())
                .unwrap_or(chapter_id);
            ensure(
                safe_key(source_dir) && !source_dir.contains('/'),
                "unsafe source directory",
            )?;
            let md = root
                .join("chapters")
                .join(source_dir)
                .join(format!("{}.md", text(&p["slug"])?));
            let bytes = fs::read(&md).map_err(|e| format!("manuscript {}: {e}", md.display()))?;
            let md_sha = digest(&bytes);
            ensure(
                p["sha256"] == md_sha,
                format!("{key}: manuscript SHA mismatch"),
            )?;
            let (heads, sources, lines) = manuscript(&bytes)?;
            let hs: Vec<_> = heads.iter().filter(|(l, _)| *l == 1).collect();
            ensure(
                hs.len() == 1,
                format!("{key}: manuscript has {} H1s", hs.len()),
            )?;
            let title = hs[0].1.clone();
            ensure(
                p["title"] == title,
                format!(
                    "{key}: manifest title {} != manuscript H1 {title}",
                    p["title"]
                ),
            )?;
            let ids = p["figures"]
                .as_array()
                .ok_or("figures array missing")?
                .iter()
                .map(|f| text(&f["id"]))
                .collect::<R<Vec<_>>>()?;
            for id in &ids {
                let (ch, num) = id.split_once('.').ok_or("bad figure id")?;
                ensure(
                    ch.parse::<u32>()? == chapter
                        && num.parse::<u32>()? > 0
                        && figs.insert(id.clone()),
                    format!("wrong chapter/duplicate figure {id}"),
                )?;
            }
            // Optional golden enriched by the Markdown pipeline: verify visible linked text even when
            // references were implicit code spans in the source manuscript, never search the site HTML.
            let candidates = [
                build.join("fragments").join(format!("{key}.expected.json")),
                build.join("generated").join(format!("{key}.expected.json")),
                build.join("goldens").join(format!("{key}.expected.json")),
                build.join(format!("{key}.expected.json")),
                build.join("generated").join(&key).join("expected.json"),
            ];
            if let Some(g) = candidates.iter().find(|p| p.is_file()) {
                let v = data(g)?;
                ensure(
                    v["source_sha256"] == md_sha,
                    format!("stale golden: {}", g.display()),
                )?;
                let blocks = v["blocks"].as_array().ok_or("golden blocks missing")?;
                let golden_h1 = blocks
                    .iter()
                    .find(|b| b["path"] == "h1")
                    .ok_or("golden H1 missing")?;
                ensure(
                    golden_h1["text"] == title,
                    "manuscript/golden H1 disagreement",
                )?;
                let first = blocks
                    .iter()
                    .find(|b| b["path"] == "h2" && b["text"] == "Sources")
                    .and_then(|b| b["source_lines"][0].as_u64())
                    .ok_or("golden Sources heading missing")?;
                let end = blocks
                    .iter()
                    .find(|b| {
                        b["path"] == "h2"
                            && b["source_lines"][0].as_u64().is_some_and(|n| n > first)
                    })
                    .and_then(|b| b["source_lines"][0].as_u64())
                    .unwrap_or(u64::MAX);
                let all = v["source_links"]
                    .as_array()
                    .ok_or("golden source_links missing")?;
                let filtered = json!(all
                    .iter()
                    .filter(|l| l["source_lines"][0]
                        .as_u64()
                        .is_some_and(|n| first < n && n < end))
                    .collect::<Vec<_>>());
                let golden = source_links(&filtered)?;
                ensure(
                    sources == golden,
                    format!("{key}: source Markdown disagrees with independent source-link golden"),
                )?;
            }
            if let Some(a) = approval.as_ref() {
                let rel = text(&a["sources_receipt"])?;
                let path = Path::new(&rel);
                ensure(
                    path.starts_with("review")
                        && path
                            .components()
                            .all(|c| matches!(c, std::path::Component::Normal(_))),
                    "unsafe receipt path",
                )?;
                let raw = fs::read(root.join(path))?;
                ensure(
                    a["link_receipt_sha256"] == digest(&raw),
                    "source receipt digest mismatch",
                )?;
                if let Some(r) = m["source_receipts"].get(chapter_id) {
                    ensure(
                        r == &a["link_receipt_sha256"],
                        format!("{chapter_id}: manifest/source receipt hash mismatch"),
                    )?;
                }
                let rec: Value = serde_json::from_slice(&raw)?;
                let slug = text(&p["slug"])?;
                ensure(
                    rec["status"] == "pass"
                        && rec["chapter"] == chapter_id
                        && rec["source_hashes"][&slug] == md_sha,
                    "receipt not bound to this manuscript",
                )?;
                let locations = rec["links"]
                    .as_array()
                    .ok_or("no occurrence list in receipt")?;
                let got = locations
                    .iter()
                    .filter(|v| v["page"] == format!("{slug}.md") && v["in_sources"] == true)
                    .map(|l| text(&l["destination"]))
                    .collect::<R<Vec<_>>>()?;
                ensure(
                    got.iter().eq(sources.iter().map(|(u, _)| u)),
                    format!("{key}: receipt occurrences disagree with manuscript Sources"),
                )?;
            }
            if let Some(links) = p.get("source_links") {
                ensure(
                    sources == source_links(links)?,
                    "manifest reference mismatch",
                )?
            }
            ensure(!sources.is_empty(), format!("{key} has no Sources anchors"))?;
            let html_sha = digest(&fs::read(site.join(&href))?);
            pages.push(Page {
                golden: data(
                    candidates
                        .iter()
                        .find(|p| p.is_file())
                        .ok_or_else(|| format!("{key}: independent block golden is required"))?,
                )?,
                key,
                href,
                title,
                chapter,
                figs: ids,
                heads,
                md_sha,
                html_sha,
                sources,
                source_lines: lines,
            });
        }
        let aux = &m["auxiliary"];
        let glossary = aux
            .get("glossary")
            .or_else(|| {
                aux.as_array()?
                    .iter()
                    .find(|a| a["key"] == "glossary" || a["href"] == "glossary.html")
            })
            .ok_or("manifest must declare the glossary auxiliary (not a regular page)")?;
        ensure(
            glossary["href"] == "glossary.html",
            "wrong auxiliary glossary path",
        )?;
        let glossary_title = text(&glossary["title"])?;
        let glossary_hash = digest(&fs::read(site.join("glossary.html"))?);
        if let Some(files) = m.get("files").and_then(Value::as_object) {
            for (name, spec) in files {
                ensure(
                    name == "index.html"
                        || name == "glossary.html"
                        || pages.iter().any(|p| &p.href == name),
                    format!("unexpected release member {name}"),
                )?;
                ensure(
                    spec["sha256"] == digest(&fs::read(site.join(name))?),
                    format!("release file hash mismatch for {name}"),
                )?;
            }
            ensure(
                files.len() == pages.len() + 2
                    && files.contains_key("index.html")
                    && files.contains_key("glossary.html"),
                "manifest files omit routes or root entry",
            )?;
        }
        ensure(!pages.is_empty(), "empty manifest")?;
        let entry_s = text(&m["entry"])?;
        let entry = pages
            .iter()
            .position(|p| p.key == entry_s || p.href == entry_s)
            .or_else(|| (entry_s == "index.html").then_some(0))
            .ok_or_else(|| format!("unknown entry {entry_s}"))?;
        let _ = fs::metadata(site.join("index.html"))?;
        let receipt = build.join("sources_receipt.json");
        if receipt.is_file() {
            let r = data(&receipt)?;
            let list = r.get("pages").unwrap_or(&r);
            for page in &mut pages {
                let row = list
                    .get(&page.key)
                    .or_else(|| list.as_array()?.iter().find(|v| v["key"] == page.key))
                    .ok_or_else(|| format!("receipt has no entry for {}", page.key))?;
                let refs = row.get("links").or(row.get("sources")).unwrap_or(row);
                let receipt_links = source_links(refs)?;
                ensure(
                    page.sources == receipt_links,
                    format!("{}: source links differ from receipt", page.key),
                )?;
            }
        }
        let mut intents = BTreeMap::new();
        for p in &pages {
            if p.figs.is_empty() {
                continue;
            }
            let chapter_id = p.key.split('/').next().unwrap();
            let cp = build
                .parent()
                .unwrap()
                .join("figures")
                .join(chapter_id)
                .join("captions.json");
            let caps = data(&cp)?;
            for id in &p.figs {
                let intent = caps
                    .get(id)
                    .ok_or_else(|| format!("no editorial intent for figure {id}"))?;
                ensure(
                    intent["caption"]
                        .as_str()
                        .is_some_and(|t| !t.trim().is_empty())
                        && intent["title"]
                            .as_str()
                            .is_some_and(|t| !t.trim().is_empty())
                        && intent["max_controls"].is_u64()
                        && intent["format"].is_string(),
                    format!("invalid figure intent {id}"),
                )?;
                intents.insert(id.clone(), intent.clone());
            }
        }
        Ok(Self {
            reviewed_terms: data(&build.join("glossary/glossary.json"))?,
            glossary_title,
            glossary_hash,
            intents,
            pages,
            entry,
            site,
            manifest_hash: digest(&raw),
        })
    }
    pub fn id(&self, k: &str) -> R<usize> {
        self.pages
            .iter()
            .position(|p| p.key == k)
            .ok_or_else(|| format!("unpublished/unknown target {k}").into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nested_sources_keep_group_labels_and_each_leaf_once() {
        let(_,links,lines)=manuscript(b"# F\n\n## Sources\n\n- Stock:\n  - [a](https://example.org/a): text.\n  - [b](https://example.org/b)\n- [Other](https://example.org/o)\n").unwrap();
        assert_eq!(lines, ["Stock:", "a: text.", "b", "Other"]);
        assert_eq!(links.len(), 3);
    }
    #[test]
    fn relative_paths_preserve_chapter_identity() {
        assert_eq!(
            href_from("08-storage/01-layout.html", "09-workbench/01-layout.html"),
            "../09-workbench/01-layout.html"
        );
        assert_eq!(
            href_from("index.html", "09-workbench/index.html"),
            "09-workbench/index.html"
        );
        assert_eq!(
            href_from("08-storage/index.html", "08-storage/01-layout.html"),
            "01-layout.html"
        );
        assert_eq!(
            href_from("08-storage/01-layout.html", "glossary.html"),
            "../glossary.html"
        );
    }
    #[test]
    fn headings_and_source_expectations_come_from_markdown() {
        let (h,links,lines)=manuscript(b"# What `rc` counts\n\n[Other](https://example.org/outside).\n\n## Sources\n\n- [Reading `rc`](https://example.org/source)\n\n## Another section\n\n[Not a source](https://example.org/other).\n").unwrap();
        assert_eq!(h[0], (1, "What rc counts".into()));
        assert_eq!(
            links,
            vec![("https://example.org/source".into(), "Reading rc".into())]
        );
        assert_eq!(lines, ["Reading rc"]);
    }
    #[test]
    fn output_keys_cannot_escape() {
        for bad in ["", "../book", "/outside", "a//b", "a/%2foutside", "a?query"] {
            assert!(!safe_key(bad))
        }
        assert!(safe_key("01-objects/01-layout"));
    }
}
