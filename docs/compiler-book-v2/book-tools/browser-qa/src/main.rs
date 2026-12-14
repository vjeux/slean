#![forbid(unsafe_code)]
mod auxiliary;
mod book;
mod driver;
mod figures;
mod fixture;
mod intro_links;
mod nav;
mod pixels;
mod reader;
mod scriptless_aux;
use book::Book;
use driver::Driver;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
type R<T> = Result<T, Box<dyn std::error::Error>>;
const WORK: &str = env!("CARGO_MANIFEST_DIR");
const PORTABLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../.book-qa");
fn digest(x: &[u8]) -> String {
    format!("{:x}", Sha256::digest(x))
}
fn ensure(b: bool, msg: impl Into<String>) -> R<()> {
    if b {
        Ok(())
    } else {
        Err(msg.into().into())
    }
}
fn text(v: &Value) -> R<String> {
    Ok(v.as_str()
        .ok_or_else(|| format!("expected text, got {v}"))?
        .into())
}
fn json_file(p: &Path, v: &Value) -> R<()> {
    let t = p.with_extension("json.tmp");
    fs::write(&t, serde_json::to_vec_pretty(v)?)?;
    fs::rename(t, p)?;
    Ok(())
}
fn file_url(p: &Path) -> String {
    let mut s = "file://".to_string();
    for &b in p.as_os_str().as_encoded_bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            s.push(b as char)
        } else {
            s.push_str(&format!("%{b:02X}"))
        }
    }
    s
}
struct Qa {
    b: Driver,
    alt: Option<Driver>,
    book: Book,
    site: PathBuf,
    out: PathBuf,
    chapter: u32,
    rows: Vec<Value>,
    shots: Vec<Value>,
    fail: Vec<String>,
    trace: Vec<Value>,
    request_count: usize,
}
impl Qa {
    fn clicks(&self) -> usize {
        self.b.clicks + self.alt.as_ref().map_or(0, |d| d.clicks)
    }
    fn prefer_motion(&mut self, reduced: bool) -> R<()> {
        if self.b.reduced == reduced {
            return Ok(());
        }
        if self.alt.is_none() {
            self.alt = Some(Driver::launch(
                &Path::new(WORK).join("target/browser-private"),
                reduced,
            )?)
        }
        std::mem::swap(&mut self.b, self.alt.as_mut().unwrap());
        Ok(())
    }
    fn open(&self, i: usize, frag: &str) -> R<()> {
        self.open_file(&self.book.pages[i].href, frag)
    }
    fn open_file(&self, file: &str, frag: &str) -> R<()> {
        self.b
            .go(&format!("{}{frag}", file_url(&self.site.join(file))))?;
        self.b.paint()
    }
    fn record(&mut self, case: String, r: R<Value>) {
        match r {
            Ok(v) => self
                .rows
                .push(json!({"case":case,"result":"pass","evidence":v})),
            Err(e) => {
                eprintln!("FAIL {case}: {e}");
                self.fail.push(format!("{case}: {e}"));
                self.rows
                    .push(json!({"case":case,"result":"fail","error":e.to_string()}))
            }
        }
    }
    fn logs(&mut self) -> R<Value> {
        let mut errors = vec![];
        for l in self.b.logs("browser")? {
            if l["level"] == "SEVERE" {
                errors.push(l)
            }
        }
        let js = self.b.js("return globalThis.__bookQaErr||[]", json!([]))?;
        errors.extend(js.as_array().ok_or("exception log")?.iter().cloned());
        let before = self.request_count;
        for v in self.b.logs("performance")? {
            let msg: Value = serde_json::from_str(&text(&v["message"])?)?;
            let m = &msg["message"];
            let p = &m["params"];
            match m["method"].as_str() {
                Some("Network.requestWillBeSent" | "Network.webSocketCreated") => {
                    self.request_count += 1;
                    let url = p["request"]["url"]
                        .as_str()
                        .or(p["url"].as_str())
                        .unwrap_or("");
                    let path = url.split('#').next().unwrap();
                    if !(url.starts_with("data:")
                        || url.starts_with("about:")
                        || url.starts_with("blob:")
                        || p["type"] == "Document"
                            && (self
                                .book
                                .pages
                                .iter()
                                .any(|x| path == file_url(&self.site.join(&x.href)))
                                || path == file_url(&self.site.join("index.html"))
                                || path == file_url(&self.site.join("glossary.html"))))
                    {
                        errors.push(json!([
                            "unexpected request",
                            p["type"],
                            url.chars().take(300).collect::<String>()
                        ]))
                    }
                }
                Some("Network.loadingFailed") if p["canceled"] != true => {
                    errors.push(json!(["load failed", p["errorText"], p["blockedReason"]]))
                }
                _ => (),
            }
        }
        ensure(
            errors.is_empty(),
            format!("browser errors or loads: {errors:?}"),
        )?;
        Ok(json!({"requests":self.request_count-before}))
    }
    fn drain(&mut self, c: &str) {
        let r = self.logs();
        self.record(format!("{c}/runtime"), r)
    }
    fn capture(&mut self, i: usize, w: u32, theme: &str, rel: &str, subject: Value) -> R<()> {
        let p = self.out.join(rel);
        fs::create_dir_all(p.parent().unwrap())?;
        self.b.shot(&p)?;
        let bytes = fs::read(&p)?;
        let image = pixels::Pixels::load(&bytes)?;
        let stats = image.stats();
        self.shots.push(json!({"file":rel,"page":self.book.pages[i].key,"pageSha256":self.book.pages[i].html_sha,"theme":theme,"subject":subject,"pixels":stats,"sha256":digest(&bytes)}));
        ensure(
            image.w == w as usize
                && image.h == if w == 390 { 844 } else { 1000 }
                && stats["highContrastHorizontalEdges"].as_u64().unwrap_or(0) > 400
                && stats["lumaLevels"].as_u64().unwrap_or(0) > 30,
            format!("blank or wrong PNG: {stats}"),
        )
    }
    fn page_shots(&mut self, i: usize, w: u32) -> R<Value> {
        let mut px = vec![];
        self.b.viewport(w)?;
        for t in ["light", "dark"] {
            self.open(i, "")?;
            nav::theme(&mut self.b, t)?;
            self.b
                .js("scrollTo({top:0,behavior:'instant'})", json!([]))?;
            self.b.paint()?;
            let h=self.b.js("const h=document.querySelector('#reader-article h1'),r=h.getBoundingClientRect();return {title:h.innerText,top:r.top,bottom:r.bottom}",json!([]))?;
            ensure(
                h["title"] == self.book.pages[i].title
                    && h["top"].as_f64().is_some_and(|y| (0.0..640.0).contains(&y)),
                format!("title not framed: {h}"),
            )?;
            let rel = format!("pages/{w}-{t}/{}.png", self.book.pages[i].key);
            self.capture(i, w, t, &rel, h)?;
            px.push(pixels::Pixels::load(&fs::read(self.out.join(rel))?)?);
        }
        let delta = px[0].changed(&px[1])?;
        ensure(
            delta > 0.35
                && px[0].stats()["medianLuma"].as_i64().unwrap()
                    - px[1].stats()["medianLuma"].as_i64().unwrap()
                    > 40,
            format!("theme images indistinct: {delta}"),
        )?;
        Ok(json!({"changedFraction":delta}))
    }
    fn report(&self, done: bool) -> R<()> {
        json_file(
            &self.out.join("screenshot-manifest.json"),
            &json!({"chapter":self.chapter,"count":self.shots.len(),"captures":self.shots}),
        )?;
        json_file(
            &self.out.join("test-report.json"),
            &json!({"status":if !done{"in_progress"}else if self.fail.is_empty(){"automated_pass"}else{"fail"},"scope":"browser tests, not manuscript acceptance or visual review","chapter":self.chapter,"manifestSha256":self.book.manifest_hash,"browser":self.b.version,"nativeClicks":self.clicks(),"observedRequests":self.request_count,"failures":self.fail,"checks":self.rows,"figureTrace":self.trace,"inputs":self.book.pages.iter().map(|p|json!({"key":p.key,"htmlSha256":p.html_sha,"manuscriptSha256":p.md_sha})).collect::<Vec<_>>()}),
        )
    }
    fn run(&mut self) -> R<()> {
        self.report(false)?;
        let root_hash = digest(&fs::read(self.site.join("index.html"))?);
        let mut contexts = self
            .book
            .pages
            .iter()
            .enumerate()
            .map(|(i, p)| (i, p.href.clone()))
            .collect::<Vec<_>>();
        if !contexts.iter().any(|(_, h)| h == "index.html") {
            contexts.push((self.book.entry, "index.html".into()))
        }
        let mut feature_counts = [0usize; 3];
        let mut ids: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut refs = vec![];
        for (i, file) in &contexts {
            self.b.viewport(1440)?;
            let r = (|| {
                self.open_file(file, "")?;
                let v = nav::snapshot(self)?;
                let ev = nav::audit(self, *i, file, &v, 1440)?;
                ids.insert(
                    self.book.pages[*i].key.clone(),
                    v["ids"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect(),
                );
                refs.extend(ev["fragments"].as_array().unwrap().iter().cloned());
                Ok(ev)
            })();
            self.record(format!("{file}/whole-site-contract"), r);
            let ux = reader::inspect(self, *i, file);
            if self.book.pages[*i].chapter == self.chapter {
                if let Ok(v) = &ux {
                    for (j, field) in ["terms", "fences", "cards"].iter().enumerate() {
                        feature_counts[j] += v[*field].as_array().map_or(0, Vec::len)
                    }
                }
            }
            self.record(format!("{file}/reader-contract"), ux);
            self.drain(file)
        }
        // A chapter need not contain a specially labeled note; reader::inspect requires the exact author-sourced cards on every page. Do not require invented callouts to reach a quota.
        self.record("chapter-reader-feature-coverage".into(),ensure(feature_counts[0]>0 && feature_counts[1]>0,format!("missing glossary terms or labeled fences in chapter: counts={feature_counts:?}")).map(|_|json!({"terms":feature_counts[0],"fences":feature_counts[1],"cards":feature_counts[2]})));
        for w in [1440, 390] {
            self.b.viewport(w)?;
            let r = reader::globe(self);
            self.record(format!("glossary/{w}"), r);
            self.drain("glossary")
        }
        for v in refs {
            let k = text(&v[0])?;
            let id = text(&v[1])?;
            if !ids.get(&k).is_some_and(|s| s.contains(&id)) {
                self.record(
                    format!("{k}#{id}"),
                    Err("invalid cross-page fragment".into()),
                )
            }
        }
        if self.chapter == 0
            && self
                .book
                .pages
                .iter()
                .any(|p| p.key == "09-workbench/index")
        {
            for width in [390, 1440] {
                let r = intro_links::run(self, width);
                self.record(format!("intro-authored-final-links/{width}"), r);
            }
        }
        let selected = self
            .book
            .pages
            .iter()
            .enumerate()
            .filter_map(|(i, p)| (p.chapter == self.chapter).then_some(i))
            .collect::<Vec<_>>();
        let fig_count = selected
            .iter()
            .map(|i| self.book.pages[*i].figs.len())
            .sum::<usize>();
        if self.chapter == 1 {
            let mut got = selected
                .iter()
                .flat_map(|i| self.book.pages[*i].figs.iter().cloned())
                .collect::<Vec<_>>();
            got.sort();
            let mut expected = (1..=11).map(|n| format!("1.{n}")).collect::<Vec<_>>();
            expected.sort();
            self.record(
                "chapter-1/eleven-manuscript-oracles".into(),
                ensure(got == expected, format!("incomplete chapter 1: {got:?}"))
                    .map(|_| json!(got)),
            )
        }
        for (i, file) in contexts {
            let active = selected.contains(&i);
            if !active && file != "index.html" {
                continue;
            }
            let p = self.book.pages[i].clone();
            for w in [1440, 390] {
                let c = format!("{file}/{w}");
                self.b.viewport(w)?;
                let r = (|| {
                    self.open_file(&file, "")?;
                    nav::audit(self, i, &file, &nav::snapshot(self)?, w)
                })();
                self.record(format!("{c}/inventory"), r);
                if active && file == p.href {
                    let r = self.page_shots(i, w);
                    self.record(format!("{c}/light-dark"), r);
                    for id in &p.figs {
                        let r = figures::plate_matrix(self, i, id, w);
                        self.record(format!("{c}/figure-{id}/viewport"), r)
                    }
                }
                for opaque in [false, true] {
                    let term = reader::glossary_gesture(self, i, &file, w, opaque);
                    self.record(format!("{c}/definition/opaque-{opaque}"), term);
                    self.drain(&c);
                    let r = nav::gestures(self, i, &file, w, opaque);
                    self.record(format!("{c}/{}", if opaque { "opaque" } else { "file" }), r);
                    self.drain(&c)
                }
                self.report(false)?
            }
        }
        for p in self.book.pages.clone() {
            let unchanged = digest(&fs::read(self.site.join(&p.href))?) == p.html_sha;
            self.record(
                format!("{}/immutable", p.key),
                ensure(unchanged, "HTML changed during run").map(|_| json!(p.html_sha)),
            )
        }
        let expected = 4 * selected.len() + 4 * fig_count;
        self.record(
            "capture-matrix".into(),
            ensure(
                self.shots.len() == expected,
                format!("{}/{expected} images", self.shots.len()),
            )
            .map(|_| json!(expected)),
        );
        self.record(
            "root-immutable".into(),
            ensure(
                root_hash == digest(&fs::read(self.site.join("index.html"))?),
                "root changed",
            )
            .map(|_| json!(root_hash)),
        );
        self.record(
            "glossary-immutable".into(),
            ensure(
                self.book.glossary_hash == digest(&fs::read(self.site.join("glossary.html"))?),
                "glossary bytes changed",
            )
            .map(|_| json!(self.book.glossary_hash)),
        );
        self.report(true)?;
        println!(
            "{} checks; {} native clicks; {} images; {} failures; {}",
            self.rows.len(),
            self.clicks(),
            self.shots.len(),
            self.fail.len(),
            self.out.display()
        );
        ensure(
            self.fail.is_empty(),
            "browser QA failed; see test-report.json",
        )
    }
}
fn run(site: &Path, manifest: &Path, chapter: Option<u32>, out: &Path) -> R<()> {
    let book = Book::load(site, manifest)?;
    let auxiliary = chapter.is_none();
    let chapter = chapter.unwrap_or(book.pages[book.entry].chapter);
    ensure(
        book.pages.iter().any(|p| p.chapter == chapter),
        format!("chapter {chapter} not published"),
    )?;
    let site = book.site.clone();
    let parent = out.parent().ok_or("use run-specific --out path")?;
    let parent = if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    };
    if let Ok(existing) = out.canonicalize() {
        return Err(format!("refusing existing output {}", existing.display()).into());
    }
    let mut ancestor = parent;
    while !ancestor.is_dir() {
        ancestor = ancestor
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
    }
    ensure(
        !ancestor.canonicalize()?.starts_with(&site),
        "output must be outside site",
    )?;
    fs::create_dir_all(parent)?;
    ensure(
        !parent.canonicalize()?.starts_with(&site),
        "output must be outside site",
    )?;
    fs::create_dir(out)?;
    let b = Driver::start(&Path::new(WORK).join("target/browser-private"))?;
    let mut qa = Qa {
        b,
        book,
        site,
        chapter,
        out: out.to_owned(),
        rows: vec![],
        shots: vec![],
        fail: vec![],
        alt: None,
        trace: vec![],
        request_count: 0,
    };
    if auxiliary {
        auxiliary::capture(&mut qa)
    } else {
        qa.run()
    }
}
fn main() -> R<()> {
    let mut args = std::env::args().skip(1);
    let mut opts = BTreeMap::new();
    let mut auxiliary = false;
    while let Some(k) = args.next() {
        if k == "--auxiliary" {
            ensure(!auxiliary, "duplicate --auxiliary")?;
            auxiliary = true;
            continue;
        }
        if k == "--fixture" || k == "--fixture-figures" {
            return fixture::test(k == "--fixture-figures");
        }
        if k == "--help" {
            println!(
                "book-browser-qa --site DIR --manifest PATH (--chapter NUM | --auxiliary) --out NEW-RUN-DIR\nbook-browser-qa --fixture"
            );
            return Ok(());
        }
        ensure(
            ["--site", "--manifest", "--chapter", "--out"].contains(&k.as_str()),
            format!("unknown flag {k}"),
        )?;
        ensure(
            opts.insert(k, args.next().ok_or("missing value")?)
                .is_none(),
            "duplicate option",
        )?;
    }
    let opt = |k: &str| opts.get(k).ok_or_else(|| format!("missing {k}"));
    run(
        Path::new(opt("--site")?),
        Path::new(opt("--manifest")?),
        if auxiliary {
            ensure(
                !opts.contains_key("--chapter"),
                "choose chapter or auxiliaries, not both",
            )?;
            None
        } else {
            Some(opt("--chapter")?.parse()?)
        },
        Path::new(opt("--out")?),
    )
}
