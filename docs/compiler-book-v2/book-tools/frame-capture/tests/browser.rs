//! End-to-end fixture for the CLI contract. No accepted chapter, cache or manuscript is changed.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
fn hash(b: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn write(p: PathBuf, b: impl AsRef<[u8]>) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, b).unwrap()
}
const CH: &str = "77-fixture";
fn pages() -> Vec<Value> {
    ["index","next"].into_iter().enumerate().map(|(i,slug)|json!({"chapter":77,"chapter_id":CH,"key":format!("{CH}/{slug}"),"slug":slug,"title":format!("Page {i}"),"href":format!("{CH}/{slug}.html"),"sha256":hash(format!("source {i}")),"figures":[{"id":format!("77.{}",i+1),"title":"Test plate"}]})).collect()
}
fn build(root: &Path, stage: &str, bad: bool) {
    let candidate = stage == "candidate";
    let tool = root.join("book-tools");
    let build = tool.join(".build");
    let out = if candidate {
        build.join("candidate")
    } else {
        root.join("book-site")
    };
    let ps = pages();
    let entry = &ps[0];
    let frames = root.join("frames");
    let source = hash("figure source");
    let mut bodies = BTreeMap::new();
    let mut desc = BTreeMap::new();
    for (i, p) in ps.iter().enumerate() {
        let slug = p["slug"].as_str().unwrap();
        let key = p["key"].as_str().unwrap();
        let id = p["figures"][0]["id"].as_str().unwrap();
        let rel = format!("chapters/{CH}/{slug}.md");
        write(root.join(&rel), format!("source {i}"));
        let dest = "https://example.org/article";
        let link = "__BOOK_ROOT__77-fixture/next.html";
        let blocks = json!([{"text":p["title"],"path":"h1"},{"text":"Article · second","path":"p","marks":[{"tag":"a","text":"Article","href":dest,"target":"_blank","rel":"noopener","citation":"true"},{"tag":"em","text":"Article"},{"tag":"a","text":"second","href":link,"book_page":"77-fixture/next"}]},{"text":"let x :=  2\n","path":"pre","language":"lean"},{"text":"Caption","path":"figure/figcaption","figure":id}]);
        let golden = json!({"blocks":blocks,"source_lines":[],"source":rel,"source_sha256":p["sha256"],"block_selector":"h1,p,pre,figcaption","table_widths_by_row":[],"ordered_list_starts":[],"thematic_breaks":0,"source_links":[{"href":dest,"label":"Article","label_marks":[{"path":"em","text":"Article"}]},{"href":link,"label":"second","label_marks":[]}]});
        write(
            build.join(format!("fragments/{CH}/{slug}.expected.json")),
            golden.to_string(),
        );
        let mut frame = String::new();
        if !candidate {
            for (w, cl) in [(1440, "ssr-wide"), (390, "ssr-narrow")] {
                let h = fs::read_to_string(frames.join(format!("{id}-{w}.html"))).unwrap();
                frame.push_str(&format!("<div class=\"{cl}\">{h}</div>"));
            }
        }
        let cite = if bad { "false" } else { "true" };
        bodies.insert(key,format!("<h1>Page {i}</h1><div class=\"astryx-card\" role=\"note\"><p><a data-citation=\"{cite}\" href=\"{dest}\" rel=\"noopener\" target=\"_blank\"><em><span data-glossary-term=\"article\">Article</span></em></a> · <a data-book-page=\"77-fixture/next\" href=\"{link}\">second</a><span data-ui>Read the glossary</span></p></div><div class=\"code-frame\"><pre><code class=\"language-lean\"><span>let</span> x :=  2\n</code></pre></div><figure data-figure=\"{id}\"><div data-stage>{frame}</div><div data-controls></div><figcaption>Caption</figcaption></figure>"));
        desc.insert(
            id,
            json!({"format":if i==0{"static"}else{"interactive"},"max_controls":i}),
        );
    }
    write(
        tool.join(format!("figures/{CH}/captions.json")),
        serde_json::to_vec(&desc).unwrap(),
    );
    let mut files = BTreeMap::new();
    for (p, file, prefix) in [
        (&ps[0], "index.html", ""),
        (&ps[0], "77-fixture/index.html", "../"),
        (&ps[1], "77-fixture/next.html", "../"),
    ] {
        let body = bodies[p["key"].as_str().unwrap()].replace("__BOOK_ROOT__", prefix);
        let data = serde_json::to_string(&bodies)
            .unwrap()
            .replace('<', "\\u003c");
        let html = format!(
            r##"<!doctype html><meta charset="utf-8"><meta name="manuscript-sha256" content="{}"><style>body{{background-color:#faf8f5;color:#1c1b18}}@media(prefers-color-scheme:dark){{body{{background-color:#1b1e1e;color:#eae9df}}}}.ssr-narrow{{display:none}}@media(max-width:600px){{.ssr-wide{{display:none}}.ssr-narrow{{display:block}}}}svg{{width:160px;height:90px}}</style><body data-page="{}"><nav id="chapter-nav"><a data-book-page="77-fixture/index">Back</a><a data-book-page="77-fixture/next">Next</a></nav><article id="reader-article">{body}</article><script>const lib={data};window.BookFigures={{}};function adapt(){{for(const f of document.querySelectorAll('figure')){{const id=f.dataset.figure;BookFigures[id]=()=>{{const s=f.querySelector('[data-stage]');s.innerHTML='<svg viewBox="0 0 90 60" aria-labelledby="caption"><title id="caption">Still</title><rect width="30" height="16"/></svg>';if(id==='77.2'){{f.dataset.state=JSON.stringify({{tick:0}});f.querySelector('[data-controls]').append(document.createElement('button'));}}}};BookFigures[id]();f.dataset.ready='true';}}}}adapt();document.querySelector('nav').onclick=e=>{{const key=e.target.dataset.bookPage;if(key){{document.querySelector('article').innerHTML=lib[key].replaceAll('__BOOK_ROOT__','{prefix}');document.body.dataset.page=key;adapt()}}}};</script>"##,
            p["sha256"].as_str().unwrap(),
            p["key"].as_str().unwrap()
        );
        files.insert(file, json!({"bytes":html.len(),"sha256":hash(&html)}));
        write(out.join(file), html);
    }
    let glossary = "<!doctype html><title>Terms</title><p>Auxiliary folio, not a chapter.</p>";
    write(out.join("glossary.html"), glossary);
    files.insert(
        "glossary.html",
        json!({"bytes":glossary.len(),"sha256":hash(glossary)}),
    );
    let fp = hash(serde_json::to_vec(&files).unwrap());
    write(build.join(if candidate{"candidate-manifest.json"}else{"manifest.json"}),json!({"schema":1,"stage":stage,"fingerprint":fp,"entry":entry["key"],"figure_sources":{CH:source},"pages":ps,"auxiliary":[{"href":"glossary.html"}],"files":files}).to_string());
}
fn invoke(root: &Path, mode: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_book-frame-capture"))
        .arg("--root")
        .arg(root)
        .args(["--chapter", CH, mode, "--frames-out"])
        .arg(root.join("frames"))
        .arg("--out")
        .arg(root.join("evidence"))
        .output()
        .unwrap()
}
#[test]
#[ignore = "requires local portable Chromium; run cargo test --offline --locked -- --ignored"]
fn two_pages_all_modes_and_stale_guards() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("browser-fixture-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    build(&root, "candidate", false);
    let r = invoke(&root, "--candidate");
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let receipt = root.join("frames/capture-receipt.json");
    let before = fs::read(&receipt).unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&before).unwrap()["files"]
            .as_object()
            .unwrap()
            .len(),
        5
    );
    build(&root, "release", false);
    let r = invoke(&root, "--release");
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    assert_eq!(fs::read(&receipt).unwrap(), before);
    let report: Value =
        serde_json::from_slice(&fs::read(root.join("evidence/frame-capture.json")).unwrap())
            .unwrap();
    assert_eq!(report["rows"].as_array().unwrap().len(), 20);
    assert_eq!(
        report["rows"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["no_script"]["theme"] == "dark")
            .count(),
        6
    );
    // Same visible size, same source, newly hashed folio: an obsolete SSR drawing must still fail.
    let folio = root.join("book-site/77-fixture/next.html");
    let text = fs::read_to_string(&folio).unwrap();
    let changed = text.replacen("width=\"30\"", "width=\"29\"", 1);
    assert_ne!(changed, text);
    write(folio, &changed);
    let path = root.join("book-tools/.build/manifest.json");
    let mut manifest: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    manifest["files"]["77-fixture/next.html"] =
        json!({"bytes":changed.len(),"sha256":hash(&changed)});
    manifest["fingerprint"] = json!(hash(serde_json::to_vec(&manifest["files"]).unwrap()));
    write(path, manifest.to_string());
    let r = invoke(&root, "--release");
    assert!(!r.status.success());
    assert!(
        String::from_utf8_lossy(&r.stderr).contains("static frame differs"),
        "{}",
        String::from_utf8_lossy(&r.stderr)
    );
    build(&root, "release", false);
    build(&root, "candidate", true);
    let r = invoke(&root, "--candidate");
    assert!(!r.status.success());
    assert!(String::from_utf8_lossy(&r.stderr).contains("citation"));
    assert_eq!(fs::read(&receipt).unwrap(), before);
    write(root.join("frames/fallback.css"), "/* changed */");
    let r = invoke(&root, "--release");
    assert!(!r.status.success());
    assert!(String::from_utf8_lossy(&r.stderr).contains("capture receipt"));
    fs::remove_dir_all(root).unwrap();
}
