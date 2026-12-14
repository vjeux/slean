#![forbid(unsafe_code)]
mod contract;
mod driver;
mod frame;
#[cfg(test)]
mod tests;
use anyhow::{Context, Result, ensure};
use contract::*;
use driver::Driver;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
};
const FIDELITY: &str = include_str!("fidelity.js");
const EXPORT: &str = include_str!("export.js");
const HELP: &str = "book-frame-capture --root BOOK --chapter ID|NUMBER (--candidate|--release) [--out EVIDENCE_DIR] [--frames-out FRAMES_DIR] [--site SITE_DIR] [--manifest FILE]\n--candidate: capture and validate all initial SVGs before installing any. Explicit --frames-out required to replace 01-objects. --release: read frames/receipt, check physical, entry alias, opaque and no-script views; never write frames. BOOK_CHROME_CACHE points to the read-only portable Chromium cache.";
struct Args {
    root: PathBuf,
    ch: String,
    stage: String,
    out: Option<PathBuf>,
    frames: Option<PathBuf>,
    site: Option<PathBuf>,
    manifest: Option<PathBuf>,
}
fn args() -> Result<Args> {
    let mut vals = BTreeMap::new();
    let mut stage = None;
    let mut a = env::args().skip(1);
    while let Some(k) = a.next() {
        if k == "--help" || k == "-h" {
            println!("{HELP}");
            std::process::exit(0)
        }
        if k == "--candidate" || k == "--release" {
            ensure!(
                stage.replace(k[2..].to_owned()).is_none(),
                "choose one mode"
            );
            continue;
        }
        ensure!(
            [
                "--root",
                "--chapter",
                "--out",
                "--frames-out",
                "--site",
                "--manifest"
            ]
            .contains(&k.as_str()),
            "unknown flag {k}"
        );
        ensure!(
            vals.insert(k.clone(), a.next().context("missing flag value")?)
                .is_none(),
            "duplicate {k}"
        );
    }
    let root = vals
        .remove("--root")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .into()
        })
        .canonicalize()?;
    Ok(Args {
        root,
        ch: vals.remove("--chapter").context(HELP)?,
        stage: stage.context(HELP)?,
        out: vals.remove("--out").map(Into::into),
        frames: vals.remove("--frames-out").map(Into::into),
        site: vals.remove("--site").map(Into::into),
        manifest: vals.remove("--manifest").map(Into::into),
    })
}
fn source_oracle(root: &Path, p: &Page) -> Result<Value> {
    let g = read_json(&input(
        root,
        &format!(
            "book-tools/.build/fragments/{}/{}.expected.json",
            p.chapter_id, p.slug
        ),
    )?)?;
    check_source(root, p, &g)?;
    Ok(g)
}
fn verify_file(root: &Path, href: &str, m: &Value) -> Result<PathBuf> {
    let path = input(root, href)?;
    check_bytes(&fs::read(&path)?, &m["files"][href]).with_context(|| href.to_owned())?;
    Ok(path)
}
fn inspect(b: &Driver, g: &Value, p: &Page, prefix: &str, sha: &str) -> Result<Value> {
    b.js(FIDELITY, json!([g, p, prefix, sha]))
        .with_context(|| p.key.clone())
}
fn query(b: &Driver, root: &Value, sel: &str) -> Result<Vec<Value>> {
    Ok(b.cdp(
        "DOM.querySelectorAll",
        json!({"nodeId":root,"selector":sel}),
    )?["nodeIds"]
        .as_array()
        .context("nodeIds")?
        .clone())
}
fn static_page(b: &Driver, p: &Page, w: u32, theme: &str, files: &Files) -> Result<Value> {
    let root = b.cdp("DOM.getDocument", json!({"depth":1}))?["root"]["nodeId"].clone();
    let only = |selector: &str| -> Result<Value> {
        let r = query(b, &root, selector)?;
        ensure!(r.len() == 1, "missing/duplicate {selector} on {}", p.key);
        Ok(r[0].clone())
    };
    let h1 = b.cdp(
        "DOM.getBoxModel",
        json!({"nodeId":only("#reader-article h1")?}),
    )?["model"]["border"][1]
        .as_f64()
        .context("could not measure scriptless H1")?;
    let paper = if theme == "dark" {
        "rgb(27, 30, 30)"
    } else {
        "rgb(250, 248, 245)"
    };
    let ink = if theme == "dark" {
        "rgb(234, 233, 223)"
    } else {
        "rgb(28, 27, 24)"
    };
    let styles = b.cdp(
        "CSS.getComputedStyleForNode",
        json!({"nodeId":only("body")?}),
    )?;
    let matches = |name: &str, value: &str| {
        styles["computedStyle"]
            .as_array()
            .is_some_and(|v| v.iter().any(|x| x["name"] == name && x["value"] == value))
    };
    ensure!(
        (0.0..if w == 390 { 784. } else { 940. }).contains(&h1)
            && matches("background-color", paper)
            && matches("color", ink),
        "scriptless {} {w}/{theme}: heading y={h1}, expected explicit readable {paper} and {ink}",
        p.key
    );
    let metrics = b.cdp("Page.getLayoutMetrics", json!({}))?;
    let cw = metrics["cssContentSize"]["width"]
        .as_f64()
        .context("no content width")?;
    let vw = metrics["cssLayoutViewport"]["clientWidth"]
        .as_f64()
        .context("no layout viewport")?;
    ensure!(
        vw > 0. && vw <= w as f64 && cw <= vw + 1.,
        "scriptless {} {w}/{theme}: horizontal overflow: {cw} > {vw}",
        p.key
    );
    let all = query(b, &root, "#reader-article figure[data-figure]")?;
    ensure!(
        all.len() == p.figures.len()
            && query(b, &root, "#reader-article [data-ready=true]")?.is_empty(),
        "missing static figure or page executed script"
    );
    let mut boxes = Vec::new();
    for f in &p.figures {
        let id = s(&f["id"])?;
        let base = format!("#reader-article figure[data-figure=\"{id}\"] [data-stage]");
        for (ww, cl) in [(390, "ssr-narrow"), (1440, "ssr-wide")] {
            let sel = format!("{base} > .{cl}");
            let nodes = query(b, &root, &sel)?;
            ensure!(nodes.len() == 1, "missing or duplicate {id}/{cl}");
            let outer = b.cdp("DOM.getOuterHTML", json!({"nodeId":nodes[0]}))?;
            let name = format!("{id}-{ww}.html");
            let h = std::str::from_utf8(files.get(&name).context("frame file missing")?)?;
            ensure!(
                frame::normalized(s(&outer["outerHTML"])?)
                    == frame::normalized(&format!("<div class=\"{cl}\">{h}</div>")),
                "static frame differs from captured {name}"
            );
            let svgs = query(b, &nodes[0], "svg")?;
            ensure!(!svgs.is_empty(), "no static SVG in {name}");
            for svg in svgs {
                let r = b.cdp("DOM.getBoxModel", json!({"nodeId":svg}));
                if ww == w {
                    let m = &r?["model"];
                    let width = m["width"].as_f64().context("SVG width")?;
                    let height = m["height"].as_f64().context("SVG height")?;
                    ensure!(
                        width >= 8. && height >= 8. && width <= w as f64 + 1.,
                        "invalid no-script geometry {name}: {width} × {height}"
                    );
                    boxes.push(json!([id, width, height]));
                } else {
                    ensure!(r.is_err(), "other static variant painted: {id}/{cl}")
                }
            }
        }
    }
    Ok(
        json!({"figures":all.len(),"painted":boxes,"theme":theme,"paper":paper,"ink":ink,"h1_top":h1,"client_width":vw,"content_width":cw}),
    )
}
fn read_frames(dir: &Path, chapter: &str, pages: &[Page], figsource: &str) -> Result<Files> {
    let mut frames = Files::new();
    for p in pages.iter().filter(|p| p.chapter_id == chapter) {
        for f in &p.figures {
            for w in [390, 1440] {
                let n = format!("{}-{w}.html", s(&f["id"])?);
                let h = fs::read(input(dir, &n)?)?;
                frame::validate(std::str::from_utf8(&h)?)?;
                frames.insert(n, h);
            }
        }
    }
    frames.insert(
        "fallback.css".into(),
        fs::read(input(dir, "fallback.css")?)?,
    );
    ensure!(
        read_json(&input(dir, "capture-receipt.json")?)?
            == verification_receipt(chapter, figsource, &frames)?,
        "stale or incomplete capture receipt: {chapter}"
    );
    Ok(frames)
}
fn opaque(
    b: &Driver,
    alias: &str,
    entry: &Page,
    selected: &[&Page],
    oracle: &BTreeMap<String, Value>,
) -> Result<Vec<Value>> {
    b.go("about:blank")?;
    let frm=b.asynchronous("const [src,done]=arguments;const f=document.createElement('iframe');f.setAttribute('sandbox','allow-scripts');f.style='width:100vw;height:100vh;border:0';document.body.style.margin='0';f.onload=()=>done(f);f.srcdoc=src;document.body.append(f)",json!([alias]))?;
    b.cmd("POST", "/frame", Some(json!({"id":frm})))?;
    ensure!(
        b.js("return origin", json!([]))? == "null",
        "iframe not opaque"
    );
    let mut rows = Vec::new();
    for p in selected {
        let r=b.asynchronous("const [key,done]=arguments;const root=document.querySelector('#reader-article');const cur=()=>document.body.dataset.page===key;const fail=()=>document.querySelector('#reader-notice')?.hidden===false;if(cur()){done(true);return}const a=[...document.querySelectorAll('#chapter-nav a[data-book-page]')].find(a=>a.dataset.bookPage===key);if(!a){done(false);return}const o=new MutationObserver(()=>{if(cur()||fail()){o.disconnect();done(cur());}});o.observe(document.body,{attributes:true,childList:true,subtree:true});a.click();",json!([p.key]))?;
        ensure!(r == true, "failed to mount embedded {}", p.key);
        b.paint()?;
        rows.push(json!({"key":p.key,"proof":inspect(b,&oracle[&p.key],p,"",&entry.sha256)?}));
    }
    b.cmd("POST", "/frame", Some(json!({"id":null})))?;
    b.offline("about:blank")?;
    Ok(rows)
}
fn run(opt: Args) -> Result<()> {
    let candidate = opt.stage == "candidate";
    let tools = opt.root.join("book-tools");
    let build = tools.join(".build");
    let mp = opt.manifest.unwrap_or_else(|| {
        build.join(if candidate {
            "candidate-manifest.json"
        } else {
            "manifest.json"
        })
    });
    let m = read_json(&mp)?;
    let pages = known_pages(&m, &opt.stage)?;
    let entry = pages.iter().find(|p| m["entry"] == p.key).unwrap();
    let selected: Vec<_> = pages
        .iter()
        .filter(|p| p.chapter_id == opt.ch || opt.ch.parse::<u32>().ok() == Some(p.chapter))
        .collect();
    let ch = &selected
        .first()
        .context("chapter not represented in manifest")?
        .chapter_id;
    let figsource = s(&m["figure_sources"][ch]).context("missing chapter figure_sources hash")?;
    ensure!(digest(figsource), "invalid chapter figure source");
    let accepted = tools.join("figures").join(ch).join("first-frames");
    ensure!(
        !(candidate && ch == "01-objects" && opt.frames.is_none()),
        "frozen chapter: an explicit --frames-out path is required"
    );
    let frames = output(opt.frames.as_deref().unwrap_or(&accepted))?;
    let out = output(
        &opt.out
            .unwrap_or_else(|| build.join("evidence").join(&opt.stage).join(ch)),
    )?;
    ensure!(
        out != frames && !out.starts_with(&frames) && !frames.starts_with(&out),
        "evidence and frames paths must be separate"
    );
    let site = opt
        .site
        .unwrap_or_else(|| {
            if candidate {
                build.join("candidate")
            } else {
                opt.root.join("book-site")
            }
        })
        .canonicalize()?;
    let mut paths = selected
        .iter()
        .map(|p| (*p, p.href.as_str(), "../"))
        .collect::<Vec<_>>();
    if !candidate {
        paths.push((entry, "index.html", ""));
    }
    let mut oracles = BTreeMap::new();
    for (p, href, _) in &paths {
        verify_file(&site, href, &m)?;
        oracles.insert(p.key.clone(), source_oracle(&opt.root, p)?);
    }
    let caps = read_json(&tools.join("figures").join(ch).join("captions.json"))?;
    let mut refs = BTreeMap::new();
    if !candidate {
        for (p, _, _) in &paths {
            if !refs.contains_key(&p.chapter_id) {
                let d = if &p.chapter_id == ch {
                    frames.clone()
                } else {
                    tools
                        .join("figures")
                        .join(&p.chapter_id)
                        .join("first-frames")
                };
                refs.insert(
                    p.chapter_id.clone(),
                    read_frames(
                        &d,
                        &p.chapter_id,
                        &pages,
                        s(&m["figure_sources"][&p.chapter_id])?,
                    )?,
                );
            }
        }
    }
    let cache = env::var_os("BOOK_CHROME_CACHE")
        .map(PathBuf::from)
        .unwrap_or_else(|| opt.root.join(".book-qa"));
    let b = Driver::start(&cache)?;
    b.cdp("CSS.enable", json!({}))?;
    let mut files = Files::new();
    let mut css = BTreeSet::new();
    let mut rows = Vec::new();
    for w in [1440, 390] {
        b.viewport(w)?;
        for (p, href, prefix) in &paths {
            let u = file_url(&verify_file(&site, href, &m)?);
            b.go(&u)?;
            b.paint()?;
            let proof = inspect(&b, &oracles[&p.key], p, prefix, &p.sha256)?;
            let mut row = json!({"route":href,"width":w,"fidelity":proof});
            if candidate {
                let fs = with_format(p.figures.clone(), &caps)?;
                let drawn = b.js(EXPORT, json!([fs, w]))?;
                let mut summary = Vec::new();
                for v in drawn.as_array().context("frame export array")? {
                    let id = s(&v["id"])?;
                    let name = format!("{id}-{w}.html");
                    let h = s(&v["markup"])?;
                    frame::validate(h).with_context(|| name.clone())?;
                    ensure!(
                        files.insert(name, h.as_bytes().to_vec()).is_none(),
                        "duplicate frame"
                    );
                    if let Some(c) = v["css"].as_str().filter(|s| !s.is_empty()) {
                        css.insert(c.to_string());
                    }
                    summary.push(json!({"id":id,"svg":v["svg"],"interactive":v["interactive"]}));
                }
                row["captured"] = json!(summary);
            }
            b.offline(&u)?;
            rows.push(row);
        }
        if !candidate {
            b.cdp(
                "Emulation.setScriptExecutionDisabled",
                json!({"value":true}),
            )?;
            for theme in ["light", "dark"] {
                b.cdp("Emulation.setEmulatedMedia",json!({"features":[{"name":"prefers-color-scheme","value":theme},{"name":"prefers-reduced-motion","value":"reduce"}]}))?;
                for (p, href, _) in &paths {
                    let u = file_url(&verify_file(&site, href, &m)?);
                    b.go(&u)?;
                    rows.push(json!({"route":href,"width":w,"no_script":static_page(&b,p,w,theme,&refs[&p.chapter_id])?}));
                    b.offline(&u)?;
                }
            }
            b.cdp(
                "Emulation.setScriptExecutionDisabled",
                json!({"value":false}),
            )?;
            rows.push(json!({"width":w,"opaque":opaque(&b,&fs::read_to_string(verify_file(&site,"index.html",&m)?)?,entry,&selected,&oracles)?}));
        }
    }
    ensure!(read_json(&mp)? == m, "manifest changed while verifying");
    for (p, href, _) in &paths {
        verify_file(&site, href, &m)?;
        ensure!(
            source_oracle(&opt.root, p)? == oracles[&p.key],
            "source oracle changed while verifying"
        );
    }
    if candidate {
        files.insert(
            "fallback.css".into(),
            css.into_iter().collect::<Vec<_>>().join("\n").into_bytes(),
        );
        let receipt = verification_receipt(ch, figsource, &files)?;
        install(&frames, files, &receipt)?;
    }
    fs::create_dir_all(&out)?;
    let report = json!({"schema":1,"status":"pass","chapter_id":ch,"stage":opt.stage,"fingerprint":m["fingerprint"],"figure_source":figsource,"browser":b.version,"rows":rows});
    let temp = out.join(format!(".report-{}.json", std::process::id()));
    fs::write(&temp, serde_json::to_vec_pretty(&report)?)?;
    fs::rename(temp, out.join("frame-capture.json"))?;
    println!(
        "{} {}: {} pages, {} checks; {}",
        opt.stage,
        ch,
        selected.len(),
        rows.len(),
        out.join("frame-capture.json").display()
    );
    Ok(())
}
fn main() -> Result<()> {
    run(args()?)
}
