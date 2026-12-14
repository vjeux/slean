//! Inspect the literal physical page with execution turned off before navigation. All observations use browser DOM/CSS, real pointer input and PNG pixels, never injected evaluation.
use super::*;
fn node(b: &Driver, root: &Value, selector: &str) -> R<Value> {
    let n = b.cdp(
        "DOM.querySelector",
        json!({"nodeId":root,"selector":selector}),
    )?["nodeId"]
        .clone();
    ensure(
        n.as_u64().is_some_and(|n| n > 0),
        format!("missing scriptless node: {selector}"),
    )?;
    Ok(n)
}
fn rect(b: &Driver, n: &Value) -> R<[f64; 4]> {
    let a = b.cdp("DOM.getBoxModel", json!({"nodeId":n}))?;
    let r = a["model"]["border"].as_array().ok_or("no painted box")?;
    Ok([
        r[0].as_f64().ok_or("left")?,
        r[1].as_f64().ok_or("top")?,
        r[4].as_f64().ok_or("right")?,
        r[5].as_f64().ok_or("bottom")?,
    ])
}
fn collect(n: &Value, out: &mut String) {
    if n["nodeType"] == 3 {
        out.push_str(n["nodeValue"].as_str().unwrap_or(""));
    }
    for c in n["children"].as_array().into_iter().flatten() {
        collect(c, out)
    }
}
fn offline(b: &Driver, href: &str) -> R<()> {
    for v in b.logs("browser")? {
        ensure(
            v["level"] != "SEVERE",
            format!("scriptless browser error: {}", v["message"]),
        )?
    }
    for v in b.logs("performance")? {
        let m: Value = serde_json::from_str(&text(&v["message"])?)?;
        let m = &m["message"];
        let p = &m["params"];
        match m["method"].as_str() {
            Some("Network.requestWillBeSent" | "Network.webSocketCreated") => {
                let u = p["request"]["url"]
                    .as_str()
                    .or(p["url"].as_str())
                    .unwrap_or("");
                ensure(
                    (p["type"] == "Document" && u == href)
                        || u.starts_with("data:")
                        || u == "about:blank",
                    format!("unexpected scriptless resource: {u:.160}"),
                )?
            }
            Some("Network.loadingFailed") => {
                ensure(p["canceled"] == true, "failed scriptless resource")?
            }
            _ => {}
        }
    }
    Ok(())
}
fn jump(b: &Driver, url: &str, rail: &str) -> R<()> {
    b.go("about:blank")?;
    b.go(url)?;
    let doc = b.cdp("DOM.getDocument", json!({"depth":1}))?["root"]["nodeId"].clone();
    let box_ = rect(
        b,
        &node(b, &doc, &format!(".scriptless-jumps a[href='#{rail}']"))?,
    )?;
    ensure(
        box_[3] - box_[1] >= 43.9 && box_[1] >= 0. && box_[3] <= 844.,
        "native jump link inaccessible",
    )?;
    let x = (box_[0] + box_[2]) / 2.;
    let y = (box_[1] + box_[3]) / 2.;
    for event in ["mousePressed", "mouseReleased"] {
        b.cdp(
            "Input.dispatchMouseEvent",
            json!({"type":event,"x":x,"y":y,"button":"left","clickCount":1}),
        )?;
    }
    let history = b.cdp("Page.getNavigationHistory", json!({}))?;
    let i = history["currentIndex"]
        .as_u64()
        .ok_or("no history cursor")? as usize;
    let layout = b.cdp("Page.getLayoutMetrics", json!({}))?;
    ensure(
        history["entries"][i]["url"] == format!("{url}#{rail}")
            && layout["cssLayoutViewport"]["pageY"]
                .as_f64()
                .is_some_and(|s| s > 0.),
        format!("native no-script jump did not reach #{rail} on {url}"),
    )?;
    offline(b, url)
}
pub(super) fn capture(q: &Qa, rows: &mut Vec<Value>) -> R<Vec<Value>> {
    let b = &q.b;
    b.cmd("POST", "/frame", Some(json!({"id":null})))?;
    b.go("about:blank")?;
    b.cdp("DOM.enable", json!({}))?;
    b.cdp("CSS.enable", json!({}))?;
    b.cdp(
        "Emulation.setScriptExecutionDisabled",
        json!({"value":true}),
    )?;
    let mut proofs = vec![];
    for (slug, title) in [
        ("index", q.book.pages[q.book.entry].title.as_str()),
        ("glossary", "Glossary"),
    ] {
        let file = format!("{slug}.html");
        let path = q.site.join(&file);
        let hash = digest(&fs::read(&path)?);
        let url = file_url(&path);
        for w in [390u32, 1440] {
            b.viewport(w)?;
            let vh = if w == 390 { 844 } else { 1000 };
            for theme in ["light", "dark"] {
                b.cdp(
                    "Emulation.setEmulatedMedia",
                    json!({"features":[{"name":"prefers-color-scheme","value":theme}]}),
                )?;
                b.go("about:blank")?;
                b.go(&url)?;
                let doc = b.cdp("DOM.getDocument", json!({"depth":1}))?["root"]["nodeId"].clone();
                let h1 = node(b, &doc, "#reader-article h1")?;
                let r = rect(b, &h1)?;
                let mut h = String::new();
                collect(
                    &b.cdp("DOM.describeNode", json!({"nodeId":h1,"depth":-1}))?["node"],
                    &mut h,
                );
                ensure(
                    book::norm(&h) == title && r[1] >= 0. && r[3] < vh as f64,
                    format!("{file} {w}: scriptless title clipped or missing ({h}, {r:?})"),
                )?;
                ensure(
                    b.cdp(
                        "DOM.querySelector",
                        json!({"nodeId":doc,"selector":"[data-ready=true], html[data-theme]"}),
                    )?["nodeId"]
                        == 0,
                    "page scripts ran",
                )?;
                let metrics = b.cdp("Page.getLayoutMetrics", json!({}))?;
                let cw = metrics["cssContentSize"]["width"]
                    .as_f64()
                    .ok_or("no content width")?;
                let vw = metrics["cssLayoutViewport"]["clientWidth"]
                    .as_f64()
                    .ok_or("no viewport width")?;
                ensure(
                    vw > 0. && vw <= w as f64 && (cw - vw).abs() <= 1.,
                    format!("{file}/{w}: no-script horizontal overflow {cw} / {vw}"),
                )?;
                let styles = b.cdp(
                    "CSS.getComputedStyleForNode",
                    json!({"nodeId":node(b,&doc,"body")?}),
                )?;
                let color = |k: &str| {
                    styles["computedStyle"]
                        .as_array()
                        .and_then(|v| v.iter().find(|x| x["name"] == k))
                        .and_then(|x| x["value"].as_str())
                };
                let (paper, ink) = if theme == "dark" {
                    ("rgb(27, 30, 30)", "rgb(234, 233, 223)")
                } else {
                    ("rgb(250, 248, 245)", "rgb(28, 27, 24)")
                };
                ensure(
                    color("background-color") == Some(paper) && color("color") == Some(ink),
                    format!("{file}/{w}: system {theme} not painted"),
                )?;
                let mut proof = json!({"page":file,"theme":theme,"width":w,"client_width":vw,"content_width":cw,"h1_top":r[1],"h1_bottom":r[3],"paper":paper,"ink":ink});
                if slug == "glossary" {
                    let defs = b.cdp(
                        "DOM.querySelectorAll",
                        json!({"nodeId":doc,"selector":"#reader-article dt[id]"}),
                    )?;
                    let count = defs["nodeIds"].as_array().ok_or("no terms")?.len();
                    let top = rect(b, &node(b, &doc, "#reader-article dd")?)?[1];
                    ensure(
                        count == q.book.reviewed_terms.as_array().ok_or("no registry")?.len()
                            && top >= 0.
                            && top < vh as f64 - 30.,
                        "scriptless glossary did not open on definitions",
                    )?;
                    proof["terms"] = json!(count);
                    proof["first_definition"] = json!(top);
                }
                let rel = format!("pages/{w}-{theme}/scriptless/{slug}-noscript.png");
                let dest = q.out.join(&rel);
                fs::create_dir_all(dest.parent().unwrap())?;
                b.shot(&dest)?;
                let data = fs::read(&dest)?;
                let px = pixels::Pixels::load(&data)?;
                ensure(
                    px.w == w as usize && px.h == vh,
                    "wrong scriptless PNG dimensions",
                )?;
                rows.push(json!({"file":rel,"page":file,"theme":theme,"pageSha256":hash,"subject":{"title":title},"pixels":px.stats(),"sha256":digest(&data)}));
                offline(b, &url)?;
                if w == 390 {
                    for rail in ["chapter-rail", "section-rail"] {
                        jump(b, &url, rail)?
                    }
                    proof["native_jumps"] = json!(["chapter-rail", "section-rail"]);
                }
                proofs.push(proof);
            }
        }
        ensure(hash == digest(&fs::read(path)?), "auxiliary input changed")?;
    }
    Ok(proofs)
}
