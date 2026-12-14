//! Physical release or candidate, JavaScript execution disabled *before* navigation. All DOM and style evidence comes from the browser debugger, never JS injected into the page. Reader-facing HTML is read-only; outputs are private.
use anyhow::{Context, Result, ensure};
use base64::prelude::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};
#[allow(dead_code)]
#[path = "../../../../frame-capture/src/driver.rs"]
mod driver;
use driver::Driver;
fn hash(b: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn main() -> Result<()> {
    let root = env::current_dir()?.canonicalize()?;
    let args = env::args().skip(1).collect::<Vec<_>>();
    ensure!(
        args.len() == 2
            && matches!(args[0].as_str(), "release" | "candidate")
            && args[1]
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-'),
        "release|candidate fresh-label"
    );
    let cand = args[0] == "candidate";
    let site = root.join(if cand {
        "book-tools/.build/candidate"
    } else {
        "book-site"
    });
    let mf = root.join(if cand {
        "book-tools/.build/candidate-manifest.json"
    } else {
        "book-tools/.build/manifest.json"
    });
    let raw = fs::read(&mf)?;
    let m: Value = serde_json::from_slice(&raw)?;
    let fp = m["fingerprint"].as_str().context("fingerprint")?;
    ensure!(fp.len() == 64 && m["stage"] == args[0], "bad manifest");
    let out = root.join(format!("book-site-qa/scriptless-{}-{}", &fp[..12], args[1]));
    fs::create_dir(&out)?;
    let b = Driver::start(&root.join(".book-qa"))?;
    b.cdp("CSS.enable", json!({}))?;
    b.cdp(
        "Emulation.setScriptExecutionDisabled",
        json!({"value":true}),
    )?;
    let mut findings = vec![];
    let mut rows = vec![];
    let mut shots = vec![];
    for (file, slug) in [("index.html", "opening"), ("glossary.html", "glossary")] {
        let p = site.join(file);
        let h = hash(fs::read(&p)?);
        ensure!(h == m["files"][file]["sha256"], "{file} changed");
        for w in [390, 1440] {
            b.viewport(w)?;
            for mode in ["light", "dark"] {
                b.cdp(
                    "Emulation.setEmulatedMedia",
                    json!({"features":[{"name":"prefers-color-scheme","value":mode}]}),
                )?;
                let url = format!("file://{}", p.display());
                b.go(&url)?;
                let dom = b.cdp("DOM.getDocument", json!({"depth":1}))?["root"]["nodeId"].clone();
                let id = |s: &str| -> Result<Value> {
                    Ok(
                        b.cdp("DOM.querySelector", json!({"nodeId":dom,"selector":s}))?["nodeId"]
                            .clone(),
                    )
                };
                ensure!(id("[data-ready=true]")? == 0, "scripts executed");
                let body = id("body")?;
                let title = id("#reader-article h1")?;
                let bbox =
                    b.cdp("DOM.getBoxModel", json!({"nodeId":title}))?["model"]["border"].clone();
                let aty = bbox[1].as_f64().context("heading y")?;
                let style = b.cdp("CSS.getComputedStyleForNode", json!({"nodeId":body}))?;
                let value = |key: &str| -> Option<&str> {
                    style["computedStyle"]
                        .as_array()?
                        .iter()
                        .find(|v| v["name"] == key)?["value"]
                        .as_str()
                };
                let bg = value("background-color").context("missing paper color")?;
                let ink = value("color").context("missing ink")?;
                let expected = if mode == "dark" {
                    "rgb(27, 30, 30)"
                } else {
                    "rgb(250, 248, 245)"
                };
                if bg != expected {
                    findings.push(format!(
                        "{file}/{w}/{mode}: paper={bg}, expected {expected}"
                    ));
                }
                let metrics = b.cdp("Page.getLayoutMetrics", json!({}))?;
                let client = metrics["cssLayoutViewport"]["clientWidth"]
                    .as_f64()
                    .context("no layout width")?;
                let content = metrics["cssContentSize"]["width"]
                    .as_f64()
                    .context("no content width")?;
                let vh = if w == 390 { 844. } else { 1000. };
                if content > client + 1. {
                    findings.push(format!(
                        "{file}/{w}/{mode}: horizontal overflow {content} > {client}"
                    ));
                    if mode == "light" {
                        let snap = b.cdp(
                            "DOMSnapshot.captureSnapshot",
                            json!({"computedStyles":["overflow-x","display"]}),
                        )?;
                        let doc = &snap["documents"][0];
                        let nodes = &doc["nodes"];
                        let layout = &doc["layout"];
                        let strings = &snap["strings"];
                        let string = |i: &Value| {
                            i.as_u64()
                                .and_then(|n| strings[n as usize].as_str())
                                .unwrap_or("")
                        };
                        let mut culprits = vec![];
                        for (i, bounds) in layout["bounds"]
                            .as_array()
                            .context("layout tree")?
                            .iter()
                            .enumerate()
                        {
                            let right =
                                bounds[0].as_f64().unwrap_or(0.) + bounds[2].as_f64().unwrap_or(0.);
                            if right <= client + 1. {
                                continue;
                            }
                            let n = layout["nodeIndex"][i].as_u64().context("node index")? as usize;
                            let mut ancestry = vec![];
                            let mut ix = n;
                            for _ in 0..12 {
                                let a = nodes["attributes"][ix]
                                    .as_array()
                                    .into_iter()
                                    .flatten()
                                    .collect::<Vec<_>>();
                                let class = a
                                    .chunks_exact(2)
                                    .find(|v| string(v[0]) == "class")
                                    .map(|v| string(v[1]))
                                    .unwrap_or("");
                                ancestry.push(format!(
                                    "{}.{}",
                                    string(&nodes["nodeName"][ix]),
                                    class
                                ));
                                let Some(k) = nodes["parentIndex"][ix].as_u64() else {
                                    break;
                                };
                                ix = k as usize;
                            }
                            culprits.push(json!({"right":right,"bounds":bounds,"ancestors":ancestry,"text": string(&nodes["nodeValue"][n]).chars().take(100).collect::<String>()}));
                        }
                        fs::write(
                            out.join(format!("overflow-{slug}-{w}.json")),
                            serde_json::to_vec_pretty(&culprits)?,
                        )?;
                    }
                }
                if !(0.0..vh - 60.).contains(&aty) {
                    findings.push(format!(
                        "{file}/{w}/{mode}: title begins below reading viewport at y={aty}"
                    ));
                }
                let rel = format!("pages/{w}-{mode}/scriptless/{slug}.png");
                let dest = out.join(&rel);
                fs::create_dir_all(dest.parent().unwrap())?;
                let img = BASE64_STANDARD.decode(
                    b.cdp(
                        "Page.captureScreenshot",
                        json!({"format":"png","fromSurface":true}),
                    )?["data"]
                        .as_str()
                        .context("PNG")?,
                )?;
                fs::write(&dest, &img)?;
                shots.push(json!({"file":rel,"sha256":hash(&img),"page":file,"pageSha256":h,"theme":mode,"subject":{"page":slug}}));
                rows.push(
                    json!({"file":file,"width":w,"scheme":mode,"paper":bg,"ink":ink,"h1_top":aty,"client_width":client,"content_width":content}),
                );
                b.offline(&url)?;
            }
        }
    }
    ensure!(fs::read(&mf)? == raw, "test inputs changed");
    fs::write(
        out.join("screenshot-manifest.json"),
        serde_json::to_vec_pretty(
            &json!({"diagnostic":true,"captures":shots,"count":shots.len()}),
        )?,
    )?;
    fs::write(
        out.join("report.json"),
        serde_json::to_vec_pretty(
            &json!({"fingerprint":fp,"rows":rows,"findings":findings,"browser":b.version}),
        )?,
    )?;
    println!(
        "{} real no-script openings; {} findings: {findings:?}",
        rows.len(),
        findings.len()
    );
    ensure!(
        findings.is_empty(),
        "no-script reader did not open correctly: {}",
        Path::new(&out).display()
    );
    Ok(())
}
