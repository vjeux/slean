//! Separate diagnostic: positive/negative-control screenshots and ink-space measurements for two static diagrams. Read-only site, disposable Chromium, no remote resources, no publication.
use anyhow::{Context, Result, ensure};
use base64::prelude::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs};
#[allow(dead_code)]
#[path = "../../../../../frame-capture/src/driver.rs"]
mod driver;
fn main() -> Result<()> {
    let root = env::current_dir()?.canonicalize()?;
    let before = match env::args().nth(1).as_deref() {
        Some("before") => true,
        Some("after") => false,
        _ => anyhow::bail!("before|after"),
    };
    let build = root.join("book-tools/.build");
    let base = if before {
        build.join("local-history/d77899652b4b")
    } else {
        build
    };
    let mf = fs::read(base.join("manifest.json"))?;
    let m: Value = serde_json::from_slice(&mf)?;
    let site = if before {
        base.join("book-site")
    } else {
        root.join("book-site")
    };
    let fp = m["fingerprint"]
        .as_str()
        .context("no release fingerprint")?;
    ensure!(
        m["stage"] == "release" && fp.len() == 64,
        "invalid manifest"
    );
    let out = root.join(format!("book-site-qa/ink-{}", &fp[..12]));
    fs::create_dir(&out)?;
    let b = driver::Driver::start(&root.join(".book-qa"))?;
    let (mut rows, mut shots) = (vec![], vec![]);
    for w in [390, 1440] {
        b.viewport(w)?;
        for theme in ["light", "dark"] {
            b.cdp("Emulation.setEmulatedMedia",json!({"features":[{"name":"prefers-color-scheme","value":theme},{"name":"prefers-reduced-motion","value":"reduce"}]}))?;
            for (id, href) in [
                ("7.12", "07-execution/05-exact-compiler.html"),
                ("9.6", "09-workbench/02-resident-daemons.html"),
            ] {
                let path = site.join(href);
                let hash = format!("{:x}", Sha256::digest(fs::read(&path)?));
                ensure!(m["files"][href]["sha256"] == hash, "stale input");
                let url = format!("file://{}", path.display());
                b.go(&url)?;
                b.paint()?;
                b.js("document.querySelector('figure[data-figure=\"'+arguments[0]+'\"]').scrollIntoView({block:'start',behavior:'instant'});",json!([id]))?;
                b.paint()?;
                let geometry=b.js(r#"const id=arguments[0],f=document.querySelector('figure[data-figure="'+id+'"]'),box=n=>n.getBoundingClientRect();if(f.dataset.ready!=='true')throw Error('unmounted plate');if(id==='9.6'){return [...f.querySelectorAll('[data-route-input]')].map(g=>{const r=box(g.querySelector('rect')),s=box(g.querySelector('text'));return {text:g.textContent,left:s.left-r.left,right:r.right-s.right,top:s.top-r.top,bottom:r.bottom-s.bottom}})}return [...f.querySelectorAll('[data-call-allocations]')].map(t=>({text:t.textContent,clearBelow:Math.min(...[...t.parentElement.querySelectorAll('line')].map(l=>box(l).top))-box(t).bottom}));"#,json!([id]))?;
                let a = geometry.as_array().context("no geometry")?;
                let pass = if id == "9.6" {
                    a.len() == 3
                        && a.iter().all(|x| {
                            ["left", "right"]
                                .iter()
                                .all(|k| x[k].as_f64().is_some_and(|d| d >= 4.))
                                && ["top", "bottom"]
                                    .iter()
                                    .all(|k| x[k].as_f64().is_some_and(|d| d >= 2.))
                        })
                } else {
                    a.len() == 2
                        && a.iter()
                            .all(|x| x["clearBelow"].as_f64().is_some_and(|d| d >= 3.))
                };
                let rel = format!("figures/{w}-{theme}/figure-{id}.png");
                let p = out.join(&rel);
                fs::create_dir_all(p.parent().unwrap())?;
                let img = BASE64_STANDARD.decode(
                    b.cdp(
                        "Page.captureScreenshot",
                        json!({"format":"png","fromSurface":true}),
                    )?["data"]
                        .as_str()
                        .context("PNG")?,
                )?;
                fs::write(p, &img)?;
                shots.push(json!({"file":rel,"page":href,"pageSha256":hash,"sha256":format!("{:x}",Sha256::digest(&img)),"theme":theme,"subject":{"figure":id}}));
                rows.push(
                    json!({"id":id,"width":w,"theme":theme,"fitted":pass,"geometry":geometry}),
                );
                b.offline(&url)?;
            }
        }
    }
    fs::write(
        out.join("screenshot-manifest.json"),
        serde_json::to_vec_pretty(
            &json!({"diagnostic":true,"count":shots.len(),"captures":shots}),
        )?,
    )?;
    fs::write(
        out.join("report.json"),
        serde_json::to_vec_pretty(
            &json!({"fingerprint":fp,"rows":rows,"expected":if before{"reject known bad narrow"}else{"fit all"}}),
        )?,
    )?;
    ensure!(
        mf == fs::read(base.join("manifest.json"))?,
        "changed in flight"
    );
    if before {
        for id in ["7.12", "9.6"] {
            ensure!(
                rows.iter()
                    .filter(|r| r["id"] == id && r["width"] == 390)
                    .all(|r| r["fitted"] == false),
                "negative control failed"
            )
        }
    } else {
        ensure!(
            rows.iter().all(|r| r["fitted"] == true),
            "expected both fixes at both widths: {rows:?}"
        )
    };
    println!(
        "{}: {} width/theme/plate geometries and actual PNGs at {}",
        if before {
            "confirmed old failure"
        } else {
            "corrected plates pass"
        },
        rows.len(),
        out.display()
    );
    Ok(())
}
