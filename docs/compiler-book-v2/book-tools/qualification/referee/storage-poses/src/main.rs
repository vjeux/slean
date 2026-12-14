//! Diagnostic supplement to the book's ordinary initial-state screenshot roster. Reads a fixed release; no source/pack edits or publication. Checks ordinary manipulated diagrams only.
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
fn data(p: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(p)?)?)
}
fn main() -> Result<()> {
    let root = env::current_dir()?.canonicalize()?;
    let stage = env::args().nth(2).unwrap_or_else(|| "release".into());
    ensure!(
        matches!(stage.as_str(), "release" | "candidate"),
        "stage must be release or candidate"
    );
    let mp = root.join(if stage == "release" {
        "book-tools/.build/manifest.json"
    } else {
        "book-tools/.build/candidate-manifest.json"
    });
    let site = root.join(if stage == "release" {
        "book-site"
    } else {
        "book-tools/.build/candidate"
    });
    let m = data(&mp)?;
    let fp = m["fingerprint"].as_str().context("missing fingerprint")?;
    ensure!(
        m["stage"] == stage && fp.len() == 64,
        "wrong stage or fingerprint"
    );
    let name = env::args()
        .nth(1)
        .context("fresh diagnostic label required")?;
    ensure!(
        name.chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
            && !name.is_empty(),
        "invalid label"
    );
    let chapter = env::args().nth(3).map_or(Ok(8u64), |c| c.parse())?;
    ensure!(matches!(chapter, 8 | 9), "supported chapter: 8 or 9");
    let out = root.join(format!("book-site-qa/poses{chapter}-{}-{name}", &fp[..12]));
    fs::create_dir(&out)?;
    let b = Driver::start(&root.join(".book-qa"))?;
    let mut cases = vec![];
    let mut pictures = vec![];
    let mut errors = vec![];
    let js = r#"const [id]=arguments,s=document.querySelector('figure[data-figure="'+id+'"] [data-stage] svg'),r=s.getBoundingClientRect(),ss=[...s.querySelectorAll('text')].map(e=>({t:e.textContent,b:e.getBoundingClientRect()}));const outside=ss.filter(({b})=>b.width&&b.height&&(b.left<r.left-1||b.right>r.right+1||b.top<r.top-1||b.bottom>r.bottom+1)).map(a=>a.t);const collisions=[];for(let i=0;i<ss.length;i++)for(let j=0;j<i;j++){const a=ss[i].b,b=ss[j].b,wx=Math.min(a.right,b.right)-Math.max(a.left,b.left),hy=Math.min(a.bottom,b.bottom)-Math.max(a.top,b.top);if(wx>=2&&hy>Math.min(a.height,b.height)*.32)collisions.push([ss[i].t,ss[j].t])}return {outside,collisions,labels:ss.map(x=>x.t),shapes:s.querySelectorAll('circle,path,rect,line').length};"#;
    for w in [390u32, 1440] {
        b.viewport(w)?;
        for mode in ["dark", "light"] {
            b.cdp("Emulation.setEmulatedMedia",json!({"features":[{"name":"prefers-color-scheme","value":mode},{"name":"prefers-reduced-motion","value":"reduce"}]}))?;
            for page in m["pages"]
                .as_array()
                .context("pages")?
                .iter()
                .filter(|p| p["chapter"] == chapter)
            {
                let href = page["href"].as_str().unwrap();
                let p = site.join(href);
                ensure!(
                    m["files"][href]["sha256"] == hash(fs::read(&p)?),
                    "input changed"
                );
                let url = format!("file://{}", p.display());
                b.go(&url)?;
                b.paint()?;
                ensure!(
                    b.js("return document.documentElement.dataset.theme", json!([]))? == mode,
                    "actual theme differs"
                );
                for f in page["figures"].as_array().unwrap() {
                    let id = f["id"].as_str().unwrap();
                    let states: &[u8] = match id {
                        "8.2" | "8.9" | "8.11" | "9.7" | "9.8" | "9.10" => &[0, 1],
                        "8.4" => &[0, 1, 2, 3, 4, 5],
                        "9.2" => &[0, 1, 2, 3],
                        "9.4" => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
                        _ => &[0],
                    };
                    for &state in states {
                        let host=b.js("const f=document.querySelector('figure[data-figure=\"'+arguments[0]+'\"]');f.scrollIntoView({block:'start',behavior:'instant'});return f.dataset.ready",json!([id]))?;
                        ensure!(host == "true", "unmounted {id}");
                        if state > 0 {
                            let e=b.js("const c=document.querySelector('figure[data-figure=\"'+arguments[0]+'\"] [data-controls] :is(button,input)');return c;",json!([id]))?;
                            let eid = e["element-6066-11e4-a52e-4f735466cecf"]
                                .as_str()
                                .context("no native element")?;
                            if matches!(id, "8.4" | "9.2" | "9.4") {
                                b.cmd(
                                    "POST",
                                    &format!("/element/{eid}/value"),
                                    Some(json!({"text":"\u{e014}","value":["\u{e014}"]})),
                                )?;
                            } else {
                                b.cmd("POST", &format!("/element/{eid}/click"), Some(json!({})))?;
                            }
                            b.js("document.querySelector('figure[data-figure=\"'+arguments[0]+'\"]').scrollIntoView({block:'start',behavior:'instant'})",json!([id]))?;
                        }
                        b.paint()?;
                        let v = b.js(js, json!([id]))?;
                        ensure!(v["shapes"].as_u64().unwrap_or(0) > 3, "missing shapes");
                        if v["outside"] != json!([]) || v["collisions"] != json!([]) {
                            errors.push(json!([id, w, mode, state, v["outside"], v["collisions"]]));
                        }
                        if id == "8.4" && state == 4 {
                            let fork=b.js("const ends=[...document.querySelectorAll('figure[data-figure=\"8.4\"] [data-checked-start]')].map(e=>e.getBoundingClientRect());return ends.length===2&&Math.abs(ends[0].x-ends[1].x)<1&&Math.abs(ends[0].y-ends[1].y)>=ends[0].height+2;",json!([]))?;
                            if fork != true {
                                errors.push(json!([
                                    id,
                                    w,
                                    mode,
                                    state,
                                    "sibling endpoints not distinct on the drawn fork"
                                ]));
                            }
                        }
                        if states.len() > 1 {
                            let n=b.js("return JSON.parse(document.querySelector('figure[data-figure=\"'+arguments[0]+'\"]').dataset.state).value",json!([id]))?;
                            ensure!(n == state, "{id}: wanted actual state {state}, got {n}");
                        }
                        if state > 0 {
                            let d = out.join(format!("figures/{w}-{mode}"));
                            fs::create_dir_all(&d)?;
                            let rel = format!("figures/{w}-{mode}/figure-{id}-pose-{state}.png");
                            let bytes = BASE64_STANDARD.decode(
                                b.cdp(
                                    "Page.captureScreenshot",
                                    json!({"format":"png","fromSurface":true}),
                                )?["data"]
                                    .as_str()
                                    .context("no screenshot")?,
                            )?;
                            let dest = out.join(&rel);
                            fs::write(&dest, &bytes)?;
                            pictures.push(json!({"file":rel,"sha256":hash(&bytes),"page":href,"pageSha256":m["files"][href]["sha256"],"theme":mode,"subject":{"figure":id,"pose":state}}));
                        }
                        cases.push(json!({"file":href,"figure":id,"width":w,"theme":mode,"state":state,"geometry":v}));
                    }
                }
                b.offline(&url)?;
            }
        }
    }
    ensure!(data(&mp)? == m, "release changed in flight");
    ensure!(
        (pictures.len(), cases.len()) == if chapter == 8 { (32, 76) } else { (60, 108) },
        "wrong pose inventory: {},{}",
        pictures.len(),
        cases.len()
    );
    fs::write(
        out.join("screenshot-manifest.json"),
        serde_json::to_vec_pretty(
            &json!({"diagnostic":true,"count":pictures.len(),"captures":pictures}),
        )?,
    )?;
    fs::write(
        out.join("geometry.json"),
        serde_json::to_vec_pretty(
            &json!({"fingerprint":fp,"browser":b.version,"case_count":cases.len(),"error_count":errors.len(),"errors":errors,"cases":cases}),
        )?,
    )?;
    println!(
        "{} placement checks, {} separate changed-pose PNGs, {} layout findings: {}",
        cases.len(),
        pictures.len(),
        errors.len(),
        out.display()
    );
    ensure!(errors.is_empty(), "label placement: {errors:?}");
    Ok(())
}
