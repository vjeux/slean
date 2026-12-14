#![forbid(unsafe_code)]
//! Compare the painted glyphs in the two kernel figures with their connector or border.
//! Capture the text and the edge separately over the same background so antialiasing counts.
use anyhow::{Context, Result, ensure};
use base64::prelude::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs};
type R<T> = Result<T, Box<dyn std::error::Error>>;
#[allow(dead_code)]
#[path = "../../../../frame-capture/src/driver.rs"]
mod driver;
#[allow(dead_code)]
#[path = "../../../../browser-qa/src/pixels.rs"]
mod pixels;
fn shot(b: &driver::Driver) -> Result<Vec<u8>> {
    b.paint()?;
    Ok(BASE64_STANDARD.decode(
        b.cdp(
            "Page.captureScreenshot",
            json!({"format":"png","fromSurface":true}),
        )?["data"]
            .as_str()
            .context("image")?,
    )?)
}
fn main() -> Result<()> {
    let root = env::current_dir()?.canonicalize()?;
    let arg = env::args().nth(1).context("fresh diagnostic label")?;
    ensure!(arg.bytes().all(|b| b.is_ascii_lowercase() || b == b'-'));
    let out = root.join(format!("book-site-qa/kernel-ink-{arg}"));
    fs::create_dir(&out)?;
    let m: Value =
        serde_json::from_slice(&fs::read(root.join("book-tools/.build/manifest.json"))?)?;
    let b = driver::Driver::start(&root.join(".book-qa"))?;
    let mut rows = vec![];
    for w in [390, 1440] {
        b.viewport(w)?;
        for theme in ["light", "dark"] {
            b.cdp("Emulation.setEmulatedMedia",json!({"features":[{"name":"prefers-color-scheme","value":theme},{"name":"prefers-reduced-motion","value":"reduce"}]}))?;
            for (id, page) in [
                ("6.1", "06-kernel/index.html"),
                ("6.18", "06-kernel/05-speculative-checks.html"),
            ] {
                let p = root.join("book-site").join(page);
                let digest = format!("{:x}", Sha256::digest(fs::read(&p)?));
                ensure!(m["files"][page]["sha256"] == digest);
                let url = format!("file://{}", p.display());
                b.go(&url)?;
                b.paint()?;
                let metrics=b.js(r#"const id=arguments[0],figure=document.querySelector('figure[data-figure="'+id+'"]');figure.scrollIntoView({block:'start',behavior:'instant'});const svg=figure.querySelector('[data-stage] svg'),rect=t=>{let r=t.getBoundingClientRect();return [r.left,r.top,r.right,r.bottom]};const all=[...svg.querySelectorAll('text')];let targets=id==='6.18'?all.filter(t=>t.textContent==='Confirm with exact'):all.filter(t=>t.textContent==='Instance & projection');if(targets.length!==1)throw Error('unexpected targets');let t=targets[0];t.setAttribute('data-ink-test-text','');let borders;if(id==='6.18'){borders=[t.parentNode.querySelector('rect')]}else{borders=[t.previousElementSibling];if(!borders[0]?.querySelector('line'))throw Error('no associated arrow')}borders.forEach(e=>e.setAttribute('data-ink-test-edge',''));return {text:t.textContent,ink_box:rect(t),edge_box:rect(borders[0]),bounds:rect(svg)};"#,json!([id]))?;
                let pic = shot(&b)?;
                fs::write(out.join(format!("{w}-{theme}-{id}.png")), &pic)?;
                let toggle = |label: bool, edge: bool| {
                    b.js(r#"const t=document.querySelector('[data-ink-test-text]'),e=document.querySelector('[data-ink-test-edge]');t.style.visibility=arguments[0]?'visible':'hidden';if(e.localName==='rect')e.style.strokeOpacity=arguments[1]?'1':'0';else e.style.visibility=arguments[1]?'visible':'hidden';return true"#,json!([label,edge]))
                };
                toggle(true, false)?;
                let text = shot(&b)?;
                toggle(false, true)?;
                let edge = shot(&b)?;
                toggle(false, false)?;
                let bg = shot(&b)?;
                let text =
                    pixels::Pixels::load(&text).map_err(|e| anyhow::anyhow!(e.to_string()))?;
                let edge =
                    pixels::Pixels::load(&edge).map_err(|e| anyhow::anyhow!(e.to_string()))?;
                let bg = pixels::Pixels::load(&bg).map_err(|e| anyhow::anyhow!(e.to_string()))?;
                let box_t = metrics["ink_box"].as_array().unwrap();
                let mut xy = vec![];
                let mut ed = vec![];
                let mut intersection = 0usize;
                let delta = |p: [u8; 3], q: [u8; 3]| {
                    p.iter().zip(q).map(|(a, b)| a.abs_diff(b)).max().unwrap()
                };
                for y in (box_t[1].as_f64().unwrap().floor() as usize).saturating_sub(2)
                    ..(box_t[3].as_f64().unwrap().ceil() as usize + 3).min(bg.h)
                {
                    for x in (box_t[0].as_f64().unwrap().floor() as usize).saturating_sub(18)
                        ..(box_t[2].as_f64().unwrap().ceil() as usize + 18).min(bg.w)
                    {
                        let k = y * bg.w + x;
                        let ti = delta(text.rgb[k], bg.rgb[k]) >= 16;
                        let ei = delta(edge.rgb[k], bg.rgb[k]) >= 16;
                        if ti {
                            xy.push((x as i32, y as i32));
                        }
                        if ei {
                            ed.push((x as i32, y as i32));
                        }
                        if ti && ei {
                            intersection += 1;
                        }
                    }
                }
                ensure!(!xy.is_empty(), "no text pixels");
                let d2 = ed
                    .iter()
                    .flat_map(|(x, y)| xy.iter().map(move |(i, j)| (x - i).pow(2) + (y - j).pow(2)))
                    .min();
                let left = xy.iter().map(|p| p.0).min().unwrap();
                let right = xy.iter().map(|p| p.0).max().unwrap();
                let gb = metrics["edge_box"].as_array().unwrap();
                let row = json!({"fingerprint":m["fingerprint"],"page_sha":digest,"width":w,"theme":theme,"id":id,"metrics":metrics,"text_pixels":xy.len(),"edge_pixels_near_text":ed.len(),"overlap_pixels":intersection,"nearest_pixel_centers":d2.map(|n|(n as f64).sqrt()),"glyph_ink_x":[left,right],"inset_ink_px":if id=="6.18"{json!([left as f64-gb[0].as_f64().unwrap(),gb[2].as_f64().unwrap()-right as f64-1.0])}else{Value::Null}});
                println!("{row}");
                rows.push(row);
                b.offline(&url)?;
            }
        }
    }
    fs::write(out.join("report.json"), serde_json::to_vec_pretty(&rows)?)?;
    ensure!(
        rows.len() == 8
            && rows.iter().all(|r| {
                r["overlap_pixels"] == 0
                    && r["nearest_pixel_centers"].as_f64().is_none_or(|d| d >= 4.0)
                    && (r["id"] != "6.18"
                        || r["inset_ink_px"].as_array().is_some_and(|s| {
                            s.len() == 2 && s.iter().all(|x| x.as_f64().is_some_and(|v| v >= 4.0))
                        }))
            }),
        "painted glyphs must clear the associated connector and decision-cell edges"
    );
    Ok(())
}
