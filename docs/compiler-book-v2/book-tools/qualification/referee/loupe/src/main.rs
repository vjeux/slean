//! Private visual inspection aid; never an automatic aesthetic verdict. Show the four actual screen images for a page or figure, with layout and themes intact.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, io::Write, path::Path};
type R<T> = Result<T, Box<dyn std::error::Error>>;
#[allow(dead_code)]
#[path = "../../../../browser-qa/src/pixels.rs"]
mod pixels;
fn chunk(out: &mut Vec<u8>, ty: &[u8; 4], data: &[u8]) {
    out.extend((data.len() as u32).to_be_bytes());
    out.extend(ty);
    out.extend(data);
    let mut h = crc32fast::Hasher::new();
    h.update(ty);
    h.update(data);
    out.extend(h.finalize().to_be_bytes());
}
fn save(p: &Path, w: usize, h: usize, rgb: &[[u8; 3]]) -> R<()> {
    let mut o = b"\x89PNG\r\n\x1a\n".to_vec();
    let mut head = Vec::new();
    head.extend((w as u32).to_be_bytes());
    head.extend((h as u32).to_be_bytes());
    head.extend([8, 2, 0, 0, 0]);
    chunk(&mut o, b"IHDR", &head);
    let mut z = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::fast());
    for row in rgb.chunks_exact(w) {
        z.write_all(&[0])?;
        for p in row {
            z.write_all(p)?
        }
    }
    chunk(&mut o, b"IDAT", &z.finish()?);
    chunk(&mut o, b"IEND", &[]);
    fs::write(p, o)?;
    Ok(())
}
fn main() -> R<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("input QA dir, private loupe dir".into());
    }
    let qa = Path::new(&args[0]);
    let dir = Path::new(&args[1]);
    fs::create_dir_all(dir)?;
    let manifest = fs::read(qa.join("screenshot-manifest.json"))?;
    let v: Value = serde_json::from_slice(&manifest)?;
    let mut groups: BTreeMap<String, BTreeMap<String, (&str, &str)>> = BTreeMap::new();
    for row in v["captures"].as_array().ok_or("no captures")? {
        let p = row["file"].as_str().ok_or("no name")?;
        let seg = p.split('/').collect::<Vec<_>>();
        if seg.len() < 3 || p.contains("..") || p.starts_with('/') {
            return Err("invalid capture".into());
        }
        let key = format!(
            "{}-{}",
            seg[0],
            seg.last().unwrap().trim_end_matches(".png")
        );
        let hash = row["sha256"].as_str().ok_or("no hash")?;
        groups
            .entry(key)
            .or_default()
            .insert(seg[1].into(), (p, hash));
    }
    let mut records = vec![];
    for (id, rows) in groups {
        if rows.len() != 4 {
            continue;
        }
        let out = dir.join(format!("{id}.png"));
        let (u, v) = (864 + 250 + 8, 600 * 2 + 8);
        // Always decode and hash the four current captures. A partially generated directory may have older same-named PNGs and is not a receipt.
        {
            let mut dst = vec![[130, 130, 125]; u * v];
            for (m, (name, sha)) in &rows {
                let b = fs::read(qa.join(name))?;
                if format!("{:x}", Sha256::digest(&b)) != *sha {
                    return Err("changed raster".into());
                }
                let im = pixels::Pixels::load(&b)?;
                let mobile = m.starts_with("390-");
                let tw = if mobile { 250 } else { 864 };
                let th = tw * im.h / im.w;
                let x0 = if mobile { 872 } else { 0 };
                let y0 = if m.ends_with("dark") { 608 } else { 0 };
                if th > 600 {
                    return Err("unexpected screenshot aspect ratio".into());
                }
                for y in 0..th {
                    for x in 0..tw {
                        let l = x * im.w / tw;
                        let t = y * im.h / th;
                        let r = ((x + 1) * im.w / tw).max(l + 1);
                        let d = ((y + 1) * im.h / th).max(t + 1);
                        let mut sums = [0usize; 3];
                        for yy in t..d {
                            for xx in l..r {
                                for (k, a) in im.rgb[yy * im.w + xx].iter().enumerate() {
                                    sums[k] += *a as usize;
                                }
                            }
                        }
                        let n = (d - t) * (r - l);
                        dst[(y0 + y) * u + x0 + x] = sums.map(|s| (s / n) as u8);
                    }
                }
            }
            save(&out, u, v, &dst)?;
        }
        records.push(json!({"subject":id,"images":rows}));
    }
    fs::write(
        dir.join("index.json"),
        serde_json::to_vec_pretty(
            &json!({"source_manifest_sha256":format!("{:x}",Sha256::digest(&manifest)),"views":records}),
        )?,
    )?;
    println!(
        "{} complete four-viewport sets from {}",
        records.len(),
        qa.display()
    );
    Ok(())
}
