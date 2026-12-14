//! Changed poses deserve their own raster/geometry review: a correct first frame cannot certify an arrow that only appears on the fourth step.
use crate::model::{json, rel, sha};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
fn key(v: &Value, k: &str) -> Result<String> {
    Ok(v[k].as_str().with_context(|| format!("no {k}"))?.to_owned())
}
fn steps(id: &str) -> u64 {
    match id {
        "8.2" | "8.9" | "8.11" | "9.7" | "9.8" | "9.10" => 1,
        "8.4" => 5,
        "9.2" => 3,
        "9.4" => 9,
        _ => 0,
    }
}
fn dims(bytes: &[u8], w: u64) -> bool {
    let h = if w == 390 { 844 } else { 1000 };
    bytes.len() >= 33
        && bytes.starts_with(b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR")
        && bytes[16..20] == (w as u32).to_be_bytes()
        && bytes[20..24] == (h as u32).to_be_bytes()
}
pub fn check(root: &Path, m: &Value, ch: u64) -> Result<()> {
    let fp = key(m, "fingerprint")?;
    ensure!(
        matches!(ch, 8 | 9) && crate::model::check_digest(&fp),
        "bad pose chapter/FP"
    );
    let dir = root
        .join(format!("book-site-qa/poses{ch}-{}-inspected", &fp[..12]))
        .canonicalize()?;
    ensure!(
        dir.starts_with(root.join("book-site-qa").canonicalize()?),
        "foreign pose directory"
    );
    let geom: Value = json(&dir.join("geometry.json"))?;
    let bytes = fs::read(dir.join("screenshot-manifest.json"))?;
    let sm: Value = serde_json::from_slice(&bytes)?;
    let vr: Value = json(&dir.join("visual-review.json"))?;
    ensure!(
        geom["fingerprint"] == fp
            && geom["error_count"] == 0
            && geom["errors"].as_array().is_some_and(Vec::is_empty)
            && vr["result"] == "pass"
            && vr["manifestSha256"] == sha(&bytes)
            && vr["releaseFingerprint"] == fp
            && vr["blockingVisualFindings"]
                .as_array()
                .is_some_and(Vec::is_empty),
        "{ch}: missing visual PASS for the changed poses on this release and screenshot manifest"
    );
    let mut expect = BTreeSet::new();
    let mut shots = BTreeMap::new();
    for p in m["pages"]
        .as_array()
        .context("no pages")?
        .iter()
        .filter(|p| p["chapter"] == ch)
    {
        let href = key(p, "href")?;
        let hash = key(&m["files"][&href], "sha256")?;
        for f in p["figures"].as_array().context("no figures")? {
            let id = key(f, "id")?;
            for w in [390u64, 1440] {
                for t in ["light", "dark"] {
                    for s in 0..=steps(&id) {
                        ensure!(
                            expect.insert((href.clone(), id.clone(), w, t.to_owned(), s)),
                            "duplicate geometry"
                        );
                        if s > 0 {
                            let rel = format!("figures/{w}-{t}/figure-{id}-pose-{s}.png");
                            ensure!(
                                shots
                                    .insert(
                                        rel,
                                        (
                                            href.clone(),
                                            hash.clone(),
                                            id.clone(),
                                            w,
                                            t.to_owned(),
                                            s
                                        )
                                    )
                                    .is_none(),
                                "duplicate changed pose"
                            );
                        }
                    }
                }
            }
        }
    }
    ensure!(
        !shots.is_empty()
            && sm["count"] == shots.len()
            && vr["capturesInspected"] == shots.len()
            && geom["case_count"] == expect.len(),
        "{ch}: wrong changed-pose inventory"
    );
    for g in geom["cases"].as_array().context("no geometry cases")? {
        ensure!(
            expect.remove(&(
                key(g, "file")?,
                key(g, "figure")?,
                g["width"].as_u64().context("no width")?,
                key(g, "theme")?,
                g["state"].as_u64().context("no state")?
            )) && g["geometry"]["outside"]
                .as_array()
                .is_some_and(Vec::is_empty)
                && g["geometry"]["collisions"]
                    .as_array()
                    .is_some_and(Vec::is_empty)
                && g["geometry"]["shapes"].as_u64().is_some_and(|n| n > 3),
            "{ch}: layout or coverage error in actual changed pose"
        );
    }
    for s in sm["captures"].as_array().context("no changed-pose PNGs")? {
        let file = key(s, "file")?;
        let (href, hash, id, w, t, state) = shots
            .remove(&file)
            .context("unexpected or duplicate changed pose")?;
        let p = dir.join(rel(&file)?).canonicalize()?;
        ensure!(p.starts_with(&dir), "foreign pose PNG");
        let png = fs::read(p)?;
        ensure!(
            s["page"] == href
                && s["pageSha256"] == hash
                && s["theme"] == t
                && s["subject"]["figure"] == id
                && s["subject"]["pose"] == state
                && s["sha256"] == sha(&png)
                && dims(&png, w),
            "{file}: wrong physical capture, mode or raster"
        );
    }
    ensure!(
        shots.is_empty() && expect.is_empty(),
        "{ch}: missing actual changed states"
    );
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn raster_dimensions_and_pose_counts() {
        let mut png = b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR".to_vec();
        png.extend_from_slice(&390u32.to_be_bytes());
        png.extend_from_slice(&844u32.to_be_bytes());
        png.resize(33, 0);
        assert!(dims(&png, 390));
        assert!(!dims(&png, 1440));
        assert_eq!(steps("8.4"), 5);
        assert_eq!(steps("9.4"), 9);
        assert_eq!(steps("9.9"), 0);
    }
}
