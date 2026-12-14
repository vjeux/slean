//! Write a manual chapter verdict only after the referee names the actual montage subjects they viewed, supplies their observations, and the complete terminal release evidence still matches. There is no default list or auto-pass.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
};
type R<T> = Result<T, Box<dyn std::error::Error>>;
fn obj(p: impl AsRef<Path>) -> R<Value> {
    Ok(serde_json::from_slice(&fs::read(p)?)?)
}
fn field<'a>(v: &'a Value, k: &str) -> R<&'a str> {
    Ok(v[k].as_str().ok_or_else(|| format!("missing {k}"))?)
}
fn sha(b: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn main() -> R<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() != 5 {
        return Err("chapter-qa-dir exact-loupe-dir release-full-fingerprint explicit-comma-separated-viewed-subjects observation".into());
    }
    let qa = Path::new(&args[0]);
    let view = Path::new(&args[1]);
    let fp = &args[2];
    if args[4].chars().count() < 45 {
        return Err("actual visual observations required".into());
    }
    let m_bytes = fs::read("book-tools/.build/manifest.json")?;
    let m: Value = serde_json::from_slice(&m_bytes)?;
    if fp.len() != 64 || m["fingerprint"] != *fp || m["stage"] != "release" {
        return Err("stale release".into());
    }
    let b = obj(qa.join("test-report.json"))?;
    let ch = b["chapter"].as_u64().ok_or("not a chapter")?;
    if b["manifestSha256"] != sha(m_bytes)
        || b["status"] != "automated_pass"
        || !b["failures"].as_array().is_some_and(Vec::is_empty)
    {
        return Err("needs a current passing chapter run".into());
    }
    let smbytes = fs::read(qa.join("screenshot-manifest.json"))?;
    let sm: Value = serde_json::from_slice(&smbytes)?;
    let hash = sha(&smbytes);
    let ix = obj(view.join("index.json"))?;
    if ix["source_manifest_sha256"] != hash || sm["chapter"] != ch {
        return Err("stale loupe index".into());
    }
    let imgs = sm["captures"]
        .as_array()
        .ok_or("no shots")?
        .iter()
        .map(|v| {
            Ok((
                field(v, "file")?,
                (
                    field(v, "sha256")?,
                    field(v, "page")?,
                    field(v, "pageSha256")?,
                ),
            ))
        })
        .collect::<R<BTreeMap<_, _>>>()?;
    let mut expected = BTreeSet::new();
    for p in m["pages"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|p| p["chapter"] == ch)
    {
        expected.insert(format!("pages-{}", field(p, "slug")?));
        for f in p["figures"].as_array().unwrap() {
            expected.insert(format!("figures-figure-{}", field(f, "id")?));
        }
    }
    let mut claimed = BTreeSet::new();
    for k in args[3].split(',') {
        if !claimed.insert(k.to_owned()) {
            return Err("duplicate viewed subject".into());
        }
    }
    if !(!expected.is_empty()
        && claimed == expected
        && imgs.len() == expected.len() * 4
        && sm["count"] == imgs.len())
    {
        return Err(format!("incomplete or wrong explicit subjects: wanted {expected:?}").into());
    }
    let mut seen = BTreeSet::new();
    for v in ix["views"].as_array().ok_or("no views")? {
        let s = field(v, "subject")?;
        if !claimed.remove(s) || !view.join(format!("{s}.png")).is_file() {
            return Err("missing/repeated loupe".into());
        }
        for mode in ["1440-light", "1440-dark", "390-light", "390-dark"] {
            let im = &v["images"][mode];
            let filename = im[0].as_str().ok_or("missing mode")?;
            let (h, p, ph) = *imgs.get(filename).ok_or("no such capture")?;
            if !seen.insert(filename)
                || h != im[1]
                || p.is_empty()
                || m["files"][format!("{p}.html")]["sha256"] != ph
                || h != sha(fs::read(qa.join(filename))?)
            {
                return Err("changed or unrelated source capture".into());
            }
        }
    }
    if seen.len() != imgs.len() || !claimed.is_empty() {
        return Err("missing inspected rasters".into());
    }
    let receipt = json!({"chapter":ch,"result":"pass","releaseFingerprint":fp,"manifestSha256":hash,"capturesInspected":imgs.len(),"subjectsInspected":expected,"observations":[args[4]],"blockingVisualFindings":[]});
    let out = qa.join("visual-review.json");
    if out.exists() {
        return Err("will not overwrite a manual verdict".into());
    }
    fs::write(out, serde_json::to_vec_pretty(&receipt)?)?;
    println!(
        "chapter {ch}: bound referee observations to {} actual captures",
        imgs.len()
    );
    Ok(())
}
