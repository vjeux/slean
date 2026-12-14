use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};
pub fn sha(data: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(data))
}
pub fn read_json(p: &Path) -> Result<Value> {
    serde_json::from_slice(&fs::read(p).with_context(|| p.display().to_string())?)
        .with_context(|| p.display().to_string())
}
pub fn s(v: &Value) -> Result<&str> {
    v.as_str().context("expected string")
}
pub fn digest(v: &str) -> bool {
    v.len() == 64
        && v.bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}
fn part(s: &str) -> bool {
    s.as_bytes().first().is_some_and(u8::is_ascii_alphanumeric)
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-' || b == b'_')
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Page {
    pub key: String,
    pub title: String,
    pub href: String,
    pub chapter: u32,
    pub chapter_id: String,
    pub slug: String,
    pub sha256: String,
    pub figures: Vec<Value>,
}
impl Page {
    pub fn validate(&self) -> Result<()> {
        let Some((n, name)) = self.chapter_id.split_once('-') else {
            bail!("invalid chapter ID")
        };
        ensure!(
            n.len() >= 2
                && n.bytes().all(|b| b.is_ascii_digit())
                && n.parse::<u32>()? == self.chapter
                && part(name)
                && part(&self.slug),
            "invalid route"
        );
        ensure!(
            self.key == format!("{}/{}", self.chapter_id, self.slug)
                && self.href == format!("{}.html", self.key)
                && digest(&self.sha256),
            "invalid page {}",
            self.key
        );
        for f in &self.figures {
            let id = s(&f["id"])?;
            let n = id
                .strip_prefix(&format!("{}.", self.chapter))
                .context("wrong figure chapter")?;
            ensure!(
                n.parse::<u32>().is_ok_and(|j| j > 0 && j.to_string() == n),
                "invalid figure {id}"
            );
        }
        Ok(())
    }
}
// Resolve existing ancestors without following a symlink at the destination or admitting '..'.
pub fn output(p: &Path) -> Result<PathBuf> {
    ensure!(
        !p.components().any(|c| matches!(c, Component::ParentDir)),
        "output may not contain '..'"
    );
    let abs = std::path::absolute(p)?;
    let mut dir = PathBuf::new();
    for c in abs.components() {
        dir.push(c.as_os_str());
        if let Ok(m) = fs::symlink_metadata(&dir) {
            ensure!(
                !m.file_type().is_symlink(),
                "symlink output ancestor: {}",
                dir.display()
            );
        }
    }
    Ok(dir)
}
pub fn input(base: &Path, rel: &str) -> Result<PathBuf> {
    let p = base.join(rel).canonicalize()?;
    ensure!(
        p.starts_with(base.canonicalize()?) && p.is_file(),
        "input outside root: {rel}"
    );
    Ok(p)
}
pub fn file_url(p: &Path) -> String {
    let mut s = "file://".to_string();
    for &b in p.as_os_str().as_encoded_bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            s.push(b as char)
        } else {
            use std::fmt::Write;
            write!(&mut s, "%{b:02X}").unwrap();
        }
    }
    s
}
pub fn check_bytes(data: &[u8], descriptor: &Value) -> Result<()> {
    ensure!(
        descriptor["bytes"] == data.len() && descriptor["sha256"] == sha(data),
        "stale bundle: byte length or SHA-256 differs from manifest"
    );
    Ok(())
}
pub fn check_source(root: &Path, p: &Page, g: &Value) -> Result<()> {
    let approval = root.join(format!("book-tools/approved/{}.json", p.chapter_id));
    let source_dir = if approval.exists() {
        let approval = read_json(&approval)?;
        let dir = s(&approval["source_dir"])?;
        ensure!(
            part(dir) && approval["id"] == p.chapter_id,
            "invalid approved source directory"
        );
        dir.to_owned()
    } else {
        p.chapter_id.clone()
    };
    let rel = format!("chapters/{}/{}.md", source_dir, p.slug);
    ensure!(
        g["source"] == rel && g["source_sha256"] == p.sha256,
        "stale/wrong oracle {}",
        p.key
    );
    ensure!(
        sha(fs::read(input(root, &rel)?)?) == p.sha256,
        "manuscript changed: {rel}"
    );
    Ok(())
}
pub fn with_format(mut fs: Vec<Value>, caps: &Value) -> Result<Vec<Value>> {
    for f in &mut fs {
        let id = s(&f["id"])?;
        let c = &caps[id];
        let format = s(&c["format"])?;
        ensure!(
            matches!(format, "interactive" | "static") && c["max_controls"].is_u64(),
            "missing figure policy: {id}"
        );
        f["format"] = json!(format);
        f["max_controls"] = c["max_controls"].clone();
    }
    Ok(fs)
}
pub type Files = BTreeMap<String, Vec<u8>>;
pub fn verification_receipt(ch: &str, figsource: &str, files: &Files) -> Result<Value> {
    ensure!(digest(figsource), "bad figure source digest");
    Ok(
        json!({"schema":1,"chapter_id":ch,"figure_source":figsource,"files":files.iter().map(|(n,b)|(n,sha(b))).collect::<BTreeMap<_,_>>() }),
    )
}
// Reject unrecognized contents rather than replacing a manuscript, an output parent, or another tool's directory.
pub fn install(dir: &Path, mut frames: Files, receipt: &Value) -> Result<()> {
    let parent = dir.parent().context("missing output parent")?;
    fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(".frame-stage-{}", std::process::id()));
    let backup = parent.join(format!(".frame-before-{}", std::process::id()));
    ensure!(
        !tmp.exists() && !backup.exists(),
        "previous staging directory exists"
    );
    frames.insert(
        "capture-receipt.json".into(),
        serde_json::to_vec_pretty(receipt)?,
    );
    if dir.exists() {
        for e in fs::read_dir(dir)? {
            let e = e?;
            ensure!(
                e.file_type()?.is_file()
                    && frames.contains_key(e.file_name().to_str().unwrap_or("")),
                "foreign or obsolete file in frames dir: {}",
                e.path().display()
            );
        }
    }
    fs::create_dir(&tmp)?;
    let r = (|| -> Result<()> {
        for (n, b) in frames {
            fs::write(tmp.join(n), b)?;
        }
        let existed = dir.exists();
        if existed {
            fs::rename(dir, &backup)?;
        }
        if let Err(e) = fs::rename(&tmp, dir) {
            if existed {
                fs::rename(&backup, dir)?;
            }
            return Err(e.into());
        }
        if existed {
            fs::remove_dir_all(backup)?;
        }
        Ok(())
    })();
    if tmp.exists() {
        fs::remove_dir_all(tmp)?;
    }
    r
}
pub fn known_pages(m: &Value, stage: &str) -> Result<Vec<Page>> {
    ensure!(
        m["stage"] == stage
            && m["schema"] == 1
            && m["files"].is_object()
            && digest(s(&m["fingerprint"])?),
        "invalid manifest stage/schema"
    );
    ensure!(
        m["fingerprint"] == sha(serde_json::to_vec(&m["files"])?),
        "manifest fingerprint differs from file inventory"
    );
    let pages: Vec<Page> = serde_json::from_value(m["pages"].clone())?;
    let mut keys = BTreeSet::new();
    let mut figs = BTreeSet::new();
    for p in &pages {
        p.validate()?;
        ensure!(
            keys.insert(&p.key) && m["files"][&p.href].is_object(),
            "missing/duplicate route {}",
            p.key
        );
        for f in &p.figures {
            ensure!(figs.insert(s(&f["id"])?), "duplicate figure id");
        }
    }
    ensure!(
        pages.iter().any(|p| m["entry"] == p.key) && m["files"]["index.html"].is_object(),
        "missing entry/alias"
    );
    Ok(pages)
}
