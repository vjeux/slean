#![forbid(unsafe_code)]
mod artifact;
mod frame_gate;
mod gloss;
#[cfg(test)]
mod integration;
mod model;
mod pose_gate;
mod prose;
mod render;
mod visual_gate;
use anyhow::{Context, Result, ensure};
use model::{Content, sha};
use render::Files;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    time::{SystemTime, UNIX_EPOCH},
};
struct Lock(PathBuf);
impl Drop for Lock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}
fn locked(p: &Path) -> Result<Lock> {
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(p)
        .with_context(|| {
            format!(
                "another assembler holds {}, not overwriting it",
                p.display()
            )
        })?;
    writeln!(f, "pid {}", std::process::id())?;
    Ok(Lock(p.to_owned()))
}
fn write_atomic(p: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = p.with_added_extension(format!("tmp.{}", std::process::id()));
    fs::write(&tmp, bytes)?;
    fs::rename(tmp, p)?;
    Ok(())
}
// The output contains precisely an entry folio and one short, flat directory per chapter. Fail on foreign files and symlinks before swapping a new tree into place.
fn on_disk(dir: &Path) -> Result<BTreeMap<String, String>> {
    let mut m = BTreeMap::new();
    let entries = fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
    ensure!(entries.len() <= 12, "not a generated book directory");
    for e in entries {
        let name = e.file_name().to_string_lossy().to_string();
        let kind = e.file_type()?;
        let p = e.path();
        if matches!(name.as_str(), "index.html" | "glossary.html") && kind.is_file() {
            m.insert(name, sha(fs::read(p)?));
            continue;
        }
        ensure!(
            kind.is_dir() && model::part(&name),
            "foreign file/dir in output: {name}"
        );
        let children = fs::read_dir(&p)?.collect::<std::io::Result<Vec<_>>>()?;
        ensure!(
            children.len() <= 150,
            "unexpectedly large handoff directory: {name}"
        );
        for f in children {
            let n = f.file_name().to_string_lossy().to_string();
            ensure!(
                f.file_type()?.is_file() && n.strip_suffix(".html").is_some_and(model::part),
                "foreign output {name}/{n}"
            );
            m.insert(format!("{name}/{n}"), sha(fs::read(f.path())?));
        }
    }
    Ok(m)
}
fn put(root: &Path, build: &Path, mode: &str, files: &Files, m: &Value) -> Result<()> {
    let dst = if mode == "release" {
        root.join("book-site")
    } else {
        build.join("candidate")
    };
    let mf = if mode == "release" {
        build.join("manifest.json")
    } else {
        build.join("candidate-manifest.json")
    };
    let owned = build.join(format!("{mode}-owned.json"));
    let expected = files
        .iter()
        .map(|(k, v)| (k.clone(), sha(v)))
        .collect::<BTreeMap<_, _>>();
    let prior = if dst.exists() {
        ensure!(
            dst.symlink_metadata()?.is_dir(),
            "destination is not an owned directory"
        );
        let d = on_disk(&dst)?;
        if !d.is_empty() {
            let saved: BTreeMap<String, String> =
                model::json(&owned).context("refusing to replace an untracked site")?;
            ensure!(
                saved == d,
                "refusing to replace files modified outside this builder"
            );
            ensure!(
                saved.keys().all(|s| expected.contains_key(s)),
                "removing a previously released route requires an explicit decision"
            )
        }
        Some(d)
    } else {
        None
    };
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let stage = build.join(format!("export-{mode}-{}-{stamp}", std::process::id()));
    fs::create_dir(&stage)?;
    for (k, bytes) in files {
        let p = stage.join(model::rel(k)?);
        fs::create_dir_all(p.parent().context("missing chapter dir")?)?;
        fs::write(p, bytes)?
    }
    ensure!(
        on_disk(&stage)? == expected,
        "staged manifest digest mismatch"
    );
    if prior.is_some() {
        #[cfg(target_os = "linux")]
        rustix::fs::renameat_with(
            rustix::fs::CWD,
            &stage,
            rustix::fs::CWD,
            &dst,
            rustix::fs::RenameFlags::EXCHANGE,
        )?;
        #[cfg(not(target_os = "linux"))]
        anyhow::bail!("requires Linux for atomic directory exchange");
    } else {
        fs::rename(&stage, &dst)?
    }
    write_atomic(&mf, &serde_json::to_vec_pretty(m)?)?;
    write_atomic(&owned, &serde_json::to_vec_pretty(&expected)?)?;
    println!(
        "{} {}: {} files. Verified entry {}. Receipt {}",
        mode,
        m["fingerprint"],
        files.len(),
        dst.join("index.html").display(),
        mf.display()
    );
    Ok(())
}
fn main() -> Result<()> {
    let cmd = env::args().nth(1).unwrap_or_else(|| "build".to_string());
    let tools = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let root = tools.parent().unwrap();
    let build = tools.join(".build");
    fs::create_dir_all(&build)?;
    if matches!(cmd.as_str(), "artifact-check" | "publish") {
        let _guard = locked(&build.join("assembler.lock"))?;
        return artifact::run(root, &cmd, &env::args().skip(2).collect::<Vec<_>>());
    }
    if cmd == "prose-audit" {
        let id = env::args()
            .nth(2)
            .context("prose-audit requires source chapter dir")?;
        let rows = prose::survey(root, &id)?;
        println!("{}", serde_json::to_string_pretty(&rows)?);
        ensure!(
            rows.iter().all(|r| r.kind != "paragraph" || r.words < 130),
            "one or more paragraphs reach 130 words"
        );
        return Ok(());
    }
    if cmd == "catalog" {
        let c: Vec<model::ChapterSlot> = model::json(&tools.join("catalog.json"))?;
        for s in c {
            println!("{:02}\t{}\t{}", s.chapter, s.id, s.topic)
        }
        return Ok(());
    }
    ensure!(
        matches!(cmd.as_str(), "build" | "candidate" | "check" | "headings"),
        "usage: slean-book-site [build|check|candidate|catalog|headings]"
    );
    if cmd == "headings" {
        let id = env::args()
            .nth(2)
            .context("headings needs a source directory")?;
        ensure!(model::part(&id), "invalid directory");
        let src = root.join("chapters").join(id);
        let mut paths = fs::read_dir(src)?
            .map(|e| e.map(|d| d.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        paths.sort();
        for p in paths {
            if p.extension().is_some_and(|x| x == "md") {
                let mut in_code = false;
                for (n, line) in model::file(&p)?.lines().enumerate() {
                    if line.starts_with("```") {
                        in_code = !in_code;
                    }
                    if !in_code
                        && ["# ", "## ", "### "]
                            .iter()
                            .any(|tag| line.starts_with(tag))
                    {
                        println!(
                            "{}:{}\t{}",
                            p.file_name().unwrap().to_string_lossy(),
                            n + 1,
                            line
                        )
                    }
                }
            }
        }
        return Ok(());
    }
    let _guard = locked(&build.join("assembler.lock"))?;
    let release = cmd != "candidate";
    let c = Content::load(root, release)?;
    let (files, manifest) = render::build(tools, &c, release)?;
    if cmd == "check" {
        let actual = on_disk(&root.join("book-site"))?;
        let ex = files.iter().map(|(k, v)| (k.clone(), sha(v))).collect();
        ensure!(actual == ex, "compiled release differs from book-site");
        let old: Value = model::json(&build.join("manifest.json"))?;
        ensure!(old == manifest, "preflight manifest no longer matches");
        println!("verified {}", manifest["fingerprint"]);
        return Ok(());
    }
    put(
        root,
        &build,
        if release { "release" } else { "candidate" },
        &files,
        &manifest,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn publication_preserves_unowned_files() -> Result<()> {
        let base = std::env::temp_dir().join(format!(
            "book-tree-{}-{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
        ));
        let build = base.join("tool-build");
        fs::create_dir_all(&build)?;
        let one = BTreeMap::from([
            ("index.html".to_string(), b"entry".to_vec()),
            ("01-objects/index.html".into(), b"chapter".to_vec()),
        ]);
        let m = serde_json::json!({"fingerprint":"test"});
        put(&base, &build, "release", &one, &m)?;
        let mut two = one.clone();
        two.insert("06-kernel/index.html".into(), b"kernel".to_vec());
        put(&base, &build, "release", &two, &m)?;
        assert!(put(&base, &build, "release", &one, &m).is_err());
        let p = base.join("book-site/01-objects/index.html");
        fs::write(&p, "editor's changes")?;
        assert!(put(&base, &build, "release", &two, &m).is_err());
        assert_eq!(model::file(&p)?, "editor's changes");
        fs::remove_dir_all(base)?;
        Ok(())
    }
}
