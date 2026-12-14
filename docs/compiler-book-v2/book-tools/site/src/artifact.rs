//! The explicit publish command is the only network-write path. Build and validation are local/read-only.
use crate::model::{check_digest, json, rel, sha};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};
// Public source must not select a deployment. Updating a SITE requires both a
// separately supplied target and a content-reconciled, private predecessor.
fn check_target(old: &Value, requested_id: &str, requested_key: &str) -> Result<()> {
    ensure!(
        requested_id.len() >= 5 && requested_id.bytes().all(|b| b.is_ascii_digit()),
        "invalid requested SITE id"
    );
    ensure!(
        !requested_key.is_empty() && !requested_key.chars().any(char::is_whitespace),
        "invalid requested SITE reference"
    );
    ensure!(
        old["artifact_id"] == requested_id
            && old["reference_key"] == requested_key
            && old["tree_write_token"]
                .as_str()
                .is_some_and(|s| !s.is_empty()),
        "publication target differs from its reconciled predecessor"
    );
    Ok(())
}
fn meta(args: &[String]) -> Result<Value> {
    let p = Command::new("meta").args(args).output()?;
    if !p.status.success() {
        bail!(
            "Meta CLI {}: {}{}",
            p.status,
            String::from_utf8_lossy(&p.stderr),
            String::from_utf8_lossy(&p.stdout)
        )
    }
    serde_json::from_slice(&p.stdout).context("Meta CLI did not return JSON")
}
fn txt<'a>(v: &'a Value, k: &str) -> Result<&'a str> {
    v[k].as_str().with_context(|| format!("missing string {k}"))
}
fn strict(v: &Value) -> Result<()> {
    let entries = v.as_array().context("missing strict checks")?;
    ensure!(
        !entries.is_empty()
            && entries
                .iter()
                .all(|r| r["result"] == "pass"
                    && r["findings"].as_array().is_some_and(Vec::is_empty)),
        "strict check did not pass: {v}"
    );
    Ok(())
}
fn make_args(
    files: &BTreeMap<String, String>,
    dir: &Path,
    with_mimes: bool,
) -> Result<Vec<String>> {
    ensure!(
        !files.is_empty() && files.contains_key("index.html"),
        "missing entry"
    );
    let mut names = vec!["index.html".to_string()];
    names.extend(files.keys().filter(|p| p.as_str() != "index.html").cloned());
    let mut urls = Vec::new();
    for n in &names {
        ensure!(
            n.ends_with(".html") && !n.contains(','),
            "unpublishable path"
        );
        urls.push(format!("file://{}", dir.join(rel(n)?).display()))
    }
    let mut flags = vec![
        format!("--file={}", urls.join(",")),
        format!("--file-path={}", names.join(",")),
    ];
    // Only check/create accept per-file MIME. For update the service infers HTML from
    // the actual bytes and canonical paths; remote_files independently checks all MIME values.
    if with_mimes {
        flags.push(format!(
            "--file-mime={}",
            vec!["text/html"; names.len()].join(",")
        ));
    }
    Ok(flags)
}
fn describe(id: &str) -> Result<Value> {
    ensure!(
        id.len() >= 5 && id.bytes().all(|b| b.is_ascii_digit()),
        "invalid artifact id"
    );
    meta(&[
        "artifacts.artifact".into(),
        "describe".into(),
        format!("--id={id}"),
        "--output=json".into(),
    ])
}
fn remote_files(d: &Value) -> Result<BTreeMap<String, String>> {
    let items = d["files"].as_array().context("missing remote files")?;
    let mut f = BTreeMap::new();
    for x in items {
        let k = txt(x, "path")?;
        ensure!(
            k.ends_with(".html")
                && x["mime"] == "text/html"
                && f.insert(k.into(), txt(x, "sha256")?.into()).is_none(),
            "unexpected remote file: {x}"
        );
    }
    Ok(f)
}
fn qa(root: &Path, m: &Value, msha: &str, dirs: &[String]) -> Result<()> {
    let expected = m["pages"]
        .as_array()
        .context("missing routes")?
        .iter()
        .map(|p| p["chapter"].as_u64().context("missing chapter"))
        .collect::<Result<BTreeSet<_>>>()?;
    let mut done = BTreeSet::new();
    let mut aux_done = false;
    let qroot = root.join("book-site-qa").canonicalize()?;
    for arg in dirs {
        let p = PathBuf::from(arg);
        let dir = if p.is_absolute() { p } else { root.join(p) }.canonicalize()?;
        ensure!(
            dir.starts_with(&qroot),
            "QA outside unified evidence directory"
        );
        let b: Value = json(&dir.join("test-report.json"))?;
        let c = b["chapter"].as_u64();
        ensure!(
            b["status"] == "automated_pass" && b["manifestSha256"] == msha,
            "duplicate, stale, incomplete or failing browser evidence: {}",
            dir.display()
        );
        let smp = dir.join("screenshot-manifest.json");
        let bytes = fs::read(&smp)?;
        let sm: Value = serde_json::from_slice(&bytes)?;
        let vr: Value = json(&dir.join("visual-review.json"))?;
        ensure!(
            vr["result"] == "pass"
                && vr["manifestSha256"] == sha(&bytes)
                && vr["blockingVisualFindings"]
                    .as_array()
                    .is_some_and(Vec::is_empty),
            "{c:?}: no visual PASS for these screenshot bytes"
        );
        if let Some(c) = c {
            ensure!(
                b["failures"].as_array().is_some_and(Vec::is_empty) && done.insert(c),
                "{c}: duplicate or failed chapter"
            );
            crate::visual_gate::matrix(m, &b, &sm, &vr)?;
            let p = m["pages"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["chapter"] == c)
                .context("unexpected QA chapter")?;
            let id = txt(p, "chapter_id")?;
            ensure!(crate::model::part(id), "bad chapter id");
            let fr: Value = json(
                &root
                    .join("book-tools/.build/evidence/release")
                    .join(id)
                    .join("frame-capture.json"),
            )?;
            crate::frame_gate::frames(m, id, &fr)?;
            if matches!(c, 8 | 9) {
                crate::pose_gate::check(root, m, c)?;
            }
        } else {
            ensure!(!aux_done, "duplicate auxiliary QA");
            crate::frame_gate::auxiliary(m, &b, &sm, &vr)?;
            aux_done = true;
        }
        let shots = sm["captures"]
            .as_array()
            .context("missing screenshot captures")?;
        ensure!(!shots.is_empty(), "empty screenshot manifest");
        for sc in shots {
            let p = dir.join(rel(txt(sc, "file")?)?);
            ensure!(
                p.canonicalize()?.starts_with(&dir) && txt(sc, "sha256")? == sha(fs::read(p)?),
                "changed screenshot"
            );
        }
    }
    ensure!(
        done == expected && aux_done,
        "real browser+visual evidence must cover both auxiliary openings and every chapter in this release (got {done:?}, need {expected:?}; auxiliaries={aux_done}); fixtures cannot be published"
    );
    Ok(())
}
pub fn run(root: &Path, cmd: &str, dirs: &[String]) -> Result<()> {
    let working = root.join("book-tools/.build");
    let mbytes = fs::read(working.join("manifest.json"))?;
    let mf: Value = serde_json::from_slice(&mbytes)?;
    ensure!(mf["stage"] == "release", "candidate cannot be published");
    let fp = txt(&mf, "fingerprint")?;
    ensure!(check_digest(fp), "invalid release fingerprint");
    let files = mf["files"]
        .as_object()
        .context("missing release file list")?
        .iter()
        .map(|(p, v)| Ok((p.clone(), txt(v, "sha256")?.to_owned())))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let site = root.join("book-site");
    ensure!(
        super::on_disk(&site)? == files,
        "local book-site differs from the tested release"
    );
    let metadata = working.join("publication.json");
    let previous = if metadata.is_file() {
        Some(json::<Value>(&metadata)?)
    } else {
        None
    };
    let existing = previous
        .as_ref()
        .map(|p| txt(p, "artifact_id"))
        .transpose()?;
    let mut check = vec![
        "artifacts.artifact".into(),
        "check".into(),
        "--strict".into(),
        "--output=json".into(),
    ];
    if let Some(id) = existing {
        check.push(format!("--id={id}"));
        check.push("--replace-tree".into())
    } else {
        check.push("--entry=index.html".into());
        check.push("--title=The slean compiler book".into())
    }
    check.extend(make_args(&files, &site, true)?);
    strict(&meta(&check)?)?;
    if cmd == "artifact-check" {
        println!("Strict local SITE file check passed: {fp}");
        return Ok(());
    }
    ensure!(cmd == "publish", "invalid publication request");
    ensure!(
        !fp.starts_with("830c80fb")
            && !fp.starts_with("d77899652b4b")
            && !fp.starts_with("da30461089b2"),
        "this candidate was rejected in visual review"
    );
    let old = previous
        .as_ref()
        .context("publish updates an existing SITE; a reconciled predecessor is required")?;
    let id =
        std::env::var("BOOK_PUBLICATION_ARTIFACT_ID").context("supply the intended SITE id")?;
    let key = std::env::var("BOOK_PUBLICATION_REFERENCE_KEY")
        .context("supply the intended SITE reference key")?;
    check_target(old, &id, &key)?;
    let manifest_hash = sha(&mbytes);
    qa(root, &mf, &manifest_hash, dirs)?;
    let remote = describe(&id)?;
    ensure!(
        remote["id"] == id
            && remote["reference_key"] == key
            && remote["state"] == "present"
            && remote["kind"] == "SITE"
            && remote["entry_path"] == "index.html",
        "not the requested book SITE"
    );
    let prev: BTreeMap<String, String> = serde_json::from_value(old["files"].clone())?;
    let actual = remote_files(&remote)?;
    if actual == files && old["fingerprint"] == fp {
        strict(&meta(&[
            "artifacts.artifact".into(),
            "check".into(),
            format!("--id={id}"),
            "--strict".into(),
            "--output=json".into(),
        ])?)?;
        println!("Already published and verified: {}", txt(&remote, "url")?);
        return Ok(());
    }
    ensure!(
        actual == prev
            && old["tree_write_token"] == remote["tree_write_token"]
            && prev.keys().all(|k| files.contains_key(k)),
        "remote book changed since the last reconciled publication; refusing to replace or remove files"
    );
    ensure!(
        manifest_hash == sha(fs::read(working.join("manifest.json"))?)
            && super::on_disk(&site)? == files,
        "release changed during qualification"
    );
    let mut args = vec![
        "artifacts.artifact".into(),
        "update".into(),
        format!("--id={id}"),
        "--replace-tree".into(),
        format!("--if-tree-match={}", txt(old, "tree_write_token")?),
    ];
    args.extend(make_args(&files, &site, false)?);
    args.push(format!("--idempotency-key=full-compiler-book-update-{fp}"));
    args.push("--output=json".into());
    let mut shape = args.clone();
    shape.insert(0, "--validate-only".into());
    ensure!(meta(&shape)?["valid"] == true, "invalid CLI shape");
    meta(&args)?;
    let remote = describe(&id)?;
    ensure!(
        remote["id"] == id
            && remote["reference_key"] == key
            && remote["state"] == "present"
            && remote["kind"] == "SITE"
            && remote["entry_path"] == "index.html"
            && remote_files(&remote)? == files,
        "published book does not match release bytes"
    );
    strict(&meta(&[
        "artifacts.artifact".into(),
        "check".into(),
        format!("--id={id}"),
        "--strict".into(),
        "--output=json".into(),
    ])?)?;
    let receipt = json!({"schema":1,"artifact_id":id,"reference_key":key,"url":remote["url"],"fingerprint":fp,"manifest_sha256":manifest_hash,"tree_write_token":remote["tree_write_token"],"files":files,"evidence":dirs});
    super::write_atomic(&metadata, &serde_json::to_vec_pretty(&receipt)?)?;
    println!("{}", serde_json::to_string_pretty(&receipt)?);
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn an_update_needs_two_matching_target_fields_and_a_predecessor_token() {
        let old = json!({"artifact_id":"12345","reference_key":"sample-book","tree_write_token":"tree1:demo"});
        assert!(check_target(&old, "12345", "sample-book").is_ok());
        assert!(check_target(&old, "12346", "sample-book").is_err());
        assert!(check_target(&old, "12345", "different-book").is_err());
        assert!(check_target(&old, "12345", "").is_err());
        assert!(
            check_target(
                &json!({"artifact_id":"12345","reference_key":"sample-book"}),
                "12345",
                "sample-book"
            )
            .is_err()
        );
    }
    #[test]
    fn checked_upload_paths_are_nested_and_explicit() {
        let files = BTreeMap::from([
            ("index.html".to_owned(), "h".into()),
            ("01-objects/index.html".into(), "h".into()),
        ]);
        let a = make_args(&files, Path::new("/tmp/site"), true).unwrap();
        let update = make_args(&files, Path::new("/tmp/site"), false).unwrap();
        assert_eq!(update, &a[..2]);
        assert_eq!(a[2], "--file-mime=text/html,text/html");
        assert!(a.contains(&"--file-path=index.html,01-objects/index.html".to_string()));
        assert!(
            make_args(
                &BTreeMap::from([
                    ("../private.html".into(), "h".into()),
                    ("index.html".into(), "h".into())
                ]),
                Path::new("/x"),
                true
            )
            .is_err()
        );
        assert!(strict(&json!([{ "result":"pass","findings":[] }])).is_ok());
        assert!(strict(&json!([])).is_err())
    }
}
