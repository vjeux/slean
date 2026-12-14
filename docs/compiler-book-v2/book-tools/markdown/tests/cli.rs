//! Process boundary smoke test, isolated entirely within this crate. No real
//! chapter record is added to the book, and no unlisted draft is touched.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};
#[test]
fn binary_generates_and_checks_one_manifest() -> Result<(), Box<dyn std::error::Error>> {
    let parent = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/fixture-books");
    fs::create_dir_all(&parent)?;
    let t = tempfile::tempdir_in(parent)?;
    let root = t.path();
    let out = root.join("fragments");
    let approval = root.join("book-tools/approved/07-execution.json");
    for d in ["book-tools/approved", "chapters/07-compiler", "review"] {
        fs::create_dir_all(root.join(d))?;
    }
    fs::write(
        root.join("review/test.md"),
        "Synthetic fixture; never a release approval.",
    )?;
    fs::write(root.join("review/test.json"), b"{}")?;
    let src = "# A `run`\n\n## Compiler\n\n[Self](../07-compiler/index.html#compiler).\n";
    fs::write(root.join("chapters/07-compiler/index.md"), src)?;
    fs::write(root.join("chapters/07-compiler/draft.md"), "not reviewed")?;
    fs::write(
        &approval,
        serde_json::to_vec(
            &json!({"id":"07-execution","chapter":7,"source_dir":"07-compiler","verdict":"PASS","pages":[{"slug":"index","sha256":format!("{:x}",Sha256::digest(src.as_bytes()))}],"review":"review/test.md","sources_receipt":"review/test.json"}),
        )?,
    )?;
    let cmd = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_book-markdown"));
        c.current_dir(root)
            .arg("--out")
            .arg(&out)
            .arg("--manifest")
            .arg(&approval);
        c
    };
    let build = cmd().output()?;
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(cmd().arg("--check").output()?.status.success());
    let chapter: Value = serde_json::from_slice(&fs::read(out.join("chapter.json"))?)?;
    assert_eq!(chapter["pages"][0]["title"], "A run");
    assert_eq!(fs::read_dir(&out)?.count(), 4);
    assert!(!out.join("draft.body.html").exists());
    fs::write(
        out.join("draft.body.html"),
        "stale previously rendered page",
    )?;
    assert!(!cmd().output()?.status.success());
    Ok(())
}
