use serde_json::{Value, json};
use std::{fs, path::PathBuf, process::Command};

/// Explicit CLI config, not Markdown front matter: one old blob/anchor may be proven, another
/// range in that very same blob may not. The allowed one still fails closed without public GET.
#[test]
#[ignore = "reads existing full local slean Git history, no network"]
fn exact_historical_exception_is_narrow() {
    const OLD: &str = "a8178fa7e78b1b86f227162812aec44ab012a1a6";
    const NEW: &str = "68faf6b6eca05de6ffb569ba77684a3ee4750f54";
    const STOCK: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
    let old =
        format!("https://github.com/vjeux/slean/blob/{OLD}/crates/slean-rt/src/alloc.rs#L1-L12");
    let other = old.replace("L1-L12", "L2-L12");
    let now =
        format!("https://github.com/vjeux/slean/blob/{NEW}/crates/slean-rt-core/src/alloc.rs#L1");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("historic-review-fixture-{}", std::process::id()));
    let dir = root.join("chapters/c");
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("index.md"),
        format!("## Sources\n\n- [present]({now})\n- [then]({old})\n- [other]({other})\n"),
    )
    .unwrap();
    let allow = root.join("reviewer.json");
    fs::write(&allow,serde_json::to_vec(&json!({"schema":1,"chapter":"c","entries":[{"url":old,"revision":OLD,"reason":"Original allocator comparison"}]})).unwrap()).unwrap();
    let rec = root.join("output.json");
    let result = Command::new(env!("CARGO_BIN_EXE_book-links"))
        .env_remove("https_proxy")
        .env_remove("HTTPS_PROXY")
        .args([
            "--chapter",
            "c",
            "--source-dir",
            "c",
            "--slean-pin",
            NEW,
            "--lean-pin",
            STOCK,
            "--history-allowlist",
        ])
        .arg(allow)
        .arg("--root")
        .arg(&root)
        .arg("--output")
        .arg(&rec)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let receipt: Value = serde_json::from_slice(&fs::read(rec).unwrap()).unwrap();
    assert_eq!(receipt["slean_pin"], NEW);
    assert_eq!(receipt["lean_pin"], STOCK);
    assert_eq!(
        receipt["reviewer_policy"]["allowlist_sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    let check = |url: &str| {
        receipt["url_checks"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["destination"] == url)
            .unwrap()
    };
    assert_eq!(check(&old)["local_evidence"]["commit"], OLD);
    assert_eq!(check(&old)["local_evidence"]["pin"], NEW);
    assert_eq!(check(&old)["local_evidence"]["lines"], json!([1, 12]));
    assert_eq!(check(&old)["status"], "unverified");
    assert!(check(&other)["local_evidence"].is_null());
    assert_eq!(check(&other)["status"], "fail");
    assert_eq!(check(&now)["local_evidence"]["commit"], NEW);
    assert!(check(&now)["local_evidence"]["historical_justification"].is_null());
    assert_eq!(receipt["status"], "fail");
    fs::remove_dir_all(root).unwrap();
}
