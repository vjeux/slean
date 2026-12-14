//! A real CLI invocation with the network deliberately unavailable. A valid local file and a hash
//! must never turn a missing public GET into a passing receipt.
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf, process::Command};
#[test]
fn cli_writes_content_bound_failure_receipt() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("receipt-fixture-{}", std::process::id()));
    let chapter = root.join("chapters/ch");
    fs::create_dir_all(&chapter).unwrap();
    let md = "# Example\n\nA link to [file][id].\n\n## Sources\n\n- [file][id]\n- `unlinked.rs`\n\n[id]: https://github.com/vjeux/slean/blob/2eeb24446/crates/slean-rt-core/src/alloc.rs#L171-L186\n";
    fs::write(chapter.join("index.md"), md).unwrap();
    let receipt = root.join("receipt.json");
    let result = Command::new(env!("CARGO_BIN_EXE_book-links"))
        .env_remove("https_proxy")
        .env_remove("HTTPS_PROXY")
        .args(["--chapter", "ch", "--source-dir", "ch", "--root"])
        .arg(&root)
        .arg("--output")
        .arg(&receipt)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1), "{:?}", result);
    let r: Value = serde_json::from_slice(&fs::read(receipt).unwrap()).unwrap();
    assert_eq!(r["schema"], 1);
    assert_eq!(r["status"], "fail");
    assert_eq!(r["chapter"], "ch");
    assert_eq!(
        r["source_hashes"]["index"],
        format!("{:x}", Sha256::digest(md))
    );
    assert_eq!(r["occurrences"], 2);
    assert_eq!(r["unique_urls"], 1);
    assert_eq!(r["links"][0]["line"], 3);
    assert_eq!(r["links"][1]["section"], "Example / Sources");
    assert_eq!(r["issues"][0]["line"], 8);
    assert_eq!(r["url_checks"][0]["web"]["status"], "unverified");
    assert!(r["url_checks"][0]["web"]["final_status"].is_null());
    fs::remove_dir_all(root).unwrap();
}
