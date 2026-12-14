use super::*;
#[test]
fn valid_local_diagram_and_inert_vocabulary() {
    let h = "<svg aria-labelledby='t'><title id='t'>Cell</title><defs><pattern id='pat'></pattern></defs><rect width='8' height='8' fill='url(#pat)'></rect></svg>";
    frame::validate(h).unwrap();
    for h in [
        "<svg><canvas></canvas></svg>",
        "<svg><rect fill='url(#missing)'></rect></svg>",
        "<svg><use href='other.svg'></use></svg>",
        "<svg><rect style='position:fixed'></rect></svg>",
        "<div>no diagram</div>",
        "<svg><g role='button'></g></svg>",
    ] {
        assert!(frame::validate(h).is_err(), "accepted {h}");
    }
}
#[test]
fn path_guards_and_duplicate_inventory() {
    assert!(output(Path::new("tmp/../first-frames")).is_err());
    let mut p:Page=serde_json::from_value(json!({"key":"77-example/index","href":"77-example/index.html","title":"Title","slug":"index","chapter":77,"chapter_id":"77-example","figures":[{"id":"77.1"}],"sha256":"b".repeat(64)})).unwrap();
    p.validate().unwrap();
    for id in ["17.1", "77.01", "77.0", "77.2/old"] {
        p.figures[0]["id"] = json!(id);
        assert!(p.validate().is_err());
    }
    p.figures.clear();
    p.slug = "../index".into();
    assert!(p.validate().is_err());
}
#[test]
fn stale_hashes_and_receipts() {
    let h = b"<article>book</article>";
    let d = json!({"bytes":h.len(),"sha256":sha(h)});
    assert!(check_bytes(h, &d).is_ok());
    assert!(check_bytes(b"<article>Book</article>", &d).is_err());
    let frames = Files::from([
        ("fallback.css".into(), vec![]),
        ("77.1-390.html".into(), h.to_vec()),
    ]);
    let digest = sha(b"chapter inputs");
    let receipt = verification_receipt("77-example", &digest, &frames).unwrap();
    assert_eq!(receipt["files"]["77.1-390.html"], sha(h));
    assert_ne!(
        verification_receipt("77-example", &sha(b"other input"), &frames).unwrap(),
        receipt
    );
    assert!(verification_receipt("77-example", "", &frames).is_err());
}
#[test]
fn cannot_replace_unrelated_directory() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("foreign-output-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("unrelated.md"), "author text").unwrap();
    assert!(install(&dir, Files::new(), &json!({})).is_err());
    assert_eq!(
        fs::read_to_string(dir.join("unrelated.md")).unwrap(),
        "author text"
    );
    fs::remove_dir_all(dir).unwrap();
}
