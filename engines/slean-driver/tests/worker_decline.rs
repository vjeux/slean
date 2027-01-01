//! spec 031 FR66: the requests `lean --lake-worker` declines. The module is included on its own
//! (std and serde_json only), so this test needs no Lean runtime.

#[path = "../src/worker_decline.rs"]
mod worker_decline;

use worker_decline::declined;

/// spec 031 FR66: a module whose setup file loads plugins or dynamic libraries (as Lake passes
/// them), like one whose command line does, is declined, and so is one whose setup file cannot
/// be read; one whose setup loads none runs.
#[test]
fn setup_files_loading_plugins_or_dynlibs_are_declined() {
    let dir = std::env::temp_dir().join(format!("slean-worker-setup-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, json: &str| std::fs::write(dir.join(name), json).unwrap();
    write(
        "plain.json",
        r#"{"name": "A", "dynlibs": [], "plugins": []}"#,
    );
    write(
        "plugin.json",
        r#"{"name": "A", "dynlibs": [], "plugins": [{"path": "/p/libP.so"}]}"#,
    );
    write(
        "dynlib.json",
        r#"{"name": "A", "dynlibs": ["/p/libD.so"], "plugins": []}"#,
    );
    let argv = |setup: &str| -> Vec<String> {
        ["A.lean", "-o", "A.olean", "--setup", setup]
            .map(String::from)
            .to_vec()
    };
    assert_eq!(declined(&argv("plain.json"), &dir, None), None);
    assert!(declined(&argv("plugin.json"), &dir, None).is_some_and(|w| w.contains("plugins")));
    assert!(declined(&argv("dynlib.json"), &dir, None).is_some_and(|w| w.contains("dynlibs")));
    let eq = vec![format!("--setup={}", dir.join("plugin.json").display())];
    assert!(declined(&eq, &dir, None).is_some());
    assert!(declined(&argv("missing.json"), &dir, None).is_some());
    assert!(declined(&["--plugin=/p/libP.so".to_string()], &dir, None).is_some());
    assert_eq!(declined(&["A.lean".to_string()], &dir, None), None);
    // (spec 017 FR102: what Lake gives in memory counts, whether a file has the name or not)
    let plain = r#"{"name": "A", "dynlibs": [], "plugins": []}"#;
    let given = |setup, json| declined(&argv(setup), &dir, Some(json));
    for setup in ["missing.json", "plugin.json"] {
        assert_eq!(given(setup, plain), None);
        for (json, what) in [
            (r#"{"dynlibs": ["/p/libD.so"]}"#, "dynlibs"),
            (r#"{"plugins": [{"path": "/p/libP.so"}]}"#, "plugins"),
            ("{", "cannot be read"),
        ] {
            assert!(given(setup, json).is_some_and(|w| w.contains(what)));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
