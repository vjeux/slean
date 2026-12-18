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
    assert_eq!(declined(&argv("plain.json"), &dir), None);
    assert!(declined(&argv("plugin.json"), &dir).is_some_and(|w| w.contains("plugins")));
    assert!(declined(&argv("dynlib.json"), &dir).is_some_and(|w| w.contains("dynlibs")));
    let eq = vec![format!("--setup={}", dir.join("plugin.json").display())];
    assert!(declined(&eq, &dir).is_some());
    assert!(declined(&argv("missing.json"), &dir).is_some());
    assert!(declined(&["--plugin=/p/libP.so".to_string()], &dir).is_some());
    assert_eq!(declined(&["A.lean".to_string()], &dir), None);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 031 FR66: a request's imports are its setup file's `importArts` (every module it imports
/// outside the toolchain's own), and a worker runs it only when it imports every module an earlier
/// run imported (whose initializers ran in the process); a worker that ran nothing runs anything,
/// and a run with unknown imports (no setup file) leaves only a restart for the next.
#[test]
fn a_worker_runs_only_requests_importing_what_it_imported() {
    use std::collections::BTreeSet;
    use worker_decline::{Imported, import_closure};
    let dir = std::env::temp_dir().join(format!("slean-worker-imports-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let setup = |name: &str, mods: &[&str]| {
        let arts: serde_json::Map<String, serde_json::Value> = mods
            .iter()
            .map(|m| (m.to_string(), serde_json::json!([["a.olean"], ["a.ir"]])))
            .collect();
        let json =
            serde_json::json!({"name": name, "importArts": arts, "plugins": [], "dynlibs": []});
        std::fs::write(dir.join(format!("{name}.json")), json.to_string()).unwrap();
        vec![
            format!("{name}.lean"),
            "--setup".to_string(),
            format!("{name}.json"),
        ]
    };
    let set = |mods: &[&str]| mods.iter().map(|m| m.to_string()).collect::<BTreeSet<_>>();
    let a = setup("A", &["Mathlib.Order.Basic", "Mathlib.Tactic.SetLike"]);
    let b = setup("B", &["Mathlib.Order.Basic"]);
    let c = setup(
        "C",
        &["Mathlib.Order.Basic", "Mathlib.Tactic.SetLike", "Aesop"],
    );
    assert_eq!(
        import_closure(&a, &dir),
        Some(set(&["Mathlib.Order.Basic", "Mathlib.Tactic.SetLike"]))
    );
    assert_eq!(import_closure(&["A.lean".to_string()], &dir), None);
    let mut w = Imported::default();
    assert!(w.admits(import_closure(&a, &dir).as_ref()));
    w.record(import_closure(&a, &dir));
    // B lacks Mathlib.Tactic.SetLike, whose initializer declared a rule set in the process.
    assert!(!w.admits(import_closure(&b, &dir).as_ref()));
    assert!(w.admits(import_closure(&c, &dir).as_ref()));
    assert!(!w.admits(None));
    let mut fresh = Imported::default();
    assert!(fresh.admits(None));
    fresh.record(None);
    assert!(!fresh.admits(import_closure(&c, &dir).as_ref()));
    let _ = std::fs::remove_dir_all(&dir);
}
