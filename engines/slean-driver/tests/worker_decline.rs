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

/// spec 014 FR31: a run with a limit on its process's memory (`lean -M`, in every form `lean` takes)
/// gets a process of its own: a worker holds other runs' memory, and one limit for all of them.
#[test]
fn a_run_with_a_memory_limit_is_declined() {
    let dir = std::env::temp_dir();
    let forms: [&[&str]; 6] = [
        &["-M", "4096"],
        &["-M4096"],
        &["--memory=4096"],
        &["--memory", "4096"],
        &["-Dmax_memory=4096"],
        &["-D", "max_memory=4096"],
    ];
    for f in forms {
        let argv: Vec<String> = f.iter().chain(&["A.lean"]).map(|a| a.to_string()).collect();
        assert!(declined(&argv, &dir).is_some(), "{f:?}");
        assert!(worker_decline::served(&argv, &dir).is_err(), "{f:?}");
    }
    let argv = ["-DmaxHeartbeats=4096", "A.lean"].map(String::from);
    assert_eq!(declined(&argv, &dir), None);
}

/// spec 043 FR8: the session server declines a run that loads or saves a snapshot (it loads no
/// AOT library to relocate the snapshot's closures against); a lake worker's sessions take it
/// (`xtask incr-check`'s sessions pass loads snapshots in one worker at once).
#[test]
fn snapshot_runs_are_declined_by_the_session_server() {
    let dir = std::env::temp_dir();
    for a in ["--incr-load=/s/A.snap", "--incr-save=/s/A.snap"] {
        let argv = vec!["A.lean".to_string(), a.to_string()];
        assert!(
            worker_decline::served(&argv, &dir).is_err_and(|w| w.contains("AOT library")),
            "{a}"
        );
        assert_eq!(declined(&argv, &dir), None, "{a}");
    }
}

/// spec 044 FR23: the session server serves a language server's worker (`--worker`) and a run
/// loading no native code, and declines a run loading plugins or dynamic libraries (on its command
/// line or through its setup file), an option that changes the process otherwise and a setup file
/// that cannot be read.
#[test]
fn the_session_server_serves_workers_and_runs_without_native_code() {
    use worker_decline::served;
    let dir = std::env::temp_dir().join(format!("slean-session-native-{}", std::process::id()));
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
    assert_eq!(served(&argv("plain.json"), &dir), Ok(()));
    assert!(served(&argv("plugin.json"), &dir).is_err());
    assert!(served(&argv("dynlib.json"), &dir).is_err());
    assert!(served(&argv("missing.json"), &dir).is_err());
    let s = |v: &[&str]| v.iter().map(|a| a.to_string()).collect::<Vec<_>>();
    assert!(served(&s(&["--plugin=/p/libP.so", "A.lean"]), &dir).is_err());
    assert!(served(&s(&["--load-dynlib", "/p/libD.so", "A.lean"]), &dir).is_err());
    assert_eq!(served(&s(&["A.lean"]), &dir), Ok(()));
    assert_eq!(served(&s(&["--worker", "file:///A.lean"]), &dir), Ok(()));
    assert!(served(&s(&["--server", "A.lean"]), &dir).is_err());
    assert!(served(&s(&["--tstack=100", "A.lean"]), &dir).is_err());
    assert!(served(&s(&["-e", "A.lean"]), &dir).is_err());
    assert!(served(&s(&["--exitOnPanic", "A.lean"]), &dir).is_err());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 031 FR66: a request's imports are its setup file's `importArts` (every module it imports
/// outside the toolchain's own), what the worker holds against the modules whose initializers ran in
/// it (slean-lean's `an_import_lacking_an_initialized_module_is_told_which`); a request without a
/// setup file has unknown imports.
#[test]
fn a_requests_imports_are_its_setup_files_import_arts() {
    use std::collections::BTreeSet;
    use worker_decline::import_closure;
    let dir = std::env::temp_dir().join(format!("slean-worker-imports-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mods = ["Mathlib.Order.Basic", "Mathlib.Tactic.SetLike"];
    let arts: serde_json::Map<String, serde_json::Value> = mods
        .iter()
        .map(|m| (m.to_string(), serde_json::json!([["a.olean"], ["a.ir"]])))
        .collect();
    let json = serde_json::json!({"name": "A", "importArts": arts, "plugins": [], "dynlibs": []});
    std::fs::write(dir.join("A.json"), json.to_string()).unwrap();
    let a = vec![
        "A.lean".to_string(),
        "--setup".to_string(),
        "A.json".to_string(),
    ];
    assert_eq!(
        import_closure(&a, &dir),
        Some(mods.iter().map(|m| m.to_string()).collect::<BTreeSet<_>>())
    );
    assert_eq!(import_closure(&["A.lean".to_string()], &dir), None);
    let _ = std::fs::remove_dir_all(&dir);
}
