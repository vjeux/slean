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
    }
    let argv = ["-DmaxHeartbeats=4096", "A.lean"].map(String::from);
    assert_eq!(declined(&argv, &dir), None);
}
