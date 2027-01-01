//! spec 031 FR66: the requests `lean --lake-worker` declines. The module is included on its own
//! (std and serde_json only), so this test needs no Lean runtime.

#[path = "../src/worker_decline.rs"]
mod worker_decline;

use worker_decline::{declined, loads};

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

/// spec 031 FR66, spec 017 FR102: what a setup loads stays in the process, whether Lake gives it in memory or its file says it; what a run loads in memory ends with that (spec 015 FR77).
#[test]
fn what_a_setup_loads_stays() {
    let list = format!("/p/libP.{}", slean_base::natives::LOAD_LIST);
    let (list, none) = (&*list, [""; 0]);
    assert_eq!(loads(none, none), None);
    assert_eq!(loads([list], [list, list]), None);
    let why = |plugins: &[&str], dynlibs: &[&str]| loads(plugins, dynlibs).expect("it stays");
    assert!(why(&[list, "/p/libP.so"], &[]).contains("plugins"));
    assert!(why(&[list], &["/p/libD.so", list]).contains("dynlibs"));
    // (what's no path in a file)
    assert!(why(&[""], &[]).contains("plugins"));
}
