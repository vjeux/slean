//! A stand-in for Lake's side of the loader bridge (lean-patches/0071), for slean-build's tests
//! of `lake::offer` (tests/lake_offer.rs): `--slean-describe=<dir>` then one of
//! - `describe <root>`: writes a description of the workspace at `<root>` (its `lakefile.toml`
//!   as the configuration) and waits for the verdict: `native` exits with 254; otherwise it
//!   prints `lake ran` and exits with 7, as Lake would after running the command;
//! - `exit <code>`: exits without describing, as Lake does for a workspace it does not describe.

#![forbid(unsafe_code)]

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let dir = args
        .first()
        .and_then(|a| a.strip_prefix("--slean-describe="))
        .expect("--slean-describe=<dir> first");
    let dir = std::path::Path::new(dir);
    match args.get(1).map(String::as_str) {
        Some("exit") => std::process::exit(args[2].parse().unwrap()),
        Some("describe") => {
            let root = std::path::Path::new(&args[2]);
            let toml = std::fs::read_to_string(root.join("lakefile.toml")).unwrap();
            let desc = serde_json::json!({
                "root": root,
                "packages": [{"dir": root, "configFile": root.join("lakefile.lean"), "toml": toml}],
                "header": null,
            });
            std::fs::write(dir.join("workspace.json.tmp"), desc.to_string()).unwrap();
            std::fs::rename(dir.join("workspace.json.tmp"), dir.join("workspace.json")).unwrap();
            let verdict = dir.join("verdict");
            for _ in 0..60_000 {
                if let Ok(v) = std::fs::read_to_string(&verdict) {
                    if v == "native" {
                        std::process::exit(254);
                    }
                    println!("lake ran");
                    std::process::exit(7);
                }
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            std::process::exit(9);
        }
        _ => std::process::exit(2),
    }
}
