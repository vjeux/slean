//! spec 004 FR87: `cargo xtask lints`: what rustc warns about, and what clippy holds for wrong or suspicious, anywhere in the
//! workspace. Every one of them is an error here. (Clippy's other groups are about style, speed and habit: 2,577 of them
//! on Dec 23, and none said that something was wrong.)

use std::path::Path;
use std::process::Command;

pub const USAGE: &str = "  lints
      The workspace without a warning of rustc's or of cargo's, and without one of clippy's groups `correctness` and
      `suspicious` (spec 004 FR87), each named with its place. One that's meant to be so says it where it is:
      `#[allow(LINT)]` with the reason beside it. It needs clippy (`rustup component add clippy`).
";

/// What clippy looks for: these two of its groups, and nothing else of its.
const GROUPS: [&str; 6] = [
    "-A",
    "clippy::all",
    "-W",
    "clippy::correctness",
    "-W",
    "clippy::suspicious",
];

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    if let Some(a) = args.next() {
        return Err(format!("unknown argument {a}\n{USAGE}"));
    }
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    println!(
        "lints: ok, by {}",
        check(&crate::util::repo_root(), &cargo)?
    );
    Ok(())
}

/// An error that names each warning, and where it is; which clippy looked otherwise.
fn check(root: &Path, cargo: &str) -> Result<String, String> {
    let run = |args: &[&str]| {
        let out = Command::new(cargo).args(args).current_dir(root).output();
        out.map_err(|e| format!("{cargo}: {e}"))
    };
    let version = run(&["clippy", "--version"])?;
    if !version.status.success() {
        return Err(format!("lints: no clippy\n{USAGE}"));
    }
    let mut args = vec!["clippy", "--workspace", "--all-targets", "--keep-going"];
    args.extend(["--message-format=json", "--"]);
    args.extend(GROUPS);
    let out = run(&args)?;
    let said = String::from_utf8_lossy(&out.stderr);
    let mut found = of_rustc(&String::from_utf8_lossy(&out.stdout));
    found.extend(of_cargo(&said));
    if found.is_empty() && !out.status.success() {
        found.extend(said.lines().rev().take(8).map(str::to_string));
        found.reverse();
    }
    if found.is_empty() {
        return Ok(String::from_utf8_lossy(&version.stdout).trim().to_string());
    }
    Err(format!("lints: {}:\n  {}", found.len(), found.join("\n  ")))
}

/// The errors and warnings in what cargo says of a build in JSON, each once, though a crate is built for itself and for its
/// tests: where, what and by which lint.
fn of_rustc(json: &str) -> Vec<String> {
    let mut out = std::collections::BTreeSet::new();
    for line in json.lines() {
        let Ok(said) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        let message = &said["message"];
        if said["reason"] != "compiler-message" {
            continue;
        }
        let spans = message["spans"].as_array().map_or(&[][..], Vec::as_slice);
        // (what has no place is a count of the others)
        let Some(at) = spans.iter().find(|s| s["is_primary"] == true) else {
            continue;
        };
        out.insert(format!(
            "{}:{}: {} ({})",
            at["file_name"].as_str().unwrap_or("?"),
            at["line_start"],
            message["message"].as_str().unwrap_or("?"),
            message["code"]["code"].as_str().unwrap_or("rustc")
        ));
    }
    out.into_iter().collect()
}

/// The warnings of cargo's own, which it writes as text: about a manifest, as a dependency that nothing uses.
fn of_cargo(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let warnings = lines.iter().enumerate().filter_map(|(i, l)| {
        let what = l.strip_prefix("warning: ")?;
        let at = lines.get(i + 1)?.trim_start().strip_prefix("--> ")?;
        Some(format!("{at}: {what} (cargo)"))
    });
    warnings.collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR87: a warning is named once with its place and its lint, though two builds of a crate say it, and so is
    /// an error; a count of them, and what isn't about code, are none.
    #[test]
    fn a_warning_is_named_once_with_its_place() {
        let said = |level: &str, line: u32, code: &str| {
            let code = match code {
                "" => serde_json::Value::Null,
                code => serde_json::json!({ "code": code }),
            };
            let span = serde_json::json!({"is_primary": true, "file_name": "a/src/lib.rs", "line_start": line});
            let message = serde_json::json!({"message": "a thing", "level": level, "code": code, "spans": [span]});
            serde_json::json!({"reason": "compiler-message", "message": message}).to_string()
        };
        let count = serde_json::json!({"reason": "compiler-message", "message": {"message": "2 warnings emitted",
            "level": "warning", "code": null, "spans": []}});
        let json = [
            said("warning", 3, "dead_code"),
            said("warning", 3, "dead_code"),
            said("error", 9, ""),
            count.to_string(),
            serde_json::json!({"reason": "build-finished", "success": false}).to_string(),
        ];
        assert_eq!(
            of_rustc(&json.join("\n")),
            [
                "a/src/lib.rs:3: a thing (dead_code)",
                "a/src/lib.rs:9: a thing (rustc)"
            ]
        );
    }

    /// spec 004 FR87: cargo's own warnings are named too; what it says of a crate's build is only a count of rustc's.
    #[test]
    fn a_dependency_that_nothing_uses_is_named() {
        let text = "warning: unused dependency `b`\n  --> a/Cargo.toml:20:1\n   |\n20 | b = \"1\"\nwarning: `a` (manifest) \
                    generated 1 warning\n    Finished `dev` profile\n";
        assert_eq!(
            of_cargo(text),
            ["a/Cargo.toml:20:1: unused dependency `b` (cargo)"]
        );
    }
}
