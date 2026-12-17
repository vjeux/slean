//! `cargo xtask bench-summary --dir <results>`: a benchmark run's summary.json from its result
//! files and manifest (slean_oracle::bench; spec 004 FR40 and FR42): best runs without disk
//! reads, fast paths proven engaged in every timed run, totals computed from the data.

use crate::util::{Args, repo_root};

pub const USAGE: &str = "  bench-summary --dir DIR [--check]
      Write DIR/summary.json from DIR/manifest.json and the lean-bench runner files and logs it
      names (spec 004): each program's best run among those without major page faults, whether
      the fast paths it relies on engaged in every timed run (else it is not counted), and the
      totals per run, configuration and group, also over the programs every configuration
      counts. --check compares with the committed summary.json instead of writing it.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["dir"])?;
    args.check(&["dir", "check"])?;
    let dir = args
        .value("dir")
        .map(std::path::PathBuf::from)
        .ok_or("--dir DIR is required")?;
    let dir = if dir.is_absolute() {
        dir
    } else {
        repo_root().join(dir)
    };
    let summary = slean_oracle::bench::summarize(&dir)?;
    let text = serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())? + "\n";
    // The totals, readable.
    if let Some(totals) = summary["totals"].as_object() {
        for (key, groups) in totals {
            let parts: Vec<String> = groups
                .as_object()
                .into_iter()
                .flatten()
                .map(|(g, t)| {
                    let left = t["left_out"].as_array().map(|a| a.len()).unwrap_or(0);
                    format!(
                        "{g} {:.2} s ({} programs{}; common {:.2} s over {})",
                        t["seconds"].as_f64().unwrap_or(0.0),
                        t["programs"],
                        if left > 0 {
                            format!(", {left} not counted")
                        } else {
                            String::new()
                        },
                        t["common_seconds"].as_f64().unwrap_or(0.0),
                        t["common_programs"]
                    )
                })
                .collect();
            println!("{key}: {}", parts.join("; "));
        }
    }
    for r in summary["rows"].as_array().into_iter().flatten() {
        if let Some(why) = r["not_counted"].as_str() {
            println!(
                "not counted: {} {} {}: {why}",
                r["run"].as_str().unwrap_or(""),
                r["config"].as_str().unwrap_or(""),
                r["program"].as_str().unwrap_or("")
            );
        }
    }
    let path = dir.join("summary.json");
    if args.has("check") {
        let old = std::fs::read_to_string(&path).unwrap_or_default();
        return if old == text {
            println!("{}: up to date", path.display());
            Ok(())
        } else {
            Err(format!(
                "{} differs from what the result files give: run `cargo xtask bench-summary --dir {}`",
                path.display(),
                dir.display()
            ))
        };
    }
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    println!("wrote {}", path.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR44: committed results carry their raw data, a manifest and a summary, and no
    /// hostname or home path anywhere under perf/.
    #[test]
    fn perf_results_carry_raw_data_and_no_hostnames() {
        let perf = repo_root().join("perf");
        let mut files = vec![];
        crate::util::walk(&perf, &mut files);
        assert!(!files.is_empty(), "no perf/ results");
        let mut bad = vec![];
        for f in &files {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            for needle in crate::lander::INTERNAL_NEEDLES {
                if text.contains(needle) {
                    bad.push(format!("{}: contains {needle:?}", f.display()));
                }
            }
            // A home path in its short form (`~/work/…`); the tools' own dot directories
            // (`~/.cache/slean-oracle/…`, named in reports) are no one's.
            if text
                .match_indices("~/")
                .any(|(i, _)| !text[i + 2..].starts_with('.'))
            {
                bad.push(format!("{}: contains a home path (~/…)", f.display()));
            }
        }
        assert!(bad.is_empty(), "{bad:#?}");
        let Ok(dirs) = std::fs::read_dir(perf.join("lean-bench")) else {
            return;
        };
        for d in dirs.flatten().filter(|d| d.path().is_dir()) {
            for need in ["raw", "manifest.json", "summary.json", "README.md"] {
                assert!(
                    d.path().join(need).exists(),
                    "{}: no {need}",
                    d.path().display()
                );
            }
        }
    }
}
