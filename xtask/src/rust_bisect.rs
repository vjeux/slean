//! `cargo xtask oracle <corpus> --rust-bisect`: which Rust ports break the selected items (spec
//! 040 FR21). The items failing with every port on are run with every port off (still failing:
//! not a port), then with only groups of the switchable ports on (`SLEAN_RUST=<group>`); a
//! group under which an item fails is split again, down to single modules. Every configuration
//! of a level runs concurrently, as separate oracle runs. Last, every port but the culprits
//! must make the items pass: what still fails needs ports together, which the search by groups
//! alone cannot name.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// A configuration to run: the ports switched on and the items to run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub on: Vec<String>,
    pub items: Vec<String>,
}

/// A port that breaks items alone (over every other port off).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Culprit {
    pub module: String,
    pub breaks: Vec<String>,
}

/// `group` in at most `parts` contiguous chunks of near-equal sizes.
pub fn split(group: &[String], parts: usize) -> Vec<Vec<String>> {
    let parts = parts.clamp(1, group.len().max(1));
    let (q, r) = (group.len() / parts, group.len() % parts);
    let mut out = vec![];
    let mut i = 0;
    for p in 0..parts {
        let n = q + usize::from(p < r);
        if n > 0 {
            out.push(group[i..i + n].to_vec());
        }
        i += n;
    }
    out
}

/// The search by groups: `run` maps configurations to the items failing under each, in order.
pub fn search(
    candidates: &[String],
    items: &[String],
    fanout: usize,
    run: &mut dyn FnMut(&[Config]) -> Result<Vec<BTreeSet<String>>, String>,
) -> Result<Vec<Culprit>, String> {
    let mut culprits = vec![];
    let mut frontier = vec![Config {
        on: candidates.to_vec(),
        items: items.to_vec(),
    }];
    while !frontier.is_empty() {
        let mut configs = vec![];
        for c in &frontier {
            for chunk in split(&c.on, fanout) {
                configs.push(Config {
                    on: chunk,
                    items: c.items.clone(),
                });
            }
        }
        let failing = run(&configs)?;
        frontier.clear();
        for (c, f) in configs.into_iter().zip(failing) {
            let breaks: Vec<String> = c.items.iter().filter(|i| f.contains(*i)).cloned().collect();
            if breaks.is_empty() {
                continue;
            }
            if c.on.len() == 1 {
                culprits.push(Culprit {
                    module: c.on[0].clone(),
                    breaks,
                });
            } else {
                frontier.push(Config {
                    on: c.on,
                    items: breaks,
                });
            }
        }
    }
    culprits.sort_by(|a, b| a.module.cmp(&b.module));
    Ok(culprits)
}

/// A culprit's confirmation in the full build (every port on but the other culprits): the items
/// it breaks there (`confirmed`), and those passing there (`unconfirmed`: it breaks them only with
/// the other ports off; in the full build another culprit is the cause).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Confirmation {
    pub module: String,
    pub confirmed: Vec<String>,
    pub unconfirmed: Vec<String>,
}

/// spec 040 FR21: each culprit found alone is checked in the full build, every port on but the
/// other culprits (tactics, Dec 10: Omega.Core broke Mathlib.Data.List.Lex alone, but with every
/// port on but IndPredBelow and BuiltinNotation, Omega.Core on, the module passed).
pub fn confirm(
    modules: &[String],
    culprits: &[Culprit],
    run: &mut dyn FnMut(&[Config]) -> Result<Vec<BTreeSet<String>>, String>,
) -> Result<Vec<Confirmation>, String> {
    let configs: Vec<Config> = culprits
        .iter()
        .map(|c| Config {
            on: modules
                .iter()
                .filter(|m| **m == c.module || !culprits.iter().any(|o| o.module == **m))
                .cloned()
                .collect(),
            items: c.breaks.clone(),
        })
        .collect();
    let failing = run(&configs)?;
    Ok(culprits
        .iter()
        .zip(failing)
        .map(|(c, f)| Confirmation {
            module: c.module.clone(),
            confirmed: c
                .breaks
                .iter()
                .filter(|i| f.contains(*i))
                .cloned()
                .collect(),
            unconfirmed: c
                .breaks
                .iter()
                .filter(|i| !f.contains(*i))
                .cloned()
                .collect(),
        })
        .collect())
}

/// One oracle run per configuration, at most `parallel` at a time, each writing its report to
/// `dir`: the items that did not pass under each, only among the configuration's items when
/// `wanted` (they are then exact item ids; otherwise filters).
pub fn run_configs(
    xtask: &Path,
    corpus: &str,
    slean: &Path,
    configs: &[Config],
    parallel: usize,
    jobs: usize,
    dir: &Path,
    wanted: bool,
) -> Result<Vec<BTreeSet<String>>, String> {
    std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let mut out: Vec<Option<Result<BTreeSet<String>, String>>> = vec![None; configs.len()];
    for (wave, chunk) in configs.chunks(parallel.max(1)).enumerate() {
        let results: Vec<Result<BTreeSet<String>, String>> = std::thread::scope(|s| {
            let handles: Vec<_> = chunk
                .iter()
                .enumerate()
                .map(|(k, c)| {
                    let json: PathBuf = dir.join(format!("bisect-{wave}-{k}.json"));
                    s.spawn(move || run_one(xtask, corpus, slean, c, jobs, &json, wanted, k))
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err("a bisect run panicked".into()))
                })
                .collect()
        });
        for (k, r) in results.into_iter().enumerate() {
            out[wave * parallel.max(1) + k] = Some(r);
        }
    }
    out.into_iter()
        .map(|r| r.expect("every configuration ran"))
        .collect()
}

fn run_one(
    xtask: &Path,
    corpus: &str,
    slean: &Path,
    c: &Config,
    jobs: usize,
    json: &Path,
    wanted: bool,
    slot: usize,
) -> Result<BTreeSet<String>, String> {
    let _ = std::fs::remove_file(json);
    let mut cmd = std::process::Command::new(xtask);
    cmd.args(["oracle", corpus, "--slean"]).arg(slean);
    // spec 040 FR29: Lean's tests run in place, so the configurations of a wave each run in a
    // work directory of their own (slot k of the wave), sharing sources and caches.
    if corpus.starts_with("lean-tests") {
        let w = crate::oracle::isolated_work(&format!("slean-oracle-bisect-{slot}"))?;
        cmd.env("SLEAN_IMAGE_DIR", w.join("images"))
            .env("SLEAN_ORACLE_DIR", w);
    }
    for i in &c.items {
        cmd.args(["--filter", i]);
    }
    let rust = if c.on.is_empty() {
        "none".to_string()
    } else {
        c.on.join(",")
    };
    cmd.arg("--slean-env")
        .arg(format!("SLEAN_RUST={rust}"))
        .args([
            "-j",
            &jobs.to_string(),
            "--details",
            "0",
            "--no-latest",
            "--json",
        ])
        .arg(json)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let status = cmd
        .status()
        .map_err(|e| format!("{}: {e}", xtask.display()))?;
    let report = slean_oracle::report::Report::read(json).map_err(|e| {
        format!("a bisect run with SLEAN_RUST={rust} ({status}) wrote no report: {e}")
    })?;
    let items: BTreeSet<&str> = c.items.iter().map(String::as_str).collect();
    Ok(report
        .results
        .iter()
        .filter(|r| !wanted || items.contains(r.id.as_str()))
        .filter(|r| !matches!(r.status, slean_oracle::corpus::Status::Pass))
        .map(|r| r.id.clone())
        .collect())
}

/// `--rust-bisect`: the culprits for the items `filters` select that fail with every port on.
pub fn main(
    work: &Path,
    corpus: &str,
    slean: &Path,
    filters: &[String],
    jobs: usize,
    fanout: usize,
    parallel: usize,
) -> Result<(), String> {
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let dir = work.join("rust-bisect");
    let modules = slean_oracle::porting::switchable_modules(slean)?;
    let run = |configs: &[Config], wanted: bool| {
        run_configs(&xtask, corpus, slean, configs, parallel, jobs, &dir, wanted)
    };
    // Every port on: the failing items.
    let all = Config {
        on: modules.clone(),
        items: filters.to_vec(),
    };
    let failing: Vec<String> = run(std::slice::from_ref(&all), false)?
        .remove(0)
        .into_iter()
        .collect();
    println!(
        "rust-bisect: {} item(s) fail with every port on ({} switchable port(s))",
        failing.len(),
        modules.len()
    );
    if failing.is_empty() {
        return Ok(());
    }
    // Every port off: what still fails is not a port's.
    let off = run(
        &[Config {
            on: vec![],
            items: failing.clone(),
        }],
        true,
    )?
    .remove(0);
    for i in &off {
        println!("rust-bisect: {i} fails with every port off too: not a port");
    }
    let items: Vec<String> = failing.into_iter().filter(|i| !off.contains(i)).collect();
    if items.is_empty() {
        return Ok(());
    }
    let mut level = 0;
    let culprits = search(&modules, &items, fanout, &mut |configs| {
        level += 1;
        println!(
            "rust-bisect: level {level}: {} run(s) of groups alone",
            configs.len()
        );
        run(configs, true)
    })?;
    for c in &culprits {
        println!(
            "rust-bisect: culprit {} breaks {}",
            c.module,
            c.breaks.join(", ")
        );
    }
    // Each culprit in the full build: every port on but the other culprits.
    if !culprits.is_empty() {
        println!(
            "rust-bisect: confirming: {} run(s) of every port but the other culprits",
            culprits.len()
        );
        for c in confirm(&modules, &culprits, &mut |configs| run(configs, true))? {
            if c.unconfirmed.is_empty() {
                println!(
                    "rust-bisect: confirmed {}: with every port on but the other culprits, {} still fail",
                    c.module,
                    c.confirmed.join(", ")
                );
            } else {
                println!(
                    "rust-bisect: NOT confirmed {}: with every port on but the other culprits, {} pass (it breaks them only with the other ports off){}",
                    c.module,
                    c.unconfirmed.join(", "),
                    if c.confirmed.is_empty() {
                        String::new()
                    } else {
                        format!("; still failing: {}", c.confirmed.join(", "))
                    }
                );
            }
        }
    }
    // Every port but the culprits: what still fails needs ports together.
    let named: BTreeSet<&str> = culprits.iter().map(|c| c.module.as_str()).collect();
    let rest = Config {
        on: modules
            .iter()
            .filter(|m| !named.contains(m.as_str()))
            .cloned()
            .collect(),
        items: items.clone(),
    };
    let left = run(std::slice::from_ref(&rest), true)?.remove(0);
    if left.is_empty() {
        println!(
            "rust-bisect: every port but the {} culprit(s) passes all {} item(s)",
            culprits.len(),
            items.len()
        );
    } else {
        println!(
            "rust-bisect: with every port but the culprits, still failing (ports together): {}",
            left.into_iter().collect::<Vec<_>>().join(", ")
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR21: the search by groups names every port that breaks items alone, with the
    /// spec 040 FR21: a culprit found alone that breaks nothing in the full build (every port on
    /// but the other culprits) is reported unconfirmed (tactics, Dec 10: Omega.Core and
    /// Mathlib.Data.List.Lex, whose cause was IndPredBelow).
    #[test]
    fn culprits_are_confirmed_in_the_full_build() {
        let modules: Vec<String> = ["Omega", "IndPred", "Other"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let culprits = vec![
            Culprit {
                module: "IndPred".into(),
                breaks: vec!["lex".into()],
            },
            Culprit {
                module: "Omega".into(),
                breaks: vec!["lex".into()],
            },
        ];
        // lex fails when IndPred is on, or when Omega is on while Other is off.
        let mut runs = vec![];
        let out = confirm(&modules, &culprits, &mut |configs| {
            runs.extend(configs.iter().map(|c| c.on.clone()));
            Ok(configs
                .iter()
                .map(|c| {
                    let on = |m: &str| c.on.iter().any(|x| x == m);
                    let fails = on("IndPred") || (on("Omega") && !on("Other"));
                    c.items.iter().filter(|_| fails).cloned().collect()
                })
                .collect())
        })
        .unwrap();
        assert_eq!(
            runs,
            vec![
                vec!["IndPred".to_string(), "Other".into()],
                vec!["Omega".into(), "Other".into()]
            ]
        );
        assert_eq!(out[0].confirmed, vec!["lex".to_string()]);
        assert!(out[0].unconfirmed.is_empty());
        assert!(out[1].confirmed.is_empty());
        assert_eq!(out[1].unconfirmed, vec!["lex".to_string()]);
    }

    /// items each breaks, in a few levels of concurrent runs.
    #[test]
    fn the_rust_bisect_names_the_ports_that_break_items() {
        let candidates: Vec<String> = (0..300).map(|i| format!("M{i:03}")).collect();
        let items: Vec<String> = ["a", "b", "c"].iter().map(|s| s.to_string()).collect();
        // M007 breaks a; M150 and M151 each break b; M299 breaks c.
        let breaks = |m: &str| -> Vec<&str> {
            match m {
                "M007" => vec!["a"],
                "M150" | "M151" => vec!["b"],
                "M299" => vec!["c"],
                _ => vec![],
            }
        };
        let mut levels = 0;
        let mut runs = 0;
        let mut run = |configs: &[Config]| -> Result<Vec<BTreeSet<String>>, String> {
            levels += 1;
            runs += configs.len();
            Ok(configs
                .iter()
                .map(|c| {
                    c.on.iter()
                        .flat_map(|m| breaks(m))
                        .filter(|i| c.items.iter().any(|x| x == i))
                        .map(str::to_string)
                        .collect()
                })
                .collect())
        };
        let found = search(&candidates, &items, 8, &mut run).unwrap();
        let named: Vec<(&str, Vec<&str>)> = found
            .iter()
            .map(|c| {
                (
                    c.module.as_str(),
                    c.breaks.iter().map(String::as_str).collect(),
                )
            })
            .collect();
        assert_eq!(
            named,
            vec![
                ("M007", vec!["a"]),
                ("M150", vec!["b"]),
                ("M151", vec!["b"]),
                ("M299", vec!["c"])
            ]
        );
        assert!(levels <= 4, "{levels} levels");
        assert!(runs <= 8 + 4 * 3 * 8, "{runs} runs");
        assert_eq!(split(&candidates[..3], 8).len(), 3);
    }
}
