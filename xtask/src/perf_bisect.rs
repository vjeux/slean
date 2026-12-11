//! `cargo xtask perf --rust-bisect`: which Rust ports cost (or save) instructions on the selected
//! items (spec 040 FR24). Each configuration measures the items in a separate `cargo xtask perf`
//! (slean only, one round, `SLEAN_RUST=<the ports on>`), several at once: instruction counts do
//! not depend on the machine's load. A group's cost is the instructions with every port on minus
//! those with every port but the group on (every configuration names its ports, so all pay the
//! same per-call switch lookup); a group costing more than the threshold is split again, down to
//! single modules. Costs need not add up (ports interact); a port that saves instructions shows
//! as a negative cost at the level where it was measured.

use std::path::{Path, PathBuf};

/// A module's measured cost: instructions with every port on minus with every port but it on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cost {
    pub ports: Vec<String>,
    pub instructions: i64,
}

/// Splits `group` into at most `fanout` contiguous groups of nearly equal size.
pub fn split(group: &[String], fanout: usize) -> Vec<Vec<String>> {
    let n = fanout.max(2).min(group.len().max(1));
    let size = group.len().div_ceil(n);
    group.chunks(size.max(1)).map(|c| c.to_vec()).collect()
}

/// The search: `measure` returns the instructions of each configuration (the ports on). Returns
/// the single modules costing more than `threshold`, and every group measured on the way that
/// saved more than `threshold` (most costly first, then the savings).
pub fn search(
    modules: &[String],
    fanout: usize,
    threshold: i64,
    measure: &dyn Fn(&[Vec<String>]) -> Result<Vec<u64>, String>,
    log: &dyn Fn(&str),
) -> Result<(i64, Vec<Cost>, Vec<Cost>), String> {
    let all = modules.to_vec();
    let base = measure(&[all.clone(), vec![]])?;
    let (on, none) = (base[0] as i64, base[1] as i64);
    log(&format!(
        "perf rust-bisect: every port on {:.2} G, every port off {:.2} G ({:+.2} G for the ports)",
        on as f64 / 1e9,
        none as f64 / 1e9,
        (on - none) as f64 / 1e9
    ));
    let mut frontier = vec![all.clone()];
    let mut costly = vec![];
    let mut saving = vec![];
    let mut level = 0;
    while !frontier.is_empty() {
        level += 1;
        let groups: Vec<Vec<String>> = frontier.iter().flat_map(|g| split(g, fanout)).collect();
        let configs: Vec<Vec<String>> = groups
            .iter()
            .map(|g| all.iter().filter(|m| !g.contains(m)).cloned().collect())
            .collect();
        log(&format!(
            "perf rust-bisect: level {level}: {} configuration(s)",
            configs.len()
        ));
        let got = measure(&configs)?;
        frontier.clear();
        for (g, i) in groups.into_iter().zip(got) {
            let cost = on - i as i64;
            if cost > threshold {
                if g.len() == 1 {
                    costly.push(Cost {
                        ports: g,
                        instructions: cost,
                    });
                } else {
                    frontier.push(g);
                }
            } else if cost < -threshold {
                saving.push(Cost {
                    ports: g,
                    instructions: cost,
                });
            }
        }
    }
    costly.sort_by_key(|c| -c.instructions);
    saving.sort_by_key(|c| c.instructions);
    Ok((on - none, costly, saving))
}

/// Measures one configuration: a child `cargo xtask perf` over the selected items with
/// `SLEAN_RUST=<on>`; the sum of slean's instructions over the items.
fn measure_one(xtask: &Path, args: &[String], on: &[String], json: &Path) -> Result<u64, String> {
    let rust = if on.is_empty() {
        "none".to_string()
    } else {
        on.join(",")
    };
    let report = measure_report(xtask, args, &rust, json)
        .map_err(|e| format!("{e} ({} port(s) on)", on.len()))?;
    let mut sum = 0;
    for i in &report.items {
        match i.slean_instructions {
            Some(n) => sum += n,
            None => return Err(format!("{}: {} was not measured", json.display(), i.id)),
        }
    }
    Ok(sum)
}

/// A child `cargo xtask perf` over the selected items (slean only, one round) with
/// `SLEAN_RUST=<rust>`: its report.
fn measure_report(
    xtask: &Path,
    args: &[String],
    rust: &str,
    json: &Path,
) -> Result<slean_oracle::perf::PerfReport, String> {
    let _ = std::fs::remove_file(json);
    let log = json.with_extension("log");
    let tag = json
        .file_stem()
        .map(|s| format!("bisect{}", s.to_string_lossy()))
        .unwrap_or_default();
    let status = std::process::Command::new(xtask)
        .env("SLEAN_PERF_LOG_TAG", tag)
        .arg("perf")
        .args(args)
        .args([
            "--slean-only",
            "--runs",
            "1",
            "--busy-ok",
            "--no-write",
            "--no-port-progress",
        ])
        .arg("--slean-env")
        .arg(format!("SLEAN_RUST={rust}"))
        .arg("--out")
        .arg(json)
        .stdout(std::process::Stdio::null())
        .stderr(std::fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?)
        .status()
        .map_err(|e| format!("{}: {e}", xtask.display()))?;
    let text = std::fs::read_to_string(json).map_err(|e| {
        let tail: Vec<String> = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .rev()
            .take(5)
            .map(String::from)
            .collect();
        format!(
            "a perf run ({status}, SLEAN_RUST={rust}) wrote no report: {e}; {}: {}",
            log.display(),
            tail.into_iter().rev().collect::<Vec<_>>().join(" | ")
        )
    })?;
    let report: slean_oracle::perf::PerfReport =
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", json.display()))?;
    if report.items.is_empty() {
        return Err(format!("{}: no item measured", json.display()));
    }
    Ok(report)
}

/// The module `perf --ports-off`'s control side excludes: no port has this name.
const PORTS_OFF_CONTROL: &str = "Slean.PortsOffControl";

/// `perf --ports-off`'s two switch values (spec 040 FR35): every port but a module no port has,
/// and every port but `modules`. Both are exclusion lists, so both sides pay the same per-call
/// switch lookup, which the default (no `SLEAN_RUST`) does not pay.
pub fn ports_off_switches(modules: &[String]) -> (String, String) {
    let off: Vec<String> = modules.iter().map(|m| format!("-{}", m.trim())).collect();
    (
        format!("all,-{PORTS_OFF_CONTROL}"),
        format!("all,{}", off.join(",")),
    )
}

/// `cargo xtask perf --ports-off <modules>`: the selected items measured with every port on and
/// with every port but `modules` on, both in one switch form, and what the ports cost per item. `args` select the items and the
/// binary, as for `--rust-bisect`.
pub fn ports_off(args: &[String], work: &Path, modules: &[String]) -> Result<(), String> {
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let dir: PathBuf = work.join("perf-ports-off");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let (control, off) = ports_off_switches(modules);
    // One after the other: the first run's oracle checks fill the cache the second reads (run at
    // once, the second read the first's checks unfinished and measured nothing).
    let a = measure_report(&xtask, args, &control, &dir.join("control.json"))?;
    let b = measure_report(&xtask, args, &off, &dir.join("off.json"))?;
    for r in [&a, &b] {
        if let Some(i) = r.items.iter().find(|i| i.slean_instructions.is_none()) {
            return Err(format!(
                "perf ports-off: {} was not measured ({})",
                i.id,
                i.notes.join("; ")
            ));
        }
    }
    println!("perf ports-off: SLEAN_RUST={control} (on) against SLEAN_RUST={off} (off)");
    println!("| item | mode | ports on | ports off | cost of the ports |");
    println!("|---|---|--:|--:|--:|");
    let (mut ton, mut toff) = (0u64, 0u64);
    for i in &a.items {
        let Some(j) = b.items.iter().find(|j| j.id == i.id && j.mode == i.mode) else {
            continue;
        };
        let (Some(on), Some(offn)) = (i.slean_instructions, j.slean_instructions) else {
            continue;
        };
        ton += on;
        toff += offn;
        println!(
            "| {} | {:?} | {:.3} G | {:.3} G | {:+.3} G ({:+.2}%) |",
            i.id,
            i.mode,
            on as f64 / 1e9,
            offn as f64 / 1e9,
            (on as f64 - offn as f64) / 1e9,
            (on as f64 - offn as f64) / offn.max(1) as f64 * 100.0
        );
    }
    println!(
        "| **all** | | {:.3} G | {:.3} G | {:+.3} G ({:+.2}%) |",
        ton as f64 / 1e9,
        toff as f64 / 1e9,
        (ton as f64 - toff as f64) / 1e9,
        (ton as f64 - toff as f64) / toff.max(1) as f64 * 100.0
    );
    Ok(())
}

/// `cargo xtask perf --rust-bisect`: `args` are the perf arguments that select the items and the
/// binary (`--filter`, `--mode`, `--corpus`, `--slean`, `--work-dir`).
pub fn main(
    slean: &Path,
    args: &[String],
    work: &Path,
    fanout: usize,
    parallel: usize,
    threshold_pct: f64,
) -> Result<(), String> {
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let dir: PathBuf = work.join("perf-rust-bisect");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let modules = slean_oracle::porting::switchable_modules(slean)?;
    if modules.is_empty() {
        return Err(format!("{}: no switchable port", slean.display()));
    }
    let n = std::sync::atomic::AtomicUsize::new(0);
    let measure = |configs: &[Vec<String>]| -> Result<Vec<u64>, String> {
        let mut out = vec![0u64; configs.len()];
        for chunk in (0..configs.len())
            .collect::<Vec<_>>()
            .chunks(parallel.max(1))
        {
            let got: Vec<(usize, Result<u64, String>)> = std::thread::scope(|s| {
                let hs: Vec<_> = chunk
                    .iter()
                    .map(|&i| {
                        let k = n.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let json = dir.join(format!("{k}.json"));
                        let (xtask, cfg) = (&xtask, &configs[i]);
                        s.spawn(move || (i, measure_one(xtask, args, cfg, &json)))
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            for (i, r) in got {
                out[i] = r?;
            }
        }
        Ok(out)
    };
    let log = |s: &str| println!("{s}");
    // The threshold: a share of the instructions with every port on.
    let (ports, costly, saving) = {
        let first = measure(&[modules.clone()])?;
        let t = ((first[0] as f64) * threshold_pct / 100.0) as i64;
        log(&format!(
            "perf rust-bisect: {} switchable port(s); threshold {:.3} G ({threshold_pct}% of every port on)",
            modules.len(),
            t as f64 / 1e9
        ));
        search(&modules, fanout, t, &measure, &log)?
    };
    let _ = ports;
    for c in &costly {
        println!(
            "perf rust-bisect: {} costs {:+.3} G",
            c.ports.join(", "),
            c.instructions as f64 / 1e9
        );
    }
    for c in &saving {
        let what = if c.ports.len() == 1 {
            c.ports[0].clone()
        } else {
            format!(
                "{} ports ({} … {})",
                c.ports.len(),
                c.ports[0],
                c.ports[c.ports.len() - 1]
            )
        };
        println!(
            "perf rust-bisect: {what} saves {:.3} G",
            -c.instructions as f64 / 1e9
        );
    }
    if costly.is_empty() {
        println!("perf rust-bisect: no single port costs more than the threshold");
    } else {
        // spec 040 FR24: the culprits are confirmed in the full build: every port but them on,
        // measured against every port on (the search measured each in a group).
        let named: Vec<&String> = costly.iter().flat_map(|c| &c.ports).collect();
        let without: Vec<String> = modules
            .iter()
            .filter(|m| !named.contains(m))
            .cloned()
            .collect();
        let both = measure(&[modules.clone(), without])?;
        let delta = both[0] as i64 - both[1] as i64;
        let sum: i64 = costly.iter().map(|c| c.instructions).sum();
        println!(
            "perf rust-bisect: confirmed: every port but the {} culprit(s) {:.3} G, every port on {:.3} G: the culprits cost {:+.3} G together (named {:+.3} G)",
            named.len(),
            both[1] as f64 / 1e9,
            both[0] as f64 / 1e9,
            delta as f64 / 1e9,
            sum as f64 / 1e9
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Cost, search, split};

    /// spec 040 FR24: the search names the ports whose cost is over the threshold, with that
    /// cost, and reports the groups that save instructions.
    #[test]
    fn ports_off_sides_share_the_switch_form() {
        // spec 040 FR35: both sides of `perf --ports-off` are exclusion lists (the default pays
        // no switch lookup, a list does), and the off side excludes exactly the modules.
        let (control, off) =
            super::ports_off_switches(&["Lean.A".to_string(), " Lean.B ".to_string()]);
        assert!(control.starts_with("all,-") && off.starts_with("all,-"));
        assert_eq!(off, "all,-Lean.A,-Lean.B");
        assert_eq!(control.matches(',').count(), 1);
    }

    #[test]
    fn the_perf_bisect_names_the_costly_ports() {
        let modules: Vec<String> = (0..20).map(|i| format!("M{i}")).collect();
        let cost = |m: &str| -> i64 {
            match m {
                "M3" => 500,
                "M11" => 300,
                "M17" => -400,
                _ => 1,
            }
        };
        let measure = |configs: &[Vec<String>]| -> Result<Vec<u64>, String> {
            Ok(configs
                .iter()
                .map(|on| (100_000 + on.iter().map(|m| cost(m)).sum::<i64>()) as u64)
                .collect())
        };
        let (ports, costly, saving) = search(&modules, 4, 50, &measure, &|_| {}).unwrap();
        assert_eq!(ports, 500 + 300 - 400 + 17);
        assert_eq!(
            costly,
            vec![
                Cost {
                    ports: vec!["M3".into()],
                    instructions: 500
                },
                Cost {
                    ports: vec!["M11".into()],
                    instructions: 300
                },
            ]
        );
        assert!(
            saving
                .iter()
                .any(|c| c.ports.contains(&"M17".to_string()) && c.instructions < -50)
        );
        assert_eq!(split(&modules, 4).len(), 4);
        assert_eq!(split(&modules[..3], 8).len(), 3);
    }
}
