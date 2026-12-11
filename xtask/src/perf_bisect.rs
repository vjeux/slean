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

/// Instructions per item (`(id, mode)`) of a report: every item must be measured.
fn per_item(
    r: &slean_oracle::perf::PerfReport,
) -> Result<std::collections::BTreeMap<(String, String), u64>, String> {
    let mut out = std::collections::BTreeMap::new();
    for i in &r.items {
        let Some(n) = i.slean_instructions else {
            return Err(format!(
                "perf ports-off-each: {} was not measured ({})",
                i.id,
                i.notes.join("; ")
            ));
        };
        out.insert((i.id.clone(), format!("{:?}", i.mode)), n);
    }
    Ok(out)
}

/// `--ports-off-each`'s switch value for one configuration: every port but the group's modules
/// (`A+B` names a group).
pub fn ports_off_each_switch(group: &str) -> String {
    let mods: Vec<String> = group
        .split('+')
        .map(|m| m.trim().to_string())
        .filter(|m| !m.is_empty())
        .collect();
    ports_off_switches(&mods).1
}

/// The configurations `--ports-off-each` measures with one binary: the control, then each
/// group's switch, `parallel` at once after the control (whose oracle checks fill the cache the
/// others read). Returns the per-item instructions of each, the control first.
fn ports_off_each_measure(
    xtask: &Path,
    args: &[String],
    dir: &Path,
    groups: &[String],
    parallel: usize,
) -> Result<Vec<std::collections::BTreeMap<(String, String), u64>>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let (control, _) = ports_off_switches(&[]);
    let mut out = vec![per_item(&measure_report(
        xtask,
        args,
        &control,
        &dir.join("control.json"),
    )?)?];
    let idx: Vec<usize> = (0..groups.len()).collect();
    for chunk in idx.chunks(parallel.max(1)) {
        let got: Vec<Result<slean_oracle::perf::PerfReport, String>> = std::thread::scope(|s| {
            let hs: Vec<_> = chunk
                .iter()
                .map(|&i| {
                    let json = dir.join(format!("off-{i}.json"));
                    let rust = ports_off_each_switch(&groups[i]);
                    s.spawn(move || measure_report(xtask, args, &rust, &json))
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for r in got {
            out.push(per_item(&r?)?);
        }
    }
    Ok(out)
}

/// `a − b` per item, and the worst item's share of `base` (percent).
fn worst_share(
    delta: &std::collections::BTreeMap<(String, String), i64>,
    base: &std::collections::BTreeMap<(String, String), u64>,
) -> (String, f64) {
    let mut worst = (String::from("-"), f64::NEG_INFINITY);
    for ((id, mode), d) in delta {
        let b = base
            .get(&(id.clone(), mode.clone()))
            .copied()
            .unwrap_or(1)
            .max(1) as f64;
        let pct = *d as f64 / b * 100.0;
        if pct > worst.1 {
            worst = (format!("{id} ({mode})"), pct);
        }
    }
    worst
}

/// The 2% rule (spec 004): a change may cost at most this share of any item's instructions.
pub const PORTS_OFF_EACH_LIMIT_PCT: f64 = 2.0;

/// `cargo xtask perf --ports-off-each <groups> [--baseline-slean A]` (spec 040 FR35): each group
/// of modules switched off alone against the control, in one switch form, `parallel` at once.
/// With a baseline binary (the same sources without the entries under test), the same
/// configurations are measured with it too, and each group's entries are costed by the
/// leave-one-out difference `(B − A)` with every port on minus `(B − A)` with the group off: what
/// the entries the binaries differ by in that group cost, per item, against the 2% rule.
pub fn ports_off_each(
    args: &[String],
    baseline: Option<&[String]>,
    work: &Path,
    groups: &[String],
    parallel: usize,
) -> Result<(), String> {
    use std::collections::BTreeMap;
    let xtask = std::env::current_exe().map_err(|e| e.to_string())?;
    let root = work.join("perf-ports-off-each");
    let b = ports_off_each_measure(&xtask, args, &root.join("b"), groups, parallel)?;
    let pct = |d: i64, base: u64| d as f64 / base.max(1) as f64 * 100.0;
    let sum = |m: &BTreeMap<(String, String), u64>| m.values().sum::<u64>();
    let diff = |x: &BTreeMap<(String, String), u64>, y: &BTreeMap<(String, String), u64>| {
        x.iter()
            .filter_map(|(k, v)| y.get(k).map(|w| (k.clone(), *v as i64 - *w as i64)))
            .collect::<BTreeMap<_, _>>()
    };
    println!(
        "perf ports-off-each: control SLEAN_RUST={}; each group: SLEAN_RUST=all,-<its modules>",
        ports_off_switches(&[]).0
    );
    println!("| ports off | ports on | ports off | cost of the ports | worst item |");
    println!("|---|--:|--:|--:|--:|");
    for (g, off) in groups.iter().zip(&b[1..]) {
        let d = diff(&b[0], off);
        let (worst, w) = worst_share(&d, off);
        let (on_s, off_s) = (sum(&b[0]), sum(off));
        println!(
            "| {g} | {:.3} G | {:.3} G | {:+.3} G ({:+.2}%) | {worst} {w:+.2}% |",
            on_s as f64 / 1e9,
            off_s as f64 / 1e9,
            (on_s as f64 - off_s as f64) / 1e9,
            pct(on_s as i64 - off_s as i64, off_s)
        );
    }
    let Some(base_args) = baseline else {
        return Ok(());
    };
    let a = ports_off_each_measure(&xtask, base_args, &root.join("a"), groups, parallel)?;
    // Every entry under test, every port on: B against A per item.
    let all = diff(&b[0], &a[0]);
    println!(
        "perf ports-off-each: every entry under test (B against A, every port on): {:+.3} G ({:+.2}%)",
        all.values().sum::<i64>() as f64 / 1e9,
        pct(all.values().sum::<i64>(), sum(&a[0]))
    );
    println!("| item | A | B | B − A |");
    println!("|---|--:|--:|--:|");
    for ((id, mode), d) in &all {
        let av = a[0][&(id.clone(), mode.clone())];
        println!(
            "| {id} ({mode}) | {:.3} G | {:.3} G | {:+.3} G ({:+.2}%) |",
            av as f64 / 1e9,
            (av as i64 + d) as f64 / 1e9,
            *d as f64 / 1e9,
            pct(*d, av)
        );
    }
    println!(
        "perf ports-off-each: each group's entries under test, leave-one-out: (B − A) every port on minus (B − A) with the group off; the 2% rule on the worst item"
    );
    println!("| group | its entries cost | worst item | within 2% |");
    println!("|---|--:|--:|---|");
    for (i, g) in groups.iter().enumerate() {
        let off = diff(&b[i + 1], &a[i + 1]);
        let marginal: BTreeMap<(String, String), i64> = all
            .iter()
            .filter_map(|(k, v)| off.get(k).map(|w| (k.clone(), v - w)))
            .collect();
        let total: i64 = marginal.values().sum();
        let (worst, w) = worst_share(&marginal, &a[0]);
        println!(
            "| {g} | {:+.3} G ({:+.2}%) | {worst} {w:+.2}% | {} |",
            total as f64 / 1e9,
            pct(total, sum(&a[0])),
            if w <= PORTS_OFF_EACH_LIMIT_PCT {
                "yes"
            } else {
                "no"
            }
        );
    }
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

    #[test]
    fn ports_off_sides_share_the_switch_form() {
        // spec 040 FR35: both sides of `perf --ports-off` are exclusion lists (the default pays
        // no switch lookup, a list does), and the off side excludes exactly the modules.
        let (control, off) =
            super::ports_off_switches(&["Lean.A".to_string(), " Lean.B ".to_string()]);
        assert!(control.starts_with("all,-") && off.starts_with("all,-"));
        assert_eq!(off, "all,-Lean.A,-Lean.B");
        // `--ports-off-each`: a group `A+B` is one configuration in the same switch form.
        assert_eq!(
            super::ports_off_each_switch("Lean.A+Lean.B"),
            "all,-Lean.A,-Lean.B"
        );
        assert_eq!(super::ports_off_each_switch("Lean.A"), "all,-Lean.A");
        assert_eq!(control.matches(',').count(), 1);
    }

    /// spec 040 FR24: the search names the ports whose cost is over the threshold, with that
    /// cost, and reports the groups that save instructions.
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
