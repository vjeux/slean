//! The search behind `xtask corpus bench`'s port bisection: which Rust ports cost (or save)
//! instructions (spec 040 FR24; `xtask perf --rust-bisect` went with the port switch, Phase 1B
//! step 4). Instruction counts do not depend on the machine's load. A group's cost is the
//! instructions with every port on minus those with every port but the group on; a group costing
//! more than the threshold is split again, down to single modules. Costs need not add up (ports
//! interact); a port that saves instructions shows as a negative cost at the level where it was
//! measured.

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

#[cfg(test)]
mod tests {
    use super::{Cost, search, split};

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
