//! The search behind `cargo xtask corpus bisect`: which Rust ports break the selected items (spec
//! 040 FR21; the oracle's `--rust-bisect` went with the compiled originals, Phase 1B step 4). The items failing with every port on are run with every port off (still failing:
//! not a port), then with only groups of the switchable ports on (`SLEAN_RUST=<group>`); a
//! group under which an item fails is split again, down to single modules. Every configuration
//! of a level runs concurrently, as separate oracle runs. Last, every port but the culprits
//! must make the items pass: what still fails needs ports together, which the search by groups
//! alone cannot name.

use std::collections::BTreeSet;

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
