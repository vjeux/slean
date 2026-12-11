//! `cargo xtask callgrind-top`: the functions of a callgrind profile by instructions, to
//! attribute a kernel's instructions exactly (sampling profilers on machines without
//! precise events attribute them to wherever the pipeline stalled).

use std::collections::HashMap;

pub const USAGE: &str =
    "  callgrind-top FILE [--top N] [--filter TEXT] [--callers TEXT] [--lines TEXT]
      The functions of a callgrind profile (valgrind --tool=callgrind
      --compress-strings=no --compress-pos=no) by self instructions, with their
      inclusive instructions (a recursive function's inclusive count includes its
      recursion). --filter keeps the functions whose name contains TEXT; --callers
      lists who calls the functions whose name contains TEXT, by inclusive cost;
      --lines lists their self instructions by source line (inlined code included).
";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut file = None;
    let mut top = 40usize;
    let mut filter = None;
    let mut callers_of = None;
    let mut lines_of = None;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--top" => {
                let v = args.next().ok_or("--top needs a count")?;
                top = v.parse().map_err(|_| format!("bad count {v:?}"))?;
            }
            "--filter" => filter = Some(args.next().ok_or("--filter needs a text")?),
            "--callers" => callers_of = Some(args.next().ok_or("--callers needs a text")?),
            "--lines" => lines_of = Some(args.next().ok_or("--lines needs a text")?),
            s if s.starts_with('-') => return Err(format!("unknown option {s}\n{USAGE}")),
            s => file = Some(s.to_string()),
        }
    }
    let file = file.ok_or(format!("missing profile file\n{USAGE}"))?;
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{file}: {e}"))?;
    // Self cost: cost lines of a function; inclusive: those plus the cost line after each
    // `calls=` line (the callee's inclusive cost at that call site).
    let mut costs: HashMap<String, (u64, u64)> = HashMap::new();
    // (caller, callee) -> inclusive cost of the calls.
    let mut edges: HashMap<(String, String), u64> = HashMap::new();
    // Calls into each function.
    let mut calls: HashMap<String, u64> = HashMap::new();
    let mut current = String::new();
    let mut callee = String::new();
    let mut after_call = false;
    let mut total = 0u64;
    // Self cost by source line of the functions `--lines` names.
    let mut cur_file = String::new();
    let mut line_costs: HashMap<(String, u64), u64> = HashMap::new();
    for line in text.lines() {
        if let Some(f) = line
            .strip_prefix("fl=")
            .or_else(|| line.strip_prefix("fi="))
            .or_else(|| line.strip_prefix("fe="))
        {
            cur_file = f.to_string();
            continue;
        }
        if let Some(name) = line.strip_prefix("fn=") {
            current = name.to_string();
            after_call = false;
            continue;
        }
        if let Some(name) = line.strip_prefix("cfn=") {
            callee = name.to_string();
            continue;
        }
        if let Some(rest) = line.strip_prefix("calls=") {
            after_call = true;
            let n: u64 = rest
                .split_ascii_whitespace()
                .next()
                .and_then(|c| c.parse().ok())
                .unwrap_or(0);
            *calls.entry(callee.clone()).or_default() += n;
            continue;
        }
        let first = line.as_bytes().first().copied().unwrap_or(b' ');
        if !(first.is_ascii_digit() || first == b'+' || first == b'-' || first == b'*') {
            continue;
        }
        let Some(cost) = line
            .split_ascii_whitespace()
            .nth(1)
            .and_then(|c| c.parse::<u64>().ok())
        else {
            continue;
        };
        if let Some(target) = &lines_of
            && !after_call
            && current.contains(target.as_str())
        {
            let ln: u64 = line
                .split_ascii_whitespace()
                .next()
                .and_then(|c| c.parse().ok())
                .unwrap_or(0);
            *line_costs.entry((cur_file.clone(), ln)).or_default() += cost;
        }
        let e = costs.entry(current.clone()).or_default();
        if after_call {
            e.1 += cost;
            after_call = false;
            if callers_of.is_some() {
                *edges.entry((current.clone(), callee.clone())).or_default() += cost;
            }
        } else {
            e.0 += cost;
            e.1 += cost;
            total += cost;
        }
    }
    if let Some(target) = callers_of {
        let mut rows: Vec<(&(String, String), &u64)> = edges
            .iter()
            .filter(|((_, c), _)| c.contains(&target))
            .collect();
        rows.sort_by(|a, b| b.1.cmp(a.1));
        println!("callers of *{target}*, by inclusive instructions of the calls:");
        for ((caller, callee), &c) in rows.into_iter().take(top) {
            println!("{:>9.3}G  {caller}  ->  {callee}", c as f64 / 1e9);
        }
        return Ok(());
    }
    if let Some(target) = lines_of {
        let mut rows: Vec<(&(String, u64), &u64)> = line_costs.iter().collect();
        rows.sort_by(|a, b| b.1.cmp(a.1));
        let sum: u64 = line_costs.values().sum();
        println!(
            "self instructions of *{target}* by source line ({:.3} G):",
            sum as f64 / 1e9
        );
        for ((f, ln), &c) in rows.into_iter().take(top) {
            let short = f.rsplit('/').take(2).collect::<Vec<_>>();
            let short: Vec<&str> = short.into_iter().rev().collect();
            println!("{:>9.3}G  {}:{ln}", c as f64 / 1e9, short.join("/"));
        }
        return Ok(());
    }
    let mut rows: Vec<(&String, &(u64, u64))> = costs
        .iter()
        .filter(|(n, _)| filter.as_deref().is_none_or(|f| n.contains(f)))
        .collect();
    rows.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    println!("total {:.3} G instructions", total as f64 / 1e9);
    println!(
        "{:>8} {:>10} {:>10} {:>12}  function",
        "self %", "self", "inclusive", "calls"
    );
    for (name, &(s, inc)) in rows.into_iter().take(top) {
        println!(
            "{:>7.2}% {:>9.3}G {:>9.3}G {:>12}  {}",
            100.0 * s as f64 / total.max(1) as f64,
            s as f64 / 1e9,
            inc as f64 / 1e9,
            calls.get(name).copied().unwrap_or(0),
            name
        );
    }
    Ok(())
}
