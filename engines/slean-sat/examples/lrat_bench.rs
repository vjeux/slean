//! Times the flat checker on a real problem: `cargo run --release -p slean-sat --example
//! lrat_bench -- <problem.cnf> <proof.lrat> [rounds]`, with the DIMACS file bv_decide hands the
//! solver and an LRAT proof in either of Lean's formats (bv_decide's own certificate is the trimmed
//! proof in the text format). Prints the parse and check times of each round.

use slean_sat::lrat::{Atom, Problem, check, parse};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cnf = std::fs::read_to_string(&args[0]).expect("read the DIMACS file");
    let proof = std::fs::read(&args[1]).expect("read the LRAT file");
    let rounds: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
    for _ in 0..rounds {
        let t0 = Instant::now();
        let mut p = Problem::with_capacity(0, proof.len() / 3);
        for line in cnf.lines() {
            if line.starts_with('p') || line.starts_with('c') || line.is_empty() {
                continue;
            }
            let lits = line
                .split_ascii_whitespace()
                .map(|w| w.parse::<i64>().expect("a DIMACS literal"))
                .filter(|&l| l != 0)
                .map(|l| (Atom::Small(l.unsigned_abs() - 1), l > 0));
            p.push_formula_clause(lits).expect("encodable formula");
        }
        let t1 = Instant::now();
        parse(&proof, &mut p).expect("Lean accepts the proof");
        let t2 = Instant::now();
        let (clauses, steps) = (p.formula_clauses(), p.steps());
        let v = check(p).expect("a proof the buffer holds");
        let t3 = Instant::now();
        println!(
            "clauses {} steps {}: formula {:.1} ms, parse {:.1} ms, check {:.1} ms ({}), work {}",
            clauses,
            steps,
            (t1 - t0).as_secs_f64() * 1e3,
            (t2 - t1).as_secs_f64() * 1e3,
            (t3 - t2).as_secs_f64() * 1e3,
            v.valid,
            v.work,
        );
    }
}
