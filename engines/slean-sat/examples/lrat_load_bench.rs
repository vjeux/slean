//! Times bv_decide's certificate loading on a real proof: `cargo run --release -p slean-sat
//! --example lrat_load_bench -- <proof.lrat> [rounds]`, with the solver's LRAT file (binary, as
//! bv_decide asks for). Prints the times of parsing, and of trimming with the text certificate
//! written as the steps come, which is what `LratCert.ofFile` computes.

use slean_sat::lrat::{Proof, Text};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let bytes = std::fs::read(&args[0]).expect("read the LRAT file");
    let rounds: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    for _ in 0..rounds {
        let t0 = Instant::now();
        let p = Proof::parse(&bytes).expect("Lean accepts the proof");
        let t1 = Instant::now();
        let mut text = Text::default();
        let trimmed = p.trim(&mut text, &mut |what| panic!("{what}"));
        let trimmed = trimmed.expect("a solver's proof");
        let text = text.into_string();
        let t2 = Instant::now();
        println!(
            "steps {} -> {trimmed}: parse {:.1} ms, trim and print {:.1} ms ({} bytes)",
            p.len(),
            (t1 - t0).as_secs_f64() * 1e3,
            (t2 - t1).as_secs_f64() * 1e3,
            text.len()
        );
    }
}
