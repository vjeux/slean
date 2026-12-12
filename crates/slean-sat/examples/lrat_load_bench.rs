//! Times bv_decide's certificate loading on a real proof: `cargo run --release -p slean-sat
//! --example lrat_load_bench -- <proof.lrat> [rounds]`, with the solver's LRAT file (binary, as
//! bv_decide asks for). Prints the times of parsing with ids, trimming and printing the text
//! certificate, which is what `LratCert.ofFile` computes (through `trim_text`, timed too).

use slean_sat::lrat::{IdProof, parse};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let bytes = std::fs::read(&args[0]).expect("read the LRAT file");
    let rounds: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    for _ in 0..rounds {
        let t0 = Instant::now();
        let mut p = IdProof::with_capacity(bytes.len() / 3);
        parse(&bytes, &mut p).expect("Lean accepts the proof");
        let t1 = Instant::now();
        let t = p.trim().expect("a solver's proof");
        let t2 = Instant::now();
        let text = t.to_text();
        let t3 = Instant::now();
        // What the certificate path runs: trimming that writes the text as it goes.
        let (_, fused) = p.trim_text().expect("a solver's proof");
        let t4 = Instant::now();
        assert_eq!(fused, text);
        println!(
            "steps {} -> {}: parse {:.1} ms, trim {:.1} ms, print {:.1} ms, trim+print fused {:.1} ms ({} bytes)",
            p.len(),
            t.len(),
            (t1 - t0).as_secs_f64() * 1e3,
            (t2 - t1).as_secs_f64() * 1e3,
            (t3 - t2).as_secs_f64() * 1e3,
            (t4 - t3).as_secs_f64() * 1e3,
            text.len()
        );
    }
}
