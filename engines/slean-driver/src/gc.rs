//! `slean gc` (spec 007 FR9): every cache slean keeps for its user brought within what it may be, now, and what no slean
//! reads any more removed; prints how much each held before and holds after.

fn human(bytes: u64) -> String {
    const UNITS: &[&str] = &["B", "KiB", "MiB", "GiB", "TiB"];
    let mut v = bytes as f64;
    let mut u = 0;
    while v >= 1024.0 && u + 1 < UNITS.len() {
        v /= 1024.0;
        u += 1;
    }
    if u == 0 {
        format!("{bytes} B")
    } else {
        format!("{v:.1} {}", UNITS[u])
    }
}

pub fn main(args: &[String]) -> i32 {
    if !args.is_empty() {
        eprintln!(
            "usage: slean gc\n\nKeeps each of slean's caches under its budget now and removes what no version reads."
        );
        return 2;
    }
    // (where the user has the proofs, which may be elsewhere)
    slean_lean::elab::proof_cache::gc();
    let Some(done) = slean_base::cache::collect() else {
        eprintln!("slean gc: no cache directory (neither XDG_CACHE_HOME nor HOME is set)");
        return 1;
    };
    for e in &done.errors {
        eprintln!("slean gc: {e}");
    }
    println!("{:<16} {:>12} {:>12}", "cache", "before", "after");
    for (cache, before, after) in &done.held {
        if *before > 0 || *after > 0 {
            println!(
                "{:<16} {:>12} {:>12}",
                cache.name(),
                human(*before),
                human(*after)
            );
        }
    }
    let (n, bytes) = done.removed;
    if n > 0 {
        println!(
            "removed {n} entr{} no version reads ({})",
            if n == 1 { "y" } else { "ies" },
            human(bytes)
        );
    }
    println!("cache root: {}", done.root.display());
    0
}
