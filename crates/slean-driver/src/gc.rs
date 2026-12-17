//! `slean gc` (spec 007 FR9): every cache slean keeps for its user brought under its budget now,
//! least recently used entries first (each cache also does so as it writes), and the entries no
//! version of slean reads any more removed; prints each cache's size before and after.

use std::path::Path;

/// The caches of the cache root `slean gc` reports, by directory name.
const CACHES: &[&str] = &[
    "images",
    "regions",
    "proofs",
    "exact-index",
    "unpacked-db",
    "cdn",
    "plugin-shims",
    "delegated",
    "durations",
    "lean-version",
    "module-summaries",
];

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
    let Some(root) = slean_config::cache_root() else {
        eprintln!("slean gc: no cache directory (neither XDG_CACHE_HOME nor HOME is set)");
        return 1;
    };
    let before: Vec<u64> = CACHES
        .iter()
        .map(|c| slean_config::lru::usage(&root.join(c)))
        .collect();
    // The entries no version reads, first: their bytes are no cache's.
    let validated = format!("olean-validated-v{}", slean_olean::valid_cache::VERSION);
    let stale =
        slean_config::lru::stale_entries(&root, slean_config::config_root().as_deref(), &validated);
    let mut stale_bytes = 0;
    for p in &stale {
        stale_bytes += slean_config::lru::size(p);
        let gone = if p.is_dir() {
            std::fs::remove_dir_all(p)
        } else {
            std::fs::remove_file(p)
        };
        if let Err(e) = gone {
            eprintln!("slean gc: {}: {e}", p.display());
        }
    }
    // Only the caches that exist: a cache's own lookup may create its directory.
    let has = |c: &str| root.join(c).is_dir();
    if has("images") {
        slean_image::gc();
    }
    slean_db::native::collect_garbage(
        slean_db::native::retention_days(),
        slean_db::native::max_bytes(),
    );
    if has("proofs") {
        slean_lean::elab::proof_cache::gc();
    }
    if has("exact-index") {
        slean_lean::meta::exact_index::gc();
    }
    slean_cdn::gc_cache(&root.join("cdn"), Path::new(""));
    // slean-db's unpacked compact databases (spec 018 FR11): whole files, safe to remove while mapped.
    slean_config::evict_lru(
        &root.join("unpacked-db"),
        slean_config::lru::budget("unpacked-db"),
        &[],
    );
    slean_config::evict_lru(
        &root.join("plugin-shims"),
        slean_config::tune("plugin-shims-max-bytes")
            .unwrap_or_else(|| slean_config::lru::budget("plugin-shims")),
        &[],
    );
    // slean-olean's module summaries (a log and its seal per library; either may go alone: a log
    // without its seal is checked entry by entry, a seal without its log seals nothing) and Lake's
    // `lean --version` answers (each written again by the next `lake build` that needs it)
    slean_config::evict_lru(
        &root.join("module-summaries"),
        slean_config::lru::module_summaries_budget(),
        &[],
    );
    slean_config::evict_lru(
        &root.join("lean-version"),
        slean_config::lru::lean_version_budget(),
        &[],
    );
    println!("{:<16} {:>12} {:>12}", "cache", "before", "after");
    for (c, b) in CACHES.iter().zip(&before) {
        let a = slean_config::lru::usage(&root.join(c));
        if *b > 0 || a > 0 {
            println!("{c:<16} {:>12} {:>12}", human(*b), human(a));
        }
    }
    if !stale.is_empty() {
        println!(
            "removed {} entr{} no version reads ({})",
            stale.len(),
            if stale.len() == 1 { "y" } else { "ies" },
            human(stale_bytes)
        );
    }
    println!("cache root: {}", root.display());
    0
}
