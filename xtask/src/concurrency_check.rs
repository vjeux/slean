//! `cargo xtask concurrency-check` (spec 010 FR58): no crate names a thread count of its own:
//! every one comes from slean-base's `concurrency` (the process's one budget, its pool, and for
//! memory-heavy work its memory's room), which work tells only how much it has. Refused outside
//! slean-base: the processor count (`std::thread::available_parallelism`), a thread pool of a
//! crate's own (rayon's `ThreadPoolBuilder`), a `const …_THREADS`, a cap or a clamp on the budget
//! (`budget().min(…)`, `budget().clamp(…)`), and a literal count of helpers asked
//! (`acquire_for_work(8, …)`). Pre-push runs it.
//!
//! Read from the crates' sources, comments left out, without their `tests/` and `benches/`
//! directories (a test may start the threads it tests with). Allowed: slean-rt-core's task manager
//! until its own pool takes its threads from the budget (the second phase); and slean-oracle,
//! which measures the machine rather than spreading work.

use std::path::{Path, PathBuf};

/// The files that may name what the check refuses.
const ALLOWED_FILES: &[&str] = &["engines/slean-rt-core/src/task.rs"];

/// The crates left out: slean-base (the budget itself) and the tools that measure the machine.
const LEFT_OUT_CRATES: &[&str] = &["slean-base", "slean-oracle"];

/// Each refused use in `text`'s code (comments left out): its line and what to do instead.
fn refused(text: &str) -> Vec<(usize, String)> {
    // The code's characters but whitespace, each with its line: so that a chain rustfmt cut over
    // lines (`budget()\n    .min(4)`) reads as one.
    let mut code: Vec<(char, usize)> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = match line.find("//") {
            Some(c) => &line[..c],
            None => line,
        };
        code.extend(
            line.chars()
                .filter(|c| !c.is_whitespace())
                .map(|c| (c, i + 1)),
        );
    }
    let s: String = code.iter().map(|&(c, _)| c).collect();
    let line_at = |byte: usize| {
        let k = s[..byte].chars().count();
        code.get(k).map_or(0, |&(_, l)| l)
    };
    let mut out = Vec::new();
    let mut find_all = |needle: &str, why: &str| {
        let mut from = 0;
        while let Some(at) = s[from..].find(needle) {
            out.push((line_at(from + at), format!("{needle}: {why}")));
            from += at + needle.len();
        }
    };
    find_all(
        "available_parallelism",
        "use slean_base::concurrency::budget() (processors() for the machine's own count)",
    );
    find_all(
        "ThreadPoolBuilder",
        "use slean_base::concurrency::{par_map, spread, join} or start_pool()",
    );
    find_all(
        "budget().min(",
        "say how much work there is (par_map(n, f), capacity(items, bytes)), not a cap",
    );
    find_all(
        "budget().clamp(",
        "say how much work there is (par_map(n, f), capacity(items, bytes)), not a clamp",
    );
    // A literal count of helpers asked.
    let mut from = 0;
    while let Some(at) = s[from..].find("acquire_for_work(") {
        let after = from + at + "acquire_for_work(".len();
        if s[after..].starts_with(|c: char| c.is_ascii_digit()) {
            out.push((
                line_at(from + at),
                "acquire_for_work(<literal>: pass the work's items (acquire_worker() for one thread)"
                    .to_string(),
            ));
        }
        from = after;
    }
    // `const …_THREADS:` (the code's whitespace is gone: `constFOO_THREADS:`).
    let mut from = 0;
    while let Some(at) = s[from..].find("const") {
        let name: String = s[from + at + 5..]
            .chars()
            .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == '_')
            .collect();
        if name.ends_with("THREADS") && s[from + at + 5 + name.len()..].starts_with(':') {
            out.push((
                line_at(from + at),
                format!("const {name}: a thread count of its own; say how much work there is"),
            ));
        }
        from += at + 5;
    }
    out.sort();
    out
}

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let n = check(&crate::util::repo_root())?;
    eprintln!("concurrency-check: {n} files, every thread count from slean-base's budget");
    Ok(())
}

/// The number of files read; an error naming each refused use.
pub fn check(root: &Path) -> Result<usize, String> {
    let mut files = vec![];
    for r in crate::util::crate_roots(root) {
        collect(&r, &mut files);
    }
    files.sort();
    let mut errors = vec![];
    for f in &files {
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        if ALLOWED_FILES.contains(&rel.as_str()) {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (line, why) in refused(&text) {
            errors.push(format!("{rel}:{line}: {why}"));
        }
    }
    if errors.is_empty() {
        Ok(files.len())
    } else {
        Err(format!(
            "concurrency-check (spec 010 FR58): thread counts outside slean-base's budget:\n  {}",
            errors.join("\n  ")
        ))
    }
}

/// Every `.rs` file under `dir`, but its `tests/`, `benches/` and `target/` directories and the
/// crates left out.
fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().to_string();
        if p.is_dir() {
            if name == "tests" || name == "benches" || name == "target" || name.starts_with('.') {
                continue;
            }
            if LEFT_OUT_CRATES.contains(&name.as_str()) {
                continue;
            }
            collect(&p, out);
        } else if name.ends_with(".rs") {
            out.push(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR58: a thread count of a crate's own is refused in code, with what to do instead:
    /// the processor count, a pool of its own, a `const …_THREADS`, a cap or a clamp on the budget
    /// (a chain cut over lines included), a literal count of helpers; a comment naming them is
    /// not, nor the work's own counts.
    #[test]
    fn threads_sized_outside_the_budget_are_refused() {
        let text = "// available_parallelism in prose\n\
                    let n = std::thread::available_parallelism();\n\
                    let p = rayon::ThreadPoolBuilder::new(); // ok\n\
                    const DECODE_THREADS: usize = 32;\n\
                    let t = slean_base::concurrency::budget()\n    .min(4);\n\
                    let u = budget().clamp(1, 8);\n\
                    let p = acquire_for_work(64, 0);\n";
        let r = refused(text);
        let lines: Vec<usize> = r.iter().map(|(l, _)| *l).collect();
        assert_eq!(lines, vec![2, 3, 4, 5, 7, 8], "{r:?}");
        assert!(r[0].1.starts_with("available_parallelism"));
        assert!(r[2].1.contains("DECODE_THREADS"));
        let fine = "let n = slean_base::concurrency::budget();\n\
                    let p = acquire_for_work(jobs.len() + 1, 0);\n\
                    let v = par_map(chunks.len(), |k| k);\n\
                    const COMPRESSOR_BYTES: u64 = 100 << 20;\n";
        assert!(refused(fine).is_empty(), "{:?}", refused(fine));
    }

    /// spec 010 FR58: the workspace passes the check.
    #[test]
    fn the_workspace_sizes_its_threads_from_the_budget() {
        check(&crate::util::repo_root()).unwrap();
    }
}
