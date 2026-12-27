//! An export file read and checked by the kernel, without Lean's frontend ([`read_export`],
//! [`check_export`]): what `leanchecker --from-export` runs (slean-frontend), and the arena's
//! `slean-kcheck` binary ([`main`]), which also re-verifies the declarations of .olean files with
//! the same kernel (`--olean`, [`olean_check`]).

#![forbid(unsafe_code)]

pub mod olean_check;

/// A digest of every expression node of a store (fields and cached data, in id order), to
/// compare stores built differently (`--digest`, spec 014 FR5): the first 8 bytes of BLAKE3 over
/// each node's fields as little-endian words. Names, levels and literals enter through the
/// nodes' content hashes, not their ids (which a parallel read assigns in any order).
pub fn store_digest(store: &slean_term::Frozen) -> u64 {
    use slean_term::{ExprView, Terms as _};
    let mut h = blake3::Hasher::new();
    let mut buf: Vec<u8> = Vec::with_capacity((1 << 16) + 64);
    store.for_each_expr(|id, n| {
        let (bits, kids) = match store.expr_view(id) {
            ExprView::App(f, a) => (0, [f.0, a.0, u32::MAX]),
            ExprView::Lam(_, t, b, bi) | ExprView::Pi(_, t, b, bi) => {
                (bi as u64, [t.0, b.0, u32::MAX])
            }
            ExprView::Let(_, t, v, b, nd) => (u64::from(nd), [t.0, v.0, b.0]),
            ExprView::Proj(_, i, x) => (u64::from(i), [x.0, u32::MAX, u32::MAX]),
            ExprView::MData(_, x) => (0, [x.0, u32::MAX, u32::MAX]),
            ExprView::BVar(i) => (u64::from(i), [u32::MAX; 3]),
            _ => (0, [u32::MAX; 3]),
        };
        for x in [
            u64::from(id.0),
            n.kind() as u64 | (bits << 8) | (u64::from(n.flags()) << 40),
            u64::from(n.loose_bvar_range()),
            u64::from(kids[0]) | (u64::from(kids[1]) << 32),
            u64::from(kids[2]),
            store.expr_leaf_hash(id),
            u64::from(n.support_mask().unwrap_or(u32::MAX)),
        ] {
            buf.extend_from_slice(&x.to_le_bytes());
        }
        if buf.len() >= 1 << 16 {
            h.update(&buf);
            buf.clear();
        }
    });
    h.update(&buf);
    let d = h.finalize();
    u64::from_le_bytes(*d.as_bytes().first_chunk::<8>().expect("32 bytes"))
}

/// How an export file is read and checked ([`read_export`], [`check_export`]).
#[derive(Clone, Debug, Default)]
pub struct Run {
    /// The kernel's workers, and up to as many reading threads (one per MiB of the file).
    pub threads: usize,
    /// The read's and the check's times on standard error.
    pub stats: bool,
    /// The store's digest on standard error (`--digest`, spec 014 FR5).
    pub digest: bool,
    /// The read alone: no expression index deferred to the check.
    pub read_only: bool,
    /// The slowest declarations to report on standard error.
    pub slowest: usize,
    /// A progress line on standard error every so many seconds.
    pub progress: Option<u64>,
}

/// The export `file` read with slean-olean's parallel reader, or why it is no export.
pub fn read_export(
    file: &slean_olean::ndjson::ExportFile,
    run: &Run,
) -> Result<slean_olean::ndjson::Export, slean_olean::ndjson::ExportError> {
    let t0 = std::time::Instant::now();
    let read_opts = slean_olean::ndjson::ReadOptions {
        // The expression index is built while the kernel starts ([`check_export`]).
        defer_index: !run.read_only,
        // Lean 4.38's kernel reads binder names and infos: two nested occurrences are one type if they agree in these, too (spec 014 FR9).
        skip_binder_names: false,
    };
    let export = file.read(run.threads.max(1), read_opts)?;
    if run.stats {
        eprintln!(
            "read {} lines, {} declarations, {} expression ids in {:.2?}",
            export.lines,
            export.decls.len(),
            export.store.expr_capacity(),
            t0.elapsed()
        );
    }
    if run.digest {
        eprintln!("store digest {:016x}", store_digest(&export.store));
    }
    Ok(export)
}

/// The declarations of `export` checked by the kernel (`only`: just those), as Lean's kernel
/// checks them in order: how many there are, or the first the kernel rejects or declines. (Who ends
/// the process after it forgets the export: freeing Mathlib's 722 K declarations and the store's
/// blocks one by one took 0.4 G instructions.)
pub fn check_export(
    export: &slean_olean::ndjson::Export,
    run: &Run,
    only: Option<Vec<usize>>,
) -> Result<usize, crate::CheckError> {
    use slean_term::Terms as _;
    let threads = run.threads.max(1);
    let (store, decls) = (&export.store, &export.decls);
    let t1 = std::time::Instant::now();
    let opts = crate::CheckOptions {
        threads,
        only,
        slowest: run.slowest,
        progress: run.progress,
        keep_going: false,
        theorem_values: None,
        session_budget: None,
        ..crate::CheckOptions::default()
    };
    // The store's expression index is built beside the workers, on a helper the process's thread
    // budget lends (spec 010 FR58), else first: a lookup before it is done waits for it.
    let ((), report) = slean_base::concurrency::join(
        || store.build_deferred_index(),
        || crate::nbe::check_export_nbe(store, decls, &opts),
    );
    if run.stats {
        eprintln!(
            "checked in {:.2?} on {} of {threads} workers",
            t1.elapsed(),
            report.workers
        );
    }
    if !report.slowest.is_empty() {
        eprintln!("slowest declarations:");
        for (secs, k) in &report.slowest {
            let name = match &decls[*k] {
                slean_olean::ndjson::ExportDecl::Constant(c) => store.name_to_string(c.name()),
                slean_olean::ndjson::ExportDecl::Inductive { types, .. } => types
                    .first()
                    .map_or_else(String::new, |t| store.name_to_string(t.cval.name)),
            };
            eprintln!("  {secs:9.3} s  #{k} {name}");
        }
    }
    let result = report.result.clone();
    std::mem::forget(report);
    result.map(|()| decls.len())
}

/// `slean-kcheck FILE.ndjson ...` (and `--olean`): this package's `slean-kcheck` executable (see
/// its documentation), which runs it with the plain `slean` build's allocator.
pub fn main() -> i32 {
    // spec 010 FR38: glibc's heap as `leanchecker --from-export` has it (the driver tunes it at
    // its start). slean-rt-core is a dependency on Linux only.
    #[cfg(target_os = "linux")]
    slean_rt_core::alloc::tune_system_heap(slean_rt_core::alloc::CHECKER_MMAP_THRESHOLD_KIB);
    run().unwrap_or_else(|wrong| {
        eprintln!(
            "usage: slean-kcheck [check] FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--progress SECS] [--only NAME]... [--read-only] [--digest]\n{wrong}"
        );
        2
    })
}

/// Its exit code, or what is wrong with the command line.
fn run() -> Result<i32, String> {
    #[allow(unused_imports)]
    use slean_term::Terms;
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // `slean-kcheck check FILE …`: how the Lean Kernel Arena's entry has called it from the start.
    if args.first().is_some_and(|a| a == "check") {
        args.remove(0);
    }
    // `--olean`: re-verify .olean files.
    if args.iter().any(|a| a == "--olean") {
        return Ok(crate::kcheck::olean_check::main(&args));
    }
    let mut file = None;
    let mut threads = 4usize;
    let mut stats = false;
    let mut read_only = false;
    let mut digest = false;
    let mut slowest = 0usize;
    let mut progress: Option<u64> = None;
    let mut only_names: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" | "--threads" => {
                threads = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .ok_or("-j needs a thread count")?;
                // spec 010 FR58: the process's thread budget.
                slean_base::concurrency::set_budget(threads);
            }
            "--stats" => stats = true,
            "--read-only" => read_only = true,
            "--digest" => digest = true,
            "--only" => only_names.push(
                it.next()
                    .cloned()
                    .ok_or("--only needs a declaration name")?,
            ),
            "--progress" => {
                progress = Some(
                    it.next()
                        .and_then(|v| v.parse().ok())
                        .ok_or("--progress needs a period in seconds")?,
                );
            }
            "--slowest" => {
                slowest = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .ok_or("--slowest needs a count")?;
            }
            s if s.starts_with('-') => return Err(format!("unknown option {s}")),
            s => file = Some(s.to_string()),
        }
    }
    let file = file.ok_or("missing input file")?;
    let run = Run {
        threads,
        stats,
        digest,
        read_only,
        slowest,
        progress,
    };
    let export = match slean_olean::ndjson::ExportFile::open(std::path::Path::new(&file)) {
        Ok(file) => file,
        Err(e) => {
            println!("rejected: malformed export: {file}: {e}");
            return Ok(1);
        }
    };
    let export = match read_export(&export, &run) {
        Ok(e) => e,
        Err(e) => {
            // spec 014 FR27: Lean 4.38's kernel has no answer for an older format's inductive types.
            if let Some(format) = &e.older {
                println!(
                    "declined: format {format}, of Lean 4.37 or earlier: {e}, which Lean 4.38's kernel goes by (format 3.2.0)"
                );
                return Ok(2);
            }
            println!("rejected: malformed export: {e}");
            return Ok(1);
        }
    };
    // `--read-only`: the export reader alone (for measuring it).
    if read_only {
        println!("read {} declarations", export.decls.len());
        // (the process ends: to free it all would be measured too)
        std::mem::forget(export);
        return Ok(0);
    }
    let named = |n: &String| {
        let name = slean_base::names::printed(n).collect();
        let at = crate::find_decl(&export.store, &export.decls, &name);
        at.ok_or_else(|| format!("no declaration named {n} in the export"))
    };
    let only: Vec<_> = only_names.iter().map(named).collect::<Result<_, _>>()?;
    let only = (!only.is_empty()).then_some(only);
    let r = check_export(&export, &run, only);
    std::mem::forget(export);
    match r {
        Ok(n) => {
            println!("accepted {n} declarations");
            return Ok(0);
        }
        Err(e) => match e.error.failure() {
            crate::Failure::Reject => {
                println!("rejected: declaration #{} {e}", e.decl);
                return Ok(1);
            }
            crate::Failure::Malformed => {
                println!("rejected: malformed export: {}", e.error);
                return Ok(1);
            }
            crate::Failure::Decline => {
                println!("declined: declaration #{} {e}", e.decl);
                // spec 040 FR3: a feature slean does not support, marked as such.
                eprintln!("slean: unsupported: {}", e.error);
                return Ok(2);
            }
        },
    }
}
