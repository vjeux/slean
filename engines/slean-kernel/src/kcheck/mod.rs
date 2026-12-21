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

/// spec 014 FR22: Lean's kernel compares `Eq`'s and `Eq.refl`'s types with the expected ones
/// structurally, `mdata` included, when it adds the quotient (`check_eq_type` of `quot.cpp`), so
/// it refuses `init_quot` when the file writes either type with an `mdata` node, which the reader
/// dropped: the quotient declaration (its first record, `Quot`) and stock's message, or `None`.
pub fn quot_refused_for_mdata(export: &slean_olean::ndjson::Export) -> Option<(usize, String)> {
    use slean_olean::ndjson::ExportDecl;
    use slean_term::Terms;
    use slean_term::decl::{ConstantInfo, QuotKind};
    let k = export.decls.iter().position(
        |d| matches!(d, ExportDecl::Constant(ConstantInfo::Quot(q)) if q.kind == QuotKind::Type),
    )?;
    let named = |s: &str| {
        export
            .mdata_types
            .iter()
            .any(|&n| export.store.name_to_string(n) == s)
    };
    let msg = if named("Eq") {
        "failed to initialize quot module, 'Eq' has an expected type"
    } else if named("Eq.refl") {
        "failed to initialize quot module, unexpected type for 'Eq' type constructor"
    } else {
        return None;
    };
    Some((k, msg.to_string()))
}

/// How an export file is read and checked ([`read_export`], [`check_export`]).
#[derive(Clone, Debug, Default)]
pub struct Run {
    /// The kernel's workers, and up to as many reading threads (one per MiB of the file).
    pub threads: usize,
    /// The read's and the check's times on standard error.
    pub stats: bool,
    /// spec 014 FR26: the proofs out of memory but while checked.
    pub cold_proofs: bool,
    /// The store's digest on standard error (`--digest`, spec 014 FR5).
    pub digest: bool,
    /// The read alone: no expression index deferred to the check.
    pub read_only: bool,
    /// The slowest declarations to report on standard error.
    pub slowest: usize,
    /// A progress line on standard error every so many seconds.
    pub progress: Option<u64>,
}

/// The export file `file` read with slean-olean's parallel reader (spec 014 FR48: one reading
/// thread for each MiB of the file, up to the kernel's threads), or why it is no export.
pub fn read_export(
    file: &std::path::Path,
    run: &Run,
) -> Result<slean_olean::ndjson::Export, String> {
    let t0 = std::time::Instant::now();
    let mib = std::fs::metadata(file).map_or(usize::MAX, |m| (m.len() >> 20) as usize);
    let read_opts = slean_olean::ndjson::ReadOptions {
        // The expression index is built while the kernel starts ([`check_export`]).
        defer_index: !run.read_only,
        cold_proofs: run.cold_proofs,
        // A checker reads no binder name (spec 014 DEC-20).
        skip_binder_names: true,
    };
    let read_threads = run.threads.max(1).min(mib.saturating_add(1));
    let export = slean_olean::ndjson::read_file_with(file, read_threads, read_opts)
        .map_err(|e| e.to_string())?;
    if run.stats {
        eprintln!(
            "read {} lines, {} declarations, {} expression ids in {:.2?}",
            export.lines,
            export.decls.len(),
            export.store.expr_capacity(),
            t0.elapsed()
        );
        if let Some(b) = &export.slab {
            let (held, total) = (b[0], b.last().copied().unwrap_or(b[0]));
            eprintln!(
                "the store holds {held} of {total} expressions in memory, the proofs' in a file{}",
                if export.names_only_earlier {
                    ""
                } else {
                    " (some term names a later constant)"
                }
            );
        }
    }
    if run.digest {
        eprintln!("store digest {:016x}", store_digest(&export.store));
    }
    Ok(export)
}

/// The declarations of `export` checked by the kernel (`only`: just those), as Lean's kernel
/// checks them in order: how many there are, or the first the kernel rejects or declines. The
/// export is never dropped: the process ends after the check (freeing Mathlib's 722 K
/// declarations and the store's blocks one by one took 0.4 G instructions).
pub fn check_export(
    export: slean_olean::ndjson::Export,
    run: &Run,
    only: Option<Vec<usize>>,
) -> Result<usize, crate::CheckError> {
    use slean_term::Terms as _;
    if let Some((k, msg)) = quot_refused_for_mdata(&export) {
        let name = match &export.decls[k] {
            slean_olean::ndjson::ExportDecl::Constant(c) => export.store.name_to_string(c.name()),
            _ => String::new(),
        };
        return Err(crate::CheckError {
            decl: k,
            name,
            error: crate::KernelError {
                failure: crate::Failure::Reject,
                msg,
                detail: None,
            },
        });
    }
    let threads = run.threads.max(1);
    let slean_olean::ndjson::Export {
        store,
        decls,
        slab,
        names_only_earlier,
        ..
    } = export;
    let store = std::sync::Arc::new(store);
    // spec 014 FR26: the pages of a checked declaration's own expressions that no type, no
    // definition's value and no inductive block reaches leave memory.
    let checked = slab.map(|bounds| {
        let store = store.clone();
        let done = std::sync::atomic::AtomicUsize::new(0);
        crate::CheckedHook(std::sync::Arc::new(move |k: usize| {
            if let (Some(&lo), Some(&hi)) = (bounds.get(k), bounds.get(k + 1)) {
                store.evict_exprs(lo..hi);
            }
            // A check reads other declarations' proofs too (a shared term, an unfolded
            // theorem): now and then all of the file's pages leave memory.
            if done.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % 256 == 255
                && let (Some(&lo), Some(&hi)) = (bounds.first(), bounds.last())
            {
                store.evict_exprs(lo..hi);
            }
        }))
    });
    if run.stats && checked.is_some() {
        eprintln!("{}", rss_line("before the check"));
    }
    let t1 = std::time::Instant::now();
    let opts = crate::CheckOptions {
        threads,
        only,
        slowest: run.slowest,
        progress: run.progress,
        keep_going: false,
        theorem_values: None,
        session_budget: None,
        checked,
        names_only_earlier,
    };
    // The store's expression index is built beside the workers, on a helper the process's thread
    // budget lends (spec 010 FR58), else first: a lookup before it is done waits for it.
    let ((), report) = slean_base::concurrency::join(
        || store.build_deferred_index(),
        || crate::nbe::check_export_nbe(&*store, &decls, &opts),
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
    let n = decls.len();
    let result = report.result.clone();
    std::mem::forget((decls, store, report));
    result.map(|()| n)
}

/// `slean-kcheck FILE.ndjson ...` (and `--olean`): this package's `slean-kcheck` executable (see
/// its documentation), which runs it with the plain `slean` build's allocator.
pub fn main() -> ! {
    // spec 010 FR38: glibc's heap as `leanchecker --from-export` has it (the driver tunes it at
    // its start). slean-rt-core is a dependency on Linux only.
    #[cfg(target_os = "linux")]
    slean_rt_core::alloc::tune_system_heap(slean_rt_core::alloc::CHECKER_MMAP_THRESHOLD_KIB);
    run();
    std::process::exit(0)
}

fn run() {
    #[allow(unused_imports)]
    use slean_term::Terms;
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `--olean`: re-verify .olean files.
    if args.iter().any(|a| a == "--olean") {
        std::process::exit(crate::kcheck::olean_check::main(&args));
    }
    let mut file = None;
    let mut threads = 4usize;
    let mut stats = false;
    let mut cold_proofs = false;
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
                    .unwrap_or_else(|| usage("-j needs a thread count"));
                // spec 010 FR58: the process's thread budget.
                slean_base::concurrency::set_budget(threads);
            }
            "--stats" => stats = true,
            "--cold-proofs" => cold_proofs = true,
            "--read-only" => read_only = true,
            "--digest" => digest = true,
            "--only" => only_names.push(
                it.next()
                    .cloned()
                    .unwrap_or_else(|| usage("--only needs a declaration name")),
            ),
            "--progress" => {
                progress = Some(
                    it.next()
                        .and_then(|v| v.parse().ok())
                        .unwrap_or_else(|| usage("--progress needs a period in seconds")),
                );
            }
            "--slowest" => {
                slowest = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or_else(|| usage("--slowest needs a count"));
            }
            s if s.starts_with('-') => usage(&format!("unknown option {s}")),
            s => file = Some(s.to_string()),
        }
    }
    let file = file.unwrap_or_else(|| usage("missing input file"));
    let run = Run {
        threads,
        stats,
        cold_proofs,
        digest,
        read_only,
        slowest,
        progress,
    };
    let export = match read_export(std::path::Path::new(&file), &run) {
        Ok(e) => e,
        Err(e) => {
            println!("rejected: malformed export: {e}");
            std::process::exit(1);
        }
    };
    // `--read-only`: the export reader alone (for measuring it).
    if read_only {
        println!("read {} declarations", export.decls.len());
        std::process::exit(0);
    }
    let only = (!only_names.is_empty()).then(|| {
        only_names
            .iter()
            .map(|n| {
                crate::find_decl(&export.store, &export.decls, n)
                    .unwrap_or_else(|| usage(&format!("no declaration named {n} in the export")))
            })
            .collect()
    });
    match check_export(export, &run, only) {
        Ok(n) => {
            println!("accepted {n} declarations");
            std::process::exit(0);
        }
        Err(e) => match e.error.failure {
            crate::Failure::Reject => {
                println!("rejected: declaration #{} {e}", e.decl);
                std::process::exit(1);
            }
            crate::Failure::Decline => {
                println!("declined: declaration #{} {e}", e.decl);
                // spec 040 FR3: a feature slean does not support, marked as such.
                eprintln!("slean: unsupported: {}", e.error.msg);
                std::process::exit(2);
            }
        },
    }
}

/// The process's resident memory, for `--stats`.
fn rss_line(at: &str) -> String {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let f = |k: &str| {
        s.lines()
            .find(|l| l.starts_with(k))
            .map(|l| l.split_whitespace().nth(1).unwrap_or("?").to_string())
            .unwrap_or_default()
    };
    format!(
        "{at}: RssAnon {} kB, RssFile {} kB",
        f("RssAnon:"),
        f("RssFile:")
    )
}

fn usage(msg: &str) -> ! {
    eprintln!(
        "usage: slean-kcheck FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--progress SECS] [--only NAME]... [--read-only] [--digest]\n{msg}"
    );
    std::process::exit(2);
}
