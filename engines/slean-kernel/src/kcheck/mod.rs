//! The kernel-only `slean check`: the export reader and the kernel, without Lean's frontend
//! (see the `slean-kcheck` binary), and `slean check --olean`, which re-verifies the
//! declarations of .olean files with the same kernel ([`olean_check`]; `slean` runs it too).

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

/// `slean-kcheck [check] FILE.ndjson ...` (and `--olean`): see the `slean-kcheck` binary's
/// documentation. The multi-call `lean` started as `kcheck` runs it (spec 004 FR26), and so does
/// this package's executable, with the plain `slean` build's allocator.
pub fn main() -> ! {
    run();
    std::process::exit(0)
}

/// spec 014 FR27: the format version of an export whose first line is lean4export's `meta` record
/// of a format older than 3.2.0 (Lean 4.38's, whose inductive types carry the five flags). Lean
/// 4.38's kernel takes the flags as its input, and older Lean's kernels computed what they say
/// otherwise (Lean 4.38's `Acc` eliminates only into `Prop`, an older `Acc.rec` into every
/// universe), so this branch's kernel has no verdict on such a file's inductive types: it declines
/// one that has them, as the official checker of Lean 4.38 does (one without them is checked).
/// `None` for anything else.
fn older_format(path: &std::path::Path) -> Option<String> {
    use std::io::Read;
    let mut f = std::fs::File::open(path).ok()?;
    let mut head = vec![0u8; 1 << 16];
    let mut n = 0;
    while n < head.len() {
        match f.read(&mut head[n..]) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(_) => return None,
        }
        if head[..n].contains(&b'\n') {
            break;
        }
    }
    let line = head[..n].split(|&b| b == b'\n').next()?;
    let mut ar = slean_olean::ndjson::Arenas::default();
    let slean_olean::ndjson::Rec::Meta(m) =
        slean_olean::ndjson::parse::parse_line(line, &mut ar).ok()?
    else {
        return None;
    };
    let mut parts = m.format_version.split('.').map(|x| x.parse::<u32>().ok());
    let (major, minor) = (parts.next()??, parts.next()??);
    ((major, minor) < (3, 2)).then(|| m.format_version.clone())
}

fn run() {
    #[allow(unused_imports)]
    use slean_term::Terms;
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `--olean`: re-verify .olean files, as `slean check --olean` does.
    if args.iter().any(|a| a == "--olean") {
        let rest = match args.first().map(String::as_str) {
            Some("check") => &args[1..],
            _ => &args[..],
        };
        std::process::exit(crate::kcheck::olean_check::main(rest));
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
    let mut it = args.iter().peekable();
    // `slean check`'s subcommand, so kbench can run this binary as it runs `slean`.
    if it.peek().is_some_and(|a| *a == "check") {
        it.next();
    }
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" | "--threads" => {
                threads = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or_else(|| usage("-j needs a thread count"));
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
    let t0 = std::time::Instant::now();
    let mib = std::fs::metadata(&file).map_or(usize::MAX, |m| (m.len() >> 20) as usize);
    // The expression index is built while the kernel starts (see below).
    let read_opts = slean_olean::ndjson::ReadOptions {
        defer_index: !read_only,
        // spec 014 FR26: the proofs out of memory but while checked.
        cold_proofs,
        // A checker reads no binder name (spec 014 DEC-20).
        skip_binder_names: true,
    };
    // spec 014 FR48: one reader thread for each MiB of the file, up to the kernel's threads: a
    // small export is read on one.
    let read_threads = threads.min(mib.saturating_add(1)).max(1);
    let mut export = match slean_olean::ndjson::read_file_with(
        std::path::Path::new(&file),
        read_threads,
        read_opts,
    ) {
        Ok(e) => e,
        Err(e) => {
            // spec 014 FR27: an older lean4export format's inductive types (without Lean 4.38's
            // flags) are declined, not rejected: this kernel has no verdict on them.
            if e.msg.contains(slean_olean::ndjson::parse::FLAGS_MISSING)
                && let Some(v) = older_format(std::path::Path::new(&file))
            {
                println!(
                    "declined: a lean4export {v} export (Lean v4.37.0 or earlier) with inductive types: this is Lean 4.38's kernel, whose inductive types carry lean4export 3.2.0's flags"
                );
                std::process::exit(2);
            }
            println!("rejected: malformed export: {e}");
            std::process::exit(1);
        }
    };
    if stats {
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
    if digest {
        eprintln!(
            "store digest {:016x}",
            crate::kcheck::store_digest(&export.store)
        );
    }
    // `--read-only`: the export reader alone (for measuring it).
    if read_only {
        println!("read {} declarations", export.decls.len());
        return;
    }
    if let Some((k, msg)) = quot_refused_for_mdata(&export) {
        let name = match &export.decls[k] {
            slean_olean::ndjson::ExportDecl::Constant(c) => export.store.name_to_string(c.name()),
            _ => String::new(),
        };
        println!("rejected: declaration #{k} {name}: {msg}");
        std::process::exit(1);
    }
    // spec 014 FR26: the pages of a checked declaration's own expressions that no type, no
    // definition's value and no inductive block reaches leave memory.
    let slab = export.slab.take();
    let names_only_earlier = export.names_only_earlier;
    let store = std::sync::Arc::new(export.store);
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
    if stats && checked.is_some() {
        eprintln!("{}", rss_line("before the check"));
    }
    let t1 = std::time::Instant::now();
    let opts = crate::CheckOptions {
        threads: threads.max(1),
        only: (!only_names.is_empty()).then(|| {
            only_names
                .iter()
                .map(|n| {
                    crate::find_decl(&*store, &export.decls, n).unwrap_or_else(|| {
                        usage(&format!("no declaration named {n} in the export"))
                    })
                })
                .collect()
        }),
        slowest,
        progress,
        keep_going: false,
        theorem_values: None,
        session_budget: None,
        checked,
        names_only_earlier,
    };
    // The store's expression index is built beside the workers: a lookup before it is done
    // waits for it.
    let report = std::thread::scope(|s| {
        s.spawn(|| store.build_deferred_index());
        crate::nbe::check_export_nbe(&*store, &export.decls, &opts)
    });
    if stats {
        eprintln!(
            "checked in {:.2?} on {} of {threads} workers",
            t1.elapsed(),
            report.workers
        );
    }
    if !report.slowest.is_empty() {
        eprintln!("slowest declarations:");
        for (secs, k) in &report.slowest {
            let name = match &export.decls[*k] {
                slean_olean::ndjson::ExportDecl::Constant(c) => store.name_to_string(c.name()),
                slean_olean::ndjson::ExportDecl::Inductive { types, .. } => types
                    .first()
                    .map_or_else(String::new, |t| store.name_to_string(t.cval.name)),
            };
            eprintln!("  {secs:9.3} s  #{k} {name}");
        }
    }
    match report.result {
        // The process ends here, without dropping the export and the report: freeing Mathlib's
        // 722 K declarations and the store's blocks one by one took 0.4 G instructions.
        Ok(()) => {
            println!("accepted {} declarations", export.decls.len());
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
        "usage: slean-kcheck [check] FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--progress SECS] [--only NAME]... [--read-only] [--digest]\n{msg}"
    );
    std::process::exit(2);
}

#[cfg(test)]
mod older_format_tests {
    /// spec 014 FR27: an export whose `meta` record names lean4export format 3.1.0 is of an older
    /// format (declined); 3.2.0's, a file without the record, or a missing file are read.
    #[test]
    fn an_older_formats_export_is_found_by_its_meta_record() {
        let dir = std::env::temp_dir().join(format!("slean-kcheck-meta-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let meta = |v: &str| {
            format!(
                "{{\"meta\":{{\"exporter\":{{\"name\":\"lean4export\",\"version\":\"{v}\"}},\"format\":{{\"version\":\"{v}\"}},\"lean\":{{\"githash\":\"0\",\"version\":\"4.34.1\"}}}}}}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n"
            )
        };
        let cases = [
            ("old.ndjson", meta("3.1.0"), Some("3.1.0".to_string())),
            ("new.ndjson", meta("3.2.0"), None),
            (
                "none.ndjson",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n".to_string(),
                None,
            ),
        ];
        for (name, text, want) in cases {
            let p = dir.join(name);
            std::fs::write(&p, text).unwrap();
            assert_eq!(super::older_format(&p), want, "{name}");
        }
        assert_eq!(super::older_format(&dir.join("missing.ndjson")), None);
        std::fs::remove_dir_all(&dir).ok();
    }
}
