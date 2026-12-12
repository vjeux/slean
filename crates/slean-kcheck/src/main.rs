//! `slean-kcheck [check] FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--only NAME]... [--read-only] [--digest]`
//! (and `slean-kcheck [check] --olean ...`, as `slean check --olean`): `slean check` with the
//! evaluation-based kernel and nothing else. It links none of Lean's frontend, so it builds in
//! seconds, also with profile instrumentation: `cargo xtask kbench-build --pgo` runs it on
//! training exports to make the profile `slean` is then built with (the kernel's functions are
//! the same code in both). Its verdicts, exit codes (0 accepted, 1 rejected, 2 declined) and
//! global allocator are those of the plain `slean check`, so `cargo xtask kbench --checker
//! slean=PATH/slean-kcheck` measures the kernel and the export reader as `slean check` runs them.

#![forbid(unsafe_code)]

use slean_term::Terms;

/// The plain `slean` build's allocator (transparent huge pages on large blocks).
#[global_allocator]
static GLOBAL: slean_kernel::alloc::HugePageAlloc = slean_kernel::alloc::HugePageAlloc;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // `--olean`: re-verify .olean files, as `slean check --olean` does.
    if args.iter().any(|a| a == "--olean") {
        let rest = match args.first().map(String::as_str) {
            Some("check") => &args[1..],
            _ => &args[..],
        };
        std::process::exit(slean_kcheck::olean_check::main(rest));
    }
    let mut file = None;
    let mut threads = 4usize;
    let mut stats = false;
    let mut read_only = false;
    let mut digest = false;
    let mut slowest = 0usize;
    let mut only_names: Vec<String> = Vec::new();
    let mut it = args.iter().peekable();
    // `slean check`'s subcommand, so kbench can run this binary as it runs `slean`.
    if it.peek().is_some_and(|a| *a == "check") {
        it.next();
    }
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" => {
                threads = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or_else(|| usage("-j needs a thread count"));
            }
            "--stats" => stats = true,
            "--read-only" => read_only = true,
            "--digest" => digest = true,
            "--only" => only_names.push(
                it.next()
                    .cloned()
                    .unwrap_or_else(|| usage("--only needs a declaration name")),
            ),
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
    // The expression index is built while the kernel starts (see below).
    let read_opts = slean_export::ReadOptions {
        defer_index: !read_only,
    };
    let export = match slean_export::read_file_with(std::path::Path::new(&file), threads, read_opts)
    {
        Ok(e) => e,
        Err(e) => {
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
    }
    if digest {
        eprintln!(
            "store digest {:016x}",
            slean_kcheck::store_digest(&export.store)
        );
    }
    // `--read-only`: the export reader alone (for measuring it).
    if read_only {
        println!("read {} declarations", export.decls.len());
        return;
    }
    let t1 = std::time::Instant::now();
    let opts = slean_kernel::CheckOptions {
        threads: threads.max(1),
        only: (!only_names.is_empty()).then(|| {
            only_names
                .iter()
                .map(|n| {
                    slean_kernel::find_decl(&export.store, &export.decls, n).unwrap_or_else(|| {
                        usage(&format!("no declaration named {n} in the export"))
                    })
                })
                .collect()
        }),
        slowest,
        progress: None,
        keep_going: false,
        theorem_values: None,
    };
    // Only the reference port looks terms up in the store's expression index: it is built
    // beside the workers, and a lookup before it is done waits for it.
    let report = std::thread::scope(|s| {
        s.spawn(|| export.store.build_deferred_index());
        slean_kernel::nbe::check_export_nbe(&export.store, &export.decls, &opts)
    });
    if stats {
        eprintln!("checked in {:.2?}", t1.elapsed());
    }
    if !report.slowest.is_empty() {
        eprintln!("slowest declarations:");
        for (secs, k) in &report.slowest {
            let name = match &export.decls[*k] {
                slean_export::ExportDecl::Constant(c) => export.store.name_to_string(c.name()),
                slean_export::ExportDecl::Inductive { types, .. } => types
                    .first()
                    .map_or_else(String::new, |t| export.store.name_to_string(t.cval.name)),
            };
            eprintln!("  {secs:9.3} s  #{k} {name}");
        }
    }
    match report.result {
        Ok(()) => println!("accepted {} declarations", export.decls.len()),
        Err(e) => match e.error.failure {
            slean_kernel::Failure::Reject => {
                println!("rejected: declaration #{} {e}", e.decl);
                std::process::exit(1);
            }
            slean_kernel::Failure::Decline => {
                println!("declined: declaration #{} {e}", e.decl);
                std::process::exit(2);
            }
        },
    }
}

fn usage(msg: &str) -> ! {
    eprintln!(
        "usage: slean-kcheck [check] FILE.ndjson [-j THREADS] [--stats] [--slowest N] [--only NAME]... [--read-only] [--digest]\n{msg}"
    );
    std::process::exit(2);
}
