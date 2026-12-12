//! `slean-kcheck FILE.ndjson [-j THREADS]`: `slean check` with the evaluation-based kernel and
//! nothing else. It links none of Lean's frontend, so it also builds with profile
//! instrumentation: `cargo xtask kbench-build --pgo` runs it on training exports to make the
//! profile `slean` is then built with (the kernel's functions are the same code in both).

#![forbid(unsafe_code)]

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut file = None;
    let mut threads = 4usize;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-j" => {
                threads = it
                    .next()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or_else(|| usage("-j needs a thread count"));
            }
            s if s.starts_with('-') => usage(&format!("unknown option {s}")),
            s => file = Some(s.to_string()),
        }
    }
    let file = file.unwrap_or_else(|| usage("missing input file"));
    let export = match slean_export::read_file(std::path::Path::new(&file), threads) {
        Ok(e) => e,
        Err(e) => {
            println!("rejected: malformed export: {e}");
            std::process::exit(1);
        }
    };
    let opts = slean_kernel::CheckOptions {
        threads: threads.max(1),
        only: None,
        slowest: 0,
        progress: None,
        keep_going: false,
    };
    let report = slean_kernel::nbe::check_export_nbe(&export.store, &export.decls, &opts);
    match report.result {
        Ok(()) => println!("accepted {} declarations", export.decls.len()),
        Err(e) => {
            println!("rejected: {e:?}");
            std::process::exit(1);
        }
    }
}

fn usage(msg: &str) -> ! {
    eprintln!("usage: slean-kcheck FILE.ndjson [-j THREADS]\n{msg}");
    std::process::exit(2);
}
