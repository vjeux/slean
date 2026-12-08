//! `slean check --olean --roots=A,B <search dir>... [--modules=X,Y] [-j THREADS] [--kernel nbe|ref] [--stats]`:
//! re-verify every declaration of the .olean files of an import closure with slean's kernel
//! (with `--modules`, only the declarations of those modules; the others are trusted).
//!
//! The constants are decoded from the .olean files (slean-olean), grouped into declaration
//! records in an order where each refers only to earlier ones, and checked in parallel. Unlike
//! `slean check FILE.ndjson`, every declaration is checked even after a failure, and all
//! failures are reported. Exit codes as for exports: 0 accepted, 1 rejected, 2 declined.

use slean_kernel::{Checker, Failure, check_decl, tc};
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean::decls::closure_decls;
use slean_term::Terms;
use slean_term::decl::ExportDecl;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Local terms a worker keeps before starting a new session.
const SESSION_EXPRS: usize = 1 << 22;
/// Declarations a worker takes at a time (consecutive, so each worker's order increases).
const CHUNK: usize = 16;

fn usage(msg: &str) -> i32 {
    eprintln!(
        "usage: slean check --olean --roots=A,B <search dir>... [-j THREADS] [--kernel nbe|ref] [--stats]"
    );
    eprintln!("slean: unsupported: {msg}");
    2
}

fn decl_name(store: &slean_term::Frozen, d: &ExportDecl) -> String {
    match d {
        ExportDecl::Constant(c) => store.name_to_string(c.name()),
        ExportDecl::Inductive { types, .. } => types
            .first()
            .map_or_else(String::new, |t| store.name_to_string(t.cval.name)),
    }
}

/// Runs the command; returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut roots = Vec::new();
    let mut dirs = Vec::new();
    let mut threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut stats = false;
    // The evaluation-based checker (`--kernel nbe`, the default) or the reference port.
    let mut nbe = true;
    let mut only: Option<Vec<slean_olean::closure::ModName>> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--olean" => {}
            "-j" | "--threads" => {
                let Some(v) = it.next() else {
                    return usage("-j needs a value");
                };
                match v.parse() {
                    Ok(n) => threads = n,
                    Err(_) => return usage(&format!("bad thread count {v:?}")),
                }
            }
            "--stats" => stats = true,
            "--kernel" => match it.next().map(String::as_str) {
                Some("nbe") => nbe = true,
                Some("ref") => nbe = false,
                v => return usage(&format!("--kernel takes nbe or ref, not {v:?}")),
            },
            s if s.starts_with("--roots=") => {
                roots.extend(s["--roots=".len()..].split(',').map(mod_name));
            }
            s if s.starts_with("--modules=") => {
                only = Some(s["--modules=".len()..].split(',').map(mod_name).collect());
            }
            s if s.starts_with('-') => return usage(&format!("unknown option {s}")),
            s => dirs.push(PathBuf::from(s)),
        }
    }
    if roots.is_empty() || dirs.is_empty() {
        return usage("--roots and at least one search directory are required");
    }
    let threads = threads.clamp(1, 1024);

    let t0 = Instant::now();
    let closure = match open_closure(&SearchPath::new(dirs), &roots) {
        Ok(c) => c,
        Err(e) => {
            println!("rejected: {e}");
            return 1;
        }
    };
    let t_open = t0.elapsed();
    let t1 = Instant::now();
    let input = match closure_decls(&closure) {
        Ok(d) => d,
        Err(e) => {
            println!("rejected: {e}");
            return 1;
        }
    };
    let t_decode = t1.elapsed();
    let (store, decls) = (&input.store, &input.decls);
    let t2 = Instant::now();
    let env = match slean_kernel::build_env(store, decls) {
        Ok(env) => env,
        Err(e) => {
            println!("rejected: declaration #{} {e}", e.decl);
            return 1;
        }
    };
    let t_env = t2.elapsed();
    if stats {
        eprintln!(
            "{} modules opened in {t_open:.2?}; {} declarations ({} repeated constants skipped), {} expression ids decoded and ordered in {t_decode:.2?}; environment in {t_env:.2?}",
            closure.len(),
            decls.len(),
            input.duplicates.len(),
            store.expr_capacity(),
        );
    }

    // The records to check: all, or those of the `--modules`.
    let todo: Vec<usize> = match &only {
        None => (0..decls.len()).collect(),
        Some(ms) => {
            let wanted: Vec<u32> = closure
                .iter()
                .enumerate()
                .filter(|(_, m)| ms.contains(&m.name))
                .map(|(i, _)| i as u32)
                .collect();
            if wanted.len() != ms.len() {
                return usage("a --modules entry is not in the closure");
            }
            (0..decls.len())
                .filter(|&k| wanted.contains(&input.module_of[k]))
                .collect()
        }
    };
    let todo = &todo;
    let t3 = Instant::now();
    let next = AtomicUsize::new(0);
    let failures: Mutex<Vec<(usize, Failure, String)>> = Mutex::new(Vec::new());
    let slowest: Mutex<Vec<(Duration, usize)>> = Mutex::new(Vec::new());
    // The evaluation-based workers share one table of term supports.
    let supports = slean_kernel::nbe::TermSupports::new(store);
    let supports = &supports;
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for i in 0..threads {
            let (env, next, failures, slowest) = (&env, &next, &failures, &slowest);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(tc::STACK_SIZE)
                .spawn_scoped(s, move || {
                    let mut w = nbe.then(|| {
                        let mut w = slean_kernel::nbe::Worker::with_supports(store, env, supports);
                        w.set_stack_room(tc::STACK_SIZE);
                        w
                    });
                    let mut tc = (!nbe).then(|| {
                        let mut tc = Checker::new(store, env);
                        tc.set_stack_room(tc::STACK_SIZE - tc::STACK_MARGIN);
                        tc
                    });
                    let mut mine: Vec<(Duration, usize)> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if start >= todo.len() {
                            break;
                        }
                        for &k in &todo[start..(start + CHUNK).min(todo.len())] {
                            if let Some(tc) = &mut tc
                                && tc.st.num_local_exprs() > SESSION_EXPRS
                            {
                                tc.reset_session();
                            }
                            let t = Instant::now();
                            let r = match (&mut w, &mut tc) {
                                (Some(w), _) => w.check(decls, k),
                                (None, Some(tc)) => check_decl(tc, decls, k),
                                (None, None) => unreachable!("one checker per worker"),
                            };
                            mine.push((t.elapsed(), k));
                            if let Err(e) = r {
                                failures.lock().unwrap_or_else(|p| p.into_inner()).push((
                                    k,
                                    e.failure,
                                    e.msg.clone(),
                                ));
                                if let Some(w) = &mut w {
                                    w.reset();
                                }
                                if let Some(tc) = &mut tc {
                                    tc.reset_session();
                                }
                            }
                        }
                    }
                    mine.sort_unstable_by(|a, b| b.cmp(a));
                    mine.truncate(10);
                    slowest
                        .lock()
                        .unwrap_or_else(|p| p.into_inner())
                        .extend(mine);
                })
                .expect("spawn a kernel thread");
            handles.push(h);
        }
        for h in handles {
            if h.join().is_err() {
                failures.lock().unwrap_or_else(|p| p.into_inner()).push((
                    usize::MAX,
                    Failure::Decline,
                    "internal error: the kernel panicked".into(),
                ));
            }
        }
    });
    let t_check = t3.elapsed();
    let mut failures = failures.into_inner().unwrap_or_else(|p| p.into_inner());
    failures.sort_by_key(|f| f.0);
    let rejected = failures.iter().filter(|f| f.1 == Failure::Reject).count();
    let declined = failures.len() - rejected;
    let limit = std::env::var("SLEAN_CHECK_SHOW")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(50);
    for (k, f, msg) in failures.iter().take(limit) {
        let name = decls
            .get(*k)
            .map_or_else(String::new, |d| decl_name(store, d));
        let module = input.module_of.get(*k).map_or_else(String::new, |&m| {
            slean_olean::closure::mod_name_string(&closure[m as usize].name)
        });
        let what = if *f == Failure::Reject {
            "rejected"
        } else {
            "declined"
        };
        println!("{what}: declaration #{k} {name} (in {module}): {msg}");
    }
    if stats {
        let mut slowest = slowest.into_inner().unwrap_or_else(|p| p.into_inner());
        slowest.sort_unstable_by(|a, b| b.cmp(a));
        for (d, k) in slowest.iter().take(10) {
            eprintln!("  {d:.2?} {}", decl_name(store, &decls[*k]));
        }
        eprintln!(
            "checked {} declarations on {threads} threads in {t_check:.2?} (total {:.2?})",
            todo.len(),
            t0.elapsed()
        );
    }
    if rejected > 0 {
        println!(
            "rejected {rejected} of {} declarations ({declined} declined)",
            decls.len()
        );
        1
    } else if declined > 0 {
        println!("declined {declined} of {} declarations", todo.len());
        2
    } else {
        println!("accepted {} declarations", todo.len());
        0
    }
}
