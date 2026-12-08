//! `cargo xtask lean-patches-check`: checks that a Lean built with slean's `lean-patches/` keeps
//! the compiled ABI of every function of the unpatched Lean (INCREMENTAL.md, section 11).
//!
//! Code compiled against the unpatched Lean (Mathlib's cached `.ir` and native code) calls Lean's
//! functions by name, including the `_redArg` and `_boxed` variants that the compiler generates.
//! A patch may change function bodies, but every IR declaration of the unpatched library must
//! still exist with the same parameter types, borrow annotations and result type: a parameter
//! turning from owned to borrowed, for example, would make every precompiled caller's reference
//! counting wrong.

use slean_ir::types::Decl;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  lean-patches-check --base <lib/lean> --patched <lib/lean> [--jobs N]
      Compare the IR declarations of two Lean library directories (for example the release
      toolchain's lib/lean and a `lean-build --patches lean-patches/` stage1 lib/lean): every
      declaration of --base must exist in --patched with the same signature (parameter types,
      borrow annotations, result type, extern or not). Lists declarations the patches add.
";

/// A declaration's ABI as a printable string: kind, parameters with borrow marks, result type.
fn signature(d: &Decl) -> String {
    let kind = match d {
        Decl::Fdecl { .. } => "def",
        Decl::Extern { .. } => "extern",
    };
    let params: Vec<String> = d
        .params()
        .iter()
        .map(|p| format!("{}{:?}", if p.borrow { "@& " } else { "" }, p.ty))
        .collect();
    format!("{kind} ({}) : {:?}", params.join(", "), d.result_type())
}

/// Each file's declarations and their signatures, or the file's load error.
type FileSignatures = Result<Vec<(String, String)>, String>;

fn signatures(dir: &Path, jobs: usize) -> Result<BTreeMap<String, String>, String> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let mut files = Vec::new();
    crate::util::walk(dir, &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "ir"));
    files.sort();
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<FileSignatures>> = Mutex::new(Vec::new());
    // The IR decoder recurses on nested bodies: give the workers the main thread's stack size.
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(f) = files.get(i) else { break };
                        let r = slean_ir::load::read_ir_file(f)
                            .map(|m| {
                                m.decls
                                    .iter()
                                    .map(|d| (d.name().to_string(), signature(d)))
                                    .collect::<Vec<_>>()
                            })
                            .map_err(|e| format!("{}: {e}", f.display()));
                        results.lock().unwrap().push(r);
                    }
                })
                .expect("spawn");
        }
    });
    let mut out = BTreeMap::new();
    for r in results.into_inner().unwrap() {
        for (n, s) in r? {
            out.insert(n, s);
        }
    }
    if out.is_empty() {
        return Err(format!("{}: no IR declarations found", dir.display()));
    }
    Ok(out)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut base = None;
    let mut patched = None;
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut args = args;
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--base" => base = Some(PathBuf::from(val()?)),
            "--patched" => patched = Some(PathBuf::from(val()?)),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let base = base.ok_or_else(|| format!("--base is required\n{USAGE}"))?;
    let patched = patched.ok_or_else(|| format!("--patched is required\n{USAGE}"))?;
    let b = signatures(&base, jobs)?;
    let p = signatures(&patched, jobs)?;
    let mut errors = Vec::new();
    for (name, sig) in &b {
        match p.get(name) {
            None => errors.push(format!("missing in the patched library: {name} {sig}")),
            Some(s) if s != sig => errors.push(format!(
                "signature changed: {name}\n  base:    {sig}\n  patched: {s}"
            )),
            Some(_) => {}
        }
    }
    let added: Vec<&String> = p.keys().filter(|n| !b.contains_key(*n)).collect();
    println!(
        "{} declarations in the base library, {} in the patched one, {} added by the patches:",
        b.len(),
        p.len(),
        added.len()
    );
    for n in &added {
        println!("  {n} {}", p[*n]);
    }
    if errors.is_empty() {
        println!("every base declaration keeps its signature");
        Ok(())
    } else {
        for e in &errors {
            eprintln!("{e}");
        }
        Err(format!("{} declarations differ", errors.len()))
    }
}
