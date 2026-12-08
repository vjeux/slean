//! `cargo xtask lean-patches-check`: checks that a Lean built with slean's `lean-patches/` keeps
//! the compiled ABI that code compiled against the unpatched Lean relies on (INCREMENTAL.md,
//! section 11).
//!
//! Code compiled against the release (Mathlib's cached `.ir` and native code) calls Lean's
//! functions by name, including the `_redArg` and `_boxed` variants the compiler generates. A
//! patch may change function bodies, but each such function must still exist with the same
//! parameter types, borrow annotations and result type: a parameter turning from owned to
//! borrowed, for example, would make every precompiled caller's reference counting wrong.
//!
//! Two Lean builds also differ where the compiler's output depends on elaboration order, which
//! patches do not control: which module first realizes a `match` splitter, how closed terms are
//! numbered. Those declarations are private to their module (`_private.` names, `._closed_`
//! terms), so no other module can call them; they are listed apart.

use slean_ir::types::{Alt, Decl, Expr, FnBody, Instr, Terminal};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str =
    "  lean-patches-check --base <lib/lean> --patched <lib/lean> [--callers <dir>]... [--jobs N]
      Compare the IR declarations of two Lean library directories (for example the release
      toolchain's lib/lean and a `lean-build --patches lean-patches/` stage1 lib/lean): every
      declaration other modules can call must exist in --patched with the signature it has in
      --base (parameter types, borrow annotations, result type, extern or not). With --callers
      (directories of .ir files, such as Mathlib's .lake/build/lib/lean and its packages'), every
      Lean function those files call is checked too. Lists declarations the patches add.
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

/// Whether only the declaring module refers to the declaration: private declarations and the
/// compiler's auxiliaries (closed terms, lifted lambdas, specializations), which other modules
/// only reach by inlining the function that uses them, and `--callers` checks every call that
/// compiled code really makes.
fn module_internal(name: &str) -> bool {
    name.starts_with("_private.")
        || name.contains("._closed_")
        || name.contains("._lam_")
        || name.contains("._at_.")
}

fn callees(body: &FnBody, out: &mut BTreeSet<String>) {
    for i in &body.instrs {
        match i {
            Instr::Vdecl(_, _, Expr::Fap(f, _) | Expr::Pap(f, _)) => {
                out.insert(f.to_string());
            }
            Instr::Jdecl(_, _, b) => callees(b, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &body.term {
        for a in alts {
            match a {
                Alt::Ctor(_, b) | Alt::Default(b) => callees(b, out),
            }
        }
    }
}

/// Every `.ir` file under `dir`, decoded on `jobs` threads with large stacks (the IR decoder
/// recurses on nested bodies), passed to `f`.
fn for_each_ir<T: Send>(
    dir: &Path,
    jobs: usize,
    f: impl Fn(&[Decl]) -> T + Sync,
) -> Result<Vec<T>, String> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let mut files = Vec::new();
    crate::util::walk(dir, &mut files);
    files.retain(|f| f.extension().is_some_and(|e| e == "ir"));
    files.sort();
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Result<T, String>>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(file) = files.get(i) else { break };
                        let r = slean_ir::load::read_ir_file(file)
                            .map(|m| f(&m.decls))
                            .map_err(|e| format!("{}: {e}", file.display()));
                        results.lock().unwrap().push(r);
                    }
                })
                .expect("spawn");
        }
    });
    results.into_inner().unwrap().into_iter().collect()
}

fn signatures(dir: &Path, jobs: usize) -> Result<BTreeMap<String, String>, String> {
    let per_file = for_each_ir(dir, jobs, |decls| {
        decls
            .iter()
            .map(|d| (d.name().to_string(), signature(d)))
            .collect::<Vec<_>>()
    })?;
    let out: BTreeMap<String, String> = per_file.into_iter().flatten().collect();
    if out.is_empty() {
        return Err(format!("{}: no IR declarations found", dir.display()));
    }
    Ok(out)
}

pub const PORT_SIGS_USAGE: &str = "  port-sigs --lib <lib/lean> <Module>...
      For porting a module: its declarations that other modules can call (not private, not the
      compiler's closed terms, lambdas or specializations), with their compiled signatures
      (parameter types, borrow marks: `@&` is borrowed, result type), read from <Module>.ir in
      --lib (for example a stage1 build's lib/lean).
";

/// `cargo xtask port-sigs`: see [`PORT_SIGS_USAGE`].
pub fn port_sigs(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lib = None;
    let mut modules = Vec::new();
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lib" => lib = Some(PathBuf::from(args.next().ok_or("--lib needs a value")?)),
            m if !m.starts_with('-') => modules.push(m.to_string()),
            _ => return Err(format!("unknown argument {a}\n{PORT_SIGS_USAGE}")),
        }
    }
    let lib = lib.ok_or_else(|| format!("--lib is required\n{PORT_SIGS_USAGE}"))?;
    for m in &modules {
        let file = lib.join(m.replace('.', "/")).with_extension("ir");
        let ir =
            slean_ir::load::read_ir_file(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        println!("{m}:");
        for d in &ir.decls {
            let name = d.name().to_string();
            if !module_internal(&name) {
                println!("  {name} {}", signature(d));
            }
        }
    }
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut base = None;
    let mut patched = None;
    let mut callers = Vec::new();
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut args = args;
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--base" => base = Some(PathBuf::from(val()?)),
            "--patched" => patched = Some(PathBuf::from(val()?)),
            "--callers" => callers.push(PathBuf::from(val()?)),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let base = base.ok_or_else(|| format!("--base is required\n{USAGE}"))?;
    let patched = patched.ok_or_else(|| format!("--patched is required\n{USAGE}"))?;
    let b = signatures(&base, jobs)?;
    let p = signatures(&patched, jobs)?;
    let mut called: BTreeSet<String> = BTreeSet::new();
    for dir in &callers {
        let per_file = for_each_ir(dir, jobs, |decls| {
            let mut out = BTreeSet::new();
            for d in decls {
                if let Decl::Fdecl { body, .. } = d {
                    callees(body, &mut out);
                }
            }
            out
        })?;
        called.extend(per_file.into_iter().flatten());
    }
    let called_lean: BTreeSet<&String> = called.iter().filter(|n| b.contains_key(*n)).collect();
    let mut errors = Vec::new();
    let mut internal = Vec::new();
    for (name, sig) in &b {
        let problem = match p.get(name) {
            None => format!("missing in the patched library: {name} {sig}"),
            Some(s) if s != sig => {
                format!("signature changed: {name}\n  base:    {sig}\n  patched: {s}")
            }
            Some(_) => continue,
        };
        if module_internal(name) && !called_lean.contains(name) {
            internal.push(problem);
        } else {
            errors.push(problem);
        }
    }
    let added: Vec<&String> = p.keys().filter(|n| !b.contains_key(*n)).collect();
    println!(
        "{} declarations in the base library, {} in the patched one",
        b.len(),
        p.len()
    );
    if !callers.is_empty() {
        println!(
            "{} distinct functions called by the --callers code, {} of them Lean's",
            called.len(),
            called_lean.len()
        );
    }
    let (internal_added, added): (Vec<&String>, Vec<&String>) =
        added.into_iter().partition(|n| module_internal(n));
    println!("{} declarations added:", added.len());
    for n in &added {
        println!("  {n} {}", p[*n]);
    }
    println!(
        "module-internal differences (no other module can call these): {} changed or missing, {} added",
        internal.len(),
        internal_added.len()
    );
    for e in &internal {
        println!("  {}", e.replace('\n', "\n  "));
    }
    if errors.is_empty() {
        println!("every declaration other modules can call keeps its signature");
        Ok(())
    } else {
        for e in &errors {
            eprintln!("{e}");
        }
        Err(format!("{} declarations differ", errors.len()))
    }
}
