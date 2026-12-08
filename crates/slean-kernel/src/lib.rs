//! The slean type checker: Lean 4's kernel logic (inductive types including nested and
//! mutual ones, recursors, quotients, `Nat` and `String` literal extensions, proof
//! irrelevance, eta for functions and structures, unit-like types) on hash-consed
//! terms.
//!
//! The kernel is a port of Lean 4's `src/kernel` (v4.36.0, Apache 2.0) onto
//! [`slean_term`]: caches are keyed by 32-bit ids and structural equality is id
//! equality.
//!
//! [`check_export`] checks the declarations of an export in order; each declaration
//! sees only the constants declared before it.

#![warn(missing_docs)]

mod decl;
pub mod env;
mod expr;
pub mod inductive;
mod level;
pub mod names;
pub mod tc;

pub use env::Env;
pub use tc::{Checker, Failure, KernelError, R};

use slean_term::decl::*;
use slean_term::*;

/// Why an export was not accepted.
#[derive(Clone, Debug)]
pub struct CheckError {
    /// The index of the failing declaration in the export.
    pub decl: usize,
    /// The name of a constant of that declaration.
    pub name: String,
    /// The kernel error.
    pub error: KernelError,
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.name, self.error.msg)
    }
}

fn decl_name(d: &ExportDecl) -> Option<NameId> {
    match d {
        ExportDecl::Constant(c) => Some(c.name()),
        ExportDecl::Inductive { types, .. } => types.first().map(|t| t.cval.name),
    }
}

/// The environment of an export: every constant, with the index of its declaration as
/// its order.
pub fn build_env(store: &Frozen, decls: &[ExportDecl]) -> Result<Env, CheckError> {
    let mut env = Env::new();
    for (k, d) in decls.iter().enumerate() {
        let mut add = |info: ConstantInfo| -> Result<(), CheckError> {
            let n = info.name();
            if !env.add(info, k as u32) {
                return Err(CheckError {
                    decl: k,
                    name: store.name_to_string(n),
                    error: KernelError {
                        failure: Failure::Reject,
                        msg: format!("already declared '{}'", store.name_to_string(n)),
                    },
                });
            }
            Ok(())
        };
        match d {
            ExportDecl::Constant(c) => add(c.clone())?,
            ExportDecl::Inductive { types, ctors, recs } => {
                for t in types {
                    add(ConstantInfo::Induct(t.clone()))?;
                }
                for c in ctors {
                    add(ConstantInfo::Ctor(c.clone()))?;
                }
                for r in recs {
                    add(ConstantInfo::Rec(r.clone()))?;
                }
            }
        }
    }
    Ok(env)
}

/// Local terms a worker keeps before starting a new session.
const SESSION_EXPRS: usize = 1 << 22;

/// Checks declaration `k` of an export with `tc`, whose environment holds the whole
/// export.
pub fn check_decl(tc: &mut Checker<'_>, decls: &[ExportDecl], k: usize) -> R<()> {
    tc.limit = k as u32;
    match &decls[k] {
        ExportDecl::Constant(c) => {
            let mut block = Vec::new();
            if let ConstantInfo::Defn(d) = c
                && d.safety == DefinitionSafety::Unsafe
            {
                for &n in &d.all {
                    if n != d.cval.name
                        && let Some(e) = tc.env.get(n)
                    {
                        block.push(e.info.clone());
                    }
                }
            }
            tc.check_constant(c, &block)
        }
        ExportDecl::Inductive { types, ctors, recs } => {
            tc.check_inductive_block(types, ctors, recs)
        }
    }
}

/// Checks every declaration of an export on `threads` kernel threads, each with a
/// large stack (see [`tc::STACK_SIZE`]).
///
/// Workers take consecutive chunks of declarations from a shared counter, so each
/// worker checks its declarations in increasing order: a worker's caches only hold
/// facts about terms of earlier declarations, whose constants are all visible to later
/// ones. A rejection anywhere stops the others; the error reported is the rejection
/// of lowest index found (or a decline if nothing was rejected).
pub fn check_export(
    store: &Frozen,
    decls: &[ExportDecl],
    threads: usize,
) -> Result<(), CheckError> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let env = build_env(store, decls)?;
    let threads = threads.clamp(1, 1024);
    const CHUNK: usize = 16;
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let errors: Mutex<Vec<CheckError>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for i in 0..threads {
            let (env, next, stop, errors) = (&env, &next, &stop, &errors);
            let h = std::thread::Builder::new()
                .name(format!("slean-kernel-{i}"))
                .stack_size(tc::STACK_SIZE)
                .spawn_scoped(s, move || {
                    let mut tc = Checker::new(store, env);
                    tc.set_stack_room(tc::STACK_SIZE - tc::STACK_MARGIN);
                    loop {
                        let start = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if start >= decls.len() || stop.load(Ordering::Relaxed) {
                            break;
                        }
                        for k in start..(start + CHUNK).min(decls.len()) {
                            if tc.st.num_local_exprs() > SESSION_EXPRS {
                                tc.reset_session();
                            }
                            if let Err(e) = check_decl(&mut tc, decls, k) {
                                let name = decl_name(&decls[k])
                                    .map_or_else(String::new, |n| store.name_to_string(n));
                                if e.failure == Failure::Reject {
                                    stop.store(true, Ordering::Relaxed);
                                }
                                errors
                                    .lock()
                                    .unwrap_or_else(|p| p.into_inner())
                                    .push(CheckError {
                                        decl: k,
                                        name,
                                        error: *e,
                                    });
                                // A worker's later declarations may depend on this one.
                                tc.reset_session();
                            }
                            if stop.load(Ordering::Relaxed) {
                                break;
                            }
                        }
                    }
                })
                .expect("spawn a kernel thread");
            handles.push(h);
        }
        for h in handles {
            if h.join().is_err() {
                errors
                    .lock()
                    .unwrap_or_else(|p| p.into_inner())
                    .push(CheckError {
                        decl: 0,
                        name: String::new(),
                        error: KernelError {
                            failure: Failure::Decline,
                            msg: "internal error: the kernel panicked".into(),
                        },
                    });
            }
        }
    });
    let errors = errors.into_inner().unwrap_or_else(|p| p.into_inner());
    let best = errors
        .iter()
        .filter(|e| e.error.failure == Failure::Reject)
        .min_by_key(|e| e.decl)
        .or_else(|| errors.iter().min_by_key(|e| e.decl));
    match best {
        Some(e) => Err(e.clone()),
        None => Ok(()),
    }
}
