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
//!
//! Memory safety (SAFETY.md, spec 003 FR2): a tier-1 crate with an `unsafe` budget
//! (`cargo xtask unsafe-report --check`). Its `unsafe` is the evaluation-based checker's
//! unchecked reads of its value and environment arenas, all in `nbe::arena`, whose module
//! documentation states the invariant they rely on; the shared table of the constants each term
//! names is
//! [`slean_term::zeroed_atomics`]'s, and the huge-page allocator slean-rt-core's.

#![warn(missing_docs)]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod alloc;
pub mod builtins;
pub mod env;
pub mod error;
pub mod expr;
pub mod kcheck;
pub mod level;
pub mod limits;
pub mod loader;
pub mod names;
pub mod nbe;

pub use env::Env;
pub use error::{Failure, KernelError, R};
pub use expr::{expr_eqv, instantiate_rev, lift_loose_bvars, lower_loose_bvars};
pub use level::{mk_level_imax_prime, mk_level_max_prime};
pub use loader::{EnvLoader, Loading, NativeError, NativeValue, NoLoader};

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

pub(crate) fn decl_name(d: &ExportDecl) -> Option<NameId> {
    match d {
        ExportDecl::Constant(c) => Some(c.name()),
        ExportDecl::Inductive { types, .. } => types.first().map(|t| t.cval.name),
    }
}

/// The environment of an export: every constant, with the index of its declaration as
/// its order.
pub fn build_env<'d>(store: &Frozen, decls: &'d [ExportDecl]) -> Result<Env<'d>, CheckError> {
    build_env_below(env::OWNED as usize, store, decls)
}

/// [`build_env`] of fewer than `most` declarations, whose index is their constants' order and place:
/// an export of more is declined (spec 014 FR82).
fn build_env_below<'d>(
    most: usize,
    store: &Frozen,
    decls: &'d [ExportDecl],
) -> Result<Env<'d>, CheckError> {
    if let Some(d) = decls.get(most - 1) {
        return Err(CheckError {
            decl: most - 1,
            name: decl_name(d).map_or_else(String::new, |n| store.name_to_string(n)),
            error: KernelError {
                failure: Failure::Decline,
                msg: format!("an export of {most} declarations or more"),
                detail: None,
            },
        });
    }
    let mut env = Env::of_decls(decls);
    for (k, d) in decls.iter().enumerate() {
        let mut add = |info: Option<ConstantInfo>| -> Result<(), CheckError> {
            let (n, added) = match info {
                // An inductive block's constants: the environment's own.
                Some(info) => (info.name(), env.add(info, k as u32)),
                // A constant: read in place from its declaration.
                None => (
                    crate::decl_name(d).unwrap_or(NameId::ANONYMOUS),
                    env.add_decl(k, k as u32),
                ),
            };
            if !added {
                return Err(CheckError {
                    decl: k,
                    name: store.name_to_string(n),
                    error: KernelError {
                        failure: Failure::Reject,
                        msg: format!(
                            "constant has already been declared '{}'",
                            store.name_to_string(n)
                        ),
                        detail: None,
                    },
                });
            }
            Ok(())
        };
        match d {
            ExportDecl::Constant(_) => add(None)?,
            ExportDecl::Inductive { types, ctors, recs } => {
                for t in types {
                    add(Some(ConstantInfo::Induct(t.clone())))?;
                }
                for c in ctors {
                    add(Some(ConstantInfo::Ctor(c.clone())))?;
                }
                for r in recs {
                    add(Some(ConstantInfo::Rec(r.clone())))?;
                }
            }
        }
    }
    check_quot_names(store, &env)?;
    Ok(env)
}

/// In an export that holds the quotient package, `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`
/// are its constants of their kinds (spec 014 FR20): Lean's kernel declares the four together
/// (`add_quot`), each name free then, so a constant of one of these names declared as anything
/// else beside the package was declared before it (which then cannot be added) or after it
/// (declared twice). Without the package (a `prelude` file that never initializes it) the
/// names are free, as in Lean.
fn check_quot_names(store: &Frozen, env: &Env<'_>) -> Result<(), CheckError> {
    if !env.iter().any(|e| matches!(e.info, ConstantInfo::Quot(_))) {
        return Ok(());
    }
    let mut l = slean_term::Local::new(store);
    let names = names::Names::new(&mut l);
    for n in [names.quot, names.quot_mk, names.quot_lift, names.quot_ind] {
        let Some(e) = env.get(n) else {
            continue;
        };
        let want = builtins::quot_kind_of(&names, n);
        if !matches!(e.info, ConstantInfo::Quot(q) if Some(q.kind) == want) {
            return Err(CheckError {
                decl: e.order as usize,
                name: store.name_to_string(n),
                error: KernelError {
                    failure: Failure::Reject,
                    msg: format!(
                        "'{}' is a name of the quotient package and is declared as something else",
                        store.name_to_string(n)
                    ),
                    detail: None,
                },
            });
        }
    }
    Ok(())
}

/// What [`nbe::check_export_nbe`] checks and measures.
#[derive(Clone, Debug)]
pub struct CheckOptions {
    /// Kernel threads.
    pub threads: usize,
    /// Check only these declarations (indices into the export's declarations); all
    /// declarations are still in the environment.
    pub only: Option<Vec<usize>>,
    /// Report the time of this many slowest declarations.
    pub slowest: usize,
    /// Print the declarations in flight every this many seconds (evaluation-based checker).
    pub progress: Option<u64>,
    /// Check every declaration even after a rejection, and report every failure
    /// ([`CheckReport::errors`]; evaluation-based checker).
    pub keep_going: bool,
    /// Where the values of theorems left out of the store (`ExprId::NONE`) come from.
    pub theorem_values: Option<TheoremSource>,
    /// The values the evaluation-based checker's workers keep together before their sessions
    /// restart ([`nbe::session_values_within`], spec 014 FR17); `None`: its default budget. A
    /// check of many small declarations (an `.olean` closure's) is as fast with less.
    pub session_budget: Option<usize>,
    /// Told each declaration's index once its check is done (spec 014 FR26: its proof's pages
    /// can leave memory).
    pub checked: Option<CheckedHook>,
    /// The declarations name only constants before them, but an inductive block its own, as the
    /// export's reader found (spec 014 FR57): the check makes no pass of its own over the store's
    /// expressions to find it (one that reads every proof, which a store keeping them in a file
    /// faults back into memory) and keeps no table of every expression's constants.
    pub names_only_earlier: bool,
}

/// [`CheckOptions::checked`].
#[derive(Clone)]
pub struct CheckedHook(pub std::sync::Arc<dyn Fn(usize) + Send + Sync>);

impl std::fmt::Debug for CheckedHook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CheckedHook")
    }
}

/// Theorem values kept outside the store the declarations' terms are in (`slean-kcheck --olean
/// --cold-proofs` leaves them in the `.olean` files, spec 014 FR26): a theorem whose value is `ExprId::NONE` gets it from
/// here, decoded into the overlay of the checker that needs it, which drops it with its
/// session, so a check holds only the proofs of the declarations in flight (spec 014 FR12).
pub trait TheoremValues: Send + Sync {
    /// The value of theorem `name`, decoded into `local`.
    fn value(&self, name: NameId, local: &mut slean_term::Local<'_>) -> Result<ExprId, String>;

    /// [`TheoremValues::value`] for a worker's session `session` (a number no other session of
    /// any worker has): a source MAY keep what it decoded into `local` for the session's later
    /// values, as the overlay's terms stay valid until the session ends (spec 014 FR26).
    fn value_in_session(
        &self,
        name: NameId,
        local: &mut slean_term::Local<'_>,
        session: u64,
    ) -> Result<ExprId, String> {
        let _ = session;
        self.value(name, local)
    }

    /// Whether every value this source holds names only constants declared at or before its
    /// theorem (spec 014 FR26: a file read once shows it), so that a worker need not drop what it
    /// learnt before checking such a theorem after a later declaration ([`nbe`]'s workers
    /// otherwise do, not knowing what the value names before it is loaded).
    fn names_only_earlier(&self) -> bool {
        false
    }
}

/// A shared [`TheoremValues`].
#[derive(Clone)]
pub struct TheoremSource(pub std::sync::Arc<dyn TheoremValues>);

impl std::fmt::Debug for TheoremSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TheoremSource")
    }
}

impl Default for CheckOptions {
    fn default() -> Self {
        CheckOptions {
            threads: 1,
            only: None,
            slowest: 0,
            progress: None,
            keep_going: false,
            theorem_values: None,
            session_budget: None,
            checked: None,
            names_only_earlier: false,
        }
    }
}

/// The outcome of [`nbe::check_export_nbe`].
#[derive(Debug)]
pub struct CheckReport {
    /// The verdict.
    pub result: Result<(), CheckError>,
    /// The slowest declarations, slowest first: (seconds, declaration index).
    pub slowest: Vec<(f64, usize)>,
    /// Every failure found, by declaration index (with [`CheckOptions::keep_going`], one
    /// per failing declaration; otherwise those found before the workers stopped).
    pub errors: Vec<CheckError>,
    /// The workers that checked, at most [`CheckOptions::threads`]: a check of few declarations
    /// that its first worker finishes alone starts no other (spec 014 FR48).
    pub workers: usize,
}

/// Whether `SLEAN_DEBUG=trace-delta` asks for a trace of lazy delta steps (diagnostics).
pub fn trace_delta() -> bool {
    static T: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *T.get_or_init(|| slean_base::debug("trace-delta"))
}

/// Keeps the `n` largest times, sorted slowest first.
pub(crate) fn keep_slowest(v: &mut Vec<(f64, usize)>, n: usize) {
    v.sort_by(|a, b| b.0.total_cmp(&a.0));
    v.truncate(n);
}

/// The index of the declaration (or inductive block member) named `name`, as Lean writes it: a component that
/// holds a `.` between `«` and `»`, and a number (a private declaration's name has one) in its digits.
pub fn find_decl(store: &Frozen, decls: &[ExportDecl], name: &str) -> Option<usize> {
    let wanted = slean_base::modname::split(name);
    let named = |n: NameId| {
        let mut rest = n;
        for part in wanted.iter().rev() {
            let (prefix, is_it) = match store.name_view(rest) {
                NameView::Str(p, s) => (p, store.str(s) == part.as_str()),
                NameView::Num(p, k) => (p, k.to_string() == *part),
                NameView::Anonymous => return false,
            };
            if !is_it {
                return false;
            }
            rest = prefix;
        }
        matches!(store.name_view(rest), NameView::Anonymous)
    };
    decls.iter().position(|d| match d {
        ExportDecl::Constant(c) => named(c.name()),
        ExportDecl::Inductive { types, ctors, recs } => types
            .iter()
            .map(|t| t.cval.name)
            .chain(ctors.iter().map(|c| c.cval.name))
            .chain(recs.iter().map(|r| r.cval.name))
            .any(named),
    })
}

/// Declines a declaration with a term nested under 65,535 binders or more: the store keeps
/// loose bound variable ranges up to 65,534 and saturates beyond (`ExprNode`), so the
/// closedness of such a term cannot be read off its nodes (spec 014 FR6). Lean itself keeps
/// ranges below 2^20.
/// Why a declaration with a term nested too deep is declined.
pub const TOO_DEEP: &str = "a term of the declaration is nested under 65,535 binders or more, more than the store's loose bound variable ranges keep";

pub(crate) fn decline_if_too_deep<T: slean_term::Terms>(st: &T, d: &ExportDecl) -> R<()> {
    if nbe::decl_terms(d)
        .iter()
        .any(|&e| e != slean_term::ExprId::NONE && st.expr(e).loose_bvar_range() == u32::MAX)
    {
        return error::decline(TOO_DEEP);
    }
    Ok(())
}
