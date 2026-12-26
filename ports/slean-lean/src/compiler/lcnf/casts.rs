//! spec 023 FR126: which proofs the casts in a term go by. `toLCNF` leaves a cast (`h ▸ x`) out, and so nothing of the code that it makes
//! says that `x` has its type by `h`. `pullInstances` has to know: what goes by a hypothesis is right only where that holds.
//!
//! While a term is translated, a proof that a cast goes by belongs to the first `let` that gets what was cast. What needs no `let` of its own
//! hands it on ([`Table::pending`]) to what it's part of. (Lean has nothing of this, and nothing of it is in what Lean's code can see: a
//! program that calls `toLCNF` by itself, outside of the compiler's run, gets the code alone, as before.)

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::depends_on::FVarSet;
use crate::meta_match::util::ExprKey;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use slean_base::hash::table::FxHashMap;
use std::cell::RefCell;
use std::rc::Rc;

/// What casts go by.
#[derive(Clone, Default)]
pub(crate) struct Casts {
    /// The variables in their proofs.
    by: Vec<FKey>,
    /// Whether one of the proofs is one that `toLCNF` made up in the place of a variable (`lcProof`): it doesn't say what it stands for, so
    /// it may be a hypothesis of the innermost branch.
    unknown: bool,
}

impl Casts {
    fn is_empty(&self) -> bool {
        self.by.is_empty() && !self.unknown
    }

    fn join(&mut self, other: Casts) {
        self.by.extend(other.by);
        self.unknown |= other.unknown;
    }
}

/// The casts of one run of the compiler.
#[derive(Default)]
struct Table {
    /// Those of each `let` that has some.
    of: FxHashMap<FKey, Casts>,
    /// Those that no `let` has yet, of the term at hand.
    pending: Casts,
    /// Those that a term handed on, for when it comes from the translation's cache.
    handed_on: FxHashMap<ExprKey, Casts>,
    /// The functions that this run compiles.
    group: Rc<[Name]>,
}

thread_local! {
    /// The tables of the compiler's runs on this thread, innermost last.
    static TABLES: RefCell<Vec<Table>> = const { RefCell::new(Vec::new()) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { tables: stack(TABLES) }
}

/// `f` of the innermost run's table, if one goes on.
fn with<R>(f: impl FnOnce(&mut Table) -> R) -> Option<R> {
    TABLES.with(|t| t.borrow_mut().last_mut().map(f))
}

/// A table of its own for a run of the compiler, until the guard drops.
pub(crate) fn of_this_run() -> impl Drop {
    slean_base::scoped::push(&TABLES, Table::default())
}

/// This run compiles the functions `group`.
pub(crate) fn compiles(group: Rc<[Name]>) {
    with(|t| t.group = group);
}

/// Whether this run compiles the function `name`.
pub(crate) fn is_compiled_here(name: &Name) -> bool {
    with(|t| t.group.contains(name)) == Some(true)
}

/// The term at hand casts by `proof`.
pub(crate) fn go_by(proof: &Expr) {
    let mut casts = Casts::default();
    slean_leanobj::for_each::for_each_offset(proof, |e, _| {
        match e.view() {
            ExprView::Fvar { fvar_id } => casts.by.push(FKey(fvar_id.clone())),
            ExprView::App { .. } if crate::compiler::lcnf::to_lcnf::is_lc_proof(e) => {
                casts.unknown = true;
            }
            _ => {}
        }
        true
    });
    with(|t| t.pending.join(casts));
}

/// Begins with a term that's part of the one at hand. What it gives goes to [`end`].
pub(crate) fn begin() -> Casts {
    with(|t| std::mem::take(&mut t.pending)).unwrap_or_default()
}

/// Ends with the term `e`, which was translated anew or, if `is_known`, came from the cache.
pub(crate) fn end(before: Casts, e: &Expr, is_known: bool) {
    with(|t| {
        if is_known {
            if let Some(casts) = t.handed_on.get(&ExprKey(e.clone())) {
                t.pending = casts.clone();
            }
        } else if !t.pending.is_empty() {
            t.handed_on.insert(ExprKey(e.clone()), t.pending.clone());
        }
        t.pending.join(before);
    });
}

/// Ends with a code of its own, a function's or an alternative's: what it gives is another variable outside.
pub(crate) fn end_scope(before: Casts) {
    with(|t| t.pending = before);
}

/// The variable `x` is the `let` that gets what was cast.
pub(crate) fn declared(x: &FVarId) {
    with(|t| {
        if !t.pending.is_empty() {
            let casts = std::mem::take(&mut t.pending);
            t.of.insert(FKey(x.clone()), casts);
        }
    });
}

/// Whether the value of the `let` `x` was cast by a proof with one of the variables `s`.
pub(crate) fn depend_on(x: &FVarId, s: &FVarSet) -> bool {
    let casts = |t: &mut Table| {
        let casts = t.of.get(&FKey(x.clone()));
        casts.is_some_and(|c| c.by.iter().any(|h| s.contains(h)))
    };
    with(casts).unwrap_or(false)
}

/// Whether the value of the `let` `x` was cast by a proof that doesn't say what it goes by.
pub(crate) fn are_unknown(x: &FVarId) -> bool {
    with(|t| t.of.get(&FKey(x.clone())).is_some_and(|c| c.unknown)).unwrap_or(false)
}
