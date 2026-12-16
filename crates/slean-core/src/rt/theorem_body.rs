//! Which theorem's value this thread is elaborating (spec 001 DEC-7): a proof made there may
//! differ from Lean's, a proof inside a definition may not (a definition's value applies a
//! proof's auxiliary theorem to the hypotheses the proof uses). The elaborator marks a theorem's
//! body ([`with_theorem_body`]); a tactic asks for its own declaration ([`in_theorem_body`]).
//! A body elaborated on another thread is not marked there, which only keeps Lean's proofs.

use lean_types::init::prelude::Name;
use std::cell::RefCell;

thread_local! {
    static BODIES: RefCell<Vec<Name>> = const { RefCell::new(Vec::new()) };
}

/// Runs `f`, the elaboration of theorem `decl`'s value.
pub fn with_theorem_body<R>(decl: &Name, f: impl FnOnce() -> R) -> R {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            BODIES.with(|b| {
                b.borrow_mut().pop();
            });
        }
    }
    BODIES.with(|b| b.borrow_mut().push(decl.clone()));
    let _pop = Pop;
    f()
}

/// Whether this thread is elaborating the value of theorem `decl` (the innermost body it marks:
/// work for another declaration run on this thread meanwhile is not that body).
pub fn in_theorem_body(decl: &Name) -> bool {
    BODIES.with(|b| {
        b.borrow()
            .last()
            .is_some_and(|n| lean_calls::init::prelude::name_beq(n, decl))
    })
}
