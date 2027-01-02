//! What of a Lean file is taken from an earlier run (spec 043): the commands below an edit, of the run of a moment ago, or those of a module, of its last build. Lean has nothing of the kind.
//!
//! A run records what each of its commands reads. Slean-lean's elaborator asks here, once it's through the edited commands, which of those below them read nothing that's otherwise now ([`splice`]).
//! These are given back as the earlier run left them, moved onto the new text ([`rebase`]). What `--incr-save` keeps for that is a file of its own ([`snapshot`]).
//!
//! `lake build` has another run's results in the module's own file alone ([`file`]), in which nothing has an address: there a command is given back by doing again what it did to the environment
//! ([`journal`]), whose constants the kernel checks as it checks any other ([`given`]).
//!
//! And there are the proofs that an earlier run found, for whoever asks for that ([`proofs`], spec 017 FR48).

// spec 003 FR1
#![forbid(unsafe_code)]

mod answers;
pub mod cells;
mod check;
pub mod fast;
pub mod fast_report;
mod file;
mod given;
mod journal;
pub mod lean;
pub mod left;
pub mod proofs;
mod rebase;
mod snapshot;
mod splice;

use slean_lean::reuse::{batch, commands};

/// slean-lean's elaborator asks this crate from here on.
pub fn install() {
    slean_lean::elab::proof_cache::is_kept_by(proofs::KEEPER);
    slean_lean::server::server::file_worker::early::are_made_by(fast_report::REPORTS);
    batch::is_done_by({
        use snapshot::{is_data, load, save};
        use splice::*;
        batch::CutOff {
            load,
            save,
            is_data,
            reset,
            arm,
            try_splice,
            left,
            save_allowed,
            encode,
            ilean_shift,
            past: |stx| fast_report::past(stx).or_else(|| splice::past(stx)),
        }
    });
    commands::is_done_by({
        use check::{compares, ends, is_compared, writes_down};
        use given::*;
        commands::Keeper {
            begins,
            ends,
            is_kept,
            is_through,
            nobody_goes_on,
            writes_down,
            is_compared,
            compares,
            given,
            goes_on_here,
            lints,
            runs_behind,
            used_cells,
            looks_at_trees,
            has_looked_at_trees,
            speaks,
        }
    });
    slean_rt::runs::before_an_effect(given::before_an_effect);
}
