//! What of a Lean file is taken from an earlier run (spec 043): the commands below an edit, of the run of a moment ago, or those of a module, of its last build. Lean has nothing of the kind.
//!
//! A run records what each of its commands reads. Slean-lean's elaborator asks here, once it's through the edited commands, which of those below them read nothing that's otherwise now ([`splice`]).
//! These are given back as the earlier run left them, moved onto the new text ([`rebase`]). What `--incr-save` keeps for that is a file of its own ([`snapshot`]).
//!
//! What each command did to the environment is also written down where it's asked for ([`check`]), as calls that can be made again ([`journal`]).
//!
//! And there are the proofs that an earlier run found, for whoever asks for that ([`proofs`], spec 017 FR48).

// spec 003 FR1
#![forbid(unsafe_code)]

mod answers;
mod check;
pub mod fast;
pub mod fast_report;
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
        use snapshot::{load, save};
        use splice::*;
        batch::CutOff {
            load,
            save,
            reset,
            arm,
            try_splice,
            left,
            save_allowed,
            encode,
            ilean_shift,
        }
    });
    commands::is_done_by({
        use check::{compares, ends, is_compared, writes_down};
        commands::Keeper {
            ends,
            writes_down,
            is_compared,
            compares,
        }
    });
}
