//! What of a Lean file stays below an edit (spec 043). A run records what each command reads, and slean-lean's elaborator asks here, once it's through the edited commands, which of those below them
//! read nothing that's otherwise now ([`splice`]). These are given back as an earlier run left them, moved onto the new text ([`rebase`]).
//! What `--incr-save` keeps for that is a file of its own ([`snapshot`]). And the proofs that an earlier run found, for whoever asks for that ([`proofs`], spec 017 FR48).

// spec 003 FR1
#![forbid(unsafe_code)]

pub mod fast;
pub mod fast_report;
pub mod lean;
pub mod left;
pub mod proofs;
mod rebase;
mod snapshot;
mod splice;

/// slean-lean's elaborator asks this crate from here on.
pub fn install() {
    slean_lean::elab::proof_cache::is_kept_by(proofs::KEEPER);
    slean_lean::server::server::file_worker::early::are_made_by(fast_report::REPORTS);
    use snapshot::{is_data, load, save};
    use splice::*;
    slean_lean::reuse::batch::is_done_by(slean_lean::reuse::batch::CutOff {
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
    });
}
