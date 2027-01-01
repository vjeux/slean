//! spec 043 FR41: what a command did to the environment ([`slean_lean::env::journal`]) as plain data ([`plain`]), and done again from there ([`again`]).

mod again;
mod plain;

pub(crate) use again::{
    Kernel, a_program_was_first, goes_by_the_kernel, has_branches, note_a_change, outlined,
    refused, replay, replay_and_tell, run_own_code,
};
pub(crate) use plain::{Plain, moved, whole};

use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use slean_lean::env::environment as env;
use slean_lean::env::journal::{kept_list, nothing_yet};

pub(crate) type Done<T> = Result<T, String>;

fn as_said(e: lean_types::init::system::io_error::Error) -> String {
    let said = slean_init::system::init::system::io_error::to_string(e);
    said.as_str().to_string()
}

/// `env` as the file's commands left it, made of `start`, the environment that they began with, by all of their steps. (What was realized for the
/// imports' constants on the way is made again, too.)
pub(crate) fn all_again(start: &LeanEnvironment, now: &LeanEnvironment) -> Done<LeanEnvironment> {
    again(start, now, Kernel::Checks)
}

/// `was` after the steps that led from it to `now`, with nothing worked out yet for the imports' constants.
pub(crate) fn again(
    was: &LeanEnvironment,
    now: &LeanEnvironment,
    kernel: Kernel,
) -> Done<LeanEnvironment> {
    let from = kept_list(was).unwrap_or_else(nothing_yet);
    let steps = Plain::new().steps(&from, &kept_list(now).ok_or("no journal")?)?;
    let made = env::with_nothing_realized(Some(was), || replay(was.clone(), &steps, kernel, None))?;
    let made = env::set_exporting(made, now.is_exporting());
    Ok(env::set_recording_deps(made, now.is_recording_deps()))
}
