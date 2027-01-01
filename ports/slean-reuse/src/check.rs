//! spec 043 FR41 held against the commands themselves (`SLEAN_DEBUG=journal`): what each command did to the environment is done again without it, on the
//! environment that it began with, and what comes of that is compared with what the command left, by all that a later command can see ([`slean_lean::reuse::left`]).

use crate::journal;
use crate::lean as rl;
use crate::left::runs_alike;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use slean_lean::reuse::batch;
use slean_lean::reuse::shift::Moved;

/// Whether this process compares.
pub(crate) fn is_compared() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("journal"))
}

/// Whether the environments of this process's files keep a journal.
pub(crate) fn writes_down() -> bool {
    is_compared() || of_the_file() || crate::given::is_kept()
}

/// Whether a module's file is written of what its commands' steps make, done again.
pub(crate) fn of_the_file() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("journal-file"))
}

/// The commands have left `env`, and began with `start`: that, or what their steps make when they're done again ([`of_the_file`]), once all that was done again beside them is through. An error
/// where something of it was refused.
pub(crate) fn ends(
    start: Option<LeanEnvironment>,
    env: LeanEnvironment,
) -> Result<LeanEnvironment, String> {
    let env = match start.filter(|_| of_the_file()) {
        None => env,
        Some(start) => {
            let _ = env.checked().get();
            journal::all_again(&start, &env).map_err(|why| format!("journal-file: {why}"))?
        }
    };
    if crate::given::is_kept() {
        // (each task that did a step again has ended, once the kernel's environment is there)
        let _ = (env.checked().get(), env.all_realizations().get());
    }
    match journal::refused() {
        None => Ok(env),
        Some(why) => {
            batch::log(&format!("nothing is given: {why}"));
            crate::given::is_refused();
            Err(why)
        }
    }
}

/// The command that begins at `at` found the state `before` and left `left`.
pub(crate) fn compares(before: &CmdState, left: &CmdState, at: &PosRaw) {
    let said = match compared(before, left) {
        Ok(()) => "same".to_string(),
        Err(why) => why,
    };
    batch::log(&format!("journal {} {said}", at.byte_idx()));
}

/// `again` with the states of `now` where the two run the same: a function that a program registers is looked up again, so its two aren't one object.
fn with_functions_of(now: &LeanEnvironment, again: LeanEnvironment) -> LeanEnvironment {
    type States = LArray<Obj>;
    let one = |of: &States, made: &States| {
        let all = made.iter().enumerate().map(|(i, made)| match of.get(i) {
            Some(of) if runs_alike(of, made) => of.clone(),
            _ => made.clone(),
        });
        States::from_vec(all.collect())
    };
    let private = one(
        now.base().private().extensions(),
        again.base().private().extensions(),
    );
    let checked = again.checked().get().clone();
    let its = one(now.checked().get().extensions(), checked.extensions());
    again
        .update_base(|base| base.update_private(|k| k.with_extensions(private)))
        .with_checked(lean_obj::LTask::pure(checked.with_extensions(its)))
}

fn compared(before: &CmdState, left: &CmdState) -> Result<(), String> {
    let (was, now) = (before.env(), left.env());
    let _ = (now.checked().get(), now.all_realizations().get());
    let made =
        journal::again(was, now, journal::Kernel::Checks).map_err(|why| format!("lost: {why}"))?;
    let again = left.clone().with_env(with_functions_of(now, made));
    let effects = rl::changes(before, left, &again, Moved::default());
    let effects = effects.map_err(|why| format!("other: {why}"))?;
    let changed = &effects.changed;
    let name = |fp: &slean_record::Fp| {
        let name = changed.names.get(fp);
        name.map_or_else(|| format!("{fp:x}"), |n| n.to_string())
    };
    let kept = crate::left::kept_elsewhere(was, [now, again.env()], runs_alike);
    let mut other: Vec<String> = Vec::new();
    other.extend(
        changed
            .consts
            .iter()
            .map(|(n, part)| format!("{part:?} of {}", name(n))),
    );
    other.extend(changed.exts.keys().map(|e| format!("table {}", name(e))));
    other.extend(
        changed
            .own_exts
            .keys()
            .map(|e| format!("own table {}", name(e))),
    );
    other.extend(
        changed
            .branches
            .iter()
            .map(|(e, c)| format!("{} on the branch of {}", name(e), name(c))),
    );
    other.extend(
        kept.iter()
            .map(|c| format!("what's worked out of {}", name(c))),
    );
    for (is, what) in [
        (changed.const_set, "the constants' order"),
        (effects.own_set, "the constants of its own"),
    ] {
        if is {
            other.push(what.into());
        }
    }
    if effects.counts_moved {
        other.push("what's counted".into());
    }
    let [answers, made] = [now, again.env()].map(|env| env.synth_cache_raw_q().as_obj());
    if !runs_alike(answers, made) {
        other.push("the type class answers".into());
    }
    match other.is_empty() {
        true => Ok(()),
        false => {
            other.sort();
            Err(format!("other: {}", other.join("; ")))
        }
    }
}
