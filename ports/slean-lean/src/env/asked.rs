//! What a step ([`slean_base::step`]) asks of the environment: a step that asks anything isn't used again (spec 044 FR18). An import's
//! step goes by the modules' data, by what references hold and by constants that are everyone's, and by nothing else.
//!
//! (`main` has a list of these questions here, by which `grind` goes on from where another one stood: spec 027 FR75. This version hasn't
//! that yet, so nobody would read the list.)

use super::environment as at;
use lean_obj::Obj;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{AsyncMode, EnvExtension, LeanEnvironment};
use slean_base::step;

/// The step asks for the constant `n` in `env`. (What the imports hold is no question.)
#[inline(always)]
pub(crate) fn constant(env: &LeanEnvironment, n: &Name) {
    step::spoils_if(|| !at::imported(env, n), "a constant of the file");
}

/// The step was given the state of an extension.
#[inline(always)]
pub(crate) fn state(
    _env: &LeanEnvironment,
    _ext: &EnvExtension<Obj>,
    _mode: &AsyncMode,
    _decl: &Name,
    _state: Option<&Obj>,
) {
    step::spoils("an extension's state");
}

/// The step was given what the environment keeps for realizing something for a constant.
#[inline(always)]
pub(crate) fn realizations(_env: &LeanEnvironment, _c: &Name, _ctx: Option<&Obj>) {
    step::spoils("what is realized for a constant");
}

/// A step asks how far a constant may be unfolded.
#[cold]
pub(crate) fn reducibility(_env: &LeanEnvironment, _n: &Name) {
    step::spoils("how far a constant may be unfolded");
}
