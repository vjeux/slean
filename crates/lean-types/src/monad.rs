//! The monads of Lean's elaborator as lean-obj handles (elaborator core's `Layer`, spec 021) over
//! the generated context and state types, and their closure families.
//!
//! - `CoreM := ReaderT Core.Context (StateRefT Core.State (EIO Exception))`
//! - `MetaM := ReaderT Meta.Context (StateRefT Meta.State CoreM)`
//! - `TermElabM := ReaderT Term.Context (StateRefT Term.State MetaM)`
//! - `TacticM := ReaderT Tactic.Context (StateRefT Tactic.State TermElabM)`
//! - `CommandElabM := ReaderT Command.Context (StateRefT Command.State (EIO Exception))`

use crate::lean::{core_m, elab, meta};
use lean_obj::monad::{Io, Layer};

pub type CoreM<'a> = Layer<'a, core_m::Context, core_m::State, Io<'a>>;
pub type MetaM<'a> = Layer<'a, meta::basic::Context, meta::basic::State, CoreM<'a>>;
pub type TermM<'a> =
    Layer<'a, elab::term::term_elab_m::Context, elab::term::term_elab_m::TermState, MetaM<'a>>;
pub type TacticM<'a> =
    Layer<'a, elab::tactic::basic::Context, elab::term::term_elab_m::TacticState, TermM<'a>>;
pub type CommandM<'a> = Layer<'a, elab::command::Context, elab::command::State, Io<'a>>;

/// The closure families (`lean_obj::closure::MonadFamily`) of the monads.
pub struct CoreFamily;
pub struct MetaFamily;
pub struct TermFamily;
pub struct TacticFamily;
pub struct CommandFamily;

impl lean_obj::closure::MonadFamily for CoreFamily {
    type Handle<'a> = CoreM<'a>;
}
impl lean_obj::closure::MonadFamily for MetaFamily {
    type Handle<'a> = MetaM<'a>;
}
impl lean_obj::closure::MonadFamily for TermFamily {
    type Handle<'a> = TermM<'a>;
}
impl lean_obj::closure::MonadFamily for TacticFamily {
    type Handle<'a> = TacticM<'a>;
}
impl lean_obj::closure::MonadFamily for CommandFamily {
    type Handle<'a> = CommandM<'a>;
}
