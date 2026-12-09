//! The inner layers of grind's monad handles (lean-types' `GoalM`, spec 025 FR9), for calling
//! compiled functions of the inner monads and reading their contexts.

use lean_types::lean::meta::tactic::grind::types::Context as GrindContext;
use lean_types::monad::{CoreM, GoalM, MetaM, SymM};

/// The `SymM` layer of a `GoalM` handle (under the goal cell, the methods and the grind layer).
pub fn sym<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut SymM<'a> {
    g.inner_mut().inner_mut().inner_mut()
}

/// The `MetaM` layer of a `GoalM` handle.
pub fn meta<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut MetaM<'a> {
    sym(g).inner_mut()
}

/// The `CoreM` layer of a `GoalM` handle.
pub fn core<'b, 'a>(g: &'b mut GoalM<'a>) -> &'b mut CoreM<'a> {
    meta(g).inner_mut()
}

/// The grind context (`readThe Grind.Context`).
pub fn grind_ctx<'a>(g: &GoalM<'a>) -> &'a GrindContext {
    g.inner().inner().ctx()
}
