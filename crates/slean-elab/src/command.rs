//! Port of Lean v4.36.0's `src/Lean/Elab/Command.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the command elaborator's monad accessors and scope management. The elaborator driver,
//! linters, lifts and instances stay compiled for now.

pub mod with_weak_namespace;

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::command::scope::{Scope, ScopeApi};
use lean_types::lean::elab::command::{ContextApi, StateApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::{List, ListApi};

type CommandResult<T> = Result<T, Exception>;

/// Runs the action `x` (a Lean `CommandElabM` closure) in `m`.
fn run(m: &mut impl lean_obj::monad::MonadHandle, x: &Obj) -> CommandResult<Obj> {
    Closure::cast_ref(x)
        .call(m, Vec::new())
        .map_err(Exception::from_obj)
}

/// `Command.getRef`: the current reference.
pub fn get_ref(m: &mut CommandM<'_>) -> CommandResult<Syntax> {
    Ok(m.ctx().r#ref().clone())
}

/// `Command.getCurrMacroScope`.
pub fn get_curr_macro_scope(m: &mut CommandM<'_>) -> CommandResult<Nat> {
    Ok(m.ctx().curr_macro_scope().clone())
}

/// `Command.getMainModule`: the environment's main module.
pub fn get_main_module(m: &mut CommandM<'_>) -> CommandResult<Name> {
    Ok(m.with_state(|s| lean_calls::lean::environment::main_module(s.env())))
}

/// `Command.withFreshMacroScope x`: `x` under a fresh macro scope.
pub fn with_fresh_macro_scope(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    let fresh = m.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    m.state().update(|s| s.with_next_macro_scope(next));
    let ctx = m.ctx().clone().with_curr_macro_scope(fresh);
    m.with_ctx(&ctx, |m| run(m, &x))
}

/// `getScope`: the current (innermost) scope.
pub fn get_scope(m: &mut CommandM<'_>) -> CommandResult<Scope> {
    Ok(m.with_state(|s| {
        s.scopes()
            .iter()
            .next()
            .cloned()
            .expect("the scope stack is never empty")
    }))
}

/// `getScopes`: the scopes, innermost first.
pub fn get_scopes(m: &mut CommandM<'_>) -> CommandResult<List<Scope>> {
    Ok(m.with_state(|s| s.scopes().clone()))
}

/// The scope stack with its head replaced by `f` of it.
fn map_head(scopes: &List<Scope>, f: impl FnOnce(&Scope) -> Scope) -> List<Scope> {
    let mut v: Vec<Scope> = scopes.iter().cloned().collect();
    let head = f(v.first().expect("the scope stack is never empty"));
    v[0] = head;
    List::from_vec(v)
}

/// Applies Lean function `f : Scope → Scope`.
fn apply_scope_fn(f: &Obj, s: &Scope) -> Scope {
    Scope::from_obj(Closure::cast_ref(f).apply1(s.clone().into_obj()))
}

/// `modifyScope f`: the current scope updated by `f`.
pub fn modify_scope(m: &mut CommandM<'_>, f: Obj) -> CommandResult<()> {
    m.state().update(|s| {
        let scopes = map_head(s.scopes(), |h| apply_scope_fn(&f, h));
        s.with_scopes(scopes)
    });
    Ok(())
}

/// `withScope f x`: `x` with the current scope updated by `f`, restored after (also on error).
pub fn with_scope(m: &mut CommandM<'_>, f: Obj, x: Obj) -> CommandResult<Obj> {
    let scopes = m.with_state(|s| s.scopes().clone());
    if scopes.is_nil() {
        return run(m, &x);
    }
    let updated = map_head(&scopes, |h| apply_scope_fn(&f, h));
    m.state().update(|s| s.with_scopes(updated));
    let r = run(m, &x);
    m.state().update(|s| s.with_scopes(scopes));
    r
}

/// `getLevelNames`: the current scope's universe level names.
pub fn get_level_names(m: &mut CommandM<'_>) -> CommandResult<List<Name>> {
    Ok(get_scope(m)?.level_names().clone())
}

/// `logSnapshotTask task`: a snapshot task to report.
pub fn log_snapshot_task(
    m: &mut CommandM<'_>,
    task: lean_types::lean::language::basic::SnapshotTask<
        lean_types::lean::language::basic::SnapshotTree,
    >,
) -> CommandResult<()> {
    m.state().update(|s| {
        let tasks = s.snapshot_tasks().clone().push(task);
        s.with_snapshot_tasks(tasks)
    });
    Ok(())
}
