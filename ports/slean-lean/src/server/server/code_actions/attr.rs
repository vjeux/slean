//! Port of Lean v4.36.0's `src/Lean/Server/CodeActions/Attr.lean` (Copyright Lean FRO, Apache
//! 2.0) on SAFETY.md's safe API: evaluating code action declarations (`mkHoleCodeAction`,
//! `mkCommandCodeAction` and their `unsafe` blocks), `CommandCodeActions.insert` and
//! `insertBuiltin`. The attributes' registrations, the extensions and `addBuiltin` stay
//! compiled.

#![forbid(unsafe_code)]

use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::{ExceptView, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{Context as ImportContext, ContextApi as _, LeanEnvironment};
use lean_types::lean::server::code_actions::attr::{
    CommandCodeActions, CommandCodeActionsApi as _,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_rt::containers::TreeMapExt as _;
use slean_rt::containers::name::quick_cmp;

fn name(parts: &[&str]) -> Name {
    crate::server::support::name(parts)
}

/// `env.evalConstCheck <type> opts ``<type> n`: the declaration's value, or why it has another type.
fn eval_const_check(n: Name, env: LeanEnvironment, opts: &Options, type_name: Name) -> Obj {
    crate::env::environment::eval_const_check(env, opts, type_name, n)
}

/// `mkHoleCodeAction`'s `unsafe` block.
pub fn mk_hole_code_action_unsafe_1(n: Name, env: LeanEnvironment, opts: &Options) -> Obj {
    eval_const_check(
        n,
        env,
        opts,
        name(&["Lean", "CodeAction", "HoleCodeAction"]),
    )
}

/// `mkCommandCodeAction`'s `unsafe` block.
pub fn mk_command_code_action_unsafe_1(n: Name, env: LeanEnvironment, opts: &Options) -> Obj {
    eval_const_check(
        n,
        env,
        opts,
        name(&["Lean", "CodeAction", "CommandCodeAction"]),
    )
}

/// `IO.ofExcept e` at `Except String α`.
fn io_of_except(e: Obj) -> Result<Obj, IoError> {
    let e: lean_types::init::prelude::Except<LString, Obj> = Value::from_obj(e);
    match e.view() {
        ExceptView::Error { a0 } => Err(IoError::user_error(a0.clone())),
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        _ => unreachable!(),
    }
}

/// `mkHoleCodeAction n` (`ImportM`, its context last).
pub fn mk_hole_code_action(n: Name, ctx: &ImportContext) -> Result<Obj, IoError> {
    io_of_except(mk_hole_code_action_unsafe_1(
        n,
        ctx.env().clone(),
        ctx.opts(),
    ))
}

/// `mkCommandCodeAction n` (`ImportM`, its context last).
pub fn mk_command_code_action(n: Name, ctx: &ImportContext) -> Result<Obj, IoError> {
    io_of_except(mk_command_code_action_unsafe_1(
        n,
        ctx.env().clone(),
        ctx.opts(),
    ))
}

/// `self.insert tacticKinds action`.
pub fn insert(
    this: CommandCodeActions,
    tactic_kinds: &LArray<Name>,
    action: Obj,
) -> CommandCodeActions {
    if tactic_kinds.is_empty() {
        let on_any = this.on_any_cmd().clone().push(action);
        return this.with_on_any_cmd(on_any);
    }
    let mut m: TreeMap<Name, LArray<Obj>> = Value::from_obj(this.on_cmd().clone());
    for a in tactic_kinds.iter() {
        let prev = m.get(quick_cmp, a).cloned().unwrap_or_else(LArray::new);
        m = m.insert(quick_cmp, a.clone(), prev.push(action.clone()));
    }
    this.with_on_cmd(m.into_obj())
}

/// `insertBuiltin args proc`.
pub fn insert_builtin(args: &LArray<Name>, proc_: Obj) -> Result<(), IoError> {
    let r: LeanRef<CommandCodeActions> = LeanRef::new(
        crate::lean_globals::lean::server::code_actions::attr::BUILTIN_CMD_CODE_ACTIONS
            .get()
            .clone(),
    )
    .expect("builtinCmdCodeActions is an IO.Ref");
    r.modify(|this| insert(this, args, proc_));
    Ok(())
}

/// `builtin_initialize builtinCmdCodeActions : IO.Ref CommandCodeActions ← IO.mkRef {}`: its
/// `initFn` (`{}` is the derived default, the compiled code's shared closed term).
#[lean_obj::lean_export(
    "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.initFn._@.Lean.Server.CodeActions.Attr.262607364._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_cmd_code_actions() -> Result<Obj, IoError> {
    let empty = ::lean_types::lean::server::code_actions::attr::lean_code_action_inst_inhabited_command_code_actions_default::<crate::data::derive_rt::Rt>();
    Ok(LeanRef::<Obj>::alloc(empty.into_obj()).as_obj().clone())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkHoleCodeAction.unsafe_1",
        boxed
    )]
    pub fn mk_hole_code_action_unsafe_1(n: Name, env: LeanEnvironment, opts: &Options) -> Obj {
        super::mk_hole_code_action_unsafe_1(n, env, opts)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Server.CodeActions.Attr.0.Lean.CodeAction.mkCommandCodeAction.unsafe_1",
        boxed
    )]
    pub fn mk_command_code_action_unsafe_1(n: Name, env: LeanEnvironment, opts: &Options) -> Obj {
        super::mk_command_code_action_unsafe_1(n, env, opts)
    }
    #[lean_obj::lean_export("Lean.CodeAction.mkHoleCodeAction", io, boxed)]
    pub fn mk_hole_code_action(n: Name, ctx: &ImportContext) -> Result<Obj, IoError> {
        super::mk_hole_code_action(n, ctx)
    }
    #[lean_obj::lean_export("Lean.CodeAction.mkCommandCodeAction", io, boxed)]
    pub fn mk_command_code_action(n: Name, ctx: &ImportContext) -> Result<Obj, IoError> {
        super::mk_command_code_action(n, ctx)
    }
    #[lean_obj::lean_export("Lean.CodeAction.CommandCodeActions.insert", boxed)]
    pub fn insert(
        this: CommandCodeActions,
        tactic_kinds: &LArray<Name>,
        action: Obj,
    ) -> CommandCodeActions {
        super::insert(this, tactic_kinds, action)
    }
    #[lean_obj::lean_export("Lean.CodeAction.insertBuiltin", io, boxed)]
    pub fn insert_builtin(args: &LArray<Name>, proc_: Obj) -> Result<(), IoError> {
        super::insert_builtin(args, proc_)
    }
}
