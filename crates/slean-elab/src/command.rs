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
pub(crate) fn run(m: &mut impl lean_obj::monad::MonadHandle, x: &Obj) -> CommandResult<Obj> {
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

/// `Command.tryCatch x h`: `h` on `x`'s exception, except interrupts.
pub fn try_catch(m: &mut CommandM<'_>, x: Obj, h: Obj) -> CommandResult<Obj> {
    match run(m, &x) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if lean_calls::lean::exception::is_interrupt(&ex) {
                return Err(ex);
            }
            Closure::cast_ref(&h)
                .call(m, vec![ex.into_obj()])
                .map_err(Exception::from_obj)
        }
    }
}

/// `withMacroExpansion beforeStx afterStx x`: `x` with that expansion on the macro stack, under
/// a macro expansion info node.
pub fn with_macro_expansion(
    m: &mut CommandM<'_>,
    before_stx: Syntax,
    after_stx: Syntax,
    x: Obj,
) -> CommandResult<Obj> {
    use lean_types::lean::elab::info_tree::types::{
        Info, InfoApi, MacroExpansionInfo, MacroExpansionInfoApi,
    };
    use lean_types::lean::elab::util::{MacroStackElem, MacroStackElemApi};
    let (b2, a2) = (before_stx.clone(), after_stx.clone());
    crate::info_tree::main::with_info_context(
        m,
        move |m| {
            let elem = MacroStackElem::mk(b2, a2);
            let stack = List::cons(elem, m.ctx().macro_stack().clone());
            let ctx = m.ctx().clone().with_macro_stack(stack);
            m.with_ctx(&ctx, |m| run(m, &x))
        },
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                lean_calls::lean::local_context::EMPTY.get().clone(),
                before_stx,
                after_stx,
            )))
        },
    )
}

static NO_ELAB: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::options::name_of(&["no_elab"]));

/// `elabCommandUsing s stx elabFns`: the first command elaborator that supports `stx` (each under
/// its info tree, without incrementality unless it supports it); an unsupported-syntax signal
/// restores `s` and tries the next one.
pub fn elab_command_using(
    m: &mut CommandM<'_>,
    s: lean_types::lean::elab::command::State,
    stx: Syntax,
    elab_fns: List<lean_types::lean::keyed_decls_attribute::AttributeEntry<Obj>>,
) -> CommandResult<()> {
    use lean_calls::lean::elab::command::{
        command_throw_error, is_incremental_elab_at_elab_command_using, mk_info_tree,
        without_command_incrementality,
    };
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    use lean_types::monad::CommandFamily;
    for elab_fn in elab_fns.iter() {
        let decl_name = elab_fn.to_o_lean_entry().decl_name().clone();
        let value = elab_fn.value().clone();
        let r = (|| -> CommandResult<()> {
            let incremental = is_incremental_elab_at_elab_command_using(m, decl_name.clone())?;
            let (dn, st, v) = (decl_name.clone(), stx.clone(), value.clone());
            let act = Closure::from_monadic_fn::<CommandFamily>(0, move |m, _| {
                let (dn, st2) = (dn.clone(), st.clone());
                crate::info_tree::main::with_info_tree_context(
                    m,
                    |m| {
                        Closure::cast_ref(&v)
                            .call(m, vec![st.clone().into_obj()])
                            .map_err(Exception::from_obj)
                    },
                    move |m, trees| mk_info_tree(m, dn, st2, trees),
                )
                .map_err(|e| e.into_obj())
            });
            without_command_incrementality::<Obj>(m, !incremental, act.into_obj())?;
            Ok(())
        })();
        match r {
            Ok(()) => return Ok(()),
            Err(ex) => {
                if !lean_calls::lean::exception::is_interrupt(&ex)
                    && crate::exception::is_unsupported_syntax_exception(&ex)
                {
                    let s2 = s.clone();
                    m.state().update(|_| s2);
                    continue;
                }
                return Err(ex);
            }
        }
    }
    let st = stx.clone();
    crate::info_tree::main::with_info_tree_context(
        m,
        |m| {
            use lean_types::lean::message::MessageDataApi as _;
            let msg = lean_types::lean::message::MessageData::compose(
                lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
                    "unexpected syntax",
                )),
                lean_calls::lean::message::indent_d(lean_calls::lean::message::of_syntax(st)),
            );
            command_throw_error(m, msg).map(|_| ())
        },
        move |m, trees| mk_info_tree(m, NO_ELAB.get().clone(), stx, trees),
    )
}
