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
#[lean_obj::lean_export("Lean.Elab.Command.getRef", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_ref(m: &mut CommandM<'_>) -> CommandResult<Syntax> {
    Ok(m.ctx().r#ref().clone())
}

/// `Command.getCurrMacroScope`.
#[lean_obj::lean_export("Lean.Elab.Command.getCurrMacroScope", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn get_curr_macro_scope(m: &mut CommandM<'_>) -> CommandResult<Nat> {
    Ok(m.ctx().curr_macro_scope().clone())
}

/// `Command.getMainModule`: the environment's main module.
#[lean_obj::lean_export("Lean.Elab.Command.getMainModule", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_main_module(m: &mut CommandM<'_>) -> CommandResult<Name> {
    Ok(m.with_state(|s| crate::env::environment::main_module(s.env())))
}

/// `Command.withoutCheckDeprecated x`: `x` with the command context's `checkDeprecated := .none`,
/// so code it generates reports no deprecated constants or syntax.
pub fn without_check_deprecated<R>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut CommandM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m
        .ctx()
        .clone()
        .with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None);
    m.with_ctx(&ctx, x)
}

/// `Command.withFreshMacroScope x`: `x` under a fresh macro scope.
#[lean_obj::lean_export("Lean.Elab.Command.withFreshMacroScope", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn with_fresh_macro_scope(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    let fresh = m.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    m.state().update(|s| s.with_next_macro_scope(next));
    let ctx = m.ctx().clone().with_curr_macro_scope(fresh);
    m.with_ctx(&ctx, |m| run(m, &x))
}

/// `getScope`: the current (innermost) scope.
#[lean_obj::lean_export("Lean.Elab.Command.getScope", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Command.getScopes", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Command.modifyScope", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
pub fn modify_scope(m: &mut CommandM<'_>, f: Obj) -> CommandResult<()> {
    m.state().update(|s| {
        let scopes = map_head(s.scopes(), |h| apply_scope_fn(&f, h));
        s.with_scopes(scopes)
    });
    Ok(())
}

/// `withScope f x`: `x` with the current scope updated by `f`, restored after (also on error).
#[lean_obj::lean_export("Lean.Elab.Command.withScope", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Command.getLevelNames", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_level_names(m: &mut CommandM<'_>) -> CommandResult<List<Name>> {
    Ok(get_scope(m)?.level_names().clone())
}

/// `logSnapshotTask task`: a snapshot task to report.
#[lean_obj::lean_export("Lean.Elab.Command.logSnapshotTask", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lean.Elab.Command.tryCatch", erased = [0], boxed)]
pub fn try_catch(m: &mut CommandM<'_>, x: Obj, h: Obj) -> CommandResult<Obj> {
    match run(m, &x) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex) {
                return Err(ex);
            }
            Closure::cast_ref(&h)
                .call(m, vec![ex.into_obj()])
                .map_err(Exception::from_obj)
        }
    }
}

/// `tryCatch._redArg`: `tryCatch` without its erased type argument.
#[lean_obj::lean_export(
    "Lean.Elab.Command.tryCatch._redArg",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn try_catch_red_arg(m: &mut CommandM<'_>, x: Obj, h: Obj) -> CommandResult<Obj> {
    try_catch(m, x, h)
}

/// `withMacroExpansion beforeStx afterStx x`: `x` with that expansion on the macro stack, under
/// a macro expansion info node.
#[lean_obj::lean_export("Lean.Elab.Command.withMacroExpansion", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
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
    crate::elab::info_tree::main::with_info_context(
        m,
        move |m| {
            let elem = MacroStackElem::mk(b2, a2);
            let stack = List::cons(elem, m.ctx().macro_stack().clone());
            let ctx = m.ctx().clone().with_macro_stack(stack);
            m.with_ctx(&ctx, |m| run(m, &x))
        },
        move |_| {
            Ok(Info::of_macro_expansion_info(MacroExpansionInfo::mk(
                crate::lean_globals::lean::local_context::EMPTY
                    .get()
                    .clone(),
                before_stx,
                after_stx,
            )))
        },
    )
}

static NO_ELAB: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["no_elab"]));

/// `Command.withoutCheckDeprecated x`: `x` with the command context's `checkDeprecated := .none`.
pub fn without_check_deprecated<T>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut CommandM<'_>) -> CommandResult<T>,
) -> CommandResult<T> {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m
        .ctx()
        .clone()
        .with_check_deprecated(lean_types::lean::core_m::DeprecationCheck::None);
    m.with_ctx(&ctx, x)
}

/// `checkDeprecatedCommand stx` (private): `checkDeprecatedSyntax stx` (with the command
/// context's macro stack) when `stx`'s kind is deprecated. It runs inside the command's info tree
/// context, as the warning may come with a code action.
fn check_deprecated_command(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let env = m.with_state(|s| s.env().clone());
    let kind = slean_init::core_data::init::prelude::syntax_get_kind(stx.clone());
    if !crate::elab::deprecated_syntax::is_deprecated_syntax(env, &kind) {
        return Ok(());
    }
    let macro_stack = m.ctx().macro_stack().clone();
    let stx = stx.clone();
    lift_core_m_with(m, move |c| {
        crate::elab::deprecated_syntax::check_deprecated_syntax(c, &stx, &macro_stack)
    })
}

/// `elabCommandUsing s stx elabFns`: the first command elaborator that supports `stx` (each under
/// its info tree, without incrementality unless it supports it); an unsupported-syntax signal
/// restores `s` and tries the next one.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.elabCommandUsing",
    boxed
)]
pub fn elab_command_using(
    m: &mut CommandM<'_>,
    s: lean_types::lean::elab::command::State,
    stx: Syntax,
    elab_fns: List<lean_types::lean::keyed_decls_attribute::AttributeEntry<Obj>>,
) -> CommandResult<()> {
    use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, OLeanEntryApi};
    use lean_types::monad::CommandFamily;
    for elab_fn in elab_fns.iter() {
        let decl_name = elab_fn.to_o_lean_entry().decl_name().clone();
        let value = elab_fn.value().clone();
        let r = (|| -> CommandResult<()> {
            let incremental = is_incremental_elab(m, &decl_name)?;
            let caps = vec![
                decl_name.clone().into_obj(),
                stx.clone().into_obj(),
                value.clone(),
            ];
            let act = Closure::from_monadic_fn_with::<CommandFamily>(caps, 0, |m, caps, _| {
                let dn = Name::from_obj(caps[0].clone());
                let st = Syntax::from_obj(caps[1].clone());
                let v = caps[2].clone();
                let st2 = st.clone();
                crate::elab::info_tree::main::with_info_tree_context(
                    m,
                    |m| {
                        check_deprecated_command(m, &st)?;
                        Closure::cast_ref(&v)
                            .call(m, vec![st.clone().into_obj()])
                            .map_err(Exception::from_obj)
                    },
                    move |m, trees| crate::elab::command::mk_info_tree(m, dn, st2, trees),
                )
                .map_err(|e| e.into_obj())
            });
            crate::elab::command::without_command_incrementality(m, !incremental, act.into_obj())?;
            Ok(())
        })();
        match r {
            Ok(()) => return Ok(()),
            Err(ex) => {
                if !crate::env::exception::is_interrupt(&ex)
                    && crate::elab::exception::is_unsupported_syntax_exception(&ex)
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
    crate::elab::info_tree::main::with_info_tree_context(
        m,
        |m| {
            use lean_types::lean::message::MessageDataApi as _;
            check_deprecated_command(m, &st)?;
            let msg = lean_types::lean::message::MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("unexpected syntax"),
                ),
                crate::data::vocab::message::indent_d(
                    crate::data::vocab::message_format::of_syntax(st),
                ),
            );
            throw_error(m, msg)
        },
        move |m, trees| crate::elab::command::mk_info_tree(m, NO_ELAB.get().clone(), stx, trees),
    )
}

// ---------------------------------------------------------------------------------------------
// Universe levels, bracketed binder ids and variable declarations.

/// `getVarDecls s`: the current scope's `variable` binders.
#[lean_obj::lean_export("_private.Lean.Elab.Command.0.Lean.Elab.Command.getVarDecls", boxed)]
pub fn get_var_decls(
    s: &lean_types::lean::elab::command::State,
) -> lean_obj::LArray<lean_types::init::prelude::TSyntax> {
    // `head!` of the scope stack, never empty (the default scope has no variables).
    match s.scopes().iter().next() {
        Some(scope) => scope.var_decls().clone(),
        None => lean_obj::LArray::new(),
    }
}

/// `addUnivLevel idStx`: `universe u`: the level name added to the current scope (an error when
/// already declared).
#[lean_obj::lean_export("Lean.Elab.Command.addUnivLevel", boxed)]
pub fn add_univ_level(m: &mut CommandM<'_>, id_stx: &Syntax) -> CommandResult<()> {
    let id = slean_init::core_data::init::prelude::syntax_get_id(id_stx);
    let ctx = m.ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(id_stx, ctx.r#ref());
    let ref_ctx = ctx.with_ref(new_ref);
    let level_names = get_level_names(m)?;
    if level_names
        .iter()
        .any(|n| lean_types::externs::init::prelude::name_beq(n, &id))
    {
        // throwAlreadyDeclaredUniverseLevel (Lean.Elab.Exception)
        use lean_types::lean::message::{MessageData, MessageDataApi as _};
        let msg = MessageData::compose(
            MessageData::compose(
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("a universe level named `"),
                ),
                crate::data::vocab::message::message_of_name(id),
            ),
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new("` has already been declared"),
            ),
        );
        return m.with_ctx(&ref_ctx, |m| throw_error(m, msg));
    }
    m.state().update(|s| {
        let scopes = map_head(s.scopes(), |h| {
            let names: Vec<Name> = std::iter::once(id.clone())
                .chain(h.level_names().iter().cloned())
                .collect();
            h.clone().with_level_names(List::from_vec(names))
        });
        s.with_scopes(scopes)
    });
    Ok(())
}

static K_EXPLICIT_BINDER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Term", "explicitBinder"])
});
static K_IMPLICIT_BINDER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Term", "implicitBinder"])
});
static K_STRICT_IMPLICIT_BINDER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Term", "strictImplicitBinder"])
});
static K_INST_BINDER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Term", "instBinder"])
});

/// `getBracketedBinderIds binder`: the names a bracketed binder introduces (`[C]` introduces an
/// anonymous one).
#[lean_obj::lean_export(
    "Lean.Elab.Command.getBracketedBinderIds",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn get_bracketed_binder_ids(
    _m: &mut CommandM<'_>,
    stx: Syntax,
) -> CommandResult<lean_obj::LArray<Name>> {
    use slean_init::core_data::init::prelude::{
        syntax_get_arg as get_arg, syntax_get_id as get_id,
    };
    let n = |i: u64| Nat::from_u64(i);
    let ids = |s: &Syntax| -> lean_obj::LArray<Name> {
        lean_obj::LArray::from_vec(
            slean_init::core_data::init::prelude::syntax_get_args(&get_arg(s, &n(1)))
                .iter()
                .map(get_id)
                .collect(),
        )
    };
    let opt_ok = |a: &Syntax| {
        slean_init::core_data::init::meta::defs::syntax_is_none(a)
            || slean_init::core_data::init::prelude::syntax_matches_null(a.clone(), &n(2))
    };
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_EXPLICIT_BINDER.get())
        || slean_init::core_data::init::prelude::syntax_is_of_kind(
            stx.clone(),
            K_IMPLICIT_BINDER.get(),
        )
    {
        if !opt_ok(&slean_init::core_data::init::prelude::syntax_get_arg(
            &stx,
            &n(2),
        )) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        return Ok(ids(&stx));
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        K_STRICT_IMPLICIT_BINDER.get(),
    ) {
        if !slean_init::core_data::init::prelude::syntax_matches_null(
            slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(2)),
            &n(2),
        ) {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        }
        return Ok(ids(&stx));
    }
    if slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), K_INST_BINDER.get()) {
        let a1 = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &n(1));
        if slean_init::core_data::init::prelude::syntax_matches_null(a1.clone(), &n(2)) {
            return Ok(lean_obj::LArray::from_vec(vec![
                slean_init::core_data::init::prelude::syntax_get_id(
                    &slean_init::core_data::init::prelude::syntax_get_arg(&a1, &n(0)),
                ),
            ]));
        }
        if slean_init::core_data::init::prelude::syntax_matches_null(a1, &n(0)) {
            return Ok(lean_obj::LArray::from_vec(vec![
                <Name as lean_types::init::prelude::NameApi>::anonymous(),
            ]));
        }
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    Err(crate::elab::exception::unsupported_syntax_exception())
}

/// `visibility.ofBool isPublic`: the `public` or `private` modifier syntax.
#[lean_obj::lean_export("Lean.Parser.Command.visibility.ofBool", boxed)]
pub fn visibility_of_bool(is_public: bool) -> lean_types::init::prelude::TSyntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi, SyntaxApi};
    let (kind, atom) = if is_public {
        (
            crate::elab::options::name_of(&["Lean", "Parser", "Command", "public"]),
            "public",
        )
    } else {
        (
            crate::elab::options::name_of(&["Lean", "Parser", "Command", "private"]),
            "private",
        )
    };
    // `SourceInfo.fromRef Syntax.missing` is `.none`.
    let info = SourceInfo::none();
    let stx = slean_init::core_data::init::prelude::syntax_node1(
        info.clone(),
        kind,
        Syntax::atom(info, lean_obj::LString::new(atom)),
    );
    lean_types::init::prelude::TSyntax::from_obj(stx.into_obj())
}

/// `visibility.ofAttrKind attrKind`: `private` for a `local` attribute kind, `public` otherwise.
#[lean_obj::lean_export("Lean.Parser.Command.visibility.ofAttrKind")]
pub fn visibility_of_attr_kind(
    attr_kind: lean_types::init::prelude::TSyntax,
) -> lean_types::init::prelude::TSyntax {
    let attr_kind = Syntax::from_obj(attr_kind.into_obj());
    let n = |i: u64| Nat::from_u64(i);
    let is_local = slean_init::core_data::init::prelude::syntax_is_of_kind(
        attr_kind.clone(),
        &crate::elab::options::name_of(&["Lean", "Parser", "Term", "attrKind"]),
    ) && {
        let a0 = slean_init::core_data::init::prelude::syntax_get_arg(&attr_kind, &n(0));
        slean_init::core_data::init::prelude::syntax_matches_null(a0.clone(), &n(1))
            && slean_init::core_data::init::prelude::syntax_is_of_kind(
                slean_init::core_data::init::prelude::syntax_get_arg(&a0, &n(0)),
                &crate::elab::options::name_of(&["Lean", "Parser", "Term", "local"]),
            )
    };
    visibility_of_bool(!is_local)
}

/// `adaptExpander exp`: a command elaborator expanding with `exp`, then elaborating the result
/// (recorded as a macro expansion).
#[lean_obj::lean_export("Lean.Elab.Command.adaptExpander", boxed)]
pub fn adapt_expander(m: &mut CommandM<'_>, exp: Obj, stx: Syntax) -> CommandResult<()> {
    let stx2 = Closure::cast_ref(&exp)
        .call(m, vec![stx.clone().into_obj()])
        .map_err(Exception::from_obj)?;
    let stx2 = Syntax::from_obj(stx2);
    let k = Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        vec![stx2.clone().into_obj()],
        0,
        |m, caps, _args| {
            elab_command(m, Syntax::from_obj(caps[0].clone()))
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    with_macro_expansion(m, stx, stx2, k.into_obj())?;
    Ok(())
}

/// `mkInfoTree elaborator stx trees`: the command's info node over `trees`, in the command's
/// context.
#[lean_obj::lean_export("_private.Lean.Elab.Command.0.Lean.Elab.Command.mkInfoTree", boxed)]
pub fn mk_info_tree(
    m: &mut CommandM<'_>,
    elaborator: Name,
    stx: Syntax,
    trees: lean_types::lean::data::persistent_array::PersistentArray<
        lean_types::lean::elab::info_tree::types::InfoTree,
    >,
) -> CommandResult<lean_types::lean::elab::info_tree::types::InfoTree> {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CommandContextInfo, CommandContextInfoApi, CommandInfo, CommandInfoApi, ElabInfo,
        ElabInfoApi, Info, InfoApi, InfoTree, InfoTreeApi, PartialContextInfo,
        PartialContextInfoApi,
    };
    let file_map = m.ctx().file_map().clone();
    let scope = get_scope(m)?;
    let (env, ngen) = m.with_state(|s| (s.env().clone(), s.ngen().clone()));
    let tree = InfoTree::node(
        Info::of_command_info(CommandInfo::mk(ElabInfo::mk(elaborator, stx))),
        trees,
    );
    let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    let cctx = CommandContextInfo::mk(
        env.clone(),
        lean_types::Option::some(env),
        file_map,
        mctx,
        scope.opts().clone(),
        scope.curr_namespace().clone(),
        scope.open_decls().clone(),
        ngen,
    );
    Ok(InfoTree::context(
        PartialContextInfo::command_ctx(cctx),
        tree,
    ))
}

/// `runTermElabM elabFn`: `elabFn xs` lifted to `CommandElabM`, with `xs` the scope's `variable`s
/// elaborated as free variables (auto-bound implicits allowed, the section's messages not
/// repeated).
#[lean_obj::lean_export("Lean.Elab.Command.runTermElabM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn run_term_elab_m(m: &mut CommandM<'_>, elab_fn: Obj) -> CommandResult<Obj> {
    use lean_types::monad::TermFamily;
    let scope = get_scope(m)?;
    let var_decls = scope.var_decls().clone();
    let var_uids = scope.var_u_ids().clone();
    let body = Closure::from_monadic_fn_with::<TermFamily>(
        vec![var_uids.into_obj(), elab_fn],
        1,
        |m, caps, args| {
            let var_uids = lean_obj::LArray::<Name>::from_obj(caps[0].clone());
            let xs = lean_obj::LArray::<lean_types::lean::expr::Expr>::from_obj(args[0].clone());
            run_term_elab_m_body(m, &var_uids, &caps[1], xs).map_err(|e| e.into_obj())
        },
    );
    let binders = lean_obj::LArray::from_vec(
        var_decls
            .iter()
            .map(|d| Syntax::from_obj(d.clone().into_obj()))
            .collect(),
    );
    let with_binders = Closure::from_monadic_fn_with::<TermFamily>(
        vec![binders.into_obj(), body.into_obj()],
        0,
        |m, caps, _args| {
            crate::elab::binders::elab_binders(
                m,
                lean_obj::LArray::<Syntax>::from_obj(caps[0].clone()),
                caps[1].clone(),
            )
            .map_err(|e| e.into_obj())
        },
    );
    lift_term_elab_m_with(m, |t| {
        crate::elab::term::term_elab_m::with_auto_bound_implicit(t, with_binders.into_obj())
    })
}

/// The body of `runTermElabM` under the scope's binders `xs`.

fn run_term_elab_m_body(
    m: &mut lean_types::monad::TermM<'_>,
    var_uids: &lean_obj::LArray<Name>,
    elab_fn: &Obj,
    xs: lean_obj::LArray<lean_types::lean::expr::Expr>,
) -> CommandResult<Obj> {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::expr::Expr;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
    let mut fvars = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Expr>::empty();
    for (uid, x) in var_uids.iter().zip(xs.iter()) {
        fvars = fvars.insert(
            slean_rt::containers::name::quick_cmp,
            uid.clone(),
            x.clone(),
        );
    }
    let ctx = m.ctx().clone().with_section_f_vars(fvars.into_obj());
    let elab_fn = elab_fn.clone();
    m.with_ctx(&ctx, move |m| {
        crate::env::core_m_ops::reset_message_log(m.inner_mut().inner_mut())?;
        let xs = crate::elab::term::term_elab_m::add_auto_bound_implicits(
            m,
            &xs,
            lean_types::Option::none(),
        )?;
        if xs.iter().all(crate::data::vocab::expr::is_fvar) {
            let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                vec![elab_fn.clone(), xs.clone().into_obj()],
                0,
                |m, caps, _args| Closure::cast_ref(&caps[0]).call(m, vec![caps[1].clone()]),
            );
            return crate::elab::term::term_elab_m::without_auto_bound_implicit(m, k.into_obj());
        }
        let sort0 = crate::data::vocab::expr::mk_sort(
            crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
        );
        let ctx_type = crate::meta::for_each_expr::exports::mk_forall_fvars_prime(
            m.inner_mut(),
            xs.clone(),
            sort0,
        )?;
        // `fun xs _ => withoutAutoBoundImplicit <| elabFn xs`
        let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![elab_fn.clone()],
            2,
            |m, caps, args| {
                let inner = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
                    vec![caps[0].clone(), args[0].clone()],
                    0,
                    |m, caps, _args| Closure::cast_ref(&caps[0]).call(m, vec![caps[1].clone()]),
                );
                crate::elab::term::term_elab_m::without_auto_bound_implicit(m, inner.into_obj())
                    .map_err(|e| e.into_obj())
            },
        );
        // `withLCtx {} {} <| forallBoundedTelescope ctxType xs.size fun xs _ => …`
        let n = xs.len();
        let meta_ctx = {
            use lean_types::lean::meta::basic::ContextApi as _;
            m.inner()
                .ctx()
                .clone()
                .with_lctx(
                    crate::lean_globals::lean::local_context::EMPTY
                        .get()
                        .clone(),
                )
                .with_local_instances(lean_obj::LArray::new())
        };
        crate::elab::term::term_elab_m::with_meta_ctx(m, &meta_ctx, |m| {
            crate::elab::term::term_elab_m::forall_bounded_telescope(
                m,
                ctx_type,
                Some(n),
                k.into_obj(),
                false,
                false,
            )
        })
    })
}

/// `withInitQuotContext hint? act`: with a hint, `act` under a fresh quotation context
/// `<mainModule>.<idx>._hygCtx` (the first unused one from the hint) and the first frontend macro
/// scope, the next macro scope restored afterwards.
#[lean_obj::lean_export("Lean.Elab.Command.withInitQuotContext", boxed)]
pub fn with_init_quot_context(
    m: &mut CommandM<'_>,
    hint_q: lean_types::Option<lean_types::Boxed<u64>>,
    act: Obj,
) -> CommandResult<()> {
    use lean_types::{BoxedApi as _, OptionApi as _};
    use slean_rt::containers::tree_set::TreeSetExt as _;
    let Some(hint) = hint_q.get().map(|h| h.get()) else {
        Closure::cast_ref(&act)
            .call(m, vec![])
            .map_err(Exception::from_obj)?;
        return Ok(());
    };
    let main = get_main_module(m)?;
    let ctx_name = |idx: u64| {
        slean_init::core_data::init::prelude::name_mk_str(
            slean_init::core_data::init::prelude::name_mk_num(main.clone(), Nat::from_u64(idx)),
            lean_obj::LString::new("_hygCtx"),
        )
    };
    let mut idx = u64::from(hint as u32);
    while m.with_state(|s| {
        s.used_quot_ctxts()
            .contains(slean_rt::containers::name::quick_cmp, &ctx_name(idx))
    }) {
        idx += 1;
    }
    let quot_ctx = ctx_name(idx);
    let next_macro_scope = m.with_state(|s| s.next_macro_scope().clone());
    let first = slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
        .get()
        .clone();
    let r = (|| -> CommandResult<()> {
        let (qc, first1) = (quot_ctx.clone(), first.clone());
        m.state().update(move |s| {
            let used = s
                .used_quot_ctxts()
                .clone()
                .insert(slean_rt::containers::name::quick_cmp, qc);
            let next = Nat::from_u64(first1.to_u64().unwrap_or(1) + 1);
            s.with_used_quot_ctxts(used).with_next_macro_scope(next)
        });
        let ctx = m
            .ctx()
            .clone()
            .with_quot_context_q(lean_types::Option::some(quot_ctx))
            .with_curr_macro_scope(first);
        m.with_ctx(&ctx, |m| {
            Closure::cast_ref(&act)
                .call(m, vec![])
                .map(|_| ())
                .map_err(Exception::from_obj)
        })
    })();
    m.state()
        .update(move |s| s.with_next_macro_scope(next_macro_scope));
    r
}

// `instance : MonadLog CommandElabM` (Lean.Elab.Command): the dictionary is built from the
// exported Rust lambdas below, as compiled Lean builds it from its `_lam_N`s.
mod monad_log_paps {
    lean_obj::import! {
        pub pap fn get_file_map() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadLogCommandElabM___lam__0___boxed" / 3;
        pub pap fn get_file_name() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadLogCommandElabM___lam__1___boxed" / 3;
        pub pap fn has_errors() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadLogCommandElabM___lam__2___boxed" / 3;
        pub pap fn is_trace_tag(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadLogCommandElabM___lam__3___boxed" / 2;
        pub pap fn log_message() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadLogCommandElabM___lam__4___boxed" / 4;
        pub pap fn get_ref() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_getRef___boxed" / 3;
    }
}

/// `instMonadLogCommandElabM`: `MonadLog CommandElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLogCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_log_command_elab_m() -> lean_types::lean::log::MonadLog<Obj> {
    use lean_types::lean::log::MonadLogApi as _;
    lean_types::lean::log::MonadLog::mk(
        Value::from_obj(monad_log_paps::get_file_map().into_obj()),
        monad_log_paps::get_ref().into_obj(),
        monad_log_paps::get_file_name().into_obj(),
        monad_log_paps::has_errors().into_obj(),
        monad_log_paps::log_message().into_obj(),
    )
}

/// `instMonadLogCommandElabM`'s `getFileMap := return (← read).fileMap`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLogCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_log_get_file_map(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.ctx().file_map().clone().into_obj())
}

/// `instMonadLogCommandElabM`'s `getFileName := return (← read).fileName`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLogCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_log_get_file_name(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.ctx().file_name().clone().into_obj())
}

/// `instMonadLogCommandElabM`'s `hasErrors := return (← get).messages.hasErrors`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLogCommandElabM._lam_2",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_log_has_errors(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(Obj::boxed(
        m.with_state(|s| crate::data::vocab::message::has_errors(s.messages())) as usize,
    ))
}

/// `instMonadLogCommandElabM`'s tag test `(· matches `trace)` (compiled with the
/// `suppressElabErrors` flag it is reached under as `b`).
#[lean_obj::lean_export("Lean.Elab.Command.instMonadLogCommandElabM._lam_3", boxed)]
pub fn inst_monad_log_is_trace_tag(b: u8, n: &Obj) -> u8 {
    use lean_types::init::prelude::NameView;
    let n = Name::from_obj(n.clone());
    match n.view() {
        NameView::Str { pre, str }
            if matches!(pre.view(), NameView::Anonymous) && str.as_str() == "trace" =>
        {
            b
        }
        _ => 0,
    }
}

/// `instMonadLogCommandElabM`'s `logMessage msg`: `msg` added to the messages under the current
/// naming context (only trace messages while elaboration errors are suppressed).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLogCommandElabM._lam_4",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_log_log_message(m: &mut CommandM<'_>, msg: Obj) -> CommandResult<Obj> {
    use lean_types::lean::message::{
        BaseMessageApi as _, MessageData, MessageDataApi as _, NamingContext, NamingContextApi as _,
    };
    let msg = lean_types::lean::message::BaseMessage::<MessageData>::from_obj(msg);
    if m.ctx().suppress_elab_errors() {
        let p = monad_log_paps::is_trace_tag(Obj::boxed(1));
        if !crate::data::vocab::message::has_tag(p.into_obj(), msg.data().clone()) {
            return Ok(Obj::boxed(0));
        }
    }
    let scope = get_scope(m)?;
    let curr_namespace = scope.curr_namespace().clone();
    let scope = get_scope(m)?;
    let nc = NamingContext::mk(curr_namespace, scope.open_decls().clone());
    let data = MessageData::with_naming_context(nc, msg.data().clone());
    let msg = msg.with_data(data);
    m.state().update(|s| {
        let log = crate::data::vocab::message::add(msg, s.messages().clone());
        s.with_messages(log)
    });
    Ok(Obj::boxed(0))
}

// `instance : MonadRef CommandElabM`, `instance : MonadOptions CommandElabM` and
// `instance : MonadTrace CommandElabM` (Lean.Elab.Command), built from exported Rust lambdas.
mod monad_paps {
    lean_obj::import! {
        pub pap fn get_ref() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_getRef___boxed" / 3;
        pub pap fn with_ref() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadRefCommandElabM___lam__0___boxed" / 6;
        pub pap fn get_options(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadOptionsCommandElabM___lam__0___boxed" / 4;
        pub pap fn modify_trace_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadTraceCommandElabM___lam__0___boxed" / 4;
        pub pap fn get_trace_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadTraceCommandElabM___lam__1___boxed" / 3;
        pub pap fn get_inherited_trace_options(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadTraceCommandElabM___lam__2___boxed" / 4;
    }
}

/// `instMonadRefCommandElabM`: `MonadRef CommandElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadRefCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_ref_command_elab_m() -> lean_types::init::prelude::MonadRef<Obj> {
    use lean_types::init::prelude::MonadRefApi as _;
    lean_types::init::prelude::MonadRef::mk(
        monad_paps::get_ref().into_obj(),
        monad_paps::with_ref().into_obj(),
    )
}

/// `instMonadRefCommandElabM`'s `withRef ref x := withReader ({ · with ref }) x`.
#[lean_obj::lean_export("Lean.Elab.Command.instMonadRefCommandElabM._lam_0", erased = [0], via = "Lean.Elab.Command.CommandElabM", boxed)]
pub fn inst_monad_ref_with_ref(m: &mut CommandM<'_>, r#ref: Obj, x: Obj) -> CommandResult<Obj> {
    let ctx = m.ctx().clone().with_ref(Syntax::from_obj(r#ref));
    m.with_ctx(&ctx, |m| run(m, &x))
}

/// `instMonadOptionsCommandElabM`: `MonadOptions CommandElabM` (both fields the same closure).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadOptionsCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_options_command_elab_m() -> lean_types::lean::data::options::MonadOptions<Obj> {
    let default = crate::lean_globals::lean::elab::command::scope::INST_INHABITED_SCOPE
        .get()
        .clone()
        .into_obj();
    let get = monad_paps::get_options(default).into_obj();
    lean_types::compat::monad_options_mk(get.clone(), get)
}

/// `instMonadOptionsCommandElabM`'s `getOptions := return (← get).scopes.head!.opts` (the
/// captured default scope is `head!`'s fallback; the stack is never empty).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadOptionsCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_options_get_options(m: &mut CommandM<'_>, _default: &Obj) -> CommandResult<Obj> {
    Ok(get_scope(m)?.opts().clone().into_obj())
}

/// `instMonadTraceCommandElabM`: `MonadTrace CommandElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadTraceCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_trace_command_elab_m() -> lean_types::lean::util::trace::MonadTrace<Obj> {
    use lean_types::lean::util::trace::MonadTraceApi as _;
    let inherited = crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
        .get()
        .clone();
    lean_types::lean::util::trace::MonadTrace::mk(
        monad_paps::modify_trace_state().into_obj(),
        monad_paps::get_trace_state().into_obj(),
        monad_paps::get_inherited_trace_options(inherited).into_obj(),
    )
}

/// `instMonadTraceCommandElabM`'s `modifyTraceState f := modify ({ · with traceState := f · })`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadTraceCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_trace_modify_trace_state(m: &mut CommandM<'_>, f: Obj) -> CommandResult<Obj> {
    m.state().update(|s| {
        let ts = s.trace_state().clone();
        let ts = Value::from_obj(Closure::cast_ref(&f).apply1(ts.into_obj()));
        s.with_trace_state(ts)
    });
    Ok(Obj::boxed(0))
}

/// `instMonadTraceCommandElabM`'s `getTraceState := return (← get).traceState`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadTraceCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_trace_get_trace_state(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.trace_state().clone().into_obj()))
}

/// `instMonadTraceCommandElabM`'s `getInheritedTraceOptions := inheritedTraceOptions.get` (the
/// reference captured).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadTraceCommandElabM._lam_2",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_trace_get_inherited_trace_options(
    _m: &mut CommandM<'_>,
    r: &Obj,
) -> CommandResult<Obj> {
    let r = lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("inheritedTraceOptions is a reference");
    Ok(r.get())
}

mod macro_adapter_paps {
    lean_obj::import! {
        pub pap fn get_next_macro_scope() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadMacroAdapterCommandElabM___lam__0___boxed" / 3;
        pub pap fn set_next_macro_scope() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadMacroAdapterCommandElabM___lam__1___boxed" / 4;
    }
}

/// `instMonadMacroAdapterCommandElabM`: `MonadMacroAdapter CommandElabM` (over
/// `instMonadQuotationCommandElabM`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadMacroAdapterCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_macro_adapter_command_elab_m()
-> lean_types::lean::elab::util::MonadMacroAdapter<Obj> {
    use lean_types::lean::elab::util::MonadMacroAdapterApi as _;
    lean_types::lean::elab::util::MonadMacroAdapter::mk(
        crate::lean_globals::lean::elab::command::INST_MONAD_QUOTATION_COMMAND_ELAB_M
            .get()
            .clone(),
        macro_adapter_paps::get_next_macro_scope().into_obj(),
        macro_adapter_paps::set_next_macro_scope().into_obj(),
    )
}

/// `instMonadMacroAdapterCommandElabM`'s `getNextMacroScope := return (← get).nextMacroScope`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadMacroAdapterCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_macro_adapter_get_next_macro_scope(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.next_macro_scope().clone().into_obj()))
}

/// `instMonadMacroAdapterCommandElabM`'s `setNextMacroScope next := modify ({ · with nextMacroScope := next })`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadMacroAdapterCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_macro_adapter_set_next_macro_scope(
    m: &mut CommandM<'_>,
    next: Obj,
) -> CommandResult<Obj> {
    m.state()
        .update(|s| s.with_next_macro_scope(Value::from_obj(next)));
    Ok(Obj::boxed(0))
}

mod env_name_paps {
    lean_obj::import! {
        pub pap fn get_env() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadEnvCommandElabM___lam__0___boxed" / 3;
        pub pap fn modify_env() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadEnvCommandElabM___lam__1___boxed" / 4;
        pub pap fn get_decl_ngen() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadDeclNameGeneratorCommandElabM___lam__0___boxed" / 3;
        pub pap fn set_decl_ngen() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadDeclNameGeneratorCommandElabM___lam__1___boxed" / 4;
        pub pap fn get_curr_namespace() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadResolveNameCommandElabM___lam__0___boxed" / 3;
        pub pap fn get_open_decls() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadResolveNameCommandElabM___lam__1___boxed" / 3;
    }
}

/// `instMonadEnvCommandElabM`: `MonadEnv CommandElabM` (the state's environment).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadEnvCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_env_command_elab_m() -> lean_types::lean::environment::MonadEnv<Obj> {
    use lean_types::lean::environment::MonadEnvApi as _;
    lean_types::lean::environment::MonadEnv::mk(
        env_name_paps::get_env().into_obj(),
        env_name_paps::modify_env().into_obj(),
    )
}

/// `instMonadEnvCommandElabM`'s `getEnv := return (← get).env`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadEnvCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_env_get_env(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.env().clone()).into_obj())
}

/// `instMonadEnvCommandElabM`'s `modifyEnv f := modify fun s => { s with env := f s.env }`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadEnvCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_env_modify_env(m: &mut CommandM<'_>, f: Obj) -> CommandResult<Obj> {
    m.state().update(|s| {
        let env = s.env().clone();
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            Closure::cast_ref(&f).apply1(env.into_obj()),
        );
        s.with_env(env)
    });
    Ok(Obj::boxed(0))
}

/// `instMonadDeclNameGeneratorCommandElabM`: `MonadDeclNameGenerator CommandElabM` (the state's
/// `auxDeclNGen`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadDeclNameGeneratorCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_decl_name_generator_command_elab_m()
-> lean_types::lean::core_m::MonadDeclNameGenerator<Obj> {
    use lean_types::lean::core_m::MonadDeclNameGeneratorApi as _;
    lean_types::lean::core_m::MonadDeclNameGenerator::mk(
        env_name_paps::get_decl_ngen().into_obj(),
        env_name_paps::set_decl_ngen().into_obj(),
    )
}

/// `instMonadDeclNameGeneratorCommandElabM`'s `getDeclNGen := return (← get).auxDeclNGen`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadDeclNameGeneratorCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_decl_name_generator_get(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.aux_decl_n_gen().clone()).into_obj())
}

/// `instMonadDeclNameGeneratorCommandElabM`'s `setDeclNGen ngen := modify ({ · with auxDeclNGen := ngen })`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadDeclNameGeneratorCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_decl_name_generator_set(m: &mut CommandM<'_>, ngen: Obj) -> CommandResult<Obj> {
    m.state().update(|s| {
        s.with_aux_decl_n_gen(lean_types::lean::core_m::DeclNameGenerator::from_obj(ngen))
    });
    Ok(Obj::boxed(0))
}

/// `instMonadResolveNameCommandElabM`: `MonadResolveName CommandElabM` (the current scope's
/// namespace and open declarations).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadResolveNameCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_resolve_name_command_elab_m()
-> lean_types::lean::resolve_name::MonadResolveName<Obj> {
    use lean_types::lean::resolve_name::MonadResolveNameApi as _;
    lean_types::lean::resolve_name::MonadResolveName::mk(
        env_name_paps::get_curr_namespace().into_obj(),
        env_name_paps::get_open_decls().into_obj(),
    )
}

/// `instMonadResolveNameCommandElabM`'s `getCurrNamespace := return (← getScope).currNamespace`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadResolveNameCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_resolve_name_get_curr_namespace(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(get_scope(m)?.curr_namespace().clone().into_obj())
}

/// `instMonadResolveNameCommandElabM`'s `getOpenDecls := return (← getScope).openDecls`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadResolveNameCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_resolve_name_get_open_decls(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(get_scope(m)?.open_decls().clone().into_obj())
}

mod rec_depth_paps {
    lean_obj::import! {
        pub pap fn with_rec_depth() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadRecDepthCommandElabM___lam__0___boxed" / 6;
        pub pap fn get_rec_depth() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadRecDepthCommandElabM___lam__1___boxed" / 3;
        pub pap fn get_max_rec_depth() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadRecDepthCommandElabM___lam__2___boxed" / 3;
    }
}

/// `instMonadRecDepthCommandElabM`: `MonadRecDepth CommandElabM`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadRecDepthCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_rec_depth_command_elab_m() -> lean_types::lean::exception::MonadRecDepth<Obj> {
    use lean_types::lean::exception::MonadRecDepthApi as _;
    lean_types::lean::exception::MonadRecDepth::mk(
        rec_depth_paps::with_rec_depth().into_obj(),
        rec_depth_paps::get_rec_depth().into_obj(),
        rec_depth_paps::get_max_rec_depth().into_obj(),
    )
}

/// `instMonadRecDepthCommandElabM`'s `withRecDepth d x := withReader ({ · with currRecDepth := d }) x`.
#[lean_obj::lean_export("Lean.Elab.Command.instMonadRecDepthCommandElabM._lam_0", erased = [0], via = "Lean.Elab.Command.CommandElabM", boxed)]
pub fn inst_monad_rec_depth_with_rec_depth(
    m: &mut CommandM<'_>,
    d: Obj,
    x: Obj,
) -> CommandResult<Obj> {
    let ctx = m.ctx().clone().with_curr_rec_depth(Nat::from_obj(d));
    m.with_ctx(&ctx, |m| run(m, &x))
}

/// `instMonadRecDepthCommandElabM`'s `getRecDepth := return (← read).currRecDepth`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadRecDepthCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_rec_depth_get_rec_depth(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.ctx().curr_rec_depth().clone().into_obj())
}

/// `instMonadRecDepthCommandElabM`'s `getMaxRecDepth := return (← get).maxRecDepth`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadRecDepthCommandElabM._lam_2",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_rec_depth_get_max_rec_depth(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.max_rec_depth().clone()).into_obj())
}

mod info_except_paps {
    lean_obj::import! {
        pub pap fn get_info_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadInfoTreeCommandElabM___lam__0___boxed" / 3;
        pub pap fn modify_info_state() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadInfoTreeCommandElabM___lam__1___boxed" / 4;
        pub pap fn throw() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_instMonadExceptOfExceptionCommandElabM___lam__0___boxed" / 5;
        pub pap fn try_catch() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_tryCatch___boxed" / 6;
        pub pap fn lift_io() -> lean_obj::closure::Closure = "l_Lean_Elab_Command_liftIO___boxed" / 5;
    }
}

/// `instMonadInfoTreeCommandElabM`: `MonadInfoTree CommandElabM` (the state's `infoState`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadInfoTreeCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_info_tree_command_elab_m()
-> lean_types::lean::elab::info_tree::types::MonadInfoTree<Obj> {
    use lean_types::lean::elab::info_tree::types::MonadInfoTreeApi as _;
    lean_types::lean::elab::info_tree::types::MonadInfoTree::mk(
        info_except_paps::get_info_state().into_obj(),
        info_except_paps::modify_info_state().into_obj(),
    )
}

/// `instMonadInfoTreeCommandElabM`'s `getInfoState := return (← get).infoState`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadInfoTreeCommandElabM._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_info_tree_get_info_state(m: &mut CommandM<'_>) -> CommandResult<Obj> {
    Ok(m.with_state(|s| s.info_state().clone()).into_obj())
}

/// `instMonadInfoTreeCommandElabM`'s `modifyInfoState f := modify fun s => { s with infoState := f s.infoState }`.
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadInfoTreeCommandElabM._lam_1",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn inst_monad_info_tree_modify_info_state(m: &mut CommandM<'_>, f: Obj) -> CommandResult<Obj> {
    m.state().update(|s| {
        let info = s.info_state().clone();
        let info = lean_types::lean::elab::info_tree::types::InfoState::from_obj(
            Closure::cast_ref(&f).apply1(info.into_obj()),
        );
        s.with_info_state(info)
    });
    Ok(Obj::boxed(0))
}

/// `instMonadExceptOfExceptionCommandElabM`: `MonadExceptOf Exception CommandElabM` (`throw` and
/// `Command.tryCatch`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadExceptOfExceptionCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_except_of_exception_command_elab_m()
-> lean_types::init::prelude::MonadExceptOf<Obj> {
    use lean_types::init::prelude::MonadExceptOfApi as _;
    lean_types::init::prelude::MonadExceptOf::mk(
        info_except_paps::throw().into_obj(),
        info_except_paps::try_catch().into_obj(),
    )
}

/// `instMonadExceptOfExceptionCommandElabM`'s `throw ex := throw ex`.
#[lean_obj::lean_export("Lean.Elab.Command.instMonadExceptOfExceptionCommandElabM._lam_0", erased = [0], via = "Lean.Elab.Command.CommandElabM", boxed)]
pub fn inst_monad_except_of_throw(_m: &mut CommandM<'_>, ex: Obj) -> CommandResult<Obj> {
    Err(Exception::from_obj(ex))
}

/// `instMonadLiftTIOCommandElabM`: `MonadLiftT IO CommandElabM` (a one-field structure: `liftIO`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.instMonadLiftTIOCommandElabM",
    module = "Lean.Elab.Command"
)]
pub fn inst_monad_lift_t_io_command_elab_m() -> Obj {
    info_except_paps::lift_io().into_obj()
}

/// `liftIO x`: `x` run, its `IO.Error` an `Exception.error` at the context's reference.
#[lean_obj::lean_export("Lean.Elab.Command.liftIO", erased = [0], boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn lift_io(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    let r = Closure::cast_ref(&x).apply1(Obj::boxed(0));
    lean_obj::closure::decode_est_out(r).map_err(|e| {
        use lean_types::init::data::format::basic::FormatApi as _;
        use lean_types::lean::exception::ExceptionApi as _;
        let text = slean_init::system::init::system::io_error::to_string(
            lean_types::init::system::io_error::Error::from_obj(e),
        );
        let msg = crate::data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(text),
        );
        Exception::error(m.ctx().r#ref().clone(), msg)
    })
}

/// `withLoggingExceptions x`: `x` with its exception logged (`withLogging`), and any exception
/// from the logging itself dropped (`EIO.catchExceptions … fun _ => pure ()`).
#[lean_obj::lean_export("Lean.Elab.Command.withLoggingExceptions", boxed, types(ret = "()"))]
pub fn with_logging_exceptions(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    // `withLogging x` (`try x catch ex => logException ex`, `Command.tryCatch`), then
    // `EIO.catchExceptions`: Lean catches every exception here.
    let _ = lean_obj::except::try_catch_runtime(
        m,
        |m| run(m, &x).map(|_| ()),
        |m, ex| log_exception(m, ex),
    );
    Ok(Obj::boxed(0))
}

/// `CommandElabM` as what `recordExtraModUse*` use of their monad: the command state's
/// environment (`modifyEnv` replaces it), and `trace[cls]` through `addTrace` when the scope's
/// options trace the class.
pub struct CmdExtraModUseHost<'m, 'a>(pub &'m mut CommandM<'a>);

impl crate::env::extra_mod_uses::ExtraModUseHost for CmdExtraModUseHost<'_, '_> {
    fn host_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.0.with_state(|s| s.env().clone())
    }
    fn host_modify_env(
        &mut self,
        f: &mut dyn FnMut(
            lean_types::lean::environment::LeanEnvironment,
        ) -> lean_types::lean::environment::LeanEnvironment,
    ) {
        use lean_types::lean::elab::command::StateApi as _;
        self.0.state().update(|s| {
            let env = f(s.env().clone());
            s.with_env(env)
        });
    }
    fn host_trace(
        &mut self,
        cls: &Name,
        msg: &dyn Fn() -> lean_types::lean::message::MessageData,
    ) -> CommandResult<()> {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        let opts = get_scope(self.0)?.opts().clone();
        if crate::elab::command_linters::is_tracing_enabled_for(&opts, cls) {
            crate::elab::syntax::add_trace_cmd(self.0, cls, msg())?;
        }
        Ok(())
    }
}

/// `recordUsedSyntaxKinds stx` (private in Lean): every non-builtin syntax kind in `stx` recorded
/// as a meta use of its declaring module.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.recordUsedSyntaxKinds",
    boxed,
    types(ret = "()")
)]
pub fn record_used_syntax_kinds(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<Obj> {
    use lean_types::init::prelude::SyntaxView;
    if let SyntaxView::Node { kind, .. } = stx.view() {
        let set = lean_obj::monad::LeanRef::<Obj>::new(
            crate::lean_globals::lean::parser::extension::BUILTIN_SYNTAX_NODE_KIND_SET_REF
                .get()
                .clone(),
        )
        .expect("builtinSyntaxNodeKindSetRef is a reference")
        .get();
        if !slean_rt::containers::phash_map::PersistentHashMapExt::contains(
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::cast_ref(
                &set,
            ),
            kind,
        ) {
            crate::env::extra_mod_uses::record_extra_mod_use_from_decl_in(
                &mut CmdExtraModUseHost(m),
                kind,
                true,
            )?;
        }
    }
    for a in crate::elab::quot::args(&stx) {
        record_used_syntax_kinds(m, a)?;
    }
    Ok(Obj::boxed(0))
}

/// `liftAttrM x` (private in Lean): the `AttrM` (`CoreM`) action lifted with `liftCoreM`.
#[lean_obj::lean_export("_private.Lean.Elab.Command.0.Lean.Elab.Command.liftAttrM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn lift_attr_m(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    lift_core_m(m, x)
}

/// `liftCoreM x`: `x` run by `runCore` under `observing` (interrupts and runtime exceptions pass
/// through), its exception rethrown in `CommandElabM`.
#[lean_obj::lean_export("Lean.Elab.Command.liftCoreM", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn lift_core_m(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    lift_core_m_with(m, |cm| {
        Closure::cast_ref(&x)
            .call(cm, vec![])
            .map_err(Exception::from_obj)
    })
}

/// [`lift_core_m`] of a Rust `CoreM` action, through [`crate::elab::command_core::run_core_with`]
/// without making it a Lean closure.
pub fn lift_core_m_with<A>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut lean_types::monad::CoreM<'_>) -> core::result::Result<A, Exception>,
) -> CommandResult<A> {
    // `observing x`: Core's `tryCatch` lets interrupts and runtime exceptions through.
    crate::elab::command_core::run_core_with(m, |cm| match x(cm) {
        Ok(a) => Ok(Ok(a)),
        Err(ex)
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone()) =>
        {
            Err(ex)
        }
        Err(ex) => Ok(Err(ex)),
    })?
}

/// `profileitM Exception category opts act decl` at `CommandElabM` (the compiled `runLinters`'
/// specialization): `act` (a `CommandElabM` action, an object) run as an `EIO` action over this
/// context and state by slean-data's `profileitIOUnsafe`; with the profiler off, `act` directly.
pub fn profileit_m(
    m: &mut CommandM<'_>,
    category: &str,
    opts: &lean_types::lean::data::options::Options,
    act: Obj,
    decl: Name,
) -> CommandResult<Obj> {
    if !crate::meta::imports::get_profiler(opts) {
        return run(m, &act);
    }
    // the action applied to the handle's context arguments: an `EIO Exception α`
    let n = <CommandM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let bind = Closure::from_fn_with(vec![act], n + 1, |caps, mut args| {
        args.pop();
        lean_obj::closure::est_out(Ok(Closure::cast_ref(&caps[0]).clone().apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
        &lean_obj::LString::new(category),
        opts,
        eio,
        decl,
    ))
}

/// `addTraceAsMessages` at `CommandElabM` (the compiled `wrapAsyncAsSnapshot`'s specialization):
/// slean-data's port of the generic declaration over `CommandElabM`'s instances.
pub fn add_trace_as_messages(m: &mut CommandM<'_>) -> CommandResult<()> {
    // No traces: nothing to log, and `getResetTraces`' reset leaves them empty as they are
    // (whether or not the profile is exported).
    if m.with_state(|s| {
        use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
        use lean_types::lean::util::trace::TraceStateApi as _;
        s.trace_state().traces().size().to_small() == Some(0)
    }) {
        return Ok(());
    }
    let act = crate::data::util::trace::add_trace_as_messages(
        crate::lean_globals::lean::elab::command::INST_MONAD_OPTIONS_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_REF_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_LOG_COMMAND_ELAB_M
            .get()
            .clone(),
        crate::lean_globals::lean::elab::command::INST_MONAD_TRACE_COMMAND_ELAB_M
            .get()
            .clone(),
    );
    Closure::from_obj(act)
        .call(m, vec![])
        .map(drop)
        .map_err(Exception::from_obj)
}

/// `elabCommand stx`: the command elaborated (`elabCommand.go`), the trace messages logged
/// afterwards whatever happened (`finally addTraceAsMessages`; its error wins).
#[lean_obj::lean_export("Lean.Elab.Command.elabCommand", boxed)]
pub fn elab_command(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    {
        let r = elab_command_go(m, &stx);
        add_trace_as_messages(m)?;
        r
    }
}

static NULL_KIND: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["null"]));
static DECLARATION_KIND: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    crate::elab::options::name_of(&["Lean", "Parser", "Command", "declaration"])
});

crate::static_name! {
    ELAB_COMMAND = "Elab.command";
}

/// `withRef ref x` at `CommandElabM`: `x` at `replaceRef ref oldRef`.
fn with_ref_cmd<T>(
    m: &mut CommandM<'_>,
    r: &Syntax,
    k: impl FnOnce(&mut CommandM<'_>) -> CommandResult<T>,
) -> CommandResult<T> {
    let old = m.ctx().r#ref().clone();
    let ctx = m
        .ctx()
        .clone()
        .with_ref(slean_init::core_data::init::prelude::replace_ref(r, &old));
    m.with_ctx(&ctx, k)
}

/// `withIncRecDepth x` at `CommandElabM`: `x` one level deeper (the context's depth), the
/// maximum-recursion error at the current reference when the state's maximum (unless `0`, no
/// limit) is reached.
fn with_inc_rec_depth_cmd<T>(
    m: &mut CommandM<'_>,
    k: impl FnOnce(&mut CommandM<'_>) -> CommandResult<T>,
) -> CommandResult<T> {
    use lean_types::lean::exception::ExceptionApi as _;
    let curr = m.ctx().curr_rec_depth().clone();
    let max = m.with_state(|s| s.max_rec_depth().clone());
    // a maximum of `0` is no limit
    if !max.is_zero() && curr == max {
        // `throwMaxRecDepthAt (← getRef)`
        let r = get_ref(m)?;
        let msg = crate::data::vocab::message::message_of_format(
            <lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(
                slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE.get().clone(),
            ),
        );
        return Err(Exception::error(r, msg));
    }
    let ctx = m
        .ctx()
        .clone()
        .with_curr_rec_depth(curr.add(&Nat::from_u64(1)));
    m.with_ctx(&ctx, k)
}

/// `withFreshMacroScope x` at `CommandElabM`, of a Rust action.
fn with_fresh_macro_scope_cmd<T>(
    m: &mut CommandM<'_>,
    k: impl FnOnce(&mut CommandM<'_>) -> CommandResult<T>,
) -> CommandResult<T> {
    let fresh = m.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::from_u64(1));
    m.state().update(|s| s.with_next_macro_scope(next));
    let ctx = m.ctx().clone().with_curr_macro_scope(fresh);
    m.with_ctx(&ctx, k)
}

/// A Rust command action as a `CommandElabM Unit` closure over the Lean values `caps` (spec 003
/// FR13).
fn command_action(
    caps: Vec<Obj>,
    f: fn(&mut CommandM<'_>, &[Obj]) -> CommandResult<()>,
) -> Closure {
    Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(caps, 0, move |m, caps, _| {
        f(m, caps).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    })
}

/// `elabCommand.go stx` (private, Command.lean:760): under `withLogging` (an exception other than
/// an interrupt logged), the reference, one more recursion level and a fresh macro scope, a
/// sequence of commands elaborated in order without incrementality; a command expanded by its
/// first macro (under its info tree and the expansion's macro stack entry; with incrementality,
/// each command of the expansion reported through its own snapshot promise, reusing the old
/// expansion's when it was the same macro at the same macro scope without traces), else run by
/// its elaborators (`elabCommandUsing`); traced under `Elab.command`.
fn elab_command_go(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let r = with_ref_cmd(m, stx, |m| {
        with_inc_rec_depth_cmd(m, |m| {
            with_fresh_macro_scope_cmd(m, |m| elab_command_go_core(m, stx))
        })
    });
    match r {
        Ok(()) => Ok(()),
        Err(e) if crate::env::exception::is_interrupt(&e) => Err(e),
        Err(e) => log_exception(m, e),
    }
}

fn elab_command_go_core(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    use lean_types::init::prelude::SyntaxView;
    let SyntaxView::Node { kind, args, .. } = stx.view() else {
        let st = stx.clone();
        return crate::elab::info_tree::main::with_info_tree_context(
            m,
            |m| {
                throw_error(
                    m,
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("unexpected command"),
                    ),
                )
            },
            move |m, trees| mk_info_tree(m, NO_ELAB.get().clone(), st, trees),
        );
    };
    let (k, args) = (kind.clone(), args.clone());
    if lean_types::externs::init::prelude::name_beq(&k, NULL_KIND.get()) {
        // `withoutCommandIncrementality true <| args.forM elabCommand`
        let act = command_action(vec![args.into_obj()], |m, caps| {
            for a in lean_obj::LArray::<Syntax>::cast_ref(&caps[0]).iter() {
                elab_command(m, a.clone())?;
            }
            Ok(())
        });
        without_command_incrementality(m, true, act.into_obj())?;
        return Ok(());
    }
    // the trace node's tag: a `declaration` command's declaration kind
    let tag_stx = if slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        DECLARATION_KIND.get(),
    ) {
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1))
    } else {
        stx.clone()
    };
    // built only when a trace option is set: the node reads it only then
    let tag =
        lean_types::lean::data::options::OptionsApi::has_trace(get_scope(m)?.opts()).then(|| {
            slean_init::core_data::init::data::to_string::name::name_to_string(
                slean_init::core_data::init::prelude::syntax_get_kind(tag_stx),
                true,
            )
        });
    let st = stx.clone();
    with_trace_node_cmd(
        m,
        ELAB_COMMAND.get(),
        crate::core::rt::trace::default_trace_result::<()>,
        move |_, _| Ok(crate::data::vocab::message_format::of_syntax(st)),
        |m| elab_command_go_node(m, stx, &k),
        true,
        tag.as_ref().map_or("", |t| t.as_str()),
    )
}

fn elab_command_go_node(m: &mut CommandM<'_>, stx: &Syntax, k: &Name) -> CommandResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::prelude::*;
    let s = m.get_state();
    let env = s.env().clone();
    let r = crate::elab::util::lift_macro_m_with(m, |ctx, st| {
        crate::elab::util::expand_macro_impl_q(env, stx.clone(), &ctx, st).into_obj()
    })?;
    let r = lean_types::Option::<
        lean_types::Prod<
            Name,
            lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
        >,
    >::from_obj(r);
    match r.get().cloned() {
        Some(p) => {
            let (decl, stx_new_q) = (p.fst().clone(), p.snd().clone());
            let (st, d2) = (stx.clone(), decl.clone());
            crate::elab::info_tree::main::with_info_tree_context(
                m,
                |m| {
                    check_deprecated_command(m, stx)?;
                    elab_macro_expansion(m, stx, &decl, stx_new_q)
                },
                move |m, trees| mk_info_tree(m, d2, st, trees),
            )
        }
        None => {
            let entries = crate::env::keyed_decls_attribute::get_entries(
                crate::lean_globals::lean::elab::command::COMMAND_ELAB_ATTRIBUTE.get(),
                s.env().clone(),
                k,
            );
            if entries.iter().next().is_none() {
                let st = stx.clone();
                let k = k.clone();
                return crate::elab::info_tree::main::with_info_tree_context(
                    m,
                    |m| {
                        check_deprecated_command(m, stx)?;
                        let text = |x: &str| {
                            crate::data::vocab::message_format::string_to_message_data_port(
                                lean_obj::LString::new(x),
                            )
                        };
                        let msg = MessageData::compose(
                            MessageData::compose(
                                text("elaboration function for `"),
                                crate::data::vocab::message::message_of_name(k),
                            ),
                            text("` has not been implemented"),
                        );
                        throw_error(m, msg)
                    },
                    move |m, trees| mk_info_tree(m, NO_ELAB.get().clone(), st, trees),
                );
            }
            elab_command_using(m, s, stx.clone(), entries)
        }
    }
}

/// `elabCommand.go`'s macro expansion branch: `stxNew` (the macro's exception rethrown through
/// `liftMacroM`) elaborated under the expansion's macro stack entry.
fn elab_macro_expansion(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    decl: &Name,
    stx_new_q: lean_types::init::prelude::Except<lean_types::init::prelude::Exception, Syntax>,
) -> CommandResult<()> {
    use lean_types::init::prelude::{ExceptView, ResultApi as _};
    // `liftMacroM <| liftExcept stxNew?`
    let stx_new = crate::elab::util::lift_macro_m_with(m, |_, st| match stx_new_q.view() {
        ExceptView::Ok { a0: a } => lean_types::init::prelude::Result::<
            lean_types::init::prelude::Exception,
            lean_types::init::prelude::State,
            Obj,
        >::ok(a.clone().into_obj(), st)
        .into_obj(),
        ExceptView::Error { a0: e } => lean_types::init::prelude::Result::<
            lean_types::init::prelude::Exception,
            lean_types::init::prelude::State,
            Obj,
        >::error(e.clone(), st)
        .into_obj(),
        #[allow(unreachable_patterns)]
        _ => unreachable!("Except has two constructors"),
    })?;
    let stx_new = Syntax::from_obj(stx_new);
    let act = command_action(
        vec![decl.clone().into_obj(), stx_new.clone().into_obj()],
        |m, caps| {
            elab_expanded_commands(
                m,
                Name::cast_ref(&caps[0]),
                Syntax::cast_ref(&caps[1]).clone(),
            )
        },
    );
    with_macro_expansion(m, stx.clone(), stx_new, act.into_obj())?;
    Ok(())
}

/// `elabCommand.go`'s expansion, elaborated: with a snapshot bundle (incrementality, Note
/// [Incremental Macros]), the commands of the expansion each under their own promise of a
/// `MacroExpandedSnapshot`'s children, the old expansion's snapshots reused while the commands
/// are unchanged; else `elabCommand stxNew`.
fn elab_expanded_commands(m: &mut CommandM<'_>, decl: &Name, stx_new: Syntax) -> CommandResult<()> {
    use lean_types::init::system::promise::Promise;
    use lean_types::lean::elab::command::MacroExpandedSnapshot;
    use lean_types::lean::language::basic::{
        DynamicSnapshot, Snapshot, SnapshotBundle, SnapshotTask, SyntaxGuarded,
    };
    use lean_types::prelude::*;
    let Some(snap) = m.ctx().snap_q().get().cloned() else {
        return elab_command(m, stx_new);
    };
    let args_of = |s: &Syntax| -> Vec<Syntax> {
        if slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), NULL_KIND.get()) {
            slean_init::core_data::init::prelude::syntax_get_args(s)
                .iter()
                .cloned()
                .collect()
        } else {
            vec![s.clone()]
        }
    };
    let cmds = args_of(&stx_new);
    let next_macro_scope = m.with_state(|s| s.next_macro_scope().clone());
    let has_traces = m.with_state(|s| *s.trace_state().traces().size() > Nat::from_u64(0));
    let type_name = lean_types::init::dynamic::TypeName::<Obj>::from_obj(
        crate::elab::command_instances::inst_type_name_macro_expanded_snapshot().into_obj(),
    );
    let old_snap: Option<MacroExpandedSnapshot> = (|| {
        let old = snap.old_q().get()?;
        let val = old.val().task().get().clone();
        let typed = crate::elab::language::basic::to_typed_q(type_name.as_obj(), &val);
        let o = MacroExpandedSnapshot::from_obj(typed.get()?.clone());
        if !(lean_types::externs::init::prelude::name_beq(o.macro_decl(), decl)
            && *o.new_next_macro_scope() == next_macro_scope)
        {
            return None;
        }
        if o.has_traces() || has_traces {
            return None;
        }
        Some(o)
    })();
    let dyn_tree = || {
        crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT
            .get()
            .clone()
    };
    if let (Some(old), None) = (snap.old_q().get(), old_snap.as_ref()) {
        crate::elab::language::basic::entry_cancel_rec_full(
            ::lean_obj::retype(dyn_tree()),
            ::lean_obj::retype(old.val().clone()),
        );
    }
    let old_cmds: Option<Vec<Syntax>> = old_snap.as_ref().map(|o| args_of(o.new_stx()));
    let promises: Vec<Promise<DynamicSnapshot>> = cmds
        .iter()
        .map(|_| lean_types::externs::init::system::promise::new())
        .collect();
    let cancel_tk = m.ctx().cancel_tk_q().clone();
    let next = lean_obj::LArray::from_vec(
        promises
            .iter()
            .zip(cmds.iter())
            .map(|(p, cmd)| {
                let stx_q = lean_types::Option::some(cmd.clone());
                SnapshotTask::mk(
                    stx_q.clone(),
                    crate::elab::language::basic::default_reporting_range(&stx_q),
                    cancel_tk.clone(),
                    crate::elab::mutual_def::promise_result_d(
                        p,
                        crate::elab::language::basic::inst_inhabited_dynamic_snapshot(),
                    ),
                )
            })
            .collect(),
    );
    // `desc := decl_name%.toString`
    let desc = slean_init::core_data::init::data::to_string::name::name_to_string(
        crate::core::private_name::mk_private_name_core(
            crate::elab::options::name_of(&["Lean", "Elab", "Command"]),
            crate::elab::options::name_of(&["Lean", "Elab", "Command", "elabCommand", "go"]),
        ),
        true,
    );
    let expanded = MacroExpandedSnapshot::mk(
        Snapshot::mk(
            desc,
            crate::elab::language::basic::diagnostics_empty(),
            lean_types::Option::none(),
            lean_types::lean::util::trace::TraceState::mk(
                0,
                ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            ),
            false,
        ),
        decl.clone(),
        stx_new.clone(),
        next_macro_scope,
        has_traces,
        next,
    );
    let dynamic = crate::elab::language::basic::dynamic_snapshot_of_typed(
        type_name,
        lean_types::lean::language::basic::ToSnapshotTree::from_obj(
            crate::elab::command_instances::inst_to_snapshot_tree_macro_expanded_snapshot(),
        ),
        expanded.into_obj(),
    );
    lean_types::externs::init::system::promise::resolve(dynamic, snap.new());
    let mut reused_cmds = true;
    let opts = get_scope(m)?.opts().clone();
    for (i, (cmd, promise)) in cmds.iter().zip(promises.iter()).enumerate() {
        let old_cmd = old_cmds.as_ref().and_then(|v| v.get(i).cloned());
        let old_q = if reused_cmds {
            old_snap.as_ref().and_then(|o| {
                let stx = old_cmd.clone()?;
                let val = o.next().iter().nth(i)?.clone();
                Some(SyntaxGuarded::mk(stx, val))
            })
        } else {
            None
        };
        let bundle = SnapshotBundle::mk(lean_types::Option::from_option(old_q), promise.clone());
        let ctx = m
            .ctx()
            .clone()
            .with_snap_q(lean_types::Option::some(bundle));
        m.with_ctx(&ctx, |m| {
            if let Some(o) = old_snap.as_ref() {
                if m.ctx().snap_q().get().is_none() {
                    if let Some(t) = o.next().iter().nth(i) {
                        crate::elab::language::basic::entry_cancel_rec_full(
                            ::lean_obj::retype(dyn_tree()),
                            ::lean_obj::retype(t.clone()),
                        );
                    }
                }
            }
            elab_command(m, cmd.clone())?;
            // the promise of a command not supporting incrementality, resolved
            lean_types::externs::init::system::promise::resolve(
                crate::elab::language::basic::inst_inhabited_dynamic_snapshot(),
                promise,
            );
            Ok(())
        })?;
        reused_cmds = reused_cmds
            && old_cmd.is_some_and(|o| {
                crate::data::vocab::syntax::eq_with_info_and_trace_reuse(&opts, o, cmd.clone())
            });
    }
    Ok(())
}

/// `withoutCommandIncrementality cond act`: `act` with incremental reuse switched off when
/// `cond` (the old snapshot's elaboration cancelled, the snapshot bundle dropped from the context;
/// under `trace.Elab.reuse` the dropped reuse is reported on stderr).
#[lean_obj::lean_export("Lean.Elab.Command.withoutCommandIncrementality", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn without_command_incrementality(
    m: &mut CommandM<'_>,
    cond: bool,
    act: Obj,
) -> CommandResult<Obj> {
    use lean_types::OptionApi as _;
    use lean_types::lean::language::basic::{SnapshotBundleApi as _, SyntaxGuardedApi as _};
    let opts = get_scope(m)?.opts().clone();
    let ctx = m.ctx().clone();
    let snap = ctx.snap_q().get().cloned();
    if cond {
        if let Some(old) = snap.as_ref().and_then(|s| s.old_q().get().cloned()) {
            let inst =
                crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT
                    .get()
                    .clone();
            crate::elab::language::basic::entry_cancel_rec_full(
                ::lean_obj::retype(inst),
                ::lean_obj::retype(old.val().clone()),
            );
        }
    }
    let snap = snap.filter(|s| {
        if let Some(old) = s.old_q().get() {
            let reuse = crate::elab::quot::name(&["trace", "Elab", "reuse"]);
            if cond && crate::data::data::options::get_bool(&opts, &reuse, false) {
                let f = slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                    old.stx().clone(),
                    lean_types::Option::none(),
                    false,
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                    Nat::from_u64(0),
                    Nat::from_u64(0),
                );
                let msg = lean_obj::LString::new(&format!(
                    "reuse stopped: guard failed at {}",
                    s.as_str()
                ));
                let k = lean_obj::closure::Closure::from_fn(1, |_| lean_obj::Obj::boxed(0));
                let _: Obj = lean_types::externs::init::util::dbg_trace(msg, k.into_obj());
            }
        }
        !cond
    });
    let ctx = ctx.with_snap_q(match snap {
        Some(s) => lean_types::Option::some(s),
        None => lean_types::Option::none(),
    });
    m.with_ctx(&ctx, |m| run(m, &act))
}

/// `addLinter l`: `l` appended to the registered linters, tagged with the module whose
/// initializers register it (spec 011 FR32).
#[lean_obj::lean_export("Lean.Elab.Command.addLinter", io, boxed)]
pub fn add_linter(
    l: lean_types::lean::elab::command::Linter,
) -> core::result::Result<(), lean_types::init::system::io_error::Error> {
    crate::elab::linter_registries::Registry::Linters.push(l.into_obj());
    Ok(())
}

/// `addModuleLinter l`: `l` appended to the registered module linters, tagged with the module
/// whose initializers register it (spec 011 FR32).
#[lean_obj::lean_export("Lean.Elab.Command.addModuleLinter", io, boxed)]
pub fn add_module_linter(
    l: lean_types::lean::elab::command::ModuleLinter,
) -> core::result::Result<(), lean_types::init::system::io_error::Error> {
    crate::elab::linter_registries::Registry::Module.push(l.into_obj());
    Ok(())
}

mod wrap_async_paps {
    lean_obj::import! {
        pub pap fn act(st: lean_obj::Obj, act: lean_obj::Obj, ctx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_wrapAsync___redArg___lam__0___boxed" / 5;
    }
}

/// The function `wrapAsync` returns (its `_lam_0`): `act a` run under the captured context, from
/// the captured state; the final state is dropped.
#[lean_obj::lean_export("Lean.Elab.Command.wrapAsync._redArg._lam_0", world, boxed)]
pub fn wrap_async_act(st: Obj, act: Obj, ctx: Obj, a: Obj) -> Obj {
    // `(act a).run ctx |>.run' st`: a fresh state reference; `act`'s `EST.Out` already carries just
    // its value.
    let r = slean_init::system::init::system::io::mk_ref(st);
    Closure::cast_ref(&act).apply4(a, ctx, r, Obj::boxed(0))
}

/// `wrapAsync act cancelTk?`: `act` as a function runnable on another thread, under the current
/// context (with `cancelTk?`) and a copy of the state whose name generators are children of the
/// current ones (the parents advanced, so names stay distinct).
#[lean_obj::lean_export("Lean.Elab.Command.wrapAsync", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn wrap_async(
    m: &mut CommandM<'_>,
    act: Obj,
    cancel_tk_q: lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
) -> CommandResult<Obj> {
    use lean_types::ProdApi as _;
    use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
    let ctx = m.ctx().clone().with_cancel_tk_q(cancel_tk_q);
    let ngen = m.with_state(|s| s.ngen().clone());
    let child = NameGenerator::mk(
        <Name as lean_types::init::prelude::NameApi>::num(
            ngen.name_prefix().clone(),
            ngen.idx().clone(),
        ),
        Nat::from_u64(1),
    );
    let parent = NameGenerator::mk(
        ngen.name_prefix().clone(),
        ngen.idx().add(&Nat::from_u64(1)),
    );
    m.state_ref().modify(|s| s.with_ngen(parent));
    let decl_ngen = m.with_state(|s| s.aux_decl_n_gen().clone());
    let kids = crate::env::core_m::decl_name_gen_mk_child(decl_ngen);
    m.state_ref()
        .modify(|s| s.with_aux_decl_n_gen(kids.snd().clone()));
    let st = m
        .with_state(|s| s.clone())
        .with_aux_decl_n_gen(kids.fst().clone())
        .with_ngen(child);
    Ok(wrap_async_paps::act(st.into_obj(), act, ctx.into_obj()).into_obj())
}

/// `mkTermContext ctx s` (private in Lean): the term elaborator's context for a command: the macro
/// stack, the scope's `variable`s as section variables (their binder names to their unique
/// names) and the scope's `noncomputable`/`meta` flags, every other field at its default.
#[lean_obj::lean_export("_private.Lean.Elab.Command.0.Lean.Elab.Command.mkTermContext", boxed)]
pub fn mk_term_context(
    m: &mut CommandM<'_>,
    ctx: &lean_types::lean::elab::command::Context,
    s: &lean_types::lean::elab::command::State,
) -> CommandResult<lean_types::lean::elab::term::term_elab_m::Context> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let scope = s
        .scopes()
        .iter()
        .next()
        .cloned()
        .expect("the scope stack is never empty");
    let mut ids: Vec<Name> = Vec::new();
    for d in scope.var_decls().iter() {
        ids.extend(
            get_bracketed_binder_ids(m, Syntax::from_obj(d.clone().into_obj()))?
                .iter()
                .cloned(),
        );
    }
    let mut section_vars =
        lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Name>::empty();
    for (id, uid) in ids.into_iter().zip(scope.var_u_ids().iter()) {
        section_vars = section_vars.insert(slean_rt::containers::name::quick_cmp, id, uid.clone());
    }
    Ok(crate::elab::term::term_elab_m::default_term_context()
        .with_macro_stack(ctx.macro_stack().clone())
        .with_section_vars(section_vars.into_obj())
        .with_is_noncomputable_section(scope.is_noncomputable())
        .with_is_meta_section(scope.is_meta()))
}

/// `mkMetaContext`: the default `Meta.Context` with first-order, context and quasi-pattern
/// approximations on (the context `liftTermElabM` and the environment linters run in).
#[lean_obj::lean_export("Lean.Elab.Command.mkMetaContext", module = "Lean.Elab.Command")]
pub fn mk_meta_context() -> lean_types::lean::meta::basic::Context {
    meta_context_with(
        true,
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
    )
}

/// The default `Meta.Context` on `lctx`, with first-order, context and quasi-pattern
/// approximations on when `approx` (`mkMetaContext`).
pub(crate) fn meta_context_with(
    approx: bool,
    lctx: lean_types::lean::local_context::LocalContext,
) -> lean_types::lean::meta::basic::Context {
    use lean_types::OptionApi as _;
    use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
    use lean_types::lean::meta::basic::{Context, ContextApi as _, ProjReductionKind};
    let config = lean_types::compat::meta_config_mk(
        approx,
        approx,
        approx,
        false,
        false,
        true,
        true,
        false,
        true,
        TransparencyMode::from_repr(1),
        EtaStructMode::from_repr(0),
        true,
        true,
        true,
        ProjReductionKind::from_repr(2),
        true,
        true,
        true,
        true,
        false,
    );
    Context::mk(
        crate::meta::basic_state::exports::config_to_config_with_key(config),
        false,
        lean_types::lean_std::data::tree_set::basic::TreeSet::from_obj(
            crate::lean_globals::lean::expr::INST_EMPTY_COLLECTION_F_VAR_ID_SET
                .get()
                .clone()
                .into_obj(),
        ),
        lctx,
        lean_obj::LArray::new(),
        lean_types::Option::none(),
        Nat::from_u64(0),
        lean_types::Option::none(),
        false,
        false,
        true,
    )
}

/// `mkState env messages opts`: a command elaborator state for `env` with one scope (header `""`,
/// options `opts`), `maxRecDepth` read from `opts`, private auxiliary declaration names, fresh
/// name generators and info trees enabled.
#[lean_obj::lean_export("Lean.Elab.Command.mkState")]
pub fn mk_state(
    env: lean_types::lean::environment::LeanEnvironment,
    messages: lean_types::lean::message::MessageLog,
    opts: lean_types::lean::data::options::Options,
) -> lean_types::lean::elab::command::State {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::elab::command::scope::{Scope, ScopeApi as _};
    use lean_types::lean::elab::command::{State, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use lean_types::lean::util::trace::{TraceState, TraceStateApi as _};
    use lean_types::{ListApi as _, OptionApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let scope = Scope::mk(
        lean_obj::LString::new(""),
        opts.clone(),
        Name::anonymous(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        false,
        false,
        false,
        lean_types::List::nil(),
    );
    // `maxRecDepth.get opts`
    let max_rec_depth = {
        use lean_types::lean::data::kv_map::DataValueView;
        use lean_types::lean::data::options::OptionApi as _;
        let o = crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get();
        let found = crate::data::data::options::find_q(&opts, o.name());
        match found.get().map(|v| v.view()) {
            Some(DataValueView::OfNat { v }) => v.clone(),
            _ => o.def_value().clone(),
        }
    };
    let aux_decl_n_gen = crate::env::core_m::decl_name_gen_of_prefix(
        crate::core::modifiers::mk_private_name(&env, Name::anonymous()),
    );
    let info_state = InfoState::mk(
        true,
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );

    State::mk(
        env,
        messages,
        lean_types::List::cons(scope, lean_types::List::nil()),
        crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::from_u64(1)),
        max_rec_depth,
        slean_init::lean_globals::init::meta_types::INST_INHABITED_NAME_GENERATOR_DEFAULT
            .get()
            .clone(),
        aux_decl_n_gen,
        info_state,
        TraceState::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ),
        lean_obj::LArray::new(),
        lean_types::Option::none(),
        lean_obj::LArray::new(),
    )
}

/// `StatefulLinter.prevStateImpl l prev` (private in Lean): the linter's previous state, at its
/// index (`prev[l.idx]!`, the state cast back).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.prevStateImpl._redArg",
    boxed
)]
pub fn stateful_linter_prev_state_impl(l: &Obj, prev: &Obj) -> Obj {
    let (l, prev) = (
        Nat::from_obj(l.clone()),
        lean_obj::LArray::<Obj>::from_obj(prev.clone()),
    );
    match l.to_small().and_then(|i| prev.get(i)) {
        Some(s) => s.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            crate::lean_globals::lean::elab::command::INST_INHABITED_LINTER_STATE.get(),
            lean_obj::LString::new("Error: index out of bounds"),
        ),
    }
}

/// `StatefulLinter.preStateImpl l preSt` (private in Lean): the linter's pre-phase output, at its
/// index (`preSt[l.idx]!`, none out of bounds).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.StatefulLinter.preStateImpl._redArg",
    boxed
)]
pub fn stateful_linter_pre_state_impl(l: &Obj, pre_st: &Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::init::prelude::InhabitedApi as _;
    let (l, pre_st) = (
        Nat::from_obj(l.clone()),
        lean_obj::LArray::<Obj>::from_obj(pre_st.clone()),
    );
    match l.to_small().and_then(|i| pre_st.get(i)) {
        Some(s) => s.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(lean_types::Option::<Obj>::none().into_obj()),
            lean_obj::LString::new("Error: index out of bounds"),
        ),
    }
}

/// The trace message of `wrapAsyncAsSnapshot`'s `Elab.async` node (its `_lam_0`, `fun _ => return
/// desc`).
#[lean_obj::lean_export(
    "Lean.Elab.Command.wrapAsyncAsSnapshot._redArg._lam_0",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn wrap_async_as_snapshot_desc_msg(
    _m: &mut CommandM<'_>,
    desc: Obj,
    _x: &Obj,
) -> CommandResult<Obj> {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let fmt = Format::text(lean_obj::LString::from_obj(desc));
    Ok(crate::data::vocab::message::message_of_format(fmt).into_obj())
}

mod wrap_async_as_snapshot_paps {
    lean_obj::import! {
        pub pap fn desc_msg(desc: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_wrapAsyncAsSnapshot___redArg___lam__0___boxed" / 5;
        pub pap fn act(act: lean_obj::Obj, desc_msg: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_wrapAsyncAsSnapshot___redArg___lam__2___boxed" / 6;
        pub pap fn run(f: lean_obj::Obj, desc: lean_obj::Obj, ctx: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_Command_wrapAsyncAsSnapshot___redArg___lam__3___boxed" / 5;
    }
}

/// `wrapAsyncAsSnapshot act cancelTk? desc` without its erased type (its `_redArg`): `act` wrapped
/// to run on another thread (`wrapAsync`) with isolated streams under an `Elab.async` trace node,
/// its messages, traces and snapshot tasks reported as a snapshot tree (the wrapped action and
/// the final conversion are compiled lambdas, as `import!` paps).
#[lean_obj::lean_export(
    "Lean.Elab.Command.wrapAsyncAsSnapshot._redArg",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn wrap_async_as_snapshot_red_arg(
    m: &mut CommandM<'_>,
    act: Obj,
    cancel_tk_q: Obj,
    desc: Obj,
) -> CommandResult<Obj> {
    let msg = wrap_async_as_snapshot_paps::desc_msg(desc.clone());
    let wrapped = wrap_async_as_snapshot_paps::act(act, msg.into_obj());
    let f = wrap_async(
        m,
        wrapped.into_obj(),
        lean_types::Option::from_obj(cancel_tk_q),
    )?;
    let ctx = m.ctx().clone().into_obj();
    Ok(wrap_async_as_snapshot_paps::run(f, desc, ctx).into_obj())
}

/// `withTraceNode cls msg k (collapsed) (tag)` at `CommandElabM` (src/Lean/Util/Trace.lean): `k`;
/// when the scope's options trace `cls` (or the profiler is on and `k` took long enough), the
/// traces `k` adds become the children of a node whose message `msg` builds from `k`'s outcome
/// (`result`: `ExceptToTraceResult`), at the context's reference.
pub fn with_trace_node_cmd<T>(
    m: &mut CommandM<'_>,
    cls: &Name,
    result: impl FnOnce(&CommandResult<T>) -> crate::core::rt::trace::TraceResultKind,
    msg: impl FnOnce(
        &mut CommandM<'_>,
        &CommandResult<T>,
    ) -> CommandResult<lean_types::lean::message::MessageData>,
    k: impl FnOnce(&mut CommandM<'_>) -> CommandResult<T>,
    collapsed: bool,
    tag: &str,
) -> CommandResult<T> {
    use lean_types::lean::message::MessageData;
    use lean_types::lean::util::trace::TraceElem;
    use lean_types::prelude::*;
    let opts = get_scope(m)?.opts().clone();
    if !opts.has_trace() {
        return k(m);
    }
    let cls_enabled = crate::elab::command_linters::is_tracing_enabled_for(&opts, cls);
    let profiler = crate::core::rt::options::get_bool(
        &opts,
        &crate::core::rt::names::name(&["trace", "profiler"]),
        false,
    );
    if !(cls_enabled || profiler) {
        return k(m);
    }
    let traces = |m: &mut CommandM<'_>| m.with_state(|s| s.trace_state().traces().clone());
    let set_traces = |m: &mut CommandM<'_>, t| {
        m.state().update(|s| {
            let ts = s.trace_state().clone();
            s.with_trace_state(ts.with_traces(t))
        })
    };
    // `getResetTraces`
    let old = traces(m);
    set_traces(
        m,
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
    );
    let start = crate::core::rt::trace::now(&opts);
    let res = k(m);
    let stop = crate::core::rt::trace::now(&opts);
    let above = profiler && stop - start > crate::core::rt::trace::threshold(&opts);
    if !(cls_enabled || above) {
        let t = traces(m);
        set_traces(
            m,
            crate::core::rt::imports::persistent_array_append(old, &t),
        );
        return res;
    }
    let r = get_ref(m)?;
    // `try msg res catch _ => pure m!"<exception thrown while producing trace node message>"`
    // (`Command.tryCatch`: interrupts propagate)
    let message = match msg(m, &res) {
        Ok(msg) => msg,
        Err(e) if crate::env::exception::is_interrupt(&e) => return Err(e),
        Err(_) => crate::core::rt::message::of_str(
            "<exception thrown while producing trace node message>",
        ),
    };
    let times = if profiler { (start, stop) } else { (0.0, 0.0) };
    let data = crate::core::rt::trace::trace_data(cls, collapsed, tag, Some(result(&res)), times);
    // `addTraceNode oldTraces data ref msg`
    let children = crate::data::data::persistent_array::to_array(&traces(m));
    let mut msgs = lean_obj::LArray::new();
    for e in children.iter() {
        msgs = msgs.push(e.msg().clone());
    }
    let node = crate::elab::syntax::command_add_message_context(
        m,
        MessageData::trace(data, message, msgs),
    )?;
    let r2 = slean_init::core_data::init::prelude::replace_ref(&r, &get_ref(m)?);
    set_traces(
        m,
        crate::core::rt::imports::persistent_array_push(old, TraceElem::mk(r2, node)),
    );
    res
}

crate::static_name! {
    ELAB_ASYNC = "Elab.async";
}

/// The action `wrapAsyncAsSnapshot` hands to `wrapAsync` (its `_lam_2`, with the `_lam_1` it
/// runs): `act a` with isolated streams (stderr too under `stderrAsMessages`), from a state whose
/// messages are all reported, whose traces are this thread's and empty and whose snapshot tasks
/// are none, under an `Elab.async` trace node (`descMsg` its message); an exception other than an
/// interrupt logged; the traces logged as messages after it all (`finally`, whose error wins);
/// the output and the final state.
#[lean_obj::lean_export(
    "Lean.Elab.Command.wrapAsyncAsSnapshot._redArg._lam_2",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn wrap_async_as_snapshot_wrapped(
    m: &mut CommandM<'_>,
    act: Obj,
    desc_msg: Obj,
    a: Obj,
) -> CommandResult<Obj> {
    use lean_types::lean::util::trace::TraceState;
    use lean_types::prelude::*;
    let opts = get_scope(m)?.opts().clone();
    let o = crate::lean_globals::lean::core_m::STDERR_AS_MESSAGES.get();
    let isolate = crate::core::rt::options::get_bool(&opts, o.name(), o.def_value().get());
    let (out, st) = crate::elab::isolated_streams::with_isolated_streams_with(m, isolate, |m| {
        let tid = slean_rt::io::lean_io_get_tid();
        m.state().update(|s| {
            let msgs = crate::data::vocab::message::mark_all_reported(s.messages().clone());
            s.with_messages(msgs)
                .with_trace_state(TraceState::mk(
                    tid,
                    ::lean_obj::retype(crate::data::data::persistent_array::empty()),
                ))
                .with_snapshot_tasks(lean_obj::LArray::new())
        });
        let r = with_trace_node_cmd(
            m,
            ELAB_ASYNC.get(),
            crate::core::rt::trace::default_trace_result::<Obj>,
            |m, res| {
                use lean_types::init::prelude::{Except, ExceptApi as _};
                let ex: Except<Exception, Obj> = match res {
                    Ok(v) => Except::ok(v.clone()),
                    Err(e) => Except::error(e.clone()),
                };
                Closure::cast_ref(&desc_msg)
                    .call(m, vec![ex.into_obj()])
                    .map(Value::from_obj)
                    .map_err(Exception::from_obj)
            },
            |m| {
                Closure::cast_ref(&act)
                    .call(m, vec![a])
                    .map_err(Exception::from_obj)
            },
            true,
            "",
        );
        // `catch e => logException e` (`Command.tryCatch`: interrupts propagate)
        let r = match r {
            Ok(_) => Ok(()),
            Err(e) if crate::env::exception::is_interrupt(&e) => Err(e),
            Err(e) => log_exception(m, e),
        };
        // `finally addTraceAsMessages`
        add_trace_as_messages(m)?;
        r?;
        Ok(m.get_state())
    })?;
    Ok(lean_types::Prod::new(out.into_obj(), st.into_obj()).into_obj())
}

/// The conversion `wrapAsyncAsSnapshot` returns (its `_lam_3`, a `BaseIO` function): `f a` run
/// (`EIO`: an `EST.Out`), its output (when not empty) an informational message at the command's
/// position, its messages, traces and snapshot tasks a snapshot tree described by `desc`; an
/// exception (an interrupt or abort) the default tree.
#[lean_obj::lean_export("Lean.Elab.Command.wrapAsyncAsSnapshot._redArg._lam_3", world, boxed)]
pub fn wrap_async_as_snapshot_run(f: Obj, desc: Obj, ctx: &Obj, a: Obj) -> Obj {
    use lean_types::lean::elab::command::Context;
    use lean_types::lean::language::basic::{Snapshot, SnapshotTree};
    use lean_types::lean::message::{BaseMessage, MessageSeverity};
    use lean_types::prelude::*;
    let out = Closure::cast_ref(&f).apply2(a, Obj::boxed(0));
    let c = out.ctor().expect("an EST.Out");
    let tree = if c.tag() != 0 {
        crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_DEFAULT
            .get()
            .clone()
    } else {
        let p =
            lean_types::Prod::<lean_obj::LString, lean_types::lean::elab::command::State>::from_obj(
                c.field(0).clone(),
            );
        let (output, st) = (p.fst().clone(), p.snd().clone());
        let mut msgs = st.messages().clone();
        if !output.as_str().is_empty() {
            let ctx = Context::cast_ref(ctx);
            let pos = slean_init::core_data::init::prelude::syntax_get_pos_q(ctx.r#ref(), false)
                .get()
                .cloned()
                .unwrap_or_else(|| lean_types::init::prelude::PosRaw::from_obj(Obj::boxed(0)));
            let msg = BaseMessage::mk(
                ctx.file_name().clone(),
                crate::data::data::position::to_position(ctx.file_map().clone(), &pos),
                lean_types::Option::none(),
                false,
                MessageSeverity::Information,
                false,
                lean_obj::LString::new(""),
                crate::data::vocab::message::message_of_format(
                    lean_types::init::data::format::basic::Format::text(output),
                ),
            );
            msgs = crate::data::vocab::message::add(msg, msgs);
        }
        SnapshotTree::mk(
            Snapshot::mk(
                lean_obj::LString::from_obj(desc),
                crate::elab::language::basic::of_message_log(msgs),
                lean_types::Option::none(),
                st.trace_state().clone(),
                false,
            ),
            st.snapshot_tasks().clone(),
        )
    };
    // a `BaseIO` function returns its value directly (it cannot fail: no `EST.Out`)
    tree.into_obj()
}

/// `liftTermElabM`'s `TermElabM` action (its `_lam_0`): `observing (try withSaveInfoContext x
/// finally Meta.reportDiag)` (every exception caught, the `finally`'s replacing `x`'s).
#[lean_obj::lean_export(
    "Lean.Elab.Command.liftTermElabM._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn lift_term_elab_m_body(
    m: &mut lean_types::monad::TermM<'_>,
    x: Obj,
) -> core::result::Result<Obj, Exception> {
    use lean_types::init::prelude::{Except, ExceptApi as _};
    let r = crate::elab::info_tree::main::with_save_info_context_meta(
        m,
        |t| t.inner_mut(),
        |m| crate::elab::command::run(m, &x),
    );
    let d = crate::meta::diagnostics::exports::report_diag(m.inner_mut());
    let ex: Except<Exception, Obj> = match (r, d) {
        (_, Err(e)) | (Err(e), Ok(_)) => Except::error(e),
        (Ok(a), Ok(_)) => Except::ok(a),
    };
    Ok(ex.into_obj())
}

/// `liftTermElabM`'s `CoreM` action (its `_lam_1`): the `TermElabM` action run from the given
/// term and meta contexts and states, with its final states.
#[lean_obj::lean_export(
    "Lean.Elab.Command.liftTermElabM._redArg._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn lift_term_elab_m_run(
    m: &mut lean_types::monad::CoreM<'_>,
    meta_state: Obj,
    f: Obj,
    term_ctx: Obj,
    term_state: Obj,
    meta_ctx: &Obj,
) -> core::result::Result<Obj, Exception> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::ProdApi as _;
    let mctx = lean_types::lean::meta::basic::Context::from_obj(meta_ctx.clone());
    let ms = lean_types::lean::meta::basic::State::from_obj(meta_state);
    let (r, ms) = lean_obj::monad::Layer::run(&mctx, ms, m.reborrow(), |mm| {
        let mut m3 = mm.reborrow();
        let meta: &mut lean_types::monad::MetaM<'_> = &mut m3;
        crate::elab::term::term_elab_m::term_elab_m_run(
            meta,
            f,
            Value::from_obj(term_ctx),
            Value::from_obj(term_state),
        )
    });
    r.map(|p| lean_types::Prod::new(p.into_obj(), ms.into_obj()).into_obj())
}

/// `liftTermElabM x` without its erased type (its `_redArg`): `x` run as `TermElabM` from the
/// command's term context and the scope's universe names (with an empty message log), under
/// `mkMetaContext`, through `runCore`; its exception rethrown.
#[lean_obj::lean_export(
    "Lean.Elab.Command.liftTermElabM._redArg",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn lift_term_elab_m_red_arg(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    lift_term_elab_m_with(m, |t| crate::elab::command::run(t, &x))
}

/// [`lift_term_elab_m_red_arg`] of a Rust `TermElabM` action: the same contexts and states,
/// `observing (try withSaveInfoContext x finally Meta.reportDiag)`, `runCore`'s merge and the
/// rethrow, with direct calls instead of the compiled lambdas' closures and `runCore`'s entry
/// (about 45 µs per call that way, e.g. a linter's `liftTermElabM <| isProp ty` per command).
pub fn lift_term_elab_m_with<A>(
    m: &mut CommandM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> core::result::Result<A, Exception>,
) -> CommandResult<A> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::ListApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    let ctx = m.ctx().clone();
    let s = m.with_state(|s| s.clone());
    let scope = s
        .scopes()
        .iter()
        .next()
        .cloned()
        .expect("the scope stack is never empty");
    let term_ctx = mk_term_context(m, &ctx, &s)?;
    drop(s);
    // `{ levelNames := scope.levelNames }`: empty maps (the `leaf` scalar) and lists.
    let term_state = lean_types::compat::term_state_mk(
        scope.level_names().clone(),
        Obj::boxed(1),
        lean_types::List::nil(),
        lean_types::List::nil(),
        lean_types::List::nil(),
        Obj::boxed(1),
        lean_types::List::nil(),
    );
    let meta_state = crate::elab::info_tree::main::meta_state_with_mctx(
        lean_types::lean::metavar_context::MetavarContext::from_obj(
            crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
                .get()
                .clone()
                .into_obj(),
        ),
    );
    let meta_ctx = mk_meta_context();
    let ea = crate::elab::command_core::run_core_with(m, |core| {
        let (r, _ms) = lean_obj::monad::Layer::run(&meta_ctx, meta_state, core.reborrow(), |mm| {
            let mut m3 = mm.reborrow();
            let meta: &mut lean_types::monad::MetaM<'_> = &mut m3;
            crate::elab::term::term_elab_m::term_elab_m_run_with(meta, term_ctx, term_state, |t| {
                // `observing (try withSaveInfoContext x finally Meta.reportDiag)`
                let r = crate::elab::info_tree::main::with_save_info_context_meta(
                    t,
                    |t| t.inner_mut(),
                    x,
                );
                let d = crate::meta::diagnostics::exports::report_diag(t.inner_mut());
                Ok(match (r, d) {
                    (_, Err(e)) | (Err(e), Ok(_)) => Err(e),
                    (Ok(a), Ok(_)) => Ok(a),
                })
            })
        });
        r.map(|(ea, _ts)| ea)
    })?;
    ea
}

static SHOW_PARTIAL_SYNTAX_ERRORS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["showPartialSyntaxErrors"]));
static GUARD_MSGS_CMD: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Lean", "guardMsgsCmd"]));

/// `(stx.find? (·.isOfKind kind)).isSome`.
fn contains_kind(stx: &Syntax, kind: &Name) -> bool {
    use lean_types::init::prelude::SyntaxView;
    if crate::elab::quot::is_of_kind(stx, kind) {
        return true;
    }
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().any(|a| contains_kind(a, kind)),
        _ => false,
    }
}

/// `elabCommandTopLevel`'s quotation-context hint: `hash` of the command's source text without
/// its leading and trailing whitespace (`Char.isWhitespace`).
fn top_level_quot_hint(stx: &Syntax) -> lean_types::Option<lean_types::Boxed<u64>> {
    use lean_types::init::prelude::{PosRawApi as _, SubstringRawApi as _};
    use lean_types::{BoxedApi as _, OptionApi as _};
    let Some(ss) =
        slean_init::core_data::init::meta::defs::syntax_get_substring_q(stx, false, false)
            .get()
            .cloned()
    else {
        return lean_types::Option::none();
    };
    let s = ss.str().as_str();
    let (start, stop) = (
        ss.start_pos().byte_idx().to_u64().unwrap_or(0) as usize,
        ss.stop_pos().byte_idx().to_u64().unwrap_or(0) as usize,
    );
    let text = s.get(start..stop).unwrap_or("");
    let trimmed = text.trim_matches(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n');
    let h = slean_rt::string::hash(&lean_obj::LString::new(trimmed));
    lean_types::Option::some(lean_types::Boxed::new(h))
}

/// `elabCommandTopLevel stx`: `elabCommand stx` as the initial invocation, under `withRef stx` and
/// the `elaboration` profiler, with elaboration errors suppressed on partial syntax (unless
/// `showPartialSyntaxErrors`), the quotation context initialized from the source text's hash,
/// the per-command messages and info trees reset, the syntax kinds recorded and the snapshot
/// promise resolved after it (also when it throws), then the linters (not for `#guard_msgs`).
#[lean_obj::lean_export("Lean.Elab.Command.elabCommandTopLevel", boxed)]
pub fn elab_command_top_level(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    elab_command_top_level_with_cmds(m, stx, lean_obj::LArray::new())
}

/// `elabCommandTopLevel stx cmds` (`<= v4.35` takes `cmds` for module linters inside
/// `runLintersAsync`, spec 036 FR4; `>= v4.36` ignores `cmds` here and runs
/// `runModuleLintersAsync` in `Language.Lean.doElab`).
pub fn elab_command_top_level_with_cmds(
    m: &mut CommandM<'_>,
    stx: Syntax,
    cmds: lean_obj::LArray<Syntax>,
) -> CommandResult<()> {
    use lean_types::init::prelude::NameApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, scope::ScopeApi as _};
    use lean_types::monad::CommandFamily;
    let ctx = m.ctx().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(&stx, ctx.r#ref());
    let ctx = ctx.with_ref(r);
    m.with_ctx(&ctx, |m| {
        let opts = get_scope(m)?.opts().clone();
        let stx2 = stx.clone();
        let cmds2 = cmds.clone();
        let act = Closure::from_monadic_fn_local::<CommandFamily>(0, move |m, _| {
            elab_command_top_level_profiled(m, &stx2, &cmds2)
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        profileit_m(m, "elaboration", &opts, act.into_obj(), Name::anonymous())?;
        Ok(())
    })
}

/// `elabCommandTopLevel`'s profiled part (its `_lam_4`).
fn elab_command_top_level_profiled(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    cmds: &lean_obj::LArray<Syntax>,
) -> CommandResult<()> {
    use lean_types::lean::elab::command::{ContextApi as _, scope::ScopeApi as _};
    use lean_types::monad::CommandFamily;
    let opts = get_scope(m)?.opts().clone();
    let suppress = crate::data::vocab::syntax::has_missing(stx)
        && !crate::core::rt::options::get_bool(&opts, SHOW_PARTIAL_SYNTAX_ERRORS.get(), false);
    let ctx = m.ctx().clone().with_suppress_elab_errors(suppress);
    m.with_ctx(&ctx, |m| {
        let hint = top_level_quot_hint(stx);
        let stx2 = stx.clone();
        let cmds2 = cmds.clone();
        let act = Closure::from_monadic_fn_local::<CommandFamily>(0, move |m, _| {
            elab_command_top_level_body(m, &stx2, &cmds2)
                .map(|()| Obj::boxed(0))
                .map_err(|e| e.into_obj())
        });
        with_init_quot_context(m, hint, act.into_obj())
    })
}

/// `elabCommandTopLevel`'s body under the quotation context (its `_lam_3`).
fn elab_command_top_level_body(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    cmds: &lean_obj::LArray<Syntax>,
) -> CommandResult<()> {
    use lean_types::OptionApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi as _};
    use lean_types::lean::language::basic::SnapshotBundleApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    // `{ st with messages := {}, infoState := { enabled := st.infoState.enabled } }`
    m.state().update(|s| {
        let enabled = s.info_state().enabled();
        s.with_messages(crate::lean_globals::lean::message::EMPTY.get().clone())
            .with_info_state(InfoState::mk(
                enabled,
                lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
                lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
                lean_types::lean::data::persistent_array::PersistentArray::empty(),
            ))
    });
    // `try elabCommand stx finally …`: the finalizer's exception replaces `elabCommand`'s.
    let r = elab_command(m, stx.clone());
    record_used_syntax_kinds(m, stx.clone())?;
    if let Some(snap) = m.ctx().snap_q().get().cloned() {
        use lean_types::init::prelude::InhabitedApi as _;
        let default = crate::lean_globals::lean::language::basic::INST_INHABITED_DYNAMIC_SNAPSHOT
            .get()
            .default()
            .clone();
        lean_types::externs::init::system::promise::resolve(default, snap.new());
    }
    r?;
    if contains_kind(stx, GUARD_MSGS_CMD.get()) {
        return Ok(());
    }
    // `withLogging do unless suppressElabErrors do runLintersAsync stx; runStatefulLintersAsync stx`
    // (`Command.tryCatch`: interrupts are not caught).
    let linters = (|| {
        if !m.ctx().suppress_elab_errors() {
            crate::elab::command_linters::entries::run_linters_async(m, stx.clone())?;
        }
        crate::elab::command_linters::entries::run_stateful_linters_async(m, stx.clone())?;
        Ok(())
    })();
    if let Err(ex) = linters {
        if crate::env::exception::is_interrupt(&ex) {
            return Err(ex);
        }
        log_exception(m, ex)?;
    }
    Ok(())
}

/// `liftTermElabM x` (its erased type dropped): [`lift_term_elab_m_red_arg`].
#[lean_obj::lean_export("Lean.Elab.Command.liftTermElabM", erased = [0], boxed)]
pub fn lift_term_elab_m(m: &mut CommandM<'_>, x: Obj) -> CommandResult<Obj> {
    lift_term_elab_m_red_arg(m, x)
}

/// `wrapAsyncAsSnapshot act cancelTk? desc` (its erased type dropped):
/// [`wrap_async_as_snapshot_red_arg`].
#[lean_obj::lean_export("Lean.Elab.Command.wrapAsyncAsSnapshot", erased = [0], boxed)]
pub fn wrap_async_as_snapshot(
    m: &mut CommandM<'_>,
    act: Obj,
    cancel_tk_q: lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
    desc: lean_obj::LString,
) -> CommandResult<Obj> {
    wrap_async_as_snapshot_red_arg(m, act, cancel_tk_q.into_obj(), desc.into_obj())
}

/// `throwError msg` in `CommandElabM` (`Lean.throwError` through
/// `instAddErrorMessageContextCommandElabM`): the reference improved by the macro stack
/// (`getBetterRef`), the message given the partial context (`addMessageContextPartial`) and the
/// macro stack (`addMacroStack`).
pub fn throw_error<T>(
    m: &mut CommandM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> CommandResult<T> {
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::exception::ExceptionApi as _;
    use lean_types::lean::message::{
        MessageData, MessageDataApi as _, MessageDataContext, MessageDataContextApi as _,
    };
    let ctx = m.ctx().clone();
    let r = crate::elab::util::get_better_ref(ctx.r#ref(), ctx.macro_stack());
    let opts = get_scope(m)?.opts().clone();
    // The environment not recording dependencies (`addMessageContextPartial`: rendering only).
    let env = crate::env::environment::set_recording_deps(m.with_state(|s| s.env().clone()), false);
    let mctx = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT
        .get()
        .default()
        .clone();
    let lctx = crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone();
    let msg = MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts.clone()), msg);
    let msg = crate::elab::util::add_macro_stack_msg(&opts, msg, ctx.macro_stack());
    Err(Exception::error(r, msg))
}

/// `logException ex` in `CommandElabM` (Lean.Elab.Util): an error logged at its reference
/// (`logErrorAt`), an internal exception logged by name unless it is an abort or an interrupt.
pub fn log_exception(m: &mut CommandM<'_>, ex: Exception) -> CommandResult<()> {
    crate::core::rt::log::log_exception(m, &ex)
}

/// `isIncrementalElab decl` (Lean.Elab.Term) in `CommandElabM`: whether `decl` is a builtin
/// incremental elaborator or tagged `@[incremental]`.
pub fn is_incremental_elab(m: &mut CommandM<'_>, decl: &Name) -> CommandResult<bool> {
    let builtin = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::elab::term::BUILTIN_INCREMENTAL_ELABS
            .get()
            .clone(),
    )
    .expect("builtinIncrementalElabs is a reference")
    .get();
    if crate::data::data::name_map::basic::name_set_contains(
        lean_obj::Value::cast_ref(&builtin),
        decl,
    ) {
        return Ok(true);
    }
    let env = m.with_state(|s| s.env().clone());
    Ok(crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::term::INCREMENTAL_ATTR.get(),
        env,
        decl.clone(),
    ))
}

/// `Lean.throwError` specialized at `elabCommandUsing` (`CommandElabM`): [`throw_error`].
/// Over any view of the message (spec 016: callers hold a `MessageData`, the glue an `Obj`).
#[lean_obj::lean_export("Lean.throwError._at_._private.Lean.Elab.Command.0.Lean.Elab.Command.elabCommandUsing.spec_0", erased = [0], via = "Lean.Elab.Command.CommandElabM", boxed, types(x1 = "lean_obj::Obj"))]
pub fn throw_error_spec<M: lean_obj::Value>(m: &mut CommandM<'_>, msg: M) -> CommandResult<Obj> {
    throw_error(
        m,
        lean_types::lean::message::MessageData::from_obj(msg.into_obj()),
    )
}

/// `logException` specialized at `runLinters` (`CommandElabM`): [`log_exception`].
#[lean_obj::lean_export(
    "Lean.Elab.logException._at_.Lean.Elab.Command.runLinters.spec_4",
    via = "Lean.Elab.Command.CommandElabM",
    boxed
)]
pub fn log_exception_spec(m: &mut CommandM<'_>, ex: Obj) -> CommandResult<Obj> {
    log_exception(m, Exception::from_obj(ex))?;
    Ok(Obj::boxed(0))
}

/// `liftMacroM`'s instances at `CommandElabM` (Lean/Elab/Command.lean): the scope's options,
/// namespace and open declarations; the context's reference, macro scope, quotation context
/// (`quotContext?`, else the main module) and recursion depth; the state's maximum recursion depth
/// and next macro scope.
impl crate::elab::util::MacroLiftM for lean_types::monad::CommandM<'_> {
    fn macro_env(&mut self) -> lean_types::lean::environment::LeanEnvironment {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.env().clone())
    }
    fn macro_options(&mut self) -> lean_types::lean::data::options::Options {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::elab::command::get_scope(self)
            .expect("the scope stack is never empty")
            .opts()
            .clone()
    }
    fn macro_curr_namespace(&mut self) -> Name {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::elab::command::get_scope(self)
            .expect("the scope stack is never empty")
            .curr_namespace()
            .clone()
    }
    fn macro_open_decls(&mut self) -> List<lean_types::lean::data::open_decl::OpenDecl> {
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        crate::elab::command::get_scope(self)
            .expect("the scope stack is never empty")
            .open_decls()
            .clone()
    }
    fn macro_ref(&mut self) -> Syntax {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().r#ref().clone()
    }
    fn macro_curr_macro_scope(&mut self) -> Nat {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().curr_macro_scope().clone()
    }
    fn macro_quot_context(&mut self) -> Name {
        use lean_types::OptionApi as _;
        use lean_types::lean::elab::command::ContextApi as _;
        match self.ctx().quot_context_q().get() {
            Some(n) => n.clone(),
            None => {
                let env = crate::elab::util::MacroLiftM::macro_env(self);
                crate::env::environment::main_module(&env)
            }
        }
    }
    fn macro_rec_depth(&mut self) -> Nat {
        use lean_types::lean::elab::command::ContextApi as _;
        self.ctx().curr_rec_depth().clone()
    }
    fn macro_max_rec_depth(&mut self) -> Nat {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.max_rec_depth().clone())
    }
    fn next_macro_scope(&mut self) -> Nat {
        use lean_types::lean::elab::command::StateApi as _;
        self.with_state(|s| s.next_macro_scope().clone())
    }
    fn set_next_macro_scope(&mut self, n: Nat) {
        use lean_types::lean::elab::command::StateApi as _;
        self.state().update(|s| s.with_next_macro_scope(n));
    }
    fn macro_error_at(
        &mut self,
        r: Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> lean_types::lean::exception::Exception {
        use lean_types::lean::elab::command::ContextApi as _;
        // `withRef r (throwError msg)`
        let r = slean_init::core_data::init::prelude::replace_ref(&r, self.ctx().r#ref());
        let ctx = self.ctx().clone().with_ref(r);
        match self.with_ctx(&ctx, |m| crate::elab::command::throw_error::<()>(m, msg)) {
            Err(e) => e,
            Ok(()) => unreachable!("throwError returns no value"),
        }
    }
    fn macro_record_extra_mod_use(
        &mut self,
        decl_name: Name,
    ) -> core::result::Result<(), lean_types::lean::exception::Exception> {
        // `recordExtraModUseFromDecl (isMeta := true) declName`, its environment and trace updates
        // through `liftCoreM`.
        crate::elab::command::lift_core_m_with(self, |cm| {
            crate::elab::error_explanation::core_record_extra_mod_use(cm, decl_name, 1)
        })
        .map(|_| ())
    }
    fn macro_trace(
        &mut self,
        cls: Name,
        msg: lean_types::lean::message::MessageData,
    ) -> core::result::Result<(), lean_types::lean::exception::Exception> {
        // `trace cls fun _ => msg`: `addTrace` when `isTracingEnabledFor cls`.
        let opts = crate::elab::util::MacroLiftM::macro_options(self);
        // `getInheritedTraceOptions`: the default, `inheritedTraceOptions.get`.
        let inherited = lean_obj::monad::LeanRef::<
            lean_types::lean_std::data::hash_set::basic::HashSet<Name>,
        >::new(
            crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
                .get()
                .clone(),
        )
        .expect("inheritedTraceOptions: an IO.Ref")
        .get();
        if crate::data::util::trace::check_trace_option(&inherited, &opts, cls.clone()) {
            crate::elab::syntax::add_trace_cmd(self, &cls, msg)?;
        }
        Ok(())
    }
}

/// [`lift_core_m`] at the result's view, for Rust callers holding typed views (spec 016:
/// Rust callers call it directly; the export keeps the `Obj` signature).
pub fn lift_core_m_as<T: Value>(m: &mut CommandM<'_>, x: Obj) -> CommandResult<T> {
    lift_core_m(m, x).map(T::from_obj)
}

/// [`run_term_elab_m`] at the result's view, for Rust callers holding typed views (spec 016
/// FR54).
pub fn run_term_elab_m_as<T: Value>(m: &mut CommandM<'_>, elab_fn: Obj) -> CommandResult<T> {
    run_term_elab_m(m, elab_fn).map(T::from_obj)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.Linter.name._autoParam", module = "Lean.Elab.Command")] pub c_l_lean_elab_command_linter_name_autoparam "Lean.Elab.Command.Linter.name._autoParam" = { c_l_lean_elab_command_linter_name_autoparam_closed_28() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_0 "Lean.Elab.Command.Linter.name._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_1 "Lean.Elab.Command.Linter.name._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_10 "Lean.Elab.Command.Linter.name._autoParam._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_11 "Lean.Elab.Command.Linter.name._autoParam._closed_11" = {
        let x_1 = c_l_lean_elab_command_linter_name_autoparam_closed_10();
        let x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_2();
        let x_3 = c_l_lean_elab_command_linter_name_autoparam_closed_1();
        let x_4 = c_l_lean_elab_command_linter_name_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_13 "Lean.Elab.Command.Linter.name._autoParam._closed_13" = {
        let v237_x_1 = c_l_lean_elab_command_linter_name_autoparam_closed_10();
        let x_1 = f_l_lean_mkatom(v237_x_1.clone());
        let x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_14 "Lean.Elab.Command.Linter.name._autoParam._closed_14" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_2 "Lean.Elab.Command.Linter.name._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_20 "Lean.Elab.Command.Linter.name._autoParam._closed_20" = {
        let v241_x_1 = s("decl_name%");
        let v242_x_1 = f_l_lean_mkatom(v241_x_1.clone());
        let v242_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v242_x_2.clone()).push(v242_x_1.clone()));
        let v239_x_1 = s("declName");
        let v239_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_14();
        let v239_x_3 = c_l_lean_elab_command_linter_name_autoparam_closed_1();
        let v239_x_4 = c_l_lean_elab_command_linter_name_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v239_x_4.clone(), v239_x_3.clone(), v239_x_2.clone(), v239_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_28 "Lean.Elab.Command.Linter.name._autoParam._closed_28" = {
        let v243_x_1 = c_l_lean_elab_command_linter_name_autoparam_closed_20();
        let v243_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_13();
        let v244_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v243_x_2.clone()).push(v243_x_1.clone()));
        let v244_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_11();
        let v244_x_3 = boxed(2);
        let v245_x_1 = ctor(1, [v244_x_3.clone(), v244_x_2.clone(), v244_x_1.clone()], 0).finish();
        let v245_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v246_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v245_x_2.clone()).push(v245_x_1.clone()));
        let v246_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_9();
        let v246_x_3 = boxed(2);
        let v247_x_1 = ctor(1, [v246_x_3.clone(), v246_x_2.clone(), v246_x_1.clone()], 0).finish();
        let v247_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v248_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v247_x_2.clone()).push(v247_x_1.clone()));
        let v248_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_7();
        let v248_x_3 = boxed(2);
        let v249_x_1 = ctor(1, [v248_x_3.clone(), v248_x_2.clone(), v248_x_1.clone()], 0).finish();
        let v249_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v249_x_2.clone()).push(v249_x_1.clone()));
        let x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_4();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_4 "Lean.Elab.Command.Linter.name._autoParam._closed_4" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_2();
        let x_3 = c_l_lean_elab_command_linter_name_autoparam_closed_1();
        let x_4 = c_l_lean_elab_command_linter_name_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_5 "Lean.Elab.Command.Linter.name._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_7 "Lean.Elab.Command.Linter.name._autoParam._closed_7" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_2();
        let x_3 = c_l_lean_elab_command_linter_name_autoparam_closed_1();
        let x_4 = c_l_lean_elab_command_linter_name_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_linter_name_autoparam_closed_9 "Lean.Elab.Command.Linter.name._autoParam._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.ModuleLinter.name._autoParam", module = "Lean.Elab.Command")] pub c_l_lean_elab_command_modulelinter_name_autoparam "Lean.Elab.Command.ModuleLinter.name._autoParam" = { c_l_lean_elab_command_linter_name_autoparam_closed_28() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.wrapAsyncAsSnapshot._auto_1", module = "Lean.Elab.Command")] pub c_l_lean_elab_command_wrapasyncassnapshot_auto_1 "Lean.Elab.Command.wrapAsyncAsSnapshot._auto_1" = {
        let v294_x_1 = boxed(0);
        let v293_x_1 = c_l_lean_elab_command_wrapasyncassnapshot_auto_1_closed_6();
        let v294_x_2 = f_l_lean_name_mkstr1(v293_x_1.clone());
        let v292_x_1 = nat(8);
        let v292_x_2 = nat(0);
        let v292_x_3 = c_l_lean_elab_command_wrapasyncassnapshot_auto_1_closed_6();
        let v294_x_3 = ctor(0, [v292_x_3.clone(), v292_x_2.clone(), v292_x_1.clone()], 0).finish();
        let v294_x_4 = boxed(2);
        let v278_x_1 = ctor(3, [v294_x_4.clone(), v294_x_3.clone(), v294_x_2.clone(), v294_x_1.clone()], 0).finish();
        let v290_x_1 = s(".");
        let v291_x_1 = f_l_lean_mkatom(v290_x_1.clone());
        let v288_x_1 = c_l_lean_elab_command_linter_name_autoparam_closed_20();
        let v288_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v291_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v288_x_2.clone()).push(v288_x_1.clone()));
        let v278_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v291_x_2.clone()).push(v291_x_1.clone()));
        let v279_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v278_x_2.clone()).push(v278_x_1.clone()));
        let v277_x_1 = s("proj");
        let v277_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_14();
        let v277_x_3 = c_l_lean_elab_command_linter_name_autoparam_closed_1();
        let v277_x_4 = c_l_lean_elab_command_linter_name_autoparam_closed_0();
        let v279_x_2 = f_l_lean_name_mkstr4(v277_x_4.clone(), v277_x_3.clone(), v277_x_2.clone(), v277_x_1.clone());
        let v279_x_3 = boxed(2);
        let v280_x_1 = ctor(1, [v279_x_3.clone(), v279_x_2.clone(), v279_x_1.clone()], 0).finish();
        let v280_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_13();
        let v281_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v280_x_2.clone()).push(v280_x_1.clone()));
        let v281_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_11();
        let v281_x_3 = boxed(2);
        let v282_x_1 = ctor(1, [v281_x_3.clone(), v281_x_2.clone(), v281_x_1.clone()], 0).finish();
        let v282_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v283_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v282_x_2.clone()).push(v282_x_1.clone()));
        let v283_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_9();
        let v283_x_3 = boxed(2);
        let v284_x_1 = ctor(1, [v283_x_3.clone(), v283_x_2.clone(), v283_x_1.clone()], 0).finish();
        let v284_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v285_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v284_x_2.clone()).push(v284_x_1.clone()));
        let v285_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_7();
        let v285_x_3 = boxed(2);
        let v286_x_1 = ctor(1, [v285_x_3.clone(), v285_x_2.clone(), v285_x_1.clone()], 0).finish();
        let v286_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_5();
        let v287_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v286_x_2.clone()).push(v286_x_1.clone()));
        let v287_x_2 = c_l_lean_elab_command_linter_name_autoparam_closed_4();
        let v287_x_3 = boxed(2);
        ctor(1, [v287_x_3.clone(), v287_x_2.clone(), v287_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_wrapasyncassnapshot_auto_1_closed_6 "Lean.Elab.Command.wrapAsyncAsSnapshot._auto_1._closed_6" = { s("toString") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.instImpl._@.Lean.Elab.Command.1415735107._hygCtx._hyg.22", module = "Lean.Elab.Command")] pub c_lean_elab_command_instimpl_lean_elab_command_1415735107_hygctx_hyg_22 "Lean.Elab.Command.instImpl._@.Lean.Elab.Command.1415735107._hygCtx._hyg.22" = { lean_obj::Value::into_obj(crate::data::names::printed_name("Lean.Elab.Command.MacroExpandedSnapshot")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "command/derived.rs"]
pub mod derived;
