//! `Lean.Elab.Deriving.Basic` (`Lean/Elab/Deriving/Basic.lean`, Copyright Microsoft Corporation,
//! Apache 2.0): the `deriving` clauses' class views (tactic-meta track, module handed over by
//! tactics).
//!
//! The handler registry (`registerDerivingHandler`, `applyDerivingHandlers`,
//! `DerivingClassView.applyHandlers`) and delta deriving are in Rust as well.

use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LArray;
use lean_types::init::prelude::{Name, Syntax, TSyntax};
use lean_types::lean::elab::deriving::basic::{DerivingClassView, DerivingClassViewApi as _};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// `Lean.Parser.Command.derivingClass`.
fn kind_deriving_class() -> Name {
    super::dotted(&["Lean", "Parser", "Command", "derivingClass"])
}

/// `Lean.Parser.Command.optDeriving`.
fn kind_opt_deriving() -> Name {
    super::dotted(&["Lean", "Parser", "Command", "optDeriving"])
}

fn is_of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

fn matches_null(stx: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &lean_obj::Nat::small(n))
}

/// `DerivingClassView.ofSyntax`: `$[@[expose%$expTk?]]? $cls:term`.
pub fn deriving_class_view_of_syntax(stx: &Syntax) -> TacticResult<DerivingClassView> {
    if !is_of_kind(stx, &kind_deriving_class()) {
        return throw_unsupported_syntax();
    }
    let opt = syntax::arg(stx, 0);
    let has_expose = if syntax::is_none(&opt) {
        false
    } else if matches_null(&opt, 3) {
        true
    } else {
        return throw_unsupported_syntax();
    };
    let cls = syntax::arg(stx, 1);
    // A `TSyntax` is its syntax at runtime.
    let cls_t = TSyntax::from_obj(cls.clone().into_obj());
    Ok(DerivingClassView::mk(cls, has_expose, cls_t))
}

/// `getOptDerivingClasses optDeriving`: `deriving $[$classes],*`, or none.
pub fn get_opt_deriving_classes(stx: &Syntax) -> TacticResult<Vec<DerivingClassView>> {
    if !is_of_kind(stx, &kind_opt_deriving()) {
        return Ok(Vec::new());
    }
    let opt = syntax::arg(stx, 0);
    if !matches_null(&opt, 2) {
        return Ok(Vec::new());
    }
    syntax::sep_args(&syntax::arg(&opt, 1))
        .iter()
        .map(deriving_class_view_of_syntax)
        .collect()
}

/// `view.getClassName`: `realizeGlobalConstNoOverloadWithInfo view.cls`.
pub fn get_class_name(m: &mut CoreM<'_>, view: &DerivingClassView) -> TacticResult<Name> {
    crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
        m,
        &Syntax::from_obj(view.cls().clone().into_obj()),
        None,
    )
}

lean_obj::global! {
    /// `Lean.Elab.derivingHandlersRef : IO.Ref (NameMap (List DerivingHandler))`.
    pub static DERIVING_HANDLERS_REF: lean_obj::Obj = "l_Lean_Elab_derivingHandlersRef";
}

/// spec 011 FR32: per class (by its name's hash), the module whose initializers registered each of
/// its handlers, in registration order (the handler list holds them newest first); `None` for a
/// builtin one.
type HandlerTags = rustc_hash::FxHashMap<u64, Vec<Option<u64>>>;

static HANDLER_TAGS: crate::sync::Mutex<Option<HandlerTags>> = crate::sync::Mutex::new(None);

fn handler_tags() -> std::sync::MutexGuard<'static, Option<HandlerTags>> {
    HANDLER_TAGS.lock().unwrap_or_else(|e| e.into_inner())
}

/// Notes a handler of `class_name` registered now, tagged with the module whose initializers run.
fn note_handler(class_name: &Name) {
    // spec 044 FR3: a session's handler lists are its own (a global cell's value): its imports'
    if lean_obj::session::bound() {
        return;
    }
    handler_tags()
        .get_or_insert_with(Default::default)
        .entry(crate::env::environment::name_hash(class_name))
        .or_default()
        .push(crate::env::environment::initializing_module());
}

/// `handlers` (a class's handler list, newest first) as `env` sees them: the builtin ones and its
/// imports', newest first as a fresh process importing its modules holds them.
fn visible_handlers(
    env: &lean_types::lean::environment::LeanEnvironment,
    class_name: &Name,
    handlers: &lean_types::List<lean_obj::Obj>,
) -> Vec<lean_obj::Obj> {
    let hs: Vec<lean_obj::Obj> = handlers.iter().cloned().collect();
    // spec 044 FR3: a session sees its whole list, as a fresh process importing its modules does
    if lean_obj::session::bound() {
        return hs;
    }
    let tags = handler_tags()
        .as_ref()
        .and_then(|m| {
            m.get(&crate::env::environment::name_hash(class_name))
                .cloned()
        })
        .unwrap_or_default();
    let n = hs.len();
    // The tags in registration order, the list's last handler first; a handler registered before
    // any tag (none, through `registerDerivingHandler`) counts as builtin.
    match crate::env::environment::visible_order(
        &tags,
        n,
        crate::env::environment::closure_rank(env),
    ) {
        None => hs,
        Some(order) => order
            .into_iter()
            .rev()
            .map(|i| hs[n - 1 - i].clone())
            .collect(),
    }
}

/// `registerDerivingHandler className handler`: during initialization only, `className` made
/// derivable and `handler` put first in its handler list, tagged with the module whose
/// initializers register it (spec 011 FR32).
pub fn register_deriving_handler(
    class_name: Name,
    handler: lean_obj::Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::prelude::*;
    if !crate::data::util::importing_flag::initializing() {
        return Err(slean_init::system::init::system::io_error::user_error(
            lean_obj::LString::new(
                "failed to register deriving handler, it can only be registered during initialization",
            ),
        ));
    }
    crate::elab::term::term_elab_m::register_derivable_class(class_name.clone())?;
    note_handler(&class_name);
    let r = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(DERIVING_HANDLERS_REF.get().clone())
        .expect("IO.Ref");
    r.modify(|m| {
        let found: lean_types::Option<lean_types::List<lean_obj::Obj>> = ::lean_obj::retype(
            crate::data::data::name_map::basic::name_map_find_q(&m, &class_name),
        );
        let hs = match found.get() {
            Some(l) => lean_types::List::cons(handler, l.clone()),
            None => lean_types::List::from_vec(vec![handler]),
        };
        crate::data::data::name_map::basic::name_map_insert(
            m,
            class_name,
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(hs)),
        )
        .into_obj()
    });
    Ok(())
}

/// `withScope f x` at `CommandElabM`: `x` with the current scope replaced by `f` of it, the scope
/// stack restored afterwards (also on error); `x` alone when there is no scope.
fn with_scope<R>(
    m: &mut lean_types::monad::CommandM<'_>,
    f: impl FnOnce(
        lean_types::lean::elab::command::scope::Scope,
    ) -> lean_types::lean::elab::command::scope::Scope,
    x: impl FnOnce(
        &mut lean_types::monad::CommandM<'_>,
    ) -> Result<R, lean_types::lean::exception::Exception>,
) -> Result<R, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    let scopes = m.with_state(|s| s.scopes().clone());
    let mut v: Vec<lean_types::lean::elab::command::scope::Scope> =
        scopes.iter().cloned().collect();
    if v.is_empty() {
        return x(m);
    }
    v[0] = f(v[0].clone());
    m.state()
        .update(|s| s.with_scopes(lean_types::List::from_vec(v)));
    let r = x(m);
    m.state().update(|s| s.with_scopes(scopes));
    r
}

/// `withRef ref x` at `CommandElabM` (`replaceRef ref oldRef`, then the reader's `ref`).
fn with_ref<R>(
    m: &mut lean_types::monad::CommandM<'_>,
    r: &Syntax,
    f: impl FnOnce(&mut lean_types::monad::CommandM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::command::ContextApi as _;
    let ctx = m.ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, ctx.r#ref());
    let ctx = ctx.with_ref(new_ref);
    m.with_ctx(&ctx, f)
}

/// `Unhygienic.run `(Parser.Term.attrInstance| expose)`: no source info, `expose` scoped at
/// `UnhygienicMain` and the first frontend macro scope.
fn expose_attr_instance() -> TSyntax {
    let info =
        slean_init::core_data::init::prelude::source_info_from_ref(&Syntax::missing(), false);
    let null = |args: Vec<Syntax>| {
        Syntax::node(
            info.clone(),
            super::dotted(&["null"]),
            LArray::from_vec(args),
        )
    };
    let id = Syntax::ident(
        info.clone(),
        crate::tactic::quote::raw_substring("expose"),
        slean_init::core_data::init::prelude::add_macro_scope(
            super::dotted(&["UnhygienicMain"]),
            super::dotted(&["expose"]),
            slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
                .get()
                .clone(),
        ),
        lean_types::List::nil(),
    );
    let kind = Syntax::node(
        info.clone(),
        super::dotted(&["Lean", "Parser", "Term", "attrKind"]),
        LArray::from_vec(vec![null(vec![])]),
    );
    let attr = Syntax::node(
        info.clone(),
        super::dotted(&["Lean", "Parser", "Attr", "simple"]),
        LArray::from_vec(vec![id, null(vec![])]),
    );
    TSyntax::from_obj(
        Syntax::node(
            info,
            super::dotted(&["Lean", "Parser", "Term", "attrInstance"]),
            LArray::from_vec(vec![kind, attr]),
        )
        .into_obj(),
    )
}

/// `applyDerivingHandlers className typeNames setExpose`: the class's handlers in order until one
/// applies, in a scope with `expose` added to its attributes when `setExpose`,
/// `warn.exposeOnPrivate` off, and private instances when any type is private.

pub fn apply_deriving_handlers(
    m: &mut lean_types::monad::CommandM<'_>,
    class_name: &Name,
    type_names: &LArray<Name>,
    set_expose: bool,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::message::MessageData;
    let is_public = !type_names
        .iter()
        .any(crate::core::private_name::is_private_name);
    with_scope(
        m,
        |sc| {
            let attrs = if set_expose {
                lean_types::List::cons(expose_attr_instance(), sc.attrs().clone())
            } else {
                sc.attrs().clone()
            };
            let opts = crate::core::rt::imports::options_set_bool(
                sc.opts().clone(),
                super::dotted(&["warn", "exposeOnPrivate"]),
                false,
            );
            sc.with_attrs(attrs)
                .with_opts(opts)
                .with_is_public(is_public)
        },
        |m| {
<<<<<<< branch
            // The code generated by the handlers may refer to deprecated types. Their uses in
            // deriving clauses are reported by the callers.
            crate::elab::command::without_check_deprecated(m, |m| {
                let cls = class_name.clone();
                crate::elab::command_linters::with_trace_node(
                    m,
                    &super::dotted(&["Elab", "Deriving"]),
                    crate::core::rt::trace::default_trace_result,
                    |_, _| {
                        Ok(crate::m!(
                            "running deriving handlers for `",
                            crate::data::vocab::message_format::of_const_name_port(
                                cls.clone(),
                                false
||||||| base
            let cls = class_name.clone();
            crate::elab::command_linters::with_trace_node(
                m,
                &super::dotted(&["Elab", "Deriving"]),
                crate::core::rt::trace::default_trace_result,
                |_, _| {
                    Ok(crate::m!(
                        "running deriving handlers for `",
                        crate::data::vocab::message_format::of_const_name_port(cls.clone(), false),
                        "`"
                    ))
                },
                |m| {
                    let map = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
                        DERIVING_HANDLERS_REF.get().clone(),
                    )
                    .expect("IO.Ref")
                    .get();
                    let found: lean_types::Option<lean_types::List<lean_obj::Obj>> =
                        ::lean_obj::retype(crate::data::data::name_map::basic::name_map_find_q(
                            &map, class_name,
                        ));
                    // The handlers the command's environment sees (spec 011 FR32).
                    let env = {
                        use lean_types::lean::elab::command::StateApi as _;
                        m.with_state(|s| s.env().clone())
                    };
                    let handlers = found
                        .get()
                        .map(|hs| visible_handlers(&env, class_name, hs))
                        .filter(|hs| !hs.is_empty());
                    let Some(handlers) = handlers else {
                        return crate::elab::syntax::throw_error_cmd(
                            m,
                            crate::m!(
                                "No deriving handlers have been implemented for class `",
                                crate::data::vocab::message_format::of_const_name_port(
                                    class_name.clone(),
                                    false
                                ),
                                "`"
=======
            let cls = class_name.clone();
            crate::elab::command_linters::with_trace_node(
                m,
                &super::dotted(&["Elab", "Deriving"]),
                crate::core::rt::trace::default_trace_result,
                |_, _| {
                    Ok(crate::m!(
                        "running deriving handlers for `",
                        crate::data::vocab::message_format::of_const_name_port(cls.clone(), false),
                        "`"
                    ))
                },
                |m| {
                    let map = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
                        DERIVING_HANDLERS_REF.get().clone(),
                    )
                    .expect("IO.Ref")
                    .get();
                    let found: lean_types::Option<lean_types::List<lean_obj::Obj>> =
                        ::lean_obj::retype(crate::data::data::name_map::basic::name_map_find_q(
                            &map, class_name,
                        ));
                    // The handlers the command's environment sees (spec 011 FR32).
                    let env = {
                        use lean_types::lean::elab::command::StateApi as _;
                        m.with_state(|s| s.env().clone())
                    };
                    let handlers = found
                        .get()
                        .map(|hs| visible_handlers(&env, class_name, hs))
                        .filter(|hs| !hs.is_empty());
                    let Some(handlers) = handlers else {
                        return crate::elab::log::throw_error(
                            m,
                            crate::m!(
                                "No deriving handlers have been implemented for class `",
                                crate::data::vocab::message_format::of_const_name_port(
                                    class_name.clone(),
                                    false
                                ),
                                "`"
>>>>>>> main
                            ),
                            "`"
                        ))
                    },
                    |m| {
                        let map = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(
                            DERIVING_HANDLERS_REF.get().clone(),
                        )
                        .expect("IO.Ref")
                        .get();
                        let found: lean_types::Option<lean_types::List<lean_obj::Obj>> =
                            ::lean_obj::retype(
                                crate::data::data::name_map::basic::name_map_find_q(
                                    &map, class_name,
                                ),
                            );
                        // The handlers the command's environment sees (spec 011 FR32).
                        let env = {
                            use lean_types::lean::elab::command::StateApi as _;
                            m.with_state(|s| s.env().clone())
                        };
                        let handlers = found
                            .get()
                            .map(|hs| visible_handlers(&env, class_name, hs))
                            .filter(|hs| !hs.is_empty());
                        let Some(handlers) = handlers else {
                            return crate::elab::syntax::throw_error_cmd(
                                m,
                                crate::m!(
                                    "No deriving handlers have been implemented for class `",
                                    crate::data::vocab::message_format::of_const_name_port(
                                        class_name.clone(),
                                        false
                                    ),
                                    "`"
                                ),
                            );
                        };
                        for h in handlers.iter() {
                            let applied = lean_obj::closure::Closure::cast_ref(h)
                                .call(m, vec![type_names.clone().into_obj()])
                                .map_err(lean_types::lean::exception::Exception::from_obj)?;
                            if applied.unbox() == Some(1) {
                                return Ok(());
                            }
                        }
                        let names: Vec<MessageData> = type_names
                            .iter()
                            .map(|n| {
                                crate::m!(
                                    "`",
                                    crate::data::vocab::message_format::of_const_name_port(
                                        n.clone(),
                                        false
                                    ),
                                    "`"
                                )
                            })
                            .collect();
                        crate::elab::syntax::throw_error_cmd(
                            m,
                            crate::m!(
                                "None of the deriving handlers for class `",
                                crate::data::vocab::message_format::of_const_name_port(
                                    class_name.clone(),
                                    false
                                ),
<<<<<<< branch
                                "` applied to ",
                                crate::data::vocab::message::message_and_list(
                                    lean_types::List::from_vec(names)
                                )
||||||| base
                                "`"
                            )
                        })
                        .collect();
                    crate::elab::syntax::throw_error_cmd(
                        m,
                        crate::m!(
                            "None of the deriving handlers for class `",
                            crate::data::vocab::message_format::of_const_name_port(
                                class_name.clone(),
                                false
=======
                                "`"
                            )
                        })
                        .collect();
                    crate::elab::log::throw_error(
                        m,
                        crate::m!(
                            "None of the deriving handlers for class `",
                            crate::data::vocab::message_format::of_const_name_port(
                                class_name.clone(),
                                false
>>>>>>> main
                            ),
                        )
                    },
                    false,
                    "",
                )
            })
        },
    )
}

/// `view.applyHandlers declNames`: in a meta scope when every declaration is marked meta, at the
/// view's reference, the handlers of the class the view names (`setExpose` from the view).

pub fn apply_handlers(
    m: &mut lean_types::monad::CommandM<'_>,
    view: &DerivingClassView,
    decl_names: &LArray<Name>,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
    let env = m.with_state(|s| s.env().clone());
    let all_meta = decl_names
        .iter()
        .all(|n| crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), n.clone()));
    with_scope(
        m,
        |sc| {
            let is_meta = sc.is_meta() || all_meta;
            sc.with_is_meta(is_meta)
        },
        |m| {
            let r = Syntax::from_obj(view.r#ref().clone().into_obj());
            with_ref(m, &r, |m| {
                let v = view.clone();
                let k = lean_obj::closure::Closure::from_monadic_fn_with::<
                    lean_types::monad::CoreFamily,
                >(vec![v.into_obj()], 0, |c, caps, _| {
                    get_class_name(c, &DerivingClassView::cast_ref(&caps[0]).clone())
                        .map(|n| n.into_obj())
                        .map_err(|e| e.into_obj())
                });
                let class_name =
                    Name::from_obj(crate::elab::command::lift_core_m(m, k.into_obj())?);
                // `liftTermElabM <| Linter.checkDeprecatedAt view.cls className`
                use lean_types::init::prelude::TSyntaxApi as _;
                let cls = view.cls().raw().clone();
                let cn = class_name.clone();
                crate::elab::command::lift_term_elab_m_with(m, |t| {
                    crate::elab::linter::deprecated::check_deprecated_at(
                        t.inner_mut(),
                        &cls,
                        &cn,
                        lean_types::lean::linter::deprecated::DeprecationHint::ident(),
                    )
                })?;
                apply_deriving_handlers(m, &class_name, decl_names, view.has_expose())
            })
        },
    )
}

/// `elabDeriving`: `deriving (noncomputable)? instance C,* for D,*`. When every target is an
/// identifier naming no definition, it runs the classes' deriving handlers (under a noncomputable
/// scope when asked); otherwise it does delta deriving.
pub fn elab_deriving(
    m: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> Result<(), lean_types::lean::exception::Exception> {
    use lean_obj::Value as _;
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    if !syntax::is_node_of(stx, &kind_deriving_cmd(), 6) {
        return throw_unsupported_syntax();
    }
    let is_noncomputable = syntax::num_args(&syntax::arg(stx, 1)) == 1;
    let class_stxs = syntax::sep_args(&syntax::arg(stx, 3));
    let decls = syntax::sep_args(&syntax::arg(stx, 5));
    // `liftCoreM <| classes.mapM DerivingClassView.ofSyntax`
    let views = crate::elab::command::lift_core_m(
        m,
        lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
            vec![LArray::from_vec(class_stxs).into_obj()],
            0,
            |_, caps, _| {
                let stxs = LArray::<Syntax>::cast_ref(&caps[0]);
                let mut out = Vec::with_capacity(stxs.len());
                for c in stxs.iter() {
                    out.push(deriving_class_view_of_syntax(c).map_err(|e| e.into_obj())?);
                }
                Ok(LArray::from_vec(out).into_obj())
            },
        )
        .into_obj(),
    )?;
    let classes = LArray::<DerivingClassView>::from_obj(views);
    if decls.iter().all(syntax::is_ident) {
        // `liftCoreM <| decls.mapM (realizeGlobalConstNoOverloadWithInfo ·)`
        let names = crate::elab::command::lift_core_m(
            m,
            lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                vec![LArray::from_vec(decls.clone()).into_obj()],
                0,
                |c, caps, _| {
                    let ids = LArray::<Syntax>::cast_ref(&caps[0]);
                    let mut out = Vec::with_capacity(ids.len());
                    for id in ids.iter() {
                        out.push(
                            crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                                c,
                                id.clone(),
                                lean_types::Option::none(),
                            )
                            .map_err(|e| e.into_obj())?,
                        );
                    }
                    Ok(LArray::from_vec(out).into_obj())
                },
            )
            .into_obj(),
        )?;
        let decl_names = LArray::<Name>::from_obj(names);
        // `declNames.mapM getConstInfo`: each was just realized, so it is in the environment.
        let env = {
            use lean_types::lean::elab::command::StateApi as _;
            m.with_state(|s| s.env().clone())
        };
        let mut any_def = false;
        for n in decl_names.iter() {
            let info = crate::env::environment::find_q(env.clone(), n.clone(), false)
                .get()
                .cloned()
                .expect(
                    "realizeGlobalConstNoOverloadWithInfo names a declaration of the environment",
                );
            if matches!(info.view(), ConstantInfoView::DefnInfo { .. }) {
                any_def = true;
            }
        }
        if any_def {
            return def_deriving::elab_def_deriving(
                m,
                classes,
                LArray::from_vec(decls),
                is_noncomputable,
                lean_types::Option::some(stx.clone()),
            );
        }
        // Otherwise, we commit to using deriving handlers.
        crate::elab::command::lift_term_elab_m_with(m, |t| {
            for (decl, n) in decls.iter().zip(decl_names.iter()) {
                crate::elab::linter::deprecated::check_deprecated_at(
                    t.inner_mut(),
                    decl,
                    n,
                    lean_types::lean::linter::deprecated::DeprecationHint::ident(),
                )?;
            }
            Ok(())
        })?;
        if is_noncomputable {
            with_scope(
                m,
                |sc| sc.with_is_noncomputable(true),
                |m| {
                    for cls in classes.iter() {
                        apply_handlers(m, cls, &decl_names)?;
                    }
                    Ok(())
                },
            )
        } else {
            for cls in classes.iter() {
                apply_handlers(m, cls, &decl_names)?;
            }
            Ok(())
        }
    } else {
        def_deriving::elab_def_deriving(
            m,
            classes,
            LArray::from_vec(decls),
            is_noncomputable,
            lean_types::Option::some(stx.clone()),
        )
    }
}

fn kind_deriving_cmd() -> Name {
    crate::tactic::elab::deriving::dotted(&["Lean", "Parser", "Command", "deriving"])
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.deriving",
        decl = "Lean.Elab.elabDeriving",
        lean_src = "Lean/Elab/Deriving/Basic.lean:101",
        range = "101:35-114:31",
        selection = "101:39-101:51"
    )]
    #[lean_obj::lean_export("Lean.Elab.elabDeriving", boxed)]
    pub fn elab_deriving(
        m: &mut lean_types::monad::CommandM<'_>,
        stx: Syntax,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic::init_ports();
        super::elab_deriving(m, &stx)
    }

    use super::*;

    #[lean_obj::lean_export("Lean.Elab.applyDerivingHandlers", boxed)]
    pub fn apply_deriving_handlers(
        m: &mut lean_types::monad::CommandM<'_>,
        class_name: Name,
        type_names: LArray<Name>,
        set_expose: bool,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic::init_ports();
        super::apply_deriving_handlers(m, &class_name, &type_names, set_expose)
    }

    pub fn apply_handlers(
        m: &mut lean_types::monad::CommandM<'_>,
        view: DerivingClassView,
        decl_names: LArray<Name>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::tactic::init_ports();
        super::apply_handlers(m, &view, &decl_names)
    }

    /// `throwDeltaDeriveFailure className declName msg? suffix` (private), at any result type.
    pub fn throw_delta_derive_failure(
        m: &mut lean_types::monad::MetaM<'_>,
        class_name: Name,
        decl_name: Name,
        msg: &lean_types::Option<lean_types::lean::message::MessageData>,
        suffix: lean_types::lean::message::MessageData,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        use lean_types::prelude::*;
        crate::tactic::init_ports();
        super::delta::throw_delta_derive_failure::<lean_obj::Obj>(
            m,
            &class_name,
            &decl_name,
            msg.get().cloned(),
            suffix,
        )
    }

    /// `mkInst classExpr declName declVal val` (private): the delta-derived instance's value.
    pub fn mk_inst(
        m: &mut lean_types::monad::TermM<'_>,
        class_expr: lean_types::lean::expr::Expr,
        decl_name: Name,
        decl_val: lean_types::lean::expr::Expr,
        val: lean_types::lean::expr::Expr,
    ) -> Result<
        lean_types::lean::elab::deriving::basic::MkInstResult,
        lean_types::lean::exception::Exception,
    > {
        use lean_types::lean::elab::deriving::basic::MkInstResultApi as _;
        crate::tactic::init_ports();
        let r = super::delta::mk_inst(m, &class_expr, &decl_name, &decl_val, &val)?;
        Ok(lean_types::lean::elab::deriving::basic::MkInstResult::mk(
            r.inst_type,
            r.inst_val,
        ))
    }

    /// `processDefDeriving view decl isNoncomputable cmdRef?`.
    pub fn process_def_deriving(
        m: &mut lean_types::monad::TermM<'_>,
        view: DerivingClassView,
        decl: lean_types::lean::expr::Expr,
        is_noncomputable: bool,
        cmd_ref: lean_types::Option<Syntax>,
    ) -> TacticResult<()> {
        use lean_types::prelude::*;
        crate::tactic::init_ports();
        super::process::process_def_deriving(m, &view, &decl, is_noncomputable, cmd_ref.get())
    }

    /// `registerDerivingHandler className handler`.
    #[lean_obj::lean_export("Lean.Elab.registerDerivingHandler", io, boxed)]
    pub fn register_deriving_handler(
        class_name: Name,
        handler: lean_obj::Obj,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        crate::tactic::init_ports();
        super::register_deriving_handler(class_name, handler)
    }

    /// `DerivingClassView.ofSyntax stx`.
    pub fn deriving_class_view_of_syntax(
        _m: &mut CoreM<'_>,
        stx: TSyntax,
    ) -> TacticResult<DerivingClassView> {
        crate::tactic::init_ports();
        super::deriving_class_view_of_syntax(&Syntax::from_obj(stx.into_obj()))
    }

    /// `getOptDerivingClasses optDeriving`.
    pub fn get_opt_deriving_classes(
        _m: &mut CoreM<'_>,
        stx: Syntax,
    ) -> TacticResult<LArray<DerivingClassView>> {
        crate::tactic::init_ports();
        super::get_opt_deriving_classes(&stx).map(LArray::from_vec)
    }

    /// `DerivingClassView.getClassName view`.
    pub fn get_class_name(m: &mut CoreM<'_>, view: DerivingClassView) -> TacticResult<Name> {
        crate::tactic::init_ports();
        super::get_class_name(m, &view)
    }
}

// ---------------------------------------------------------------------------------------------
// Delta deriving (src/Lean/Elab/Deriving/Basic.lean: throwDeltaDeriveFailure, mkInst).

mod delta {
    use crate::m;
    use crate::meta::basic::MetaOps as _;
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::init::prelude::Name;
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::{BinderInfo, Expr, ExprView, MVarId};
    use lean_types::lean::message::{MessageData, MessageLog};
    use lean_types::lean::metavar_context::MetavarKind;
    use lean_types::monad::{MetaM, TermM};
    use lean_types::prelude::*;

    type R<T> = Result<T, Exception>;

    /// `logException ex` at `TermElabM` (slean-elab's port).
    fn log_exception(m: &mut TermM<'_>, ex: Exception) -> Result<Obj, Exception> {
        crate::elab::term::term_elab_m::log_exception(m, ex).map(|()| Obj::boxed(0))
    }

    fn deriving_cls() -> Name {
        ["Elab", "Deriving"].iter().fold(Name::anonymous(), |n, s| {
            Name::str(n, lean_obj::LString::new(s))
        })
    }

    fn of_const_name(n: &Name) -> MessageData {
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
    }

    fn indent_expr(e: &Expr) -> MessageData {
        crate::core::rt::message::indent_expr(e)
    }

    /// `Core.getMessageLog`.
    pub(super) fn get_message_log(m: &TermM<'_>) -> MessageLog {
        use lean_types::lean::core_m::StateApi as _;
        m.inner().inner().with_state(|s| s.messages().clone())
    }

    /// `Core.setMessageLog log`.
    pub(super) fn set_message_log(m: &mut TermM<'_>, log: MessageLog) {
        use lean_types::lean::core_m::StateApi as _;
        m.inner_mut()
            .inner_mut()
            .state()
            .update(|s| s.with_messages(log));
    }

    /// `Core.resetMessageLog`: `{}` (the reported-message count kept? no: an empty log).
    pub(super) fn reset_message_log(m: &mut TermM<'_>) {
        set_message_log(m, crate::lean_globals::lean::message::EMPTY.get().clone());
    }

    /// `throwDeltaDeriveFailure className declName msg? suffix`.
    pub(super) fn throw_delta_derive_failure<T>(
        m: &mut MetaM<'_>,
        class_name: &Name,
        decl_name: &Name,
        msg: Option<MessageData>,
        suffix: MessageData,
    ) -> R<T> {
        let suffix = match msg {
            Some(msg) => m!(", ", msg, suffix),
            None => m!(".", suffix),
        };
        let msg = m!(
            "Failed to delta derive `",
            of_const_name(class_name),
            "` instance for `",
            of_const_name(decl_name),
            "`",
            suffix
        );
        crate::tactic::meta::tactic::util::throw_error(m, msg)
    }

    /// `MkInstResult`.
    pub(super) struct MkInstResult {
        pub inst_type: Expr,
        pub inst_val: Expr,
    }

    /// The fixed inputs of `mkInst.go`.
    struct Go<'g> {
        class_expr: &'g Expr,
        cls: &'g Expr,
        xs: &'g [Expr],
        bis: &'g [BinderInfo],
        class_name: &'g Name,
        decl_name: &'g Name,
        decl_val: &'g Expr,
        inst_mvars: &'g LArray<MVarId>,
        inst_val: &'g Expr,
    }

    /// `mkInst classExpr declName declVal val`: the instance type `className … declVal …` in the
    /// first explicit non-out-param position where `val` fits and the instance synthesizes,
    /// unfolding `val` once at a time when none does (expects an empty message log).
    pub(super) fn mk_inst(
        m: &mut TermM<'_>,
        class_expr: &Expr,
        decl_name: &Name,
        decl_val: &Expr,
        val: &Expr,
    ) -> R<MkInstResult> {
        let class_expr = crate::meta::whnf::whnf_core(m.inner_mut(), class_expr.clone())?;
        let cls = crate::data::vocab::expr::get_app_fn(&class_expr);
        let cls_ty = m.inner_mut().infer_type(cls.clone())?;
        let (xs, bis, _) = crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
            m.inner_mut(),
            cls_ty,
            true,
            None,
            MetavarKind::Natural,
        )?;
        for (x, y) in xs.iter().zip(get_app_args(&class_expr)) {
            crate::meta::imports::mvar_id_assign(
                m.inner_mut(),
                crate::data::vocab::expr::mvar_id_bang(x),
                y,
            )?;
        }
        let class_expr = slean_data_mk_app_n(&cls, &xs);
        let Some(class_name) =
            crate::meta::basic_misc::exports::is_class_q(m.inner_mut(), class_expr.clone())?
                .get()
                .cloned()
        else {
            let msg = m!(
                "Failed to delta derive instance for `",
                of_const_name(decl_name),
                "`, not a class:",
                indent_expr(&class_expr)
            );
            return crate::core::rt::monad_env::throw_error(m, msg);
        };
        let mut inst_mvars = Vec::new();
        for (x, bi) in xs.iter().zip(&bis) {
            let id = crate::data::vocab::expr::mvar_id_bang(x);
            if !is_assigned(m.inner_mut(), &id) && *bi == BinderInfo::InstImplicit {
                crate::meta::meta_basic::exports::mvar_id_set_kind(
                    m.inner_mut(),
                    id.clone(),
                    MetavarKind::Synthetic,
                )?;
                inst_mvars.push(id);
            }
        }
        let inst_val = crate::meta::meta_basic::mk_fresh_expr_mvar(
            m.inner_mut(),
            Some(class_expr.clone()),
            MetavarKind::Synthetic as u8,
            Name::anonymous(),
        );
        inst_mvars.push(crate::data::vocab::expr::mvar_id_bang(&inst_val));
        let inst_mvars = LArray::from_vec(inst_mvars);
        let g = Go {
            class_expr: &class_expr,
            cls: &cls,
            xs: &xs,
            bis: &bis,
            class_name: &class_name,
            decl_name,
            decl_val,
            inst_mvars: &inst_mvars,
            inst_val: &inst_val,
        };
        go(m, &g, val.clone())
    }

    fn get_app_args(e: &Expr) -> Vec<Expr> {
        let mut args = Vec::new();
        let mut e = e.clone();
        while let ExprView::App { r#fn, arg } = e.view() {
            args.push(arg.clone());
            e = r#fn.clone();
        }
        args.reverse();
        args
    }

    fn slean_data_mk_app_n(f: &Expr, xs: &[Expr]) -> Expr {
        xs.iter().fold(f.clone(), |f, x| {
            crate::data::vocab::expr::mk_app(f, x.clone())
        })
    }

    /// `MVarId.isAssigned`: whether the metavariable context assigns it (`eAssignment`).
    fn is_assigned(m: &mut MetaM<'_>, id: &MVarId) -> bool {
        m.get_expr_mvar_assignment(id).is_some()
    }

    /// `mkInst.go val`.
    fn go(m: &mut TermM<'_>, g: &Go<'_>, val: Expr) -> R<MkInstResult> {
        let val = crate::meta::whnf::whnf_core(m.inner_mut(), val)?;
        let (ce, v) = (g.class_expr.clone(), val.clone());
        crate::core::rt::trace::trace(m, &deriving_cls(), || {
            m!(
                "Looking for arguments to `",
                ce,
                "` that can be used for the value",
                indent_expr(&v)
            )
        })?;
        let state = crate::elab::term::term_elab_m::save_state(m)?;
        let val_ty = m.inner_mut().infer_type(val.clone())?;
        let mut any_def_eq_success = false;
        let mut messages = crate::lean_globals::lean::message::EMPTY.get().clone();
        for (i, (x, bi)) in g.xs.iter().zip(g.bis).enumerate() {
            if *bi != BinderInfo::Default {
                continue;
            }
            let id = crate::data::vocab::expr::mvar_id_bang(x);
            let decl = m.inner_mut().get_mvar_decl(&id)?;
            let decl_ty = {
                use lean_types::lean::metavar_context::MetavarDeclApi as _;
                decl.r#type().clone()
            };
            if crate::data::vocab::expr2::is_out_param(&decl_ty) {
                continue;
            }
            if !crate::elab::term::term_elab_m::is_mvar_app(m, x.clone())? {
                continue;
            }
            let ok = crate::meta::meta_basic::is_expr_def_eq_guarded(
                m.inner_mut(),
                decl_ty,
                val_ty.clone(),
            )? && crate::meta::meta_basic::is_expr_def_eq_guarded(
                m.inner_mut(),
                x.clone(),
                val.clone(),
            )?;
            if !ok {
                crate::elab::term::term_elab_m::saved_state_restore(m, state.clone(), false)?;
                continue;
            }
            any_def_eq_success = true;
            let ce = g.class_expr.clone();
            crate::core::rt::trace::trace(m, &deriving_cls(), || {
                m!("Argument ", i, " gives option", indent_expr(&ce))
            })?;
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    crate::elab::app::synthesize_app_inst_mvars(
                        m,
                        g.inst_mvars,
                        g.class_expr.clone(),
                    )?;
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(
                        m, false,
                    )
                },
                |_, ex| Err(ex),
            );
            if let Err(ex) = r {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                crate::core::rt::trace::trace(m, &deriving_cls(), || {
                    m!("Option for argument ", i, " failed")
                })?;
                log_exception(m, ex)?;
                messages =
                    crate::data::vocab::message::message_log_append(messages, get_message_log(m));
                crate::elab::term::term_elab_m::saved_state_restore(m, state.clone(), false)?;
                continue;
            }
            if crate::data::vocab::message::has_errors(&get_message_log(m)) {
                crate::core::rt::trace::trace(m, &deriving_cls(), || {
                    m!("Option for argument ", i, " failed, logged errors")
                })?;
                messages =
                    crate::data::vocab::message::message_log_append(messages, get_message_log(m));
                crate::elab::term::term_elab_m::saved_state_restore(m, state.clone(), false)?;
                continue;
            }
            let ce = g.class_expr.clone();
            crate::core::rt::trace::trace(m, &deriving_cls(), || {
                m!("Argument ", i, " option succeeded", indent_expr(&ce))
            })?;
            let mut xs2: Vec<Expr> = g.xs.to_vec();
            xs2[i] = g.decl_val.clone();
            for (j, bj) in g.bis.iter().enumerate().take(xs2.len()) {
                if *bj != BinderInfo::InstImplicit {
                    continue;
                }
                let orig_inst = m.inner_mut().instantiate_mvars(g.xs[j].clone());
                let arg_ty0 = m.inner_mut().infer_type(g.xs[j].clone())?;
                let arg_ty = m.inner_mut().instantiate_mvars(arg_ty0);
                let target_arg_ty = replace_eq(&arg_ty, &val, g.decl_val);
                let found = crate::meta::synth_instance::exports::synth_instance_q(
                    m.inner_mut(),
                    target_arg_ty.clone(),
                    lean_types::Option::none(),
                )?;
                if let Some(target_inst) = found.get().cloned() {
                    if !m
                        .inner_mut()
                        .is_def_eq(orig_inst.clone(), target_inst.clone())?
                    {
                        let msg = m!(
                            "instance diamond: the instance for the target type",
                            indent_expr(&target_inst),
                            "\nis not definitionally equal to the instance for the underlying type",
                            indent_expr(&orig_inst),
                            "\nfor",
                            indent_expr(&target_arg_ty)
                        );
                        return throw_delta_derive_failure(
                            m.inner_mut(),
                            g.class_name,
                            g.decl_name,
                            Some(msg),
                            m!(""),
                        );
                    }
                    xs2[j] = target_inst;
                }
            }
            let inst_type = slean_data_mk_app_n(g.cls, &xs2);
            return Ok(MkInstResult {
                inst_type,
                inst_val: g.inst_val.clone(),
            });
        }
        let r = lean_obj::except::try_catch(
            m,
            |m| match crate::meta::whnf::unfold_definition_q(m.inner_mut(), &val, false)? {
                Some(val2) => {
                    let v2 = val2.clone();
                    crate::core::rt::trace::with_trace_node(
                        m,
                        &deriving_cls(),
                        crate::core::rt::trace::default_trace_result,
                        move |_, _| Ok(m!("Unfolded value to ", v2)),
                        |m| go(m, g, val2),
                        true,
                        "",
                    )
                    .map(Some)
                }
                None => Ok(None),
            },
            |_, ex| Err(ex),
        );
        match r {
            Ok(Some(res)) => return Ok(res),
            Ok(None) => {}
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                if !crate::data::vocab::message::has_errors(&messages) {
                    return Err(ex);
                }
                reset_message_log(m);
            }
        }
        if !any_def_eq_success {
            let msg = m!(
                "the class has no explicit non-out-param parameters where",
                indent_expr(g.decl_val),
                "\ncan be inserted."
            );
            throw_delta_derive_failure(m.inner_mut(), g.class_name, g.decl_name, Some(msg), m!(""))
        } else {
            let log = crate::data::vocab::message::message_log_append(messages, get_message_log(m));
            set_message_log(m, log);
            let note = crate::data::vocab::message::message_note(m!(
                "Delta deriving tries the following strategies: (1) inserting the definition into each explicit non-out-param parameter of a class and (2) unfolding definitions further."
            ));
            throw_delta_derive_failure(m.inner_mut(), g.class_name, g.decl_name, None, note)
        }
    }

    /// `e.replace fun e => if e == val then declVal else none`.
    fn replace_eq(e: &Expr, val: &Expr, decl_val: &Expr) -> Expr {
        let (val, decl_val) = (val.clone(), decl_val.clone());
        let f = lean_obj::closure::Closure::from_fn_with(
            vec![val.into_obj(), decl_val.into_obj()],
            1,
            |caps, args| {
                let e = Expr::cast_ref(&args[0]);
                if e == Expr::cast_ref(&caps[0]) {
                    lean_types::Option::some(Expr::cast_ref(&caps[1]).clone()).into_obj()
                } else {
                    lean_types::Option::<Expr>::none().into_obj()
                }
            },
        );
        crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
    }
}

// ---------------------------------------------------------------------------------------------
// `processDefDeriving` (src/Lean/Elab/Deriving/Basic.lean).

mod process {
    use super::delta::{get_message_log, mk_inst, reset_message_log, set_message_log};
    use crate::core::rt::core_m::CoreOps as _;
    use crate::m;
    use crate::meta::basic::MetaOps as _;
    use lean_obj::{LArray, Nat, Obj};
    use lean_types::init::prelude::{Name, Syntax};
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _,
        DefinitionSafety, DefinitionVal, DefinitionValApi as _, ReducibilityHints,
        ReducibilityHintsApi as _, TheoremVal, TheoremValApi as _,
    };
    use lean_types::lean::elab::deriving::basic::{DerivingClassView, DerivingClassViewApi as _};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::{Expr, ExprView};
    use lean_types::monad::{CoreM, TermM};
    use lean_types::prelude::*;

    type R<T> = Result<T, Exception>;

    lean_obj::import! {
        /// `addDecl decl forceExpose`.
        fn add_decl(m: &mut CoreM<'_>, d: Declaration, force_expose: bool) -> Result<Obj, Exception> =
            "l_Lean_addDecl"(d, force_expose, m..2);
    }
    /// `backward.inferInstanceAs.wrap.get opts`: `opts.getBool opt.name opt.defValue`.
    fn infer_instance_as_wrap_get(
        opts: &lean_types::lean::data::options::Options,
        opt: &Obj,
    ) -> bool {
        use lean_obj::Value as _;
        let o = lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::cast_ref(opt);
        let (name, default) = crate::core::rt::imports::bool_option(o);
        crate::core::rt::options::get_bool(opts, &name, default)
    }

    lean_obj::global! {
        /// `backward.inferInstanceAs.wrap : Lean.Option Bool`.
        pub static INFER_INSTANCE_AS_WRAP: Obj = "l_Lean_Meta_backward_inferInstanceAs_wrap";
    }

    fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
    }

    fn throw<T>(m: &mut TermM<'_>, msg: lean_types::lean::message::MessageData) -> R<T> {
        crate::core::rt::monad_env::throw_error(m, msg)
    }

    /// `withReader` on the `MetaM` layer: `k` under the `Meta.Context` `ctx`.
    fn with_meta_ctx<T>(
        m: &mut TermM<'_>,
        ctx: &lean_types::lean::meta::basic::Context,
        k: impl FnOnce(&mut TermM<'_>) -> R<T>,
    ) -> R<T> {
        m.with_inner(|meta| meta.rebind(ctx), |m| k(m))
    }

    /// `lambdaTelescope e k` at `TermElabM` (`map2MetaM`): the binders opened in `MetaM`
    /// (`lambdaTelescopeImp e true false true false none`), `k` run in the extended context.
    fn lambda_telescope<T>(
        m: &mut TermM<'_>,
        e: Expr,
        k: impl FnOnce(&mut TermM<'_>, Vec<Expr>, Expr) -> R<T>,
    ) -> R<T> {
        let (ctx, xs, body) = crate::meta::imports::lambda_telescope_imp(
            m.inner_mut(),
            e,
            true,
            false,
            true,
            false,
            None,
            false,
            |mm, xs, b| Ok((mm.context().clone(), xs.to_vec(), b)),
        )?;
        with_meta_ctx(m, &ctx, |m| k(m, xs, body))
    }

    /// `forallTelescope e k` at `TermElabM`.
    fn forall_telescope<T>(
        m: &mut TermM<'_>,
        e: Expr,
        k: impl FnOnce(&mut TermM<'_>, Vec<Expr>, Expr) -> R<T>,
    ) -> R<T> {
        let (ctx, xs, body) = m.inner_mut().forall_telescope(e, false, |mm, xs, b| {
            Ok((mm.context().clone(), xs.to_vec(), b))
        })?;
        with_meta_ctx(m, &ctx, |m| k(m, xs, body))
    }

    /// `withExporting (isExporting := b) x`: `x` with the environment's exporting flag `b`,
    /// restored afterwards.
    fn with_exporting<T>(
        m: &mut TermM<'_>,
        b: bool,
        x: impl FnOnce(&mut TermM<'_>) -> R<T>,
    ) -> R<T> {
        use crate::core::rt::core_m::CoreOps as _;
        // TermElabM's `modifyEnv` is MetaM's: each change also resets the Meta cache.
        let old = m.inner().inner().env().is_exporting();
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            crate::env::environment::set_exporting(env, b)
        });
        let r = x(m);
        crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
            crate::env::environment::set_exporting(env, old)
        });
        r
    }

    /// `withoutErrToSorry x`.
    fn without_err_to_sorry<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
        let ctx = m.ctx().clone().with_err_to_sorry(false);
        let mut m2 = m.rebind(&ctx);
        x(&mut m2)
    }

    /// The distinct constants of `e` in `Expr.foldConsts`'s visiting order.
    fn used_constants(e: &Expr) -> Vec<Name> {
        fn visit(
            e: &Expr,
            seen: &mut std::collections::HashSet<usize>,
            consts: &mut std::collections::HashSet<Name>,
            out: &mut Vec<Name>,
        ) {
            if !seen.insert(lean_obj::Value::as_obj(e).addr()) {
                return;
            }
            let c =
                |n: &Name, consts: &mut std::collections::HashSet<Name>, out: &mut Vec<Name>| {
                    if consts.insert(n.clone()) {
                        out.push(n.clone());
                    }
                };
            match e.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    visit(binder_type, seen, consts, out);
                    visit(body, seen, consts, out);
                }
                ExprView::Mdata { expr, .. } => visit(expr, seen, consts, out),
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    visit(r#type, seen, consts, out);
                    visit(value, seen, consts, out);
                    visit(body, seen, consts, out);
                }
                ExprView::App { r#fn, arg } => {
                    visit(r#fn, seen, consts, out);
                    visit(arg, seen, consts, out);
                }
                ExprView::Proj {
                    type_name,
                    r#struct,
                    ..
                } => {
                    c(type_name, consts, out);
                    visit(r#struct, seen, consts, out);
                }
                ExprView::Const { decl_name, .. } => c(decl_name, consts, out),
                _ => {}
            }
        }
        let mut out = Vec::new();
        visit(
            e,
            &mut Default::default(),
            &mut Default::default(),
            &mut out,
        );
        out
    }

    /// `processDefDeriving view decl isNoncomputable cmdRef?`: the delta-derived instance of
    /// `view.cls` for the definition `decl` unfolds to, added and registered.
    pub fn process_def_deriving(
        m: &mut TermM<'_>,
        view: &DerivingClassView,
        decl: &Expr,
        is_noncomputable: bool,
        cmd_ref: Option<&Syntax>,
    ) -> R<()> {
        let class_stx = Syntax::from_obj(view.cls().clone().into_obj());
        let decl = crate::meta::whnf::whnf_core(m.inner_mut(), decl.clone())?;
        let decl_name = match crate::data::vocab::expr::get_app_fn(&decl).view() {
            ExprView::Const { decl_name, .. } => decl_name.clone(),
            _ => {
                let msg = m!(
                    "Failed to delta derive instance, expecting a term of the form `C ...` where `C` is a constant, given",
                    crate::core::rt::message::indent_expr(&decl)
                );
                return throw(m, msg);
            }
        };
        let exposed =
            crate::env::environment::has_exposed_body(m.inner().inner().env(), decl_name.clone());
        // `withExporting (isExporting := exposed) do`: the rest of the body runs under it.
        with_exporting(m, exposed, |m| {
            let info = match crate::meta::imports::environment_find_q(&m.inner().env(), &decl_name)
            {
                Some(c) => c,
                None => {
                    return crate::core::rt::monad_env::throw_unknown_constant(
                        m,
                        decl_name.clone(),
                    );
                }
            };
            let value = match info.view() {
                ConstantInfoView::DefnInfo { val } => val.value().clone(),
                _ => {
                    let msg = m!(
                        "Failed to delta derive instance, `",
                        of_const_name(&decl_name),
                        "` is not a definition."
                    );
                    return throw(m, msg);
                }
            };
            let args = super::delta_args(&decl);
            let value = crate::data::vocab::expr2::beta(value, LArray::from_vec(args));
            let (result, pre_norm_value, inst_name) = lambda_telescope(
                m,
                value,
                |m, xs, value| {
                    without_err_to_sorry(m, |m| {
                        let decl = xs.iter().fold(decl.clone(), |f, x| {
                            crate::data::vocab::expr::mk_app(f, x.clone())
                        });
                        let mut lctx = m.inner().lctx().clone();
                        for x in &xs {
                            let fvar = crate::data::vocab::expr::fvar_id_bang(x);
                            let found = crate::data::vocab::local_context::find_q(
                                lctx.clone(),
                                fvar.clone(),
                            );
                            let user_name = crate::data::vocab::local_context::user_name(
                                found.get().expect("a telescope's local"),
                            );
                            let fresh = crate::env::core_m_ops::mk_fresh_user_name(
                                m.inner_mut().inner_mut(),
                                user_name,
                            )?;
                            lctx = crate::data::vocab::local_context::lctx_set_user_name(
                                lctx, fvar, fresh,
                            );
                        }
                        let ctx = {
                            use lean_types::lean::meta::basic::ContextApi as _;
                            m.inner().context().clone().with_lctx(lctx)
                        };
                        with_meta_ctx(m, &ctx, |m| {
                            let msg_log = get_message_log(m);
                            reset_message_log(m);
                            let r = (|| -> R<_> {
                                let class_expr = crate::elab::term::term_elab_m::elab_term(
                                    m,
                                    class_stx.clone(),
                                    lean_types::Option::none(),
                                    true,
                                    true,
                                )?;
                                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                                m,
                                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::Partial,
                                false,
                            )?;
                                if crate::data::vocab::message::has_errors(&get_message_log(m)) {
                                    return Err(crate::elab::exception::abort_term_exception());
                                }
                                forall_telescope(m, class_expr, |m, _, class_expr| {
                                    let result =
                                        mk_inst(m, &class_expr, &decl_name, &decl, &value)?;
                                    let pre_norm = crate::meta::closure::mk_value_type_closure(
                                        m.inner_mut(),
                                        &result.inst_type,
                                        &result.inst_val,
                                        true,
                                    )?;
                                    let inst_name =
                                        crate::elab::decl_name_gen::mk_instance_name_of_type(
                                            m,
                                            &pre_norm.r#type,
                                            &|env, n| {
                                                crate::env::environment::contains(
                                                    env.clone(),
                                                    n.clone(),
                                                    true,
                                                )
                                            },
                                        )?;
                                    let is_meta = {
                                        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
                                        m.ctx().is_meta_section()
                                    }
                                        || crate::compiler_ir::compiler::meta_attr::is_marked_meta(
                                            m.inner().inner().env(),
                                            decl_name.clone(),
                                        );
                                    let opts = m.inner().inner().options();
                                    let inst = if infer_instance_as_wrap_get(
                                        &opts,
                                        INFER_INSTANCE_AS_WRAP.get(),
                                    ) {
                                        super::with_decl_name_for_aux_naming(m, &inst_name, |m| {
                                            m.inner_mut().with_new_mctx_depth(false, |mm| {
                                                crate::meta::wrap_instance::wrap_instance(
                                                    mm,
                                                    &result.inst_val,
                                                    &result.inst_type,
                                                    true,
                                                    false,
                                                    is_meta,
                                                    true,
                                                )
                                            })
                                        })?
                                    } else {
                                        result.inst_val.clone()
                                    };
                                    let closure = crate::meta::closure::mk_value_type_closure(
                                        m.inner_mut(),
                                        &result.inst_type,
                                        &inst,
                                        true,
                                    )?;
                                    Ok((closure, pre_norm.value, inst_name))
                                })
                            })();
                            let log = crate::data::vocab::message::message_log_append(
                                msg_log,
                                get_message_log(m),
                            );
                            set_message_log(m, log);
                            r
                        })
                    })
                },
            )?;
            let env = m.inner().inner().env();
            let is_prop_type =
                crate::meta::infer_type::exports::is_prop(m.inner_mut(), result.r#type.clone())?;
            let level_params = lean_types::List::from_vec(result.level_params.clone());
            if is_prop_type {
                let thm = TheoremVal::mk(
                    ConstantVal::mk(inst_name.clone(), level_params, result.r#type.clone()),
                    result.value.clone(),
                    // `all := [name]`.
                    lean_types::List::from_vec(vec![inst_name.clone()]),
                );
                let d = mk_thm_or_unsafe_def(&env, thm);
                add_decl(m.inner_mut().inner_mut(), d, false)?;
            } else {
                let height =
                    crate::env::environment::get_max_height(env.clone(), result.value.clone());
                let hints = ReducibilityHints::regular(height.wrapping_add(1));
                let unsafe_ = crate::env::environment::has_unsafe(env.clone(), &result.r#type)
                    || crate::env::environment::has_unsafe(env.clone(), &result.value);
                let dval = DefinitionVal::mk(
                    ConstantVal::mk(inst_name.clone(), level_params, result.r#type.clone()),
                    result.value.clone(),
                    hints,
                    if unsafe_ {
                        DefinitionSafety::Unsafe
                    } else {
                        DefinitionSafety::Safe
                    },
                    // `all := [name]`.
                    lean_types::List::from_vec(vec![inst_name.clone()]),
                );
                let noncomputable_section = {
                    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
                    m.ctx().is_noncomputable_section()
                };
                if !(is_noncomputable || noncomputable_section) {
                    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
                    let local = AsyncMode::local();
                    let noncomp = used_constants(&pre_norm_value).into_iter().find(|n| {
                        crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable(
                            env.clone(),
                            n.clone(),
                            &local,
                        )
                    });
                    if let Some(noncomp_ref) = noncomp {
                        if let Some(cmd_ref) = cmd_ref {
                            if let Some(orig) =
                                crate::data::vocab::syntax::reprint(cmd_ref.clone()).get()
                            {
                                let new_text = super::replace_trim(
                                    orig,
                                    "deriving instance ",
                                    "deriving noncomputable instance ",
                                );
                                crate::core::rt::log::log_info_at(
                                    m.inner_mut(),
                                    cmd_ref,
                                    m!("Try this: ", new_text),
                                )?;
                            }
                        }
                        let msg = m!(
                            "failed to derive instance because it depends on `",
                            of_const_name(&noncomp_ref),
                            "`, which is noncomputable"
                        );
                        return throw(m, msg);
                    }
                }
                let is_meta = {
                    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
                    m.ctx().is_meta_section()
                } || crate::compiler_ir::compiler::meta_attr::is_marked_meta(
                    m.inner().inner().env(),
                    decl_name.clone(),
                );
                if is_noncomputable || noncomputable_section {
                    add_decl(
                        m.inner_mut().inner_mut(),
                        Declaration::defn_decl(dval),
                        false,
                    )?;
                    // `modifyEnv` at TermElabM (MetaM's): the Meta cache is reset too.
                    let n = inst_name.clone();
                    crate::meta::imports::meta_modify_env(m.inner_mut(), |env| {
                        crate::compiler_ir::compiler::noncomputable_attr::add_noncomputable(env, n)
                    });
                } else {
                    crate::env::add_decl::add_and_compile(
                        m.inner_mut().inner_mut(),
                        Declaration::defn_decl(dval),
                        true,
                        is_meta,
                    )?;
                }
            }
            let n = inst_name.clone();
            crate::core::rt::trace::trace(m, &super::deriving_cls_name(), || {
                m!("Derived instance `", of_const_name(&n), "`")
            })?;
            // `eval_prio default` is 1000; `AttributeKind.global` is 0.
            let prio = Nat::from_u64(1000);
            if is_prop_type {
                crate::meta::instances::add_instance(m.inner_mut(), &inst_name, 0, &prio)?;
            } else {
                crate::meta::instances::register_instance(m.inner_mut(), &inst_name, 0, &prio)?;
            }
            let r = {
                use lean_types::lean::core_m::ContextApi as _;
                m.inner().inner().ctx().r#ref().clone()
            };
            crate::elab::log::add_declaration_ranges_from_syntax(
                m,
                inst_name,
                &r,
                &Syntax::missing(),
            );
            Ok(())
        })
    }

    /// `mkThmOrUnsafeDef thm`.
    fn mk_thm_or_unsafe_def(
        env: &lean_types::lean::environment::LeanEnvironment,
        thm: TheoremVal,
    ) -> Declaration {
        if crate::env::environment::has_unsafe(env.clone(), thm.to_constant_val().r#type())
            || crate::env::environment::has_unsafe(env.clone(), thm.value())
        {
            let cv = thm.to_constant_val().clone();
            Declaration::defn_decl(DefinitionVal::mk(
                cv,
                thm.value().clone(),
                ReducibilityHints::opaque(),
                DefinitionSafety::Unsafe,
                thm.all().clone(),
            ))
        } else {
            Declaration::thm_decl(thm)
        }
    }
}

/// `decl.getAppArgs`.
fn delta_args(e: &lean_types::lean::expr::Expr) -> Vec<lean_types::lean::expr::Expr> {
    use lean_types::lean::expr::ExprView;
    let mut args = Vec::new();
    let mut e = e.clone();
    while let ExprView::App { r#fn, arg } = e.view() {
        args.push(arg.clone());
        e = r#fn.clone();
    }
    args.reverse();
    args
}

fn deriving_cls_name() -> Name {
    use lean_types::prelude::*;
    ["Elab", "Deriving"].iter().fold(Name::anonymous(), |n, s| {
        Name::str(n, lean_obj::LString::new(s))
    })
}

/// `(s.replace pat rep).trimAscii`.
fn replace_trim(s: &lean_obj::LString, pat: &str, rep: &str) -> String {
    s.as_str()
        .replace(pat, rep)
        .trim_matches(|c: char| c.is_ascii_whitespace())
        .to_string()
}

/// `withDeclNameForAuxNaming name x` at `TermElabM`: `x` with the declaration-name generator's
/// prefix `name` (unchanged when it already is), restored afterwards.
fn with_decl_name_for_aux_naming<T>(
    m: &mut lean_types::monad::TermM<'_>,
    name: &Name,
    x: impl FnOnce(
        &mut lean_types::monad::TermM<'_>,
    ) -> Result<T, lean_types::lean::exception::Exception>,
) -> Result<T, lean_types::lean::exception::Exception> {
    use lean_types::lean::core_m::{DeclNameGenerator, DeclNameGeneratorApi as _, StateApi as _};
    use lean_types::prelude::*;
    let ngen = m.inner().inner().with_state(|s| s.aux_decl_n_gen().clone());
    if ngen.name_prefix() == name {
        return x(m);
    }
    // `{ namePrefix := name }`: `idx := 1`, `parentIdxs := []`.
    let fresh = DeclNameGenerator::mk(
        name.clone(),
        lean_obj::Nat::from_u64(1),
        lean_types::List::nil(),
    );
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(fresh));
    let r = x(m);
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_aux_decl_n_gen(ngen));
    r
}

// ---------------------------------------------------------------------------------------------
// `elabDefDeriving` (src/Lean/Elab/Deriving/Basic.lean).

mod def_deriving {
    use crate::m;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value as _};
    use lean_types::init::prelude::{Name, Syntax};
    use lean_types::lean::declaration::ConstantInfoView;
    use lean_types::lean::elab::deriving::basic::{DerivingClassView, DerivingClassViewApi as _};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::expr::Expr;
    use lean_types::monad::{CommandM, TermFamily, TermM};
    use lean_types::prelude::*;

    type R<T> = Result<T, Exception>;

    /// `logException ex` at `TermElabM` (slean-elab's port).
    fn log_exception(m: &mut TermM<'_>, ex: Exception) -> Result<Obj, Exception> {
        crate::elab::term::term_elab_m::log_exception(m, ex).map(|()| Obj::boxed(0))
    }

    /// `withRef ref x` at `TermElabM`.
    fn with_ref<T>(m: &mut TermM<'_>, r: &Syntax, f: impl FnOnce(&mut TermM<'_>) -> T) -> T {
        use lean_types::lean::core_m::ContextApi as _;
        let core_ctx = m.inner().inner().ctx().clone();
        let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
        let core_ctx = core_ctx.with_ref(new_ref);
        m.with_inner(
            |meta| meta.map_inner(|core| core.rebind(&core_ctx)),
            |m| f(m),
        )
    }

    /// `withLogging x`: `x`, its exception (other than an interrupt or a runtime one) logged.
    fn with_logging(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<()>) -> R<()> {
        lean_obj::except::try_catch(m, x, |m, ex| log_exception(m, ex).map(drop))
    }

    fn body(
        m: &mut TermM<'_>,
        classes: &LArray<DerivingClassView>,
        decls: &LArray<Syntax>,
        is_noncomputable: bool,
        cmd_ref: Option<&Syntax>,
    ) -> R<()> {
        for decl in decls.iter() {
            with_ref(m, decl, |m| {
                with_logging(m, |m| {
                    let decl_expr: Expr = if slean_init::core_data::init::prelude::syntax_is_ident(
                        decl,
                    ) {
                        let decl_name =
                            crate::meta::reserved_name_action::realize_global_const_no_overload(
                                m.inner_mut().inner_mut(),
                                decl.clone(),
                            )?;
                        crate::elab::linter::deprecated::check_deprecated_at(
                            m.inner_mut(),
                            decl,
                            &decl_name,
                            lean_types::lean::linter::deprecated::DeprecationHint::ident(),
                        )?;
                        let env = {
                            use crate::core::rt::core_m::CoreOps as _;
                            m.inner().inner().env()
                        };
                        let info = match crate::meta::imports::environment_find_q(&env, &decl_name)
                        {
                            Some(c) => c,
                            None => {
                                return match crate::meta::imports::throw_unknown_constant::<Obj>(
                                    m.inner_mut(),
                                    decl_name.clone(),
                                ) {
                                    Err(e) => Err(e),
                                    Ok(_) => unreachable!("throwUnknownConstant throws"),
                                };
                            }
                        };
                        if !matches!(info.view(), ConstantInfoView::DefnInfo { .. }) {
                            let note = crate::data::vocab::message::message_note(m!(
                                "When any declaration is a definition, this command goes into delta deriving mode, which applies only to definitions. Delta deriving unfolds definitions and infers pre-existing instances."
                            ));
                            let msg = m!(
                                "Declaration `",
                                crate::data::vocab::message_format::of_const_name_port(
                                    decl_name.clone(),
                                    false
                                ),
                                "` is not a definition.",
                                note
                            );
                            return crate::tactic::meta::tactic::util::throw_error(
                                m.inner_mut(),
                                msg,
                            );
                        }
                        crate::core::rt::monad_env::mk_const_with_level_params(
                            m.inner_mut().inner_mut(),
                            &decl_name,
                        )?
                    } else {
                        crate::elab::synthetic_m_vars::elab_term_and_synthesize(
                            m,
                            decl.clone(),
                            lean_types::Option::none(),
                        )?
                    };
                    for cls in classes.iter() {
                        with_logging(m, |m| {
                            let (c, d) = (
                                Syntax::from_obj(cls.cls().clone().into_obj()),
                                decl_expr.clone(),
                            );
                            crate::core::rt::trace::with_trace_node(
                                m,
                                &super::deriving_cls_name(),
                                crate::core::rt::trace::default_trace_result,
                                move |_, _| {
                                    Ok(m!(
                                        "running delta deriving handler for `",
                                        c,
                                        "` and definition `",
                                        d,
                                        "`"
                                    ))
                                },
                                |m| {
                                    super::process::process_def_deriving(
                                        m,
                                        cls,
                                        &decl_expr,
                                        is_noncomputable,
                                        cmd_ref,
                                    )
                                },
                                true,
                                "",
                            )
                        })?;
                    }
                    Ok(())
                })
            })?;
        }
        Ok(())
    }

    /// `elabDefDeriving classes decls isNoncomputable cmdRef?`: delta deriving of each class
    /// for each definition (an identifier, or a term elaborated and synthesized), every failure
    /// logged, under `runTermElabM`.
    pub fn elab_def_deriving(
        m: &mut CommandM<'_>,
        classes: LArray<DerivingClassView>,
        decls: LArray<Syntax>,
        is_noncomputable: bool,
        cmd_ref: lean_types::Option<Syntax>,
    ) -> R<()> {
        let caps = vec![
            classes.into_obj(),
            decls.into_obj(),
            lean_types::Boxed::new(is_noncomputable).into_obj(),
            cmd_ref.into_obj(),
        ];
        let f = Closure::from_monadic_fn_with::<TermFamily>(caps, 1, |t, caps, _vars| {
            let classes = LArray::<DerivingClassView>::cast_ref(&caps[0]);
            let decls = LArray::<Syntax>::cast_ref(&caps[1]);
            let nc = lean_types::Boxed::<bool>::cast_ref(&caps[2]).get();
            let cmd_ref = lean_types::Option::<Syntax>::cast_ref(&caps[3]);
            body(t, classes, decls, nc, cmd_ref.get())
                .map(|()| Obj::boxed(0))
                .map_err(Exception::into_obj)
        });
        crate::elab::command::run_term_elab_m(m, f.into_obj())?;
        Ok(())
    }

    #[allow(dead_code)]
    fn _name(_: Name) {}
}

/// Startup code of `Lean.Elab.Deriving.Basic`.
pub mod startup {
    /// `builtin_initialize derivingHandlersRef : IO.Ref (NameMap (List DerivingHandler)) ←
    /// IO.mkRef {}`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Basic.0.Lean.Elab.initFn._@.Lean.Elab.Deriving.Basic.393575330._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_deriving_handlers_ref()
    -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        // `{} : NameMap _`: the empty `Std.TreeMap` (`Impl.leaf`, its second constructor).
        use slean_rt::containers::TreeMapExt as _;
        let empty = lean_types::lean_std::data::tree_map::basic::TreeMap::<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        >::empty()
        .into_obj();
        Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
            .as_obj()
            .clone())
    }

    /// `builtin_initialize registerTraceClass `Elab.Deriving`: its `initFn`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Basic.0.Lean.Elab.initFn._@.Lean.Elab.Deriving.Basic.1443173927._hygCtx._hyg.2",
        io,
        boxed
    )]
    pub fn init_fn_trace_class() -> Result<(), lean_types::init::system::io_error::Error> {
        crate::data::util::trace::register_trace_class(
            lean_obj::Shared::new(crate::core::rt::names::name(&["Elab", "Deriving"])).into_inner(),
            false,
            crate::core::rt::names::hygienic_private_name(
                &["Lean", "Elab", "Deriving", "Basic"],
                &["Lean", "Elab", "initFn"],
                1443173927,
                2,
            ),
        )
        .map(drop)
    }
}
