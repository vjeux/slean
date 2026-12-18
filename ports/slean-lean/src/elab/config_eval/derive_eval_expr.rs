//! Port of Lean v4.37.0's `src/Lean/Elab/ConfigEval/DeriveEvalExpr.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0) on lean-obj's safe API: the runtime helper of derived `EvalExpr` instances.

#![forbid(unsafe_code)]

use super::basic::{throw_unsupported_expr, with_whnf};
use crate::core::rt::names::name as nm;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::NameApi as _;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `EvalExpr.withSimpleEvalExpr c evalExprImpl e`: `evalExprImpl s args` for `e` (or its WHNF) an
/// application of the constructor `c.s`.
pub fn with_simple_eval_expr(
    m: &mut MetaM<'_>,
    c: &Name,
    eval_expr_impl: &dyn Fn(&mut MetaM<'_>, LString, Vec<Expr>) -> R<Obj>,
    e: &Expr,
) -> R<Obj> {
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let err_msg = [
        s("\nExpecting `"),
        crate::data::vocab::message_format::of_const_name_port(c.clone(), false),
        s("`."),
    ]
    .into_iter()
    .reduce(lean_types::lean::message::MessageData::compose)
    .unwrap();
    with_whnf(m, e, err_msg, |m, e| {
        let f = crate::data::vocab::expr::get_app_fn(&e);
        let Some(ctor) = crate::data::vocab::expr::const_name_q(&f).get().cloned() else {
            return throw_unsupported_expr();
        };
        let NameView::Str { pre, str } = ctor.view() else {
            return throw_unsupported_expr();
        };
        if c != pre {
            return throw_unsupported_expr();
        }
        let args: Vec<Expr> = crate::data::vocab::expr::get_app_args(e.clone())
            .iter()
            .cloned()
            .collect();
        eval_expr_impl(m, str.clone(), args)
    })
}

/// Port entry of `withSimpleEvalExpr`.
pub mod entries {
    use super::*;

    /// `EvalExpr.withSimpleEvalExpr` (its type argument erased).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.withSimpleEvalExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_simple_eval_expr(
        m: &mut MetaM<'_>,
        c: Name,
        eval_expr_impl: Obj,
        e: Expr,
    ) -> R<Obj> {
        let f = |m: &mut MetaM<'_>, s: LString, xs: Vec<Expr>| -> R<Obj> {
            lean_obj::closure::Closure::from_obj(eval_expr_impl.clone())
                .call(
                    m,
                    vec![s.into_obj(), lean_obj::LArray::from_vec(xs).into_obj()],
                )
                .map_err(Exception::from_obj)
        };
        super::with_simple_eval_expr(m, &c, &f, &e)
    }
}

// ---------------------------------------------------------------------------------------------
// `evalMetaEval` (tactic-meta track, module handed over by runtime).

/// `evalMetaEval α typeName moduleName? e` (`unsafe`): `e`'s value as a `typeName`, compiled and
/// run by `Meta.evalExpr'` (`safety := .partial`) without keeping what that adds to the
/// environment.
pub fn eval_meta_eval(
    m: &mut MetaM<'_>,
    type_name: &Name,
    module_name: Option<&Name>,
    e: &Expr,
) -> Result<Obj, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::m;
    use crate::meta::basic::MetaOps as _;
    let of_name = |n: &Name| crate::data::vocab::message::message_of_name(n.clone());
    if !crate::env::environment::contains(m.inner().env(), type_name.clone(), true) {
        let from = match module_name {
            Some(mn) => m!(" (from `", of_name(mn), "`)"),
            None => m!(""),
        };
        let msg = m!(
            "Error evaluating configuration: the type `",
            of_name(type_name),
            "`",
            from,
            " is not in scope here"
        );
        return crate::elab::port_util::throw_error(m, msg);
    }
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, type_name, true)?;
    let e_type = m.infer_type(e.clone())?;
    let c = Expr::r#const(type_name.clone(), lean_types::List::nil());
    if !crate::meta::meta_basic::is_expr_def_eq_guarded(m, c.clone(), e_type.clone())? {
        let has = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
            m,
            e_type,
            c,
            lean_types::Option::none(),
            &lean_obj::LArray::new(),
        )?;
        let msg = m!(
            "Type mismatch. Option value",
            crate::data::vocab::message_inline::inline_expr(e.clone(), lean_obj::Nat::small(30)),
            has
        );
        return crate::elab::port_util::throw_error(m, msg);
    }
    lean_obj::except::try_catch(
        m,
        |m| {
            // `withoutModifyingEnv` (`withEnv (← getEnv).unlockAsync`): MetaM's `setEnv` before
            // and after, each resetting the meta cache too.
            let env = m.inner().env();
            crate::elab::port_util::meta_modify_env(m, |e| {
                crate::env::environment::unlock_async(e)
            });
            // `DefinitionSafety.partial` is 2.
            let r = crate::meta::eval::exports::eval_expr_prime(
                m,
                type_name.clone(),
                e.clone(),
                lean_types::lean::declaration::DefinitionSafety::from_repr(2),
                true,
            );
            crate::elab::port_util::meta_modify_env(m, |_| env);
            r
        },
        |m, ex| {
            let msg = m!(
                "Error evaluating",
                crate::core::rt::message::indent_expr(e),
                "\n\nException: ",
                crate::core::rt::imports::exception_to_message_data(ex)
            );
            crate::elab::port_util::throw_error(m, msg)
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod meta_eval_entries {
    use super::*;

    /// `evalMetaEval α typeName moduleName? e` (its type argument erased).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.evalMetaEval", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn eval_meta_eval(
        m: &mut MetaM<'_>,
        type_name: Name,
        module_name: lean_types::Option<Name>,
        e: Expr,
    ) -> Result<Obj, Exception> {
        super::eval_meta_eval(m, &type_name, module_name.get(), &e)
    }
}

// --- ensureEvalExpr / deriveEvalExprUsingMetaEval ---------------------------------------------

use crate::elab::quot::{Quot, quote_name, quote_nat};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Preresolved, Syntax};
use lean_types::lean::message::MessageData;
use lean_types::monad::{CommandM, TermM};

/// The namespaces open at the module's quotations (`namespace Lean.Elab.ConfigEval`, `open Meta
/// Term Command`, `open EvalExpr`), as their `hygieneInfo` records them.
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "ConfigEval"],
    &["Lean", "Elab", "ConfigEval", "EvalExpr"],
    &["Lean", "Meta", "Command"],
    &["Lean", "Elab", "Command"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Meta"],
];

fn tk(k: &str) -> Name {
    nm(&["Lean", "Parser", "Term", k])
}

fn ck(k: &str) -> Name {
    nm(&["Lean", "Parser", "Command", k])
}

fn decl(parts: &[&str]) -> Preresolved {
    Preresolved::decl(nm(parts), lean_types::List::nil())
}

fn ns(parts: &[&str]) -> Preresolved {
    Preresolved::namespace(nm(parts))
}

/// A quotation identifier written `raw` (dotted) with its preresolved names.
fn qid(q: &Quot, raw: &str, pre: Vec<Preresolved>) -> Syntax {
    let parts: Vec<&str> = raw.split('.').collect();
    q.ident_pre(raw, nm(&parts), pre)
}

fn app(q: &Quot, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(tk("app"), vec![f, q.null(args)])
}

fn opt(q: &Quot, x: Option<Syntax>) -> Syntax {
    q.null(x.into_iter().collect())
}

/// `@x`.
fn explicit(q: &Quot, x: Syntax) -> Syntax {
    q.node(tk("explicit"), vec![q.atom("@"), x])
}

/// `EvalExpr`, as the module's quotations resolve it.
fn eval_expr_ident(q: &Quot) -> Syntax {
    qid(
        q,
        "EvalExpr",
        vec![
            decl(&["Lean", "Elab", "ConfigEval", "EvalExpr"]),
            ns(&["Lean", "Elab", "ConfigEval", "EvalExpr"]),
        ],
    )
}

/// `$[$vis?:visibility]?` then the given modifier slots, as `declModifiers`.
fn decl_modifiers(q: &Quot, vis: &Option<Syntax>, partial: bool) -> Syntax {
    let partial = partial.then(|| q.node(ck("partial"), vec![q.atom("partial")]));
    q.node(
        ck("declModifiers"),
        vec![
            q.null(vec![]),
            q.null(vec![]),
            opt(q, vis.clone()),
            q.null(vec![]),
            q.null(vec![]),
            q.null(vec![]),
            opt(q, partial),
        ],
    )
}

/// A `where` structure-instance field `lval := val`.
fn struct_inst_field(q: &Quot, lval: Syntax, val: Syntax) -> Syntax {
    q.node(
        tk("structInstField"),
        vec![
            q.node(tk("structInstLVal"), vec![lval, q.null(vec![])]),
            q.null(vec![
                q.null(vec![]),
                q.null(vec![]),
                q.node(
                    tk("structInstFieldDef"),
                    vec![q.atom(":="), q.null(vec![]), val],
                ),
            ]),
        ],
    )
}

/// `$[$vis?:visibility]? $kind:attrKind instance%$cmdRef $[$id]? : EvalExpr $ty where
/// evalExpr := $evalExpr; expectedType? := $expectedType`.
fn instance_cmd(
    q: &Quot,
    vis: &Option<Syntax>,
    kind: &Syntax,
    cmd_ref: &Syntax,
    id: Option<Syntax>,
    ty: Syntax,
    eval_expr_lval_pre: Vec<Preresolved>,
    eval_expr: Syntax,
    expected_type: Syntax,
) -> Syntax {
    let instance_tk = Syntax::atom(
        slean_init::core_data::init::prelude::source_info_from_ref(cmd_ref, true),
        LString::new("instance"),
    );
    let decl_id = id.map(|id| q.node(ck("declId"), vec![id, q.null(vec![])]));
    let sig = q.node(
        ck("declSig"),
        vec![
            q.null(vec![]),
            q.node(
                tk("typeSpec"),
                vec![q.atom(":"), app(q, eval_expr_ident(q), vec![ty])],
            ),
        ],
    );
    let fields = q.node(
        tk("structInstFields"),
        vec![q.null(vec![
            struct_inst_field(q, qid(q, "evalExpr", eval_expr_lval_pre), eval_expr),
            q.null(vec![]),
            struct_inst_field(
                q,
                qid(
                    q,
                    "expectedType?",
                    vec![decl(&[
                        "Lean",
                        "Elab",
                        "ConfigEval",
                        "EvalExpr",
                        "expectedType?",
                    ])],
                ),
                expected_type,
            ),
        ])],
    );
    let body = q.node(
        ck("whereStructInst"),
        vec![q.atom("where"), fields, q.null(vec![])],
    );
    q.node(
        ck("declaration"),
        vec![
            decl_modifiers(q, vis, false),
            q.node(
                ck("instance"),
                vec![
                    kind.clone(),
                    instance_tk,
                    q.null(vec![]),
                    opt(q, decl_id),
                    sig,
                    body,
                ],
            ),
        ],
    )
}

/// `some (f $args*)` with the parenthesis' hygiene.
fn some_paren(q: &Quot, inner: Syntax) -> Syntax {
    app(
        q,
        qid(q, "some", vec![decl(&["Option", "some"])]),
        vec![q.paren(OPENS, inner)],
    )
}

/// `withFreshMacroScope x` at `TermElabM` (Core's: the counter's next scope becomes current).
fn with_fresh_macro_scope_term<T>(
    t: &mut TermM<'_>,
    f: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _, StateApi as _};
    let core = t.inner().inner();
    let st = core.with_state(|s| s.clone());
    let fresh = st.next_macro_scope().clone();
    t.inner_mut()
        .inner_mut()
        .state()
        .set(st.with_next_macro_scope(fresh.add(&Nat::from_u64(1))));
    let core_ctx = t.inner().inner().ctx().clone();
    let cold = core_ctx.to_cold().clone().with_curr_macro_scope(fresh);
    let core_ctx = core_ctx.with_to_cold(cold);
    t.with_inner(|meta| meta.map_inner(|core| core.rebind(&core_ctx)), f)
}

/// `deriveEvalExprUsingMetaEval vis? kind cmdRef typeRef type`: an `EvalExpr` instance for the
/// constant `type` that evaluates expressions with `evalMetaEval` (`Meta.evalExpr`).
pub fn derive_eval_expr_using_meta_eval(
    m: &mut CommandM<'_>,
    vis: &lean_types::Option<Syntax>,
    kind: &Syntax,
    cmd_ref: &Syntax,
    type_ref: &Syntax,
    ty: &Expr,
) -> R<()> {
    let caps = vec![
        vis.clone().into_obj(),
        kind.clone().into_obj(),
        cmd_ref.clone().into_obj(),
        type_ref.clone().into_obj(),
        ty.clone().into_obj(),
    ];
    let x =
        Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 0, |t, caps, _| {
            let vis = lean_types::Option::<Syntax>::cast_ref(&caps[0])
                .get()
                .cloned();
            let kind = Syntax::cast_ref(&caps[1]).clone();
            let cmd_ref = Syntax::cast_ref(&caps[2]).clone();
            let type_ref = Syntax::cast_ref(&caps[3]).clone();
            let ty = Expr::cast_ref(&caps[4]).clone();
            with_fresh_macro_scope_term(t, |t| {
                meta_eval_instance_cmd(t, &vis, &kind, &cmd_ref, &type_ref, &ty)
            })
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        });
    let cmd = crate::elab::command::lift_term_elab_m(m, x.into_obj())?;
    crate::elab::command::elab_command(m, Syntax::from_obj(cmd))
}

fn meta_eval_instance_cmd(
    t: &mut TermM<'_>,
    vis: &Option<Syntax>,
    kind: &Syntax,
    cmd_ref: &Syntax,
    type_ref: &Syntax,
    ty: &Expr,
) -> R<Syntax> {
    use lean_types::lean::expr::ExprView;
    let type_name = match ty.view() {
        ExprView::Const { decl_name, us } if us.iter().next().is_none() => decl_name.clone(),
        _ => {
            let msg = [
                crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                    "Expecting a constant with no universes, not `",
                )),
                crate::data::vocab::message_format::of_expr_port(ty.clone()),
                crate::data::vocab::message_format::string_to_message_data_port(LString::new("`")),
            ]
            .into_iter()
            .reduce(MessageData::compose)
            .expect("parts");
            return crate::elab::throw::throw_error_at(t, type_ref, msg);
        }
    };
    use crate::core::rt::core_m::CoreOps as _;
    let env = t.inner().inner().env();
    let module_name = crate::env::environment::get_module_idx_for_q(&env, &type_name)
        .get()
        .map(|idx| {
            let header = crate::env::environment::header(&env);
            lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                .get(idx.to_small().unwrap_or(usize::MAX))
                .cloned()
                .unwrap_or_else(lean_types::init::prelude::Name::anonymous)
        });
    let type_id = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(
            type_ref,
            type_name.clone(),
            false,
        )
        .into_obj(),
    );
    let q = crate::elab::syntax::term_quot(t);
    // `quote moduleName?`
    let quote_module = match module_name {
        Some(n) => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::syntax_mk_c_app(
                nm(&["Option", "some"]),
                LArray::from_vec(vec![quote_name(&n)]).into_obj(),
            )
            .into_obj(),
        ),
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_c_ident(nm(&["Option", "none"])).into_obj(),
        ),
    };
    let eval_expr = q.node(
        tk("unsafe"),
        vec![
            q.atom("unsafe"),
            app(
                &q,
                qid(
                    &q,
                    "evalMetaEval",
                    vec![decl(&["Lean", "Elab", "ConfigEval", "evalMetaEval"])],
                ),
                vec![
                    explicit(&q, type_id.clone()),
                    quote_name(&type_name),
                    quote_module,
                ],
            ),
        ],
    );
    let expected_type = some_paren(
        &q,
        app(
            &q,
            qid(&q, "mkConst", vec![decl(&["Lean", "mkConst"])]),
            vec![explicit(&q, quote_name(&type_name))],
        ),
    );
    Ok(instance_cmd(
        &q,
        vis,
        kind,
        cmd_ref,
        None,
        explicit(&q, type_id),
        vec![decl(&[
            "Lean",
            "Elab",
            "ConfigEval",
            "EvalExpr",
            "evalExpr",
        ])],
        eval_expr,
        expected_type,
    ))
}

/// `ensureEvalExpr vis? kind cmdRef typeRef type`: an `EvalExpr` instance derived for `type` (and
/// the types it depends on, through `withClassInstDeps`): a `partial def` decoding each simple
/// constructor application of the inductive type, and the instance using it.
pub fn ensure_eval_expr(
    m: &mut CommandM<'_>,
    vis: &lean_types::Option<Syntax>,
    kind: &Syntax,
    cmd_ref: &Syntax,
    type_ref: &Syntax,
    ty: &Expr,
) -> R<()> {
    let extra_deps = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![type_ref.clone().into_obj()],
        1,
        |t, caps, mut args| {
            let ty = Expr::from_obj(args.pop().expect("one argument"));
            super::derive_helpers::extra_deps(t, Syntax::cast_ref(&caps[0]), &ty)
                .map(|v| LArray::from_vec(v).into_obj())
                .map_err(Value::into_obj)
        },
    );
    let caps = vec![
        vis.clone().into_obj(),
        kind.clone().into_obj(),
        cmd_ref.clone().into_obj(),
        type_ref.clone().into_obj(),
        ty.clone().into_obj(),
    ];
    let mk_cmd = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        caps,
        1,
        |t, caps, mut args| {
            let ty2 = Expr::from_obj(args.pop().expect("one argument"));
            let vis = lean_types::Option::<Syntax>::cast_ref(&caps[0])
                .get()
                .cloned();
            let kind = Syntax::cast_ref(&caps[1]).clone();
            let cmd_ref = Syntax::cast_ref(&caps[2]).clone();
            let type_ref = Syntax::cast_ref(&caps[3]).clone();
            let ty = Expr::cast_ref(&caps[4]).clone();
            let r2 = cmd_ref.clone();
            crate::elab::term::term_elab_m::with_ref(t, &r2, |t| {
                eval_expr_cmds(t, &vis, &kind, &cmd_ref, &type_ref, &ty, &ty2)
            })
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    super::util::with_class_inst_deps(
        m,
        &nm(&["Lean", "Elab", "ConfigEval", "EvalExpr"]),
        ty,
        &extra_deps.into_obj(),
        &mk_cmd.into_obj(),
    )
}

/// `ensureEvalExpr`'s command for `type'` (under `withRef cmdRef`).
fn eval_expr_cmds(
    t: &mut TermM<'_>,
    vis: &Option<Syntax>,
    kind: &Syntax,
    cmd_ref: &Syntax,
    type_ref: &Syntax,
    ty: &Expr,
    ty2: &Expr,
) -> R<Syntax> {
    use lean_types::ProdApi as _;
    use lean_types::lean::declaration::{ConstantValApi as _, InductiveValApi as _};
    let ival = super::derive_helpers::get_ind_type(t, type_ref, ty2)?;
    let ival_name = ival.to_constant_val().name().clone();
    let ind_type_ident = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_c_ident_from(
            type_ref,
            ival_name.clone(),
            false,
        )
        .into_obj(),
    );
    // ``(EvalExpr $indTypeIdent)
    let q0 = crate::elab::syntax::term_quot(t);
    let class_app = app(&q0, eval_expr_ident(&q0), vec![ind_type_ident.clone()]);
    let inst_name = crate::elab::decl_name_gen::mk_base_name_with_suffix_prime(
        t,
        LString::new("inst"),
        LArray::new(),
        class_app,
    )?;
    let eval_expr_name = slean_init::core_data::init::prelude::name_append(
        inst_name.clone(),
        slean_init::core_data::init::prelude::name_mk_simple(LString::new("evalExpr")),
    );
    let eval_expr_def = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident(eval_expr_name).into_obj(),
    );
    let mut expr_cases: Vec<(LString, Syntax)> = Vec::new();
    for ctor_name in ival.ctors().iter() {
        if !super::derive_helpers::use_ctor(&ival, ctor_name) {
            continue;
        }
        let ct = crate::meta::infer_type::exports::infer_type_imp(
            t.inner_mut(),
            Expr::r#const(ctor_name.clone(), lean_types::List::nil()),
        )?;
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            t.inner_mut(),
            ct,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let xs: Vec<Expr> = r.fst().iter().cloned().collect();
        let NameView::Str { str: ctor_s, .. } = ctor_name.view() else {
            unreachable!("useCtor admits string names only");
        };
        let ctor_s = ctor_s.clone();
        let mut vs = Vec::with_capacity(xs.len());
        for _ in &xs {
            let n =
                crate::env::core_m_ops::mk_fresh_user_name(t.inner_mut().inner_mut(), nm(&["v"]))?;
            vs.push(Syntax::from_obj(
                slean_init::core_data::init::meta::defs::mk_ident(n).into_obj(),
            ));
        }
        let q = crate::elab::syntax::term_quot(t);
        // `(pure ($(mkCIdent ctorName) $vs*))
        let ctor_ident = Syntax::from_obj(
            slean_init::core_data::init::meta::defs::mk_c_ident(ctor_name.clone()).into_obj(),
        );
        let pure_ident = || qid(&q, "pure", vec![decl(&["Pure", "pure"])]);
        let mut val = app(
            &q,
            pure_ident(),
            vec![q.paren(OPENS, app(&q, ctor_ident, vs.clone()))],
        );
        let mut rec_args = Vec::with_capacity(xs.len());
        for x in &xs {
            let x_ty = crate::meta::infer_type::exports::infer_type_imp(t.inner_mut(), x.clone())?;
            let x_ty = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
                t, x_ty,
            )?);
            rec_args.push(slean_leanobj::expr_eq::expr_eqv(&x_ty, ty2));
        }
        // the `foldrM`: the last argument innermost
        for idx in (0..xs.len()).rev() {
            let getter = q.node(
                nm(&["term__[_]_!"]),
                vec![
                    qid(&q, "args", vec![]),
                    q.node(nm(&["group"]), vec![]),
                    q.atom("["),
                    quote_nat(&Nat::from_u64(idx as u64)),
                    q.atom("]"),
                    q.node(nm(&["group"]), vec![]),
                    q.atom("!"),
                ],
            );
            let f = if rec_args[idx] {
                eval_expr_def.clone()
            } else {
                qid(
                    &q,
                    "EvalExpr.evalExpr",
                    vec![decl(&[
                        "Lean",
                        "Elab",
                        "ConfigEval",
                        "EvalExpr",
                        "evalExpr",
                    ])],
                )
            };
            let lam = q.node(
                tk("fun"),
                vec![
                    q.atom("fun"),
                    q.node(
                        tk("basicFun"),
                        vec![
                            q.null(vec![vs[idx].clone()]),
                            q.null(vec![]),
                            q.atom("=>"),
                            val,
                        ],
                    ),
                ],
            );
            val = q.node(
                nm(&["term_>>=_"]),
                vec![app(&q, f, vec![getter]), q.atom(">>="), lam],
            );
        }
        // `(guard (args.size == $(quote xs.size)) *> $val)
        let cond = q.node(
            nm(&["term_==_"]),
            vec![
                qid(&q, "args.size", vec![]),
                q.atom("=="),
                quote_nat(&Nat::from_u64(xs.len() as u64)),
            ],
        );
        let guard = app(
            &q,
            qid(&q, "guard", vec![decl(&["guard"])]),
            vec![q.paren(OPENS, cond)],
        );
        let val = q.node(nm(&["term_*>_"]), vec![guard, q.atom("*>"), val]);
        expr_cases.push((ctor_s, val));
    }
    let q = crate::elab::syntax::term_quot(t);
    let discr = qid(&q, "ctor", vec![]);
    let on_fail = qid(
        &q,
        "throwUnsupportedExpr",
        vec![decl(&[
            "Lean",
            "Elab",
            "ConfigEval",
            "throwUnsupportedExpr",
        ])],
    );
    let expr_matcher = super::util::make_string_matcher(t, &discr, expr_cases, &on_fail)?;
    let q = crate::elab::syntax::term_quot(t);
    // `$[$vis?:visibility]? partial def $evalExprDef : Expr → MetaM $indTypeIdent :=
    //    withSimpleEvalExpr $(quote ival.name) fun ctor args => $exprMatcher`
    let def_sig = q.node(
        ck("optDeclSig"),
        vec![
            q.null(vec![]),
            q.null(vec![q.node(
                tk("typeSpec"),
                vec![
                    q.atom(":"),
                    q.node(
                        tk("arrow"),
                        vec![
                            qid(
                                &q,
                                "Expr",
                                vec![decl(&["Lean", "Expr"]), ns(&["Lean", "Expr"])],
                            ),
                            q.atom("→"),
                            app(
                                &q,
                                qid(
                                    &q,
                                    "MetaM",
                                    vec![
                                        decl(&["Lean", "Meta", "MetaM"]),
                                        ns(&["Lean", "Meta", "MetaM"]),
                                    ],
                                ),
                                vec![ind_type_ident.clone()],
                            ),
                        ],
                    ),
                ],
            )]),
        ],
    );
    let def_val = q.node(
        ck("declValSimple"),
        vec![
            q.atom(":="),
            app(
                &q,
                qid(
                    &q,
                    "withSimpleEvalExpr",
                    vec![
                        decl(&[
                            "Lean",
                            "Elab",
                            "ConfigEval",
                            "EvalExpr",
                            "withSimpleEvalExpr",
                        ]),
                        ns(&[
                            "Lean",
                            "Elab",
                            "ConfigEval",
                            "EvalExpr",
                            "withSimpleEvalExpr",
                        ]),
                    ],
                ),
                vec![
                    quote_name(&ival_name),
                    q.node(
                        tk("fun"),
                        vec![
                            q.atom("fun"),
                            q.node(
                                tk("basicFun"),
                                vec![
                                    q.null(vec![qid(&q, "ctor", vec![]), qid(&q, "args", vec![])]),
                                    q.null(vec![]),
                                    q.atom("=>"),
                                    expr_matcher,
                                ],
                            ),
                        ],
                    ),
                ],
            ),
            q.node(
                nm(&["Lean", "Parser", "Termination", "suffix"]),
                vec![q.null(vec![]), q.null(vec![])],
            ),
            q.null(vec![]),
        ],
    );
    let def_cmd = q.node(
        ck("declaration"),
        vec![
            decl_modifiers(&q, vis, true),
            q.node(
                ck("definition"),
                vec![
                    q.atom("def"),
                    // `Coe Ident (TSyntax ``declId)`: `mkNode` (no source information).
                    Syntax::node(
                        lean_types::init::prelude::SourceInfo::none(),
                        ck("declId"),
                        LArray::from_vec(vec![
                            eval_expr_def.clone(),
                            Syntax::node(
                                lean_types::init::prelude::SourceInfo::none(),
                                nm(&["null"]),
                                LArray::new(),
                            ),
                        ]),
                    ),
                    def_sig,
                    def_val,
                    q.null(vec![]),
                ],
            ),
        ],
    );
    let canonical = slean_leanobj::expr_eq::expr_eqv(ty, ty2);
    let inst_id = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(cmd_ref, inst_name, canonical)
            .into_obj(),
    );
    // `some (Expr.const $(quote ival.name) [])`
    let empty_list = q.node(
        nm(&["term[_]"]),
        vec![q.atom("["), q.null(vec![]), q.atom("]")],
    );
    let expected_type = some_paren(
        &q,
        app(
            &q,
            qid(
                &q,
                "Expr.const",
                vec![
                    decl(&["Lean", "Expr", "const"]),
                    ns(&["Lean", "Expr", "const"]),
                ],
            ),
            vec![quote_name(&ival_name), empty_list],
        ),
    );
    let inst_cmd = instance_cmd(
        &q,
        vis,
        kind,
        cmd_ref,
        Some(inst_id),
        ind_type_ident,
        vec![decl(&[
            "Lean",
            "Elab",
            "ConfigEval",
            "EvalExpr",
            "evalExpr",
        ])],
        eval_expr_def,
        expected_type,
    );
    Ok(q.null(vec![def_cmd, inst_cmd]))
}

/// Entries for the generated exports (`ports.txt`).
pub mod cmd_entries {
    use super::*;
    use lean_types::init::prelude::TSyntax;

    fn vis_syntax(vis: lean_types::Option<TSyntax>) -> lean_types::Option<Syntax> {
        lean_types::Option::from_option(vis.get().map(|s| s.raw().clone()))
    }

    #[lean_obj::lean_export("Lean.Elab.ConfigEval.ensureEvalExpr", boxed)]
    pub fn ensure_eval_expr(
        m: &mut CommandM<'_>,
        vis: lean_types::Option<TSyntax>,
        kind: TSyntax,
        cmd_ref: Syntax,
        type_ref: Syntax,
        ty: Expr,
    ) -> R<()> {
        super::ensure_eval_expr(m, &vis_syntax(vis), kind.raw(), &cmd_ref, &type_ref, &ty)
    }

    #[lean_obj::lean_export("Lean.Elab.ConfigEval.deriveEvalExprUsingMetaEval", boxed)]
    pub fn derive_eval_expr_using_meta_eval(
        m: &mut CommandM<'_>,
        vis: lean_types::Option<TSyntax>,
        kind: TSyntax,
        cmd_ref: Syntax,
        type_ref: Syntax,
        ty: Expr,
    ) -> R<()> {
        super::derive_eval_expr_using_meta_eval(
            m,
            &vis_syntax(vis),
            kind.raw(),
            &cmd_ref,
            &type_ref,
            &ty,
        )
    }
}
