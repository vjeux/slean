//! Port of Lean v4.37.0's `src/Lean/Elab/ConfigEval/DeriveEvalTerm.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0) on lean-obj's safe API: the runtime helpers of derived `EvalTerm` instances
//! (constructor-name resolution, `withSimpleEvalStx`, the argument-count check).

#![forbid(unsafe_code)]

use crate::elab::quot::{arg, args, is_of_kind, name};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::TermM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// `addConstInfo stx n expectedType?` at `TermElabM`.
fn add_const_info(
    m: &mut TermM<'_>,
    stx: Syntax,
    n: Name,
    expected: Obj,
) -> Result<Obj, Exception> {
    crate::elab::log::term_add_const_info(m, &stx, &n, lean_types::Option::from_obj(expected))
        .map(|()| Obj::boxed(0))
}

/// `mkConstWithLevelParams c` at `TermElabM`.
fn mk_const_with_level_params(m: &mut TermM<'_>, c: Name) -> Result<Expr, Exception> {
    crate::elab::log::term_mk_const_with_level_params(m, &c)
}

/// `throwError msg` at `TermElabM`.
fn throw_error(
    m: &mut TermM<'_>,
    msg: lean_types::lean::message::MessageData,
) -> Result<Obj, Exception> {
    crate::elab::log::term_throw_error(m, msg)
}

lean_obj::import! {
    /// `realizeGlobalConstNoOverloadWithInfo id expectedType?` (CoreM).
    fn realize_global_const_no_overload_with_info(m: &mut lean_types::monad::CoreM<'_>, id: Syntax, expected: Obj) -> Result<Name, Exception> =
        "l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo"(id, expected, m..2);
}

fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

fn env(m: &TermM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::core_m::StateApi as _;
    m.inner().inner().with_state(|s| s.env().clone())
}

fn info_enabled(m: &TermM<'_>) -> bool {
    use crate::elab::info_tree::main::InfoTreeM as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    m.get_info_state().enabled()
}

/// `checkDeprecatedInNamespace ref pfx n` (private): `n` reported if it is deprecated; when the
/// replacement is in the same namespace, the hint replaces `ref` by `pfx` followed by the
/// replacement's last component.
pub fn check_deprecated_in_namespace(m: &mut TermM<'_>, r: &Syntax, pfx: &str, n: &Name) -> R<()> {
    use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
    let mk = crate::elab::linter::deprecated::same_namespace_field_hint(r, n, pfx);
    crate::elab::linter::deprecated::check_deprecated_at(
        m.inner_mut(),
        r,
        n,
        DeprecationHint::custom(mk.into_obj()),
    )
}

/// `resolveAtomicNameForConstNamespace c id` (private): `s` when `id` resolves to `c.s`.
pub fn resolve_atomic_name_for_const_namespace(
    m: &mut TermM<'_>,
    c: &Name,
    id: &Syntax,
) -> R<LString> {
    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(id),
    );
    if let NameView::Str { pre, str: s } = n.view() {
        if *pre == Name::anonymous() {
            let n2 = Name::str(c.clone(), s.clone());
            if crate::env::environment::contains(env(m), n2.clone(), true) {
                if info_enabled(m) {
                    add_const_info(
                        m,
                        id.clone(),
                        n2.clone(),
                        lean_types::Option::<Expr>::none().into_obj(),
                    )?;
                }
                check_deprecated_in_namespace(m, id, "", &n2)?;
                return Ok(s.clone());
            }
        }
    }
    let n = realize_global_const_no_overload_with_info(
        m.inner_mut().inner_mut(),
        id.clone(),
        lean_types::Option::<Expr>::none().into_obj(),
    )?;
    {
        use lean_types::lean::linter::deprecated::{DeprecationHint, DeprecationHintApi as _};
        crate::elab::linter::deprecated::check_deprecated_at(
            m.inner_mut(),
            id,
            &n,
            DeprecationHint::ident(),
        )?;
    }
    if !slean_init::core_data::init::prelude::name_has_macro_scopes(&n) && get_prefix(&n) == *c {
        if let NameView::Str { str: s, .. } = n.view() {
            return Ok(s.clone());
        }
    }
    unsupported()
}

/// `resolveDottedAtomicNameForConstNamespace c dotId id` (private): `.s` resolved in namespace `c`;
/// a deprecated constant is reported at the whole `.s`, `dotId`.
pub fn resolve_dotted_atomic_name_for_const_namespace(
    m: &mut TermM<'_>,
    c: &Name,
    dot_id: &Syntax,
    id: &Syntax,
) -> R<LString> {
    use lean_types::lean::elab::info_tree::types::{CompletionInfo, CompletionInfoApi as _};
    let n = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &crate::elab::quot::get_id(id),
    );
    let NameView::Str { pre, str: s } = n.view() else {
        return unsupported();
    };
    if *pre != Name::anonymous() {
        return unsupported();
    }
    let s = s.clone();
    let ty = mk_const_with_level_params(m, c.clone())?;
    crate::elab::info_tree::main::add_completion_info(
        m,
        CompletionInfo::dot_id(
            id.clone(),
            n.clone(),
            crate::lean_globals::lean::local_context::EMPTY
                .get()
                .clone(),
            lean_types::Option::some(ty),
        ),
    );
    let n2 = Name::str(c.clone(), s.clone());
    if crate::env::environment::contains(env(m), n2.clone(), true) {
        if info_enabled(m) {
            add_const_info(
                m,
                id.clone(),
                n2.clone(),
                lean_types::Option::<Expr>::none().into_obj(),
            )?;
        }
        check_deprecated_in_namespace(m, dot_id, ".", &n2)?;
        Ok(s)
    } else {
        let id2 = slean_init::core_data::init::meta::defs::mk_ident_from(id, n2, false)
            .raw()
            .clone();
        resolve_atomic_name_for_const_namespace(m, c, &id2)
    }
}

/// `EvalTerm.withSimpleEvalStx indTypeName evalStxImpl stx`: `c args*`, `c`, `.c args*` or `.c`
/// for a constructor `c` of `indTypeName`, through `evalStxImpl`.
pub fn with_simple_eval_stx(
    m: &mut TermM<'_>,
    ind_type_name: &Name,
    eval_stx_impl: &mut dyn FnMut(&mut TermM<'_>, LString, Vec<Syntax>) -> R<(Obj, Expr)>,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let ty = Expr::r#const(ind_type_name.clone(), lean_types::List::nil());
    super::instances::eval_term_with_info(m, Some(&ty), stx, |m, s| {
        let ident = name(&["ident"]);
        let app = name(&["Lean", "Parser", "Term", "app"]);
        let dot = name(&["Lean", "Parser", "Term", "dotIdent"]);
        if is_of_kind(&s, &ident) {
            let c = resolve_atomic_name_for_const_namespace(m, ind_type_name, &s)?;
            return eval_stx_impl(m, c, Vec::new());
        }
        if is_of_kind(&s, &app) {
            let f = arg(&s, 0);
            if is_of_kind(&f, &ident) {
                let c = resolve_atomic_name_for_const_namespace(m, ind_type_name, &f)?;
                return eval_stx_impl(m, c, args(&arg(&s, 1)));
            }
            if is_of_kind(&f, &dot) && is_of_kind(&arg(&f, 1), &ident) {
                let c = resolve_dotted_atomic_name_for_const_namespace(
                    m,
                    ind_type_name,
                    &f,
                    &arg(&f, 1),
                )?;
                return eval_stx_impl(m, c, args(&arg(&s, 1)));
            }
            return unsupported();
        }
        if is_of_kind(&s, &dot) && is_of_kind(&arg(&s, 1), &ident) {
            let c =
                resolve_dotted_atomic_name_for_const_namespace(m, ind_type_name, &s, &arg(&s, 1))?;
            return eval_stx_impl(m, c, Vec::new());
        }
        unsupported()
    })
}

fn plural(count: usize, singular: &str, plural: &str) -> String {
    if count == 1 {
        singular.to_string()
    } else {
        plural.to_string()
    }
}

/// `EvalTerm.checkExpectedNumberOfArguments ctor expected args`.
pub fn check_expected_number_of_arguments(
    m: &mut TermM<'_>,
    ctor: &Name,
    expected: &lean_obj::Nat,
    n_args: usize,
) -> R<()> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    if expected.to_small() == Some(n_args) {
        return Ok(());
    }
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let nat =
        |n: String| crate::data::vocab::message::message_of_format(Format::text(LString::new(&n)));
    let e = expected.to_small().unwrap_or(usize::MAX);
    let msg = [
        s("unexpected number of arguments, `"),
        crate::data::vocab::message_format::of_const_name_port(ctor.clone(), false),
        s("` expects "),
        nat(expected.to_string()),
        s(" argument"),
        s(&plural(e, "", "s")),
        s(", but "),
        nat(n_args.to_string()),
        s(" "),
        s(&plural(n_args, "was", "were")),
        s(" provided"),
    ]
    .into_iter()
    .reduce(lean_types::lean::message::MessageData::compose)
    .unwrap();
    throw_error(m, msg)?;
    unreachable!("throwError returned")
}

/// Port entries of the derived `EvalTerm` helpers.
pub mod entries {
    use super::*;
    use lean_types::Prod;

    /// `resolveAtomicNameForConstNamespace` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.EvalTerm.resolveAtomicNameForConstNamespace",
        boxed
    )]
    pub fn resolve_atomic_name_for_const_namespace(
        m: &mut TermM<'_>,
        c: Name,
        id: lean_types::init::prelude::TSyntax,
    ) -> R<LString> {
        super::resolve_atomic_name_for_const_namespace(m, &c, id.raw())
    }
    /// `resolveDottedAtomicNameForConstNamespace` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.EvalTerm.resolveDottedAtomicNameForConstNamespace",
        boxed
    )]
    pub fn resolve_dotted_atomic_name_for_const_namespace(
        m: &mut TermM<'_>,
        c: Name,
        dot_id: Syntax,
        id: lean_types::init::prelude::TSyntax,
    ) -> R<LString> {
        super::resolve_dotted_atomic_name_for_const_namespace(m, &c, &dot_id, id.raw())
    }
    /// `checkDeprecatedInNamespace ref pfx n` (private).
    #[lean_obj::lean_export(
        "_private.Lean.Elab.ConfigEval.DeriveEvalTerm.0.Lean.Elab.ConfigEval.EvalTerm.checkDeprecatedInNamespace",
        boxed,
        red_arg(x0, x1, x2, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void),
        red_arg_boxed
    )]
    pub fn check_deprecated_in_namespace(
        m: &mut TermM<'_>,
        r: Syntax,
        pfx: LString,
        n: Name,
    ) -> R<()> {
        super::check_deprecated_in_namespace(m, &r, pfx.as_str(), &n)
    }
    /// `EvalTerm.withSimpleEvalStx` (its type argument erased).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.withSimpleEvalStx", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_simple_eval_stx(
        m: &mut TermM<'_>,
        ind_type_name: Name,
        eval_stx_impl: Obj,
        stx: lean_types::init::prelude::TSyntax,
    ) -> R<Prod<Obj, Expr>> {
        let mut f = |m: &mut TermM<'_>, c: LString, xs: Vec<Syntax>| -> R<(Obj, Expr)> {
            let r = lean_obj::closure::Closure::from_obj(eval_stx_impl.clone())
                .call(
                    m,
                    vec![c.into_obj(), lean_obj::LArray::from_vec(xs).into_obj()],
                )
                .map_err(Exception::from_obj)?;
            let p: Prod<Obj, Expr> = Prod::from_obj(r);
            Ok((p.fst().clone(), p.snd().clone()))
        };
        let (v, e) = super::with_simple_eval_stx(m, &ind_type_name, &mut f, stx.raw())?;
        Ok(Prod::new(v, e))
    }
    /// `EvalTerm.checkExpectedNumberOfArguments`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.checkExpectedNumberOfArguments", boxed)]
    pub fn check_expected_number_of_arguments(
        m: &mut TermM<'_>,
        ctor: Name,
        expected: &lean_obj::Nat,
        args: &Obj,
    ) -> R<()> {
        let expected = expected.clone();
        let n = lean_obj::LArray::<Obj>::from_obj(args.clone()).len();
        super::check_expected_number_of_arguments(m, &ctor, &expected, n)
    }
}

/// `Name.getPrefix`.
fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } => pre.clone(),
        NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}

// ---------------------------------------------------------------------------------------------
// `ensureEvalTerm`: the `EvalTerm` instance of an enumeration-like inductive type.

lean_obj::import! {
    /// `withClassInstDeps className type extraDeps mkCmd` (CommandElabM).
    fn with_class_inst_deps(m: &mut lean_types::monad::CommandM<'_>, class_name: Name, ty: Expr, extra_deps: Obj, mk_cmd: Obj) -> Result<Obj, Exception> =
        "l_Lean_Elab_ConfigEval_withClassInstDeps"(class_name, ty, extra_deps, mk_cmd, m..2);
}

/// The namespaces open at `ensureEvalTerm`'s quotations (their `hygieneInfo`).
const OPENS: &[&[&str]] = &[
    &["Lean", "Elab", "ConfigEval"],
    &["Lean", "Elab", "ConfigEval", "EvalTerm"],
    &["Lean", "Meta", "Command"],
    &["Lean", "Elab", "Command"],
    &["Lean", "Elab", "Term"],
    &["Lean", "Meta"],
];

fn term_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn command_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

fn decl(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::decl(name(parts), lean_types::List::nil())
}

fn namespace(parts: &[&str]) -> lean_types::init::prelude::Preresolved {
    use lean_types::init::prelude::PreresolvedApi as _;
    lean_types::init::prelude::Preresolved::namespace(name(parts))
}

/// `$f $args*` (`Lean.Parser.Term.app`).
fn app(q: &crate::elab::quot::Quot, f: Syntax, xs: Vec<Syntax>) -> Syntax {
    q.node(term_kind("app"), vec![f, q.null(xs)])
}

/// `args[$i]!`.
fn args_get(q: &crate::elab::quot::Quot, i: usize) -> Syntax {
    let group = q.node(name(&["group"]), vec![]);
    q.node(
        name(&["term__[_]_!"]),
        vec![
            q.ident("args"),
            group.clone(),
            q.atom("["),
            crate::elab::quot::quote_nat(&lean_obj::Nat::small(i)),
            q.atom("]"),
            group,
            q.atom("!"),
        ],
    )
}

/// `$x >>= fun ($v, $e) => $val`.
fn bind_pair(q: &crate::elab::quot::Quot, x: Syntax, v: Syntax, e: Syntax, val: Syntax) -> Syntax {
    let lp = q.node(
        term_kind("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
        ],
    );
    let tuple = q.node(
        term_kind("tuple"),
        vec![
            lp,
            q.null(vec![v, q.atom(","), q.null(vec![e])]),
            q.atom(")"),
        ],
    );
    let basic = q.node(
        term_kind("basicFun"),
        vec![q.null(vec![tuple]), q.null(vec![]), q.atom("=>"), val],
    );
    let fun = q.node(term_kind("fun"), vec![q.atom("fun"), basic]);
    q.node(name(&["term_>>=_"]), vec![x, q.atom(">>="), fun])
}

/// The `stxCases` entry of a constructor: its name and
/// ``checkExpectedNumberOfArguments `c n args *> (args[i]! … >>= fun (v, e) => pure (c v*, expr))``.
fn ctor_case(
    m: &mut TermM<'_>,
    ty_prime: &Expr,
    eval_term_def: &Syntax,
    ctor: &Name,
) -> R<(LString, Syntax)> {
    let ct = crate::meta::infer_type::exports::infer_type_imp(
        m.inner_mut(),
        Expr::r#const(ctor.clone(), lean_types::List::nil()),
    )?;
    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
        m.inner_mut(),
        ct,
        lean_types::Option::none(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
    )?;
    let xs: Vec<Expr> = r.fst().iter().cloned().collect();
    // `useCtor` keeps string names only.
    let NameView::Str { str: ctor_s, .. } = ctor.view() else {
        unreachable!("useCtor keeps constructors with string names")
    };
    let ctor_s = ctor_s.clone();
    let mut vs = Vec::new();
    for _ in &xs {
        let n =
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), name(&["v"]))?;
        vs.push(
            slean_init::core_data::init::meta::defs::mk_ident(n)
                .raw()
                .clone(),
        );
    }
    let mut es = Vec::new();
    for _ in &xs {
        let n =
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut().inner_mut(), name(&["e"]))?;
        es.push(
            slean_init::core_data::init::meta::defs::mk_ident(n)
                .raw()
                .clone(),
        );
    }
    // `(Expr.const $(quote ctorName) [])`
    let q = crate::elab::syntax::term_quot(m);
    let expr_const = q.ident_pre(
        "Expr.const",
        name(&["Expr", "const"]),
        vec![
            decl(&["Lean", "Expr", "const"]),
            namespace(&["Lean", "Expr", "const"]),
        ],
    );
    let nil = q.node(
        name(&["term[_]"]),
        vec![q.atom("["), q.null(vec![]), q.atom("]")],
    );
    let mut expr = app(
        &q,
        expr_const,
        vec![crate::elab::quot::quote_name(ctor), nil],
    );
    // `es.foldlM (init := expr) fun expr e => `(Expr.app $expr $e)`
    for e in &es {
        let q = crate::elab::syntax::term_quot(m);
        let expr_app = q.ident_pre(
            "Expr.app",
            name(&["Expr", "app"]),
            vec![
                decl(&["Lean", "Expr", "app"]),
                namespace(&["Lean", "Expr", "app"]),
            ],
        );
        expr = app(&q, expr_app, vec![expr, e.clone()]);
    }
    // `(pure ($(mkCIdent ctorName) $vs*, $expr))`
    let q = crate::elab::syntax::term_quot(m);
    let pure = q.ident_pre("pure", name(&["pure"]), vec![decl(&["Pure", "pure"])]);
    let lp = q.node(
        term_kind("hygienicLParen"),
        vec![
            q.atom("("),
            q.node(name(&["hygieneInfo"]), vec![q.hygiene_ident(OPENS)]),
        ],
    );
    let ctor_app = app(
        &q,
        slean_init::core_data::init::meta::defs::mk_c_ident(ctor.clone())
            .raw()
            .clone(),
        vs.clone(),
    );
    let tuple = q.node(
        term_kind("tuple"),
        vec![
            lp,
            q.null(vec![ctor_app, q.atom(","), q.null(vec![expr])]),
            q.atom(")"),
        ],
    );
    let mut val = app(&q, pure, vec![tuple]);
    let mut rec_args = Vec::new();
    for x in &xs {
        let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), x.clone())?;
        let t = ::lean_obj::retype(crate::elab::term::term_elab_m::instantiate_mvars_spec(
            m, t,
        )?);
        rec_args.push(slean_leanobj::expr_eq::expr_eqv(&t, ty_prime));
    }
    // `foldrM` over `((range xs.size).zip recArgs).zip (vs.zip es)`.
    for idx in (0..xs.len()).rev() {
        let q = crate::elab::syntax::term_quot(m);
        let f = if rec_args[idx] {
            eval_term_def.clone()
        } else {
            q.ident_pre(
                "EvalTerm.evalTerm",
                name(&["EvalTerm", "evalTerm"]),
                vec![decl(&[
                    "Lean",
                    "Elab",
                    "ConfigEval",
                    "EvalTerm",
                    "evalTerm",
                ])],
            )
        };
        let x = app(&q, f, vec![args_get(&q, idx)]);
        val = bind_pair(&q, x, vs[idx].clone(), es[idx].clone(), val);
    }
    // `(checkExpectedNumberOfArguments $(quote ctorName) $(quote xs.size) args *> $val)`
    let q = crate::elab::syntax::term_quot(m);
    let check = q.ident_pre(
        "checkExpectedNumberOfArguments",
        name(&["checkExpectedNumberOfArguments"]),
        vec![decl(&[
            "Lean",
            "Elab",
            "ConfigEval",
            "EvalTerm",
            "checkExpectedNumberOfArguments",
        ])],
    );
    let call = app(
        &q,
        check,
        vec![
            crate::elab::quot::quote_name(ctor),
            crate::elab::quot::quote_nat(&lean_obj::Nat::small(xs.len())),
            q.ident("args"),
        ],
    );
    let val = q.node(name(&["term_*>_"]), vec![call, q.atom("*>"), val]);
    Ok((ctor_s, val))
}

/// `ensureEvalTerm`'s `mkCmd type'`: the `partial def …evalTerm` and the `instance`.
#[allow(clippy::too_many_arguments)]
fn ensure_eval_term_cmd(
    m: &mut TermM<'_>,
    vis_q: &lean_types::Option<lean_types::init::prelude::TSyntax>,
    kind: &lean_types::init::prelude::TSyntax,
    cmd_ref: &Syntax,
    type_ref: &Syntax,
    ty: &Expr,
    ty_prime: &Expr,
) -> R<Syntax> {
    use lean_types::lean::declaration::{ConstantValApi as _, InductiveValApi as _};
    let (vis_q, kind) = (vis_q.clone(), kind.clone());
    let (cmd_ref2, type_ref) = (cmd_ref.clone(), type_ref.clone());
    let (ty, ty_prime) = (ty.clone(), ty_prime.clone());
    crate::elab::term::term_elab_m::with_ref(m, cmd_ref, move |m| {
        let cmd_ref = cmd_ref2;
        let ival = super::derive_helpers::get_ind_type(m, &type_ref, &ty_prime)?;
        let ind_name = ival.to_constant_val().name().clone();
        let ind_type_ident = slean_init::core_data::init::meta::defs::mk_c_ident_from(
            &type_ref,
            ind_name.clone(),
            false,
        )
        .raw()
        .clone();
        let q = crate::elab::syntax::term_quot(m);
        let eval_term_pre = vec![
            decl(&["Lean", "Elab", "ConfigEval", "EvalTerm"]),
            namespace(&["Lean", "Elab", "ConfigEval", "EvalTerm"]),
        ];
        let inst_ty = app(
            &q,
            q.ident_pre("EvalTerm", name(&["EvalTerm"]), eval_term_pre.clone()),
            vec![ind_type_ident.clone()],
        );
        let inst_name = crate::elab::decl_name_gen::mk_base_name_with_suffix_prime(
            m,
            LString::new("inst"),
            lean_obj::LArray::from_vec(vec![]),
            inst_ty,
        )?;
        let eval_term_def = slean_init::core_data::init::meta::defs::mk_ident(
            slean_init::core_data::init::prelude::name_append(
                inst_name.clone(),
                name(&["evalTerm"]),
            ),
        )
        .raw()
        .clone();
        let mut cases = Vec::new();
        for ctor in ival.ctors().iter() {
            if super::derive_helpers::use_ctor(&ival, ctor) {
                cases.push(ctor_case(m, &ty_prime, &eval_term_def, ctor)?);
            }
        }
        let ctor_id = crate::elab::syntax::term_quot(m).ident("ctor");
        let q = crate::elab::syntax::term_quot(m);
        let on_fail = q.ident_pre(
            "throwUnsupportedSyntax",
            name(&["throwUnsupportedSyntax"]),
            vec![decl(&["Lean", "Elab", "throwUnsupportedSyntax"])],
        );
        let stx_matcher = super::util::make_string_matcher(m, &ctor_id, cases, &on_fail)?;
        let q = crate::elab::syntax::term_quot(m);
        let none = || q.null(vec![]);
        let vis = || match vis_q.get() {
            Some(v) => q.null(vec![v.raw().clone()]),
            None => q.null(vec![]),
        };
        // `$[$vis?:visibility]? partial def $evalTermDef : Term → TermElabM ($indTypeIdent × Expr) :=
        //    withSimpleEvalStx $(quote ival.name) fun ctor args => $stxMatcher`
        let partial = q.null(vec![
            q.node(command_kind("partial"), vec![q.atom("partial")]),
        ]);
        let mods = q.node(
            command_kind("declModifiers"),
            vec![none(), none(), vis(), none(), none(), none(), partial],
        );
        let no_info = lean_types::init::prelude::SourceInfo::none();
        let decl_id = Syntax::node(
            no_info.clone(),
            command_kind("declId"),
            lean_obj::LArray::from_vec(vec![
                eval_term_def.clone(),
                Syntax::node(
                    no_info,
                    crate::elab::quot::null_kind(),
                    lean_obj::LArray::from_vec(vec![]),
                ),
            ]),
        );
        let term_id = q.ident_pre(
            "Term",
            name(&["Term"]),
            vec![
                decl(&["Lean", "Syntax", "Term"]),
                namespace(&["Lean", "Elab", "Term"]),
            ],
        );
        let elab_m = q.ident_pre(
            "TermElabM",
            name(&["TermElabM"]),
            vec![
                decl(&["Lean", "Elab", "Term", "TermElabM"]),
                namespace(&["Lean", "Elab", "Term", "TermElabM"]),
            ],
        );
        let expr_id = q.ident_pre(
            "Expr",
            name(&["Expr"]),
            vec![decl(&["Lean", "Expr"]), namespace(&["Lean", "Expr"])],
        );
        let prod = q.node(
            name(&["term_×_"]),
            vec![ind_type_ident.clone(), q.atom("×"), expr_id],
        );
        let ret_ty = app(&q, elab_m, vec![q.paren(OPENS, prod)]);
        let arrow = q.node(term_kind("arrow"), vec![term_id, q.atom("→"), ret_ty]);
        let sig = q.node(
            command_kind("optDeclSig"),
            vec![
                none(),
                q.null(vec![
                    q.node(term_kind("typeSpec"), vec![q.atom(":"), arrow]),
                ]),
            ],
        );
        let with_simple = q.ident_pre(
            "withSimpleEvalStx",
            name(&["withSimpleEvalStx"]),
            vec![decl(&[
                "Lean",
                "Elab",
                "ConfigEval",
                "EvalTerm",
                "withSimpleEvalStx",
            ])],
        );
        let ind_name_q = crate::elab::quot::quote_name(&ind_name);
        let fun = q.node(
            term_kind("fun"),
            vec![
                q.atom("fun"),
                q.node(
                    term_kind("basicFun"),
                    vec![
                        q.null(vec![q.ident("ctor"), q.ident("args")]),
                        none(),
                        q.atom("=>"),
                        stx_matcher,
                    ],
                ),
            ],
        );
        let body = app(&q, with_simple, vec![ind_name_q.clone(), fun]);
        let suffix = q.node(
            name(&["Lean", "Parser", "Termination", "suffix"]),
            vec![none(), none()],
        );
        let val = q.node(
            command_kind("declValSimple"),
            vec![q.atom(":="), body, suffix, none()],
        );
        let def = q.node(
            command_kind("definition"),
            vec![q.atom("def"), decl_id, sig, val, none()],
        );
        let cmd1 = q.node(command_kind("declaration"), vec![mods, def]);
        // `$[$vis?:visibility]? $kind:attrKind instance%$cmdRef $instId:ident : EvalTerm $indTypeIdent where
        //    evalTerm := $evalTermDef
        //    typeExpr := Expr.const $(quote ival.name) []`
        let mods2 = q.node(
            command_kind("declModifiers"),
            vec![none(), none(), vis(), none(), none(), none(), none()],
        );
        let inst_tk = Syntax::atom(
            slean_init::core_data::init::prelude::source_info_from_ref(&cmd_ref, true),
            LString::new("instance"),
        );
        let inst_id = slean_init::core_data::init::meta::defs::mk_ident_from(
            &cmd_ref,
            inst_name,
            slean_leanobj::expr_eq::expr_eqv(&ty, &ty_prime),
        )
        .raw()
        .clone();
        let decl_id2 = q.null(vec![q.node(command_kind("declId"), vec![inst_id, none()])]);
        let decl_sig = q.node(
            command_kind("declSig"),
            vec![
                none(),
                q.node(
                    term_kind("typeSpec"),
                    vec![
                        q.atom(":"),
                        app(
                            &q,
                            q.ident_pre("EvalTerm", name(&["EvalTerm"]), eval_term_pre),
                            vec![ind_type_ident],
                        ),
                    ],
                ),
            ],
        );
        let field = |lhs: Syntax, val: Syntax| {
            q.node(
                term_kind("structInstField"),
                vec![
                    q.node(term_kind("structInstLVal"), vec![lhs, none()]),
                    q.null(vec![
                        none(),
                        none(),
                        q.node(
                            term_kind("structInstFieldDef"),
                            vec![q.atom(":="), none(), val],
                        ),
                    ]),
                ],
            )
        };
        let f1 = field(
            q.ident_pre(
                "evalTerm",
                name(&["evalTerm"]),
                vec![decl(&[
                    "Lean",
                    "Elab",
                    "ConfigEval",
                    "EvalTerm",
                    "evalTerm",
                ])],
            ),
            eval_term_def,
        );
        let expr_const = q.ident_pre(
            "Expr.const",
            name(&["Expr", "const"]),
            vec![
                decl(&["Lean", "Expr", "const"]),
                namespace(&["Lean", "Expr", "const"]),
            ],
        );
        let nil = q.node(name(&["term[_]"]), vec![q.atom("["), none(), q.atom("]")]);
        let f2 = field(
            q.ident_pre(
                "typeExpr",
                name(&["typeExpr"]),
                vec![decl(&[
                    "Lean",
                    "Elab",
                    "ConfigEval",
                    "EvalTerm",
                    "typeExpr",
                ])],
            ),
            app(&q, expr_const, vec![ind_name_q, nil]),
        );
        let fields = q.node(
            term_kind("structInstFields"),
            vec![q.null(vec![f1, none(), f2])],
        );
        let where_ = q.node(
            command_kind("whereStructInst"),
            vec![q.atom("where"), fields, none()],
        );
        let inst = q.node(
            command_kind("instance"),
            vec![
                kind.raw().clone(),
                inst_tk,
                none(),
                decl_id2,
                decl_sig,
                where_,
            ],
        );
        let cmd2 = q.node(command_kind("declaration"), vec![mods2, inst]);
        Ok(q.null(vec![cmd1, cmd2]))
    })
}

/// `ensureEvalTerm vis? kind cmdRef typeRef type`: derives the `EvalTerm` instances `type`
/// needs (`withClassInstDeps`), each a `partial def` evaluating constructor applications and its
/// `instance`.
#[lean_obj::lean_export("Lean.Elab.ConfigEval.ensureEvalTerm", boxed)]
pub fn ensure_eval_term(
    m: &mut lean_types::monad::CommandM<'_>,
    vis_q: lean_types::Option<lean_types::init::prelude::TSyntax>,
    kind: lean_types::init::prelude::TSyntax,
    cmd_ref: Syntax,
    type_ref: Syntax,
    ty: Expr,
) -> R<()> {
    use lean_obj::closure::Closure;
    use lean_types::monad::TermFamily;
    // The Lean values ride as the closures' fixed arguments (spec 003 FR13).
    let extra = Closure::from_monadic_fn_with::<TermFamily>(
        vec![type_ref.clone().into_obj()],
        1,
        |m, caps, args| {
            let t = Expr::from_obj(args.into_iter().next().expect("the type"));
            let tr = Syntax::from_obj(caps[0].clone());
            super::derive_helpers::extra_deps(m, &tr, &t)
                .map(|v| lean_obj::LArray::from_vec(v).into_obj())
                .map_err(|e| e.into_obj())
        },
    );
    let caps = vec![
        vis_q.into_obj(),
        kind.into_obj(),
        cmd_ref.into_obj(),
        type_ref.into_obj(),
        ty.clone().into_obj(),
    ];
    let mk = Closure::from_monadic_fn_with::<TermFamily>(caps, 1, |m, caps, args| {
        let t = Expr::from_obj(args.into_iter().next().expect("the type"));
        let vis_q =
            lean_types::Option::<lean_types::init::prelude::TSyntax>::from_obj(caps[0].clone());
        let kind = lean_types::init::prelude::TSyntax::from_obj(caps[1].clone());
        let cmd_ref = Syntax::from_obj(caps[2].clone());
        let type_ref = Syntax::from_obj(caps[3].clone());
        let ty2 = Expr::from_obj(caps[4].clone());
        ensure_eval_term_cmd(m, &vis_q, &kind, &cmd_ref, &type_ref, &ty2, &t)
            .map(|s| s.into_obj())
            .map_err(|e| e.into_obj())
    });
    with_class_inst_deps(
        m,
        name(&["Lean", "Elab", "ConfigEval", "EvalTerm"]),
        ty,
        extra.into_obj(),
        mk.into_obj(),
    )
    .map(|_| ())
}
