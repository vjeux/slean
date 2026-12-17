//! Port of Lean v4.36.0's `Lean.Elab.Deriving.ToExpr` (Lean/Elab/Deriving/ToExpr.lean): the
//! `ToExpr` deriving handler's code generation.
//!
//! `mkToExprInstanceHandler` (CommandElabM) included.

use super::util::{self as u, K_APP, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_EXPLICIT_BINDER, K_LET_DECL, K_LET_ID};
use super::util::{K_LET_ID_DECL, K_TERMINATION_SUFFIX, K_TYPE_SPEC};
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_ident};
use lean_obj::{LArray, LString, LeanStatic, Nat};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, SourceInfo, SourceInfoApi};
use lean_types::init::prelude::{Syntax, SyntaxApi};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::elab::deriving::util::{Context, ContextApi, Header, HeaderApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(crate::tactic::elab::deriving::dotted(&[$($p),*]));)*
        }
    };
}

names! {
    K_MATCH = ["Lean", "Parser", "Term", "match"];
    K_NULL = ["null"];
    K_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    K_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    K_HOLE = ["Lean", "Parser", "Term", "hole"];
    K_PROJ = ["Lean", "Parser", "Term", "proj"];
    K_LIST = ["term[_]"];
    K_EXPLICIT_UNIV = ["Lean", "Parser", "Term", "explicitUniv"];
    K_QUOTED_NAME = ["Lean", "Parser", "Term", "quotedName"];
    K_STRUCT_INST = ["Lean", "Parser", "Term", "structInst"];
    K_STRUCT_INST_FIELDS = ["Lean", "Parser", "Term", "structInstFields"];
    K_STRUCT_INST_FIELD = ["Lean", "Parser", "Term", "structInstField"];
    K_STRUCT_INST_LVAL = ["Lean", "Parser", "Term", "structInstLVal"];
    K_STRUCT_INST_FIELD_DEF = ["Lean", "Parser", "Term", "structInstFieldDef"];
    K_OPT_ELLIPSIS = ["Lean", "Parser", "Term", "optEllipsis"];
    K_INST_BINDER = ["Lean", "Parser", "Term", "instBinder"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    K_INSTANCE = ["Lean", "Parser", "Command", "instance"];
    K_DECL_SIG = ["Lean", "Parser", "Command", "declSig"];
    K_WHERE_STRUCT_INST = ["Lean", "Parser", "Command", "whereStructInst"];
    N_EXPR_APP = ["Expr", "app"];
    N_LEAN_EXPR_APP = ["Lean", "Expr", "app"];
    N_EXPR_CONST = ["Expr", "const"];
    N_LEAN_EXPR_CONST = ["Lean", "Expr", "const"];
    N_TO_LEVEL_FN_RAW = ["Lean", "toLevel"];
    N_TO_LEVEL_FN = ["Lean", "ToLevel", "toLevel"];
    N_TO_LEVEL = ["toLevel"];
    N_TO_TYPE_EXPR = ["toTypeExpr"];
    N_TO_TYPE_EXPR_FN = ["Lean", "ToExpr", "toTypeExpr"];
    N_TO_EXPR = ["toExpr"];
    N_TO_EXPR_FN = ["Lean", "ToExpr", "toExpr"];
    N_TO_EXPR_CLASS_RAW = ["ToExpr"];
    N_TO_EXPR_CLASS = ["Lean", "ToExpr"];
    NS_TO_EXPR = ["Lean", "Elab", "Deriving", "ToExpr"];
    N_TO_LEVEL_CLASS_RAW = ["ToLevel"];
    N_TO_LEVEL_CLASS = ["Lean", "ToLevel"];
    N_EXPR = ["Expr"];
    N_LEAN_EXPR = ["Lean", "Expr"];
    N_A = ["a"];
    N_INST = ["inst"];
    N_LOCALINST = ["localinst"];
    N_TRACE_TO_EXPR = ["Elab", "Deriving", "toExpr"];
}

fn mkq(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn sep_by(q: &Q, xs: Vec<Syntax>, sep: &str) -> Vec<Syntax> {
    let mut out = Vec::with_capacity(xs.len() * 2);
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push(q.atom(sep));
        }
        out.push(x);
    }
    out
}

fn app(q: &Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(&K_APP, vec![f, q.null(args)])
}

/// An identifier of the quotation with the given resolutions: the declaration, then namespaces.
fn qid_ns(
    q: &Q,
    raw: &str,
    n: &LeanStatic<Name>,
    full: &LeanStatic<Name>,
    nss: &[&LeanStatic<Name>],
) -> Syntax {
    let mut pre = vec![decl(full.get())];
    for ns in nss {
        pre.push(Preresolved::namespace(ns.get().clone()));
    }
    q.ident(raw, n.get(), pre)
}

fn to_type_expr(q: &Q, a: Syntax) -> Syntax {
    app(
        q,
        qid_ns(q, "toTypeExpr", &N_TO_TYPE_EXPR, &N_TO_TYPE_EXPR_FN, &[]),
        vec![a],
    )
}

fn to_expr(q: &Q, a: Syntax) -> Syntax {
    app(
        q,
        qid_ns(q, "toExpr", &N_TO_EXPR, &N_TO_EXPR_FN, &[]),
        vec![a],
    )
}

/// `ToExpr`, as the quotations here resolve it: the class, then the namespaces the module's opens
/// reach it through.
fn to_expr_class(q: &Q) -> Syntax {
    qid_ns(
        q,
        "ToExpr",
        &N_TO_EXPR_CLASS_RAW,
        &N_TO_EXPR_CLASS,
        &[
            &NS_TO_EXPR,
            &NS_TO_EXPR,
            &NS_TO_EXPR,
            &NS_TO_EXPR,
            &N_TO_EXPR_CLASS,
        ],
    )
}

/// `ToLevel.{u}`.
fn to_level_univ(q: &Q, u: &Name) -> Syntax {
    let cls = qid_ns(
        q,
        "ToLevel",
        &N_TO_LEVEL_CLASS_RAW,
        &N_TO_LEVEL_CLASS,
        &[&N_TO_LEVEL_CLASS, &N_TO_LEVEL_CLASS],
    );
    q.node(
        &K_EXPLICIT_UNIV,
        vec![cls, q.atom(".{"), q.null(vec![mk_ident(u)]), q.atom("}")],
    )
}

/// `quote n` for a `Name` (Init/Meta/Defs.lean's `Quote Name` instance).
fn quote_name(n: &Name) -> Syntax {
    match slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(
        lean_types::List::nil(),
        n.clone(),
    )
    .get()
    {
        Some(ss) => {
            let parts: Vec<String> = ss.iter().map(|s| s.as_str().to_string()).collect();
            let lit = format!("`{}", parts.join("."));
            let name_lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&lit),
                SourceInfo::none(),
            );
            Syntax::node(
                SourceInfo::none(),
                K_QUOTED_NAME.get().clone(),
                LArray::from_vec(vec![Syntax::from_obj(name_lit.into_obj())]),
            )
        }
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::quote_name_mk(n.clone()).into_obj(),
        ),
    }
}

fn hole(m: &MetaM<'_>) -> Syntax {
    let q = mkq(m);
    q.node(&K_HOLE, vec![q.atom("_")])
}

fn nat(n: &Nat) -> usize {
    crate::tactic::calls::nat_to_usize(n)
}

fn ctor_info(
    m: &mut MetaM<'_>,
    ctor_name: &Name,
) -> MetaResult<lean_types::lean::declaration::ConstructorVal> {
    let info = crate::env::environment::find_q(m.env(), ctor_name.clone(), false);
    match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
        _ => crate::tactic::meta::tactic::util::throw_error(
            m,
            crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(ctor_name.clone(), false),
                "` is not a constructor"
            ),
        ),
    }
}

fn level_param_names(ind_val: &InductiveVal) -> Vec<Name> {
    ind_val
        .to_constant_val()
        .level_params()
        .iter()
        .cloned()
        .collect()
}

/// `mkAppNTerm f args`: `Expr.app (… (Expr.app f a₁) …) aₙ`.
pub fn mk_app_n_term(m: &MetaM<'_>, f: Syntax, args: &[Syntax]) -> Syntax {
    let q = mkq(m);
    args.iter().fold(f, |a, b| {
        app(
            &q,
            qid_ns(
                &q,
                "Expr.app",
                &N_EXPR_APP,
                &N_LEAN_EXPR_APP,
                &[&N_LEAN_EXPR_APP, &N_LEAN_EXPR_APP],
            ),
            vec![a, b.clone()],
        )
    })
}

/// `updateIndType indVal t`: `@f args` (the output of `mkInductiveApp`) with the type's universe
/// parameters made explicit, `@f.{u, …} args`.
pub fn update_ind_type(
    m: &mut MetaM<'_>,
    ind_val: &InductiveVal,
    t: &Syntax,
) -> MetaResult<Syntax> {
    let levels: Vec<Syntax> = level_param_names(ind_val).iter().map(mk_ident).collect();
    let k_app = K_APP.get();
    let k_explicit = K_EXPLICIT.get();
    let is = |s: &Syntax, k: &Name, n: usize| crate::tactic::syntax::is_node_of(s, k, n);
    if is(t, k_app, 2) {
        let f_part = crate::tactic::syntax::arg(t, 0);
        if is(&f_part, k_explicit, 2) {
            let f = crate::tactic::syntax::arg(&f_part, 1);
            let args_node = crate::tactic::syntax::arg(t, 1);
            if slean_init::core_data::init::prelude::syntax_is_ident(&f)
                && null_args(&args_node).is_some()
            {
                let args: Vec<Syntax> = null_args(&args_node).unwrap_or_default();
                let q = mkq(m);
                let univ = q.node(
                    &K_EXPLICIT_UNIV,
                    vec![
                        f,
                        q.atom(".{"),
                        q.null(sep_by(&q, levels, ",")),
                        q.atom("}"),
                    ],
                );
                return Ok(app(&q, q.node(&K_EXPLICIT, vec![q.atom("@"), univ]), args));
            }
        }
    }
    crate::tactic::meta::tactic::util::throw_error(
        m,
        crate::tactic::calls::string_to_message_data(
            "(internal error) expecting output of `mkInductiveApp`",
        ),
    )
}

/// `Expr.const name [levels,*]`.
fn expr_const(q: &Q, name: &Name, levels: Vec<Syntax>) -> Syntax {
    let list = q.node(
        &K_LIST,
        vec![q.atom("["), q.null(sep_by(q, levels, ",")), q.atom("]")],
    );
    app(
        q,
        qid_ns(
            q,
            "Expr.const",
            &N_EXPR_CONST,
            &N_LEAN_EXPR_CONST,
            &[&N_LEAN_EXPR_CONST, &N_LEAN_EXPR_CONST],
        ),
        vec![quote_name(name), list],
    )
}

/// `mkToTypeExpr indVal argNames`: a term building the expression of the inductive type applied to
/// its arguments.
pub fn mk_to_type_expr(
    m: &mut MetaM<'_>,
    ind_val: &InductiveVal,
    arg_names: &[Name],
) -> MetaResult<Syntax> {
    let levels: Vec<Syntax> = {
        let q = mkq(m);
        level_param_names(ind_val)
            .iter()
            .map(|u| {
                q.node(
                    &K_EXPLICIT_UNIV,
                    vec![
                        qid_ns(&q, "Lean.toLevel", &N_TO_LEVEL_FN_RAW, &N_TO_LEVEL_FN, &[]),
                        q.atom(".{"),
                        q.null(vec![mk_ident(u)]),
                        q.atom("}"),
                    ],
                )
            })
            .collect()
    };
    let ind_name = ind_val.to_constant_val().name().clone();
    let ty = ind_val.to_constant_val().r#type().clone();
    let arg_names = arg_names.to_vec();
    m.forall_telescope_reducing(ty, false, false, move |m, xs, _| {
        let mut args = Vec::new();
        for (arg_name, x) in arg_names.iter().zip(xs.iter()) {
            let a = mk_ident(arg_name);
            let is_type = crate::meta::infer_type::exports::is_type(m, x.clone())?;
            let q = mkq(m);
            args.push(if is_type {
                to_type_expr(&q, a)
            } else {
                to_expr(&q, a)
            });
        }
        let q = mkq(m);
        let f = expr_const(&q, &ind_name, levels.clone());
        Ok(mk_app_n_term(m, f, &args))
    })
}

/// `mkToExprBody header indVal auxFunName levelInsts`: a `match` with an alternative per
/// constructor assembling its expression.
pub fn mk_to_expr_body(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
    level_insts: &[Syntax],
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let levels: Vec<Syntax> = {
        let q = mkq(m);
        level_insts
            .iter()
            .map(|inst| {
                q.node(
                    &K_PROJ,
                    vec![
                        inst.clone(),
                        q.atom("."),
                        qid_ns(&q, "toLevel", &N_TO_LEVEL, &N_TO_LEVEL_FN, &[]),
                    ],
                )
            })
            .collect()
    };
    let ind_name = ind_val.to_constant_val().name().clone();
    let num_indices = nat(ind_val.num_indices());
    let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
    let mut alts = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let num_params = nat(ci.num_params());
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let ctor_full = ci.to_constant_val().name().clone();
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            let mk_arg = |m: &mut MetaM<'_>, x: &Expr, a: &Syntax| -> MetaResult<Syntax> {
                let x_ty = m.infer_type(x.clone())?;
                let q = mkq(m);
                if matches!(x_ty.get_app_fn().view(), ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, &ind_name)) {
                    let mut args: Vec<Syntax> = level_insts.to_vec();
                    args.push(a.clone());
                    return Ok(app(&q, mk_ident(aux_fun_name), args));
                }
                if crate::meta::infer_type::exports::is_type(m, x.clone())? {
                    Ok(to_type_expr(&mkq(m), a.clone()))
                } else {
                    Ok(to_expr(&mkq(m), a.clone()))
                }
            };
            let mut ctor_args = Vec::new();
            let mut rhs_args = Vec::new();
            for i in 0..num_params {
                let a = mk_ident(&arg_names.get(i).cloned().unwrap_or_else(|| {
                    crate::tactic::calls::lean_panic("index out of bounds");
                    crate::tactic::names::anonymous()
                }));
                ctor_args.push(hole(m));
                let x = xs.get(i).cloned().unwrap_or_else(|| {
                    crate::tactic::calls::lean_panic("index out of bounds");
                    Expr::bvar(Nat::small(0))
                });
                rhs_args.push(mk_arg(m, &x, &a)?);
            }
            for i in 0..num_fields {
                let a = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), N_A.get().clone())?);
                ctor_args.push(a.clone());
                let x = xs.get(num_params + i).cloned().unwrap_or_else(|| {
                    crate::tactic::calls::lean_panic("index out of bounds");
                    Expr::bvar(Nat::small(0))
                });
                rhs_args.push(mk_arg(m, &x, &a)?);
            }
            let q = mkq(m);
            patterns.push(app(&q, q.node(&K_EXPLICIT, vec![q.atom("@"), mk_ident(ctor_name)]), ctor_args));
            let f = expr_const(&q, &ctor_full, levels.clone());
            let rhs = mk_app_n_term(m, f, &rhs_args);
            let q = mkq(m);
            let pats = sep_by(&q, patterns, ",");
            Ok(q.node(&K_MATCH_ALT, vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs]))
        })?;
        alts.push(alt);
    }
    let q = mkq(m);
    Ok(q.node(
        &K_MATCH,
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(sep_by(&q, discrs, ",")),
            q.atom("with"),
            q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
        ],
    ))
}

fn struct_field(q: &Q, lval: Syntax, val: Syntax) -> Syntax {
    q.node(
        &K_STRUCT_INST_FIELD,
        vec![
            q.node(&K_STRUCT_INST_LVAL, vec![lval, q.null(vec![])]),
            q.null(vec![
                q.null(vec![]),
                q.null(vec![]),
                q.node(
                    &K_STRUCT_INST_FIELD_DEF,
                    vec![q.atom(":="), q.null(vec![]), val],
                ),
            ]),
        ],
    )
}

/// `mkLocalInstanceLetDecls ctx argNames levelInsts`: a local `ToExpr` instance for each mutual
/// type (with its `toTypeExpr`).
pub fn mk_local_instance_let_decls(
    m: &mut MetaM<'_>,
    ctx: &Context,
    arg_names: &[Name],
    level_insts: &[Syntax],
) -> MetaResult<Vec<Syntax>> {
    let mut let_decls = Vec::new();
    let infos: Vec<InductiveVal> = ctx.type_infos().iter().cloned().collect();
    let aux_names: Vec<Name> = ctx.aux_fun_names().iter().cloned().collect();
    for (ind_val, aux_fun_name) in infos.iter().zip(aux_names.iter()) {
        let curr_arg_names = u::mk_induct_arg_names(m, ind_val)?;
        let num_params = nat(ind_val.num_params());
        let curr_indices: Vec<Name> = curr_arg_names.iter().skip(num_params).cloned().collect();
        let binders = u::mk_implicit_binders(m, &curr_indices);
        let mut arg_names_new: Vec<Name> = arg_names.iter().take(num_params).cloned().collect();
        arg_names_new.extend(curr_indices.iter().cloned());
        let ind_type = u::mk_inductive_app(m, ind_val, &arg_names_new);
        let inst_name =
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), N_LOCALINST.get().clone())?;
        let to_type_expr = mk_to_type_expr(m, ind_val, arg_names)?;
        let q = mkq(m);
        let mut aux_args = vec![];
        aux_args.extend(level_insts.iter().cloned());
        let to_expr_val = app(&q, mk_ident(aux_fun_name), aux_args);
        let inst = q.node(
            &K_STRUCT_INST,
            vec![
                q.atom("{"),
                q.null(vec![]),
                q.node(
                    &K_STRUCT_INST_FIELDS,
                    vec![q.null(vec![
                        struct_field(
                            &q,
                            qid_ns(&q, "toExpr", &N_TO_EXPR, &N_TO_EXPR_FN, &[]),
                            to_expr_val,
                        ),
                        q.atom(","),
                        struct_field(
                            &q,
                            qid_ns(&q, "toTypeExpr", &N_TO_TYPE_EXPR, &N_TO_TYPE_EXPR_FN, &[]),
                            to_type_expr,
                        ),
                    ])],
                ),
                q.node(&K_OPT_ELLIPSIS, vec![q.null(vec![])]),
                q.null(vec![]),
                q.atom("}"),
            ],
        );
        let ty = app(&q, to_expr_class(&q), vec![ind_type]);
        let_decls.push(q.node(
            &K_LET_DECL,
            vec![q.node(
                &K_LET_ID_DECL,
                vec![
                    q.node(&K_LET_ID, vec![mk_ident(&inst_name)]),
                    q.null(binders),
                    q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])]),
                    q.atom(":="),
                    inst,
                ],
            )],
        ));
    }
    Ok(let_decls)
}

/// `addLevels binder` in `mkAuxFunction`: `($a : $ty)` with `ty`'s universes made explicit.
fn add_levels(m: &mut MetaM<'_>, ind_val: &InductiveVal, binder: &Syntax) -> MetaResult<Syntax> {
    let is = |s: &Syntax, k: &Name, n: usize| crate::tactic::syntax::is_node_of(s, k, n);
    if is(binder, K_EXPLICIT_BINDER.get(), 5) {
        let ids = crate::tactic::syntax::arg(binder, 1);
        let ty_part = crate::tactic::syntax::arg(binder, 2);
        let dflt = crate::tactic::syntax::arg(binder, 3);
        if let (Some(ids), Some(ty_part), Some(dflt)) =
            (null_args(&ids), null_args(&ty_part), null_args(&dflt))
        {
            if !(ids.len() == 1 && ty_part.len() == 2 && dflt.is_empty()) {
                return crate::tactic::meta::tactic::util::throw_error(
                    m,
                    crate::tactic::calls::string_to_message_data(
                        "(internal error) expecting inst binder",
                    ),
                );
            }
            let a = ids[0].clone();
            let ty = ty_part[1].clone();
            let ty = update_ind_type(m, ind_val, &ty)?;
            let q = mkq(m);
            return Ok(q.node(
                &K_EXPLICIT_BINDER,
                vec![
                    q.atom("("),
                    q.null(vec![a]),
                    q.null(vec![q.atom(":"), ty]),
                    q.null(vec![]),
                    q.atom(")"),
                ],
            ));
        }
    }
    crate::tactic::meta::tactic::util::throw_error(
        m,
        crate::tactic::calls::string_to_message_data("(internal error) expecting inst binder"),
    )
}

/// `mkAuxFunction ctx i`: the `toExpr` function of the `i`th mutual type, with an explicit
/// `ToLevel` instance argument per universe parameter.
pub fn mk_aux_function(m: &mut MetaM<'_>, ctx: &Context, i: usize) -> MetaResult<Syntax> {
    let aux_fun_name = ctx.aux_fun_names().get(i).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let ind_val = ctx
        .type_infos()
        .get(i)
        .cloned()
        .expect("a mutual type of the context");
    let header = u::mk_header(m, N_TO_EXPR_CLASS.get(), 1, &ind_val)?;
    let mut to_level_insts = Vec::new();
    let mut level_binders = Vec::new();
    for lvl in level_param_names(&ind_val) {
        let inst = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
            m.inner_mut(),
            N_INST.get().clone(),
        )?);
        let q = mkq(m);
        level_binders.push(q.node(
            &K_EXPLICIT_BINDER,
            vec![
                q.atom("("),
                q.null(vec![inst.clone()]),
                q.null(vec![q.atom(":"), to_level_univ(&q, &lvl)]),
                q.null(vec![]),
                q.atom(")"),
            ],
        ));
        to_level_insts.push(inst);
    }
    let mut body = mk_to_expr_body(m, &header, &ind_val, &aux_fun_name, &to_level_insts)?;
    if ctx.use_partial() {
        let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
        let let_decls = mk_local_instance_let_decls(m, ctx, &arg_names, &to_level_insts)?;
        body = u::mk_let(m, &let_decls, body);
    }
    let header_binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let last = header_binders.last().cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("back! of an empty array");
        Syntax::missing()
    });
    let mut binders: Vec<Syntax> =
        header_binders[..header_binders.len().saturating_sub(1)].to_vec();
    binders.extend(level_binders);
    binders.push(add_levels(m, &ind_val, &last)?);
    let q = mkq(m);
    let mut modifiers: Vec<Syntax> = (0..6).map(|_| q.null(vec![])).collect();
    modifiers.push(if ctx.use_partial() {
        q.null(vec![q.node(&K_PARTIAL, vec![q.atom("partial")])])
    } else {
        q.null(vec![])
    });
    let expr_ty = qid_ns(
        &q,
        "Expr",
        &N_EXPR,
        &N_LEAN_EXPR,
        &[&N_LEAN_EXPR, &N_LEAN_EXPR],
    );
    Ok(q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, modifiers),
            q.node(
                &K_DEFINITION,
                vec![
                    q.atom("def"),
                    q.node(&K_DECL_ID, vec![mk_ident(&aux_fun_name), q.null(vec![])]),
                    q.node(
                        &K_OPT_DECL_SIG,
                        vec![
                            q.null(binders),
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), expr_ty])]),
                        ],
                    ),
                    q.node(
                        &K_DECL_VAL_SIMPLE,
                        vec![
                            q.atom(":="),
                            body,
                            q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                            q.null(vec![]),
                        ],
                    ),
                    q.null(vec![]),
                ],
            ),
        ],
    ))
}

/// `mkAuxFunctions ctx`: the functions in a `mutual` block.
pub fn mk_aux_functions(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let n = ctx.type_infos().iter().count();
    let mut aux_defs = Vec::with_capacity(n);
    for i in 0..n {
        aux_defs.push(mk_aux_function(m, ctx, i)?);
    }
    let q = mkq(m);
    Ok(q.node(
        &K_MUTUAL,
        vec![q.atom("mutual"), q.null(aux_defs), q.atom("end")],
    ))
}

/// `mkInstanceCmds ctx typeNames`: the `ToExpr` instances.
pub fn mk_instance_cmds(
    t: &mut TermM<'_>,
    ctx: &Context,
    type_names: &[Name],
) -> MetaResult<Vec<Syntax>> {
    let mut instances = Vec::new();
    let infos: Vec<InductiveVal> = ctx.type_infos().iter().cloned().collect();
    let aux_names: Vec<Name> = ctx.aux_fun_names().iter().cloned().collect();
    for (ind_val, aux_fun_name) in infos.iter().zip(aux_names.iter()) {
        let ind_name = ind_val.to_constant_val().name().clone();
        if !type_names
            .iter()
            .any(|n| crate::tactic::calls::name_beq(n, &ind_name))
        {
            continue;
        }
        let m: &mut MetaM<'_> = t.inner_mut();
        let arg_names = u::mk_induct_arg_names(m, ind_val)?;
        let mut binders = u::mk_implicit_binders(m, &arg_names);
        binders.extend(u::mk_inst_implicit_binders(
            m,
            N_TO_EXPR_CLASS.get(),
            ind_val,
            &arg_names,
        )?);
        let mut to_level_insts = Vec::new();
        for lvl in level_param_names(ind_val) {
            let inst = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
                m.inner_mut(),
                N_INST.get().clone(),
            )?);
            let q = mkq(m);
            binders.push(q.node(
                &K_INST_BINDER,
                vec![
                    q.atom("["),
                    q.null(vec![inst.clone(), q.atom(":")]),
                    to_level_univ(&q, &lvl),
                    q.atom("]"),
                ],
            ));
            to_level_insts.push(inst);
        }
        let ind_app = u::mk_inductive_app(m, ind_val, &arg_names);
        let ind_type = update_ind_type(m, ind_val, &ind_app)?;
        let to_type_expr = mk_to_type_expr(m, ind_val, &arg_names)?;
        let inst_name = u::mk_inst_name(t, N_TO_EXPR_CLASS.get(), &ind_name)?;
        let m: &mut MetaM<'_> = t.inner_mut();
        let q = mkq(m);
        let to_expr_val = app(&q, mk_ident(aux_fun_name), to_level_insts.clone());
        let fields = q.node(
            &K_STRUCT_INST_FIELDS,
            vec![q.null(vec![
                struct_field(
                    &q,
                    qid_ns(&q, "toExpr", &N_TO_EXPR, &N_TO_EXPR_FN, &[]),
                    to_expr_val,
                ),
                q.null(vec![]),
                struct_field(
                    &q,
                    qid_ns(&q, "toTypeExpr", &N_TO_TYPE_EXPR, &N_TO_TYPE_EXPR_FN, &[]),
                    to_type_expr,
                ),
            ])],
        );
        let ty = app(&q, to_expr_class(&q), vec![ind_type]);
        instances.push(q.node(
            &K_DECLARATION,
            vec![
                q.node(&K_DECL_MODIFIERS, (0..7).map(|_| q.null(vec![])).collect()),
                q.node(
                    &K_INSTANCE,
                    vec![
                        q.node(&super::util::K_ATTR_KIND, vec![q.null(vec![])]),
                        q.atom("instance"),
                        q.null(vec![]),
                        q.null(vec![
                            q.node(&K_DECL_ID, vec![mk_ident(&inst_name), q.null(vec![])]),
                        ]),
                        q.node(
                            &K_DECL_SIG,
                            vec![q.null(binders), q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])],
                        ),
                        q.node(
                            &K_WHERE_STRUCT_INST,
                            vec![q.atom("where"), fields, q.null(vec![])],
                        ),
                    ],
                ),
            ],
        ));
    }
    Ok(instances)
}

/// `mkToExprInstanceCmds declNames`: the functions and the instances.
pub fn mk_to_expr_instance_cmds(t: &mut TermM<'_>, decl_names: &[Name]) -> MetaResult<Vec<Syntax>> {
    let first = decl_names.first().cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let ctx = u::mk_context(t, N_TO_EXPR_CLASS.get(), "toExpr", &first, true)?;
    let mut cmds = vec![mk_aux_functions(t.inner_mut(), &ctx)?];
    cmds.extend(mk_instance_cmds(t, &ctx, decl_names)?);
    super::refl_beq::trace_cmds(t.inner_mut(), N_TRACE_TO_EXPR.get(), &cmds)?;
    Ok(cmds)
}

/// The arguments of a null node (`none` for any other syntax).
fn null_args(s: &Syntax) -> Option<Vec<Syntax>> {
    if crate::tactic::syntax::is_node_of(
        s,
        K_NULL.get(),
        crate::tactic::syntax::args(s).iter().count(),
    ) {
        Some(crate::tactic::syntax::args(s).iter().cloned().collect())
    } else {
        None
    }
}

/// `mkToExprInstanceHandler declNames` (private): for inductive types only (and at least one),
/// the commands of `mkToExprInstanceCmds` built in a fresh macro scope (`liftTermElabM`) and
/// elaborated as one null node with `autoImplicit` on (`withScope`), for universe levels.
pub fn mk_to_expr_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::elab::command::{ContextApi as _, StateApi as _};
    if !(super::util::cmd::all_inductive(c, decl_names) && !decl_names.is_empty()) {
        return Ok(false);
    }
    // `withFreshMacroScope <| liftTermElabM <| mkToExprInstanceCmds declNames`
    let fresh = c.with_state(|s| s.next_macro_scope().clone());
    let next = fresh.add(&Nat::small(1));
    c.state().update(|s| s.with_next_macro_scope(next));
    let ctx = c.ctx().clone().with_curr_macro_scope(fresh);
    let names = LArray::from_vec(decl_names.to_vec());
    let cmds = c.with_ctx(&ctx, |c| {
        super::util::cmd::lift_term(c, vec![names.into_obj()], |t, caps| {
            let names: Vec<Name> = LArray::<Name>::cast_ref(&caps[0]).iter().cloned().collect();
            Ok(LArray::from_vec(mk_to_expr_instance_cmds(t, &names)?))
        })
    })?;
    let stx = slean_init::core_data::init::prelude::mk_null_node(cmds);
    // `withScope (fun scope => { scope with opts := autoImplicit.set scope.opts true })`
    let scopes = c.with_state(|s| s.scopes().clone());
    let lean_types::containers::ListView::Cons { head: h, tail: t } = scopes.view() else {
        crate::elab::command::elab_command(c, stx)?;
        return Ok(true);
    };
    let opts = crate::data::data::options::set_bool(
        h.opts().clone(),
        crate::tactic::elab::deriving::dotted(&["autoImplicit"]),
        true,
    );
    let h2 = h.clone().with_opts(opts);
    let (h, t) = (h.clone(), t.clone());
    c.state()
        .update(|s| s.with_scopes(lean_types::List::cons(h2, t.clone())));
    let r = crate::elab::command::elab_command(c, stx);
    c.state()
        .update(|s| s.with_scopes(lean_types::List::cons(h, t)));
    r?;
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    fn syntaxes(a: LArray<lean_types::init::prelude::TSyntax>) -> Vec<Syntax> {
        a.iter()
            .map(|s| Syntax::from_obj(s.clone().into_obj()))
            .collect()
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkAppNTerm",
        boxed
    )]
    pub fn mk_app_n_term(
        m: &mut MetaM<'_>,
        f: lean_types::init::prelude::TSyntax,
        args: &LArray<lean_types::init::prelude::TSyntax>,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_app_n_term(
            m,
            Syntax::from_obj(f.into_obj()),
            &syntaxes(args.clone()),
        )))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.updateIndType",
        boxed
    )]
    pub fn update_ind_type(
        t: &mut TermM<'_>,
        ind_val: InductiveVal,
        ty: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::update_ind_type(
            meta(t),
            &ind_val,
            &Syntax::from_obj(ty.into_obj()),
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkToTypeExpr",
        boxed
    )]
    pub fn mk_to_type_expr(
        t: &mut TermM<'_>,
        ind_val: InductiveVal,
        arg_names: LArray<Name>,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let names: Vec<Name> = arg_names.iter().cloned().collect();
        Ok(tstx(super::mk_to_type_expr(meta(t), &ind_val, &names)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkToExprBody",
        boxed
    )]
    pub fn mk_to_expr_body(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
        level_insts: LArray<lean_types::init::prelude::TSyntax>,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_to_expr_body(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
            &syntaxes(level_insts),
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkLocalInstanceLetDecls",
        boxed
    )]
    pub fn mk_local_instance_let_decls(
        t: &mut TermM<'_>,
        ctx: Context,
        arg_names: LArray<Name>,
        level_insts: &LArray<lean_types::init::prelude::TSyntax>,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = arg_names.iter().cloned().collect();
        let r = super::mk_local_instance_let_decls(
            meta(t),
            &ctx,
            &names,
            &syntaxes(level_insts.clone()),
        )?;
        Ok(LArray::from_vec(r.into_iter().map(tstx).collect()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkAuxFunction",
        boxed
    )]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_function(meta(t), &ctx, nat(i))?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkAuxFunctions",
        boxed
    )]
    pub fn mk_aux_functions(t: &mut TermM<'_>, ctx: Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_aux_functions(meta(t), &ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkInstanceCmds",
        boxed
    )]
    pub fn mk_instance_cmds(
        t: &mut TermM<'_>,
        ctx: Context,
        type_names: &LArray<Name>,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = type_names.iter().cloned().collect();
        Ok(LArray::from_vec(
            super::mk_instance_cmds(t, &ctx, &names)?
                .into_iter()
                .map(tstx)
                .collect(),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkToExprInstanceCmds",
        boxed
    )]
    pub fn mk_to_expr_instance_cmds(
        t: &mut TermM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        Ok(LArray::from_vec(super::mk_to_expr_instance_cmds(
            t, &names,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ToExpr.0.Lean.Elab.Deriving.ToExpr.mkToExprInstanceHandler",
        boxed
    )]
    pub fn mk_to_expr_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_to_expr_instance_handler(c, &names)
    }
}
