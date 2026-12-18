//! Port of Lean v4.37.0's `Lean.Elab.Deriving.Repr` (Lean/Elab/Deriving/Repr.lean): the `Repr`
//! deriving handler's code generation.
//!
//! Not ported yet (the compiled original runs): `mkReprInstanceHandler` (CommandElabM).

use super::util::K_TYPE_SPEC;
use super::util::{self as u, K_APP, K_ATTR_KIND, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_EXPLICIT_BINDER, K_TERMINATION_SUFFIX};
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
    K_MATCH_ALTS = ["Lean", "Parser", "Term", "matchAlts"];
    K_MATCH_ALT = ["Lean", "Parser", "Term", "matchAlt"];
    K_HOLE = ["Lean", "Parser", "Term", "hole"];
    K_APPEND = ["term_++_"];
    K_GE = ["term_≥_"];
    K_IF = ["termIfThenElse"];
    K_MAX_PREC = ["termMax_prec"];
    K_STR = ["str"];
    K_NUM = ["num"];
    K_PROJ = ["Lean", "Parser", "Term", "proj"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_ATTRIBUTES = ["Lean", "Parser", "Term", "attributes"];
    K_ATTR_INSTANCE = ["Lean", "Parser", "Term", "attrInstance"];
    K_ATTR_SIMPLE = ["Lean", "Parser", "Attr", "simple"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    N_PREC = ["prec"];
    N_NAT = ["Nat"];
    N_LEAN_NAT = ["Lean", "Nat"];
    N_FORMAT_NIL = ["Format", "nil"];
    N_STD_FORMAT_NIL = ["Std", "Format", "nil"];
    N_FORMAT_LINE = ["Format", "line"];
    N_STD_FORMAT_LINE = ["Std", "Format", "line"];
    N_FORMAT_GROUP = ["Format", "group"];
    N_STD_FORMAT_GROUP = ["Std", "Format", "group"];
    N_FORMAT_NEST = ["Format", "nest"];
    N_STD_FORMAT_NEST = ["Std", "Format", "nest"];
    N_FORMAT_BRACKET = ["Format", "bracket"];
    N_STD_FORMAT_BRACKET = ["Std", "Format", "bracket"];
    N_FORMAT_TEXT = ["Format", "text"];
    N_STD_FORMAT_TEXT = ["Std", "Format", "text"];
    N_REPR = ["repr"];
    N_REPR_ARG = ["reprArg"];
    N_ADD_APP_PAREN = ["Repr", "addAppParen"];
    N_FORMAT = ["Format"];
    N_STD_FORMAT = ["Std", "Format"];
    N_NO_EXPOSE = ["no_expose"];
    N_A = ["a"];
    N_REPR_CLASS = ["Repr"];
    NS_REPR = ["Lean", "Elab", "Deriving", "Repr"];
    NS_STD = ["Std"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    N_TRACE_REPR = ["Elab", "Deriving", "repr"];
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

/// An identifier of the quotation that resolved to `full` (and, with `ns`, to the namespace of
/// the same name).
fn qid(q: &Q, raw: &str, n: &LeanStatic<Name>, full: &LeanStatic<Name>, ns: bool) -> Syntax {
    let mut pre = vec![decl(full.get())];
    if ns {
        pre.push(Preresolved::namespace(full.get().clone()));
    }
    q.ident(raw, n.get(), pre)
}

fn paren(q: &Q, inner: Syntax) -> Syntax {
    let lparen = q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_REPR.get().clone(),
                    NS_STD.get().clone(),
                    NS_META.get().clone(),
                    NS_PARSER_TERM.get().clone(),
                ],
            ),
        ],
    );
    q.node(&K_PAREN, vec![lparen, inner, q.atom(")")])
}

fn append(q: &Q, a: Syntax, b: Syntax) -> Syntax {
    q.node(&K_APPEND, vec![a, q.atom("++"), b])
}

/// A string literal written in the quotation (its atom is the literal's source text).
fn qstr(q: &Q, src: &str) -> Syntax {
    q.node(&K_STR, vec![q.atom(src)])
}

/// `Syntax.mkStrLit s`: a string literal without source info.
fn mk_str_lit(s: &str) -> Syntax {
    let quoted = slean_init::core_data::init::data::repr::string_quote(LString::new(s));
    let info = SourceInfo::none();
    Syntax::node(
        info.clone(),
        K_STR.get().clone(),
        LArray::from_vec(vec![Syntax::atom(info, quoted)]),
    )
}

/// `Syntax.mkNumLit s`: a numeric literal without source info.
fn mk_num_lit(s: &str) -> Syntax {
    let info = SourceInfo::none();
    Syntax::node(
        info.clone(),
        K_NUM.get().clone(),
        LArray::from_vec(vec![Syntax::atom(info, LString::new(s))]),
    )
}

fn format_line(q: &Q) -> Syntax {
    qid(q, "Format.line", &N_FORMAT_LINE, &N_STD_FORMAT_LINE, true)
}

fn max_prec(q: &Q) -> Syntax {
    q.node(&K_MAX_PREC, vec![q.atom("max_prec")])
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

/// `isType x <||> isProof x`.
fn is_type_or_proof(m: &mut MetaM<'_>, x: &Expr) -> MetaResult<bool> {
    Ok(crate::meta::infer_type::exports::is_type(m, x.clone())?
        || crate::meta::infer_type::exports::is_proof(m, x.clone())?)
}

/// `mkReprHeader indVal`: `mkHeader` with a `(prec : Nat)` binder.
pub fn mk_repr_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    let header = u::mk_header(m, N_REPR_CLASS.get(), 1, ind_val)?;
    let q = mkq(m);
    let prec = q.node(
        &K_EXPLICIT_BINDER,
        vec![
            q.atom("("),
            q.null(vec![q.ident("prec", N_PREC.get(), vec![])]),
            q.null(vec![q.atom(":"), qid(&q, "Nat", &N_NAT, &N_NAT, false)]),
            q.null(vec![]),
            q.atom(")"),
        ],
    );
    // `Nat`'s second resolution is the namespace `Lean.Nat`.
    let _ = &N_LEAN_NAT;
    let prec = fix_nat(&q, prec);
    let binders = header
        .binders()
        .clone()
        .push(lean_types::init::prelude::TSyntax::from_obj(
            lean_obj::Value::into_obj(prec),
        ));
    Ok(header.with_binders(binders))
}

/// The `(prec : Nat)` binder with `Nat`'s full preresolution (`decl Nat`, `namespace Lean.Nat`).
fn fix_nat(q: &Q, _binder: Syntax) -> Syntax {
    let nat = q.ident(
        "Nat",
        N_NAT.get(),
        vec![
            decl(N_NAT.get()),
            Preresolved::namespace(N_LEAN_NAT.get().clone()),
        ],
    );
    q.node(
        &K_EXPLICIT_BINDER,
        vec![
            q.atom("("),
            q.null(vec![q.ident("prec", N_PREC.get(), vec![])]),
            q.null(vec![q.atom(":"), nat]),
            q.null(vec![]),
            q.atom(")"),
        ],
    )
}

/// `mkBodyForStruct header indVal`: `Format.bracket "{ " (field := value, …) " }"`.
pub fn mk_body_for_struct(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let ctor_name = ind_val.ctors().iter().next().cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic(
            "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
        );
        crate::tactic::names::anonymous()
    });
    let ctor_val = ctor_info(m, &ctor_name)?;
    let ind_name = ind_val.to_constant_val().name().clone();
    let field_names: Vec<Name> = crate::env::structure::get_structure_fields(m.env(), ind_name)
        .iter()
        .cloned()
        .collect();
    let num_params = nat(ind_val.num_params());
    let target = mk_ident(&header.target_names().get(0).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    }));
    let ty = ctor_val.to_constant_val().r#type().clone();
    m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
        let mut fields = {
            let q = mkq(m);
            qid(&q, "Format.nil", &N_FORMAT_NIL, &N_STD_FORMAT_NIL, true)
        };
        if xs.len() != num_params + field_names.len() {
            return crate::tactic::meta::tactic::util::throw_error(
                m,
                crate::tactic::calls::string_to_message_data(
                    "`deriving Repr` failed, unexpected number of fields in structure",
                ),
            );
        }
        for (i, field_name) in field_names.iter().enumerate() {
            let name_str = slean_init::core_data::init::data::to_string::name::name_to_string(
                field_name.clone(),
                true,
            );
            let field_name_lit = mk_str_lit(name_str.as_str());
            let x = xs[num_params + i].clone();
            if i != 0 {
                let q = mkq(m);
                fields = append(&q, append(&q, fields, qstr(&q, "\",\"")), format_line(&q));
            }
            if is_type_or_proof(m, &x)? {
                let q = mkq(m);
                fields = append(
                    &q,
                    append(&q, append(&q, fields, field_name_lit), qstr(&q, "\" := \"")),
                    qstr(&q, "\"_\""),
                );
            } else {
                let indent = mk_num_lit(&(name_str.as_str().chars().count() + 4).to_string());
                let q = mkq(m);
                let proj = q.node(
                    &K_PROJ,
                    vec![target.clone(), q.atom("."), mk_ident(field_name)],
                );
                let repr = q.node(
                    &K_APP,
                    vec![
                        qid(&q, "repr", &N_REPR, &N_REPR, false),
                        q.null(vec![paren(&q, proj)]),
                    ],
                );
                let nest = q.node(
                    &K_APP,
                    vec![
                        qid(&q, "Format.nest", &N_FORMAT_NEST, &N_STD_FORMAT_NEST, true),
                        q.null(vec![indent, paren(&q, repr)]),
                    ],
                );
                let group = q.node(
                    &K_APP,
                    vec![
                        qid(
                            &q,
                            "Format.group",
                            &N_FORMAT_GROUP,
                            &N_STD_FORMAT_GROUP,
                            true,
                        ),
                        q.null(vec![paren(&q, nest)]),
                    ],
                );
                fields = append(
                    &q,
                    append(&q, append(&q, fields, field_name_lit), qstr(&q, "\" := \"")),
                    paren(&q, group),
                );
            }
        }
        let q = mkq(m);
        Ok(q.node(
            &K_APP,
            vec![
                qid(
                    &q,
                    "Format.bracket",
                    &N_FORMAT_BRACKET,
                    &N_STD_FORMAT_BRACKET,
                    false,
                ),
                q.null(vec![qstr(&q, "\"{ \""), fields, qstr(&q, "\" }\"")]),
            ],
        ))
    })
}

/// `mkBodyForInduct.mkAlts`: an alternative per constructor printing it applied to its explicit
/// arguments.
fn mk_alts(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Vec<Syntax>> {
    let ind_name = ind_val.to_constant_val().name().clone();
    let num_params = nat(ind_val.num_params());
    let num_indices = nat(ind_val.num_indices());
    let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
    let mut alts = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let ty = ci.to_constant_val().r#type().clone();
        let ctor_str = slean_init::core_data::init::data::to_string::name::name_to_string(
            ci.to_constant_val().name().clone(),
            true,
        );
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            let mut ctor_args = Vec::new();
            let mut rhs = {
                let q = mkq(m);
                q.node(
                    &K_APP,
                    vec![
                        qid(&q, "Format.text", &N_FORMAT_TEXT, &N_STD_FORMAT_TEXT, true),
                        q.null(vec![mk_str_lit(ctor_str.as_str())]),
                    ],
                )
            };
            for (i, x) in xs.iter().enumerate() {
                let a = if i < num_params {
                    mk_ident(&arg_names.get(i).cloned().unwrap_or_else(|| {
                        crate::tactic::calls::lean_panic("index out of bounds");
                        crate::tactic::names::anonymous()
                    }))
                } else {
                    mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), N_A.get().clone())?)
                };
                if i < num_params {
                    ctor_args.push(hole(m));
                } else {
                    ctor_args.push(a.clone());
                }
                let decl = m.get_fvar_local_decl(x)?;
                let bi = crate::data::vocab::local_context::binder_info(&decl);
                if bi == lean_types::lean::expr::BinderInfo::Default {
                    let x_ty = m.infer_type(x.clone())?;
                    let q = mkq(m);
                    let is_rec = matches!(
                        x_ty.get_app_fn().view(),
                        ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, &ind_name)
                    );
                    if is_rec {
                        let call = q.node(&K_APP, vec![mk_ident(aux_fun_name), q.null(vec![a.clone(), max_prec(&q)])]);
                        rhs = append(&q, append(&q, rhs, format_line(&q)), call);
                    } else if is_type_or_proof(m, x)? {
                        let q = mkq(m);
                        rhs = append(&q, append(&q, rhs, format_line(&q)), qstr(&q, "\"_\""));
                    } else {
                        let q = mkq(m);
                        let arg = q.node(
                            &K_APP,
                            vec![qid(&q, "reprArg", &N_REPR_ARG, &N_REPR_ARG, false), q.null(vec![a.clone()])],
                        );
                        rhs = append(&q, append(&q, rhs, format_line(&q)), arg);
                    }
                }
            }
            let q = mkq(m);
            patterns.push(q.node(
                &K_APP,
                vec![q.node(&K_EXPLICIT, vec![q.atom("@"), mk_ident(ctor_name)]), q.null(ctor_args)],
            ));
            let pats = sep_by(&q, patterns, ",");
            let prec = || q.ident("prec", N_PREC.get(), vec![]);
            let cond = q.node(
                &K_IF,
                vec![
                    q.atom("if"),
                    q.node(&K_GE, vec![prec(), q.atom(">="), max_prec(&q)]),
                    q.atom("then"),
                    q.node(&K_NUM, vec![q.atom("1")]),
                    q.atom("else"),
                    q.node(&K_NUM, vec![q.atom("2")]),
                ],
            );
            let nest = q.node(
                &K_APP,
                vec![
                    qid(&q, "Format.nest", &N_FORMAT_NEST, &N_STD_FORMAT_NEST, true),
                    q.null(vec![paren(&q, cond), paren(&q, rhs)]),
                ],
            );
            let group = q.node(
                &K_APP,
                vec![
                    qid(&q, "Format.group", &N_FORMAT_GROUP, &N_STD_FORMAT_GROUP, true),
                    q.null(vec![paren(&q, nest)]),
                ],
            );
            let body = q.node(
                &K_APP,
                vec![
                    qid(&q, "Repr.addAppParen", &N_ADD_APP_PAREN, &N_ADD_APP_PAREN, false),
                    q.null(vec![paren(&q, group), prec()]),
                ],
            );
            Ok(q.node(&K_MATCH_ALT, vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), body]))
        })?;
        alts.push(alt);
    }
    Ok(alts)
}

/// `mkBodyForInduct header indVal auxFunName`: a `match` on the targets.
pub fn mk_body_for_induct(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let alts = mk_alts(m, header, ind_val, aux_fun_name)?;
    let q = mkq(m);
    let discrs = sep_by(&q, discrs, ",");
    Ok(q.node(
        &K_MATCH,
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(discrs),
            q.atom("with"),
            q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
        ],
    ))
}

/// `mkBody header indVal auxFunName`.
pub fn mk_body(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Syntax> {
    let ind_name = ind_val.to_constant_val().name().clone();
    if crate::env::structure::is_structure(m.env(), ind_name) {
        mk_body_for_struct(m, header, ind_val)
    } else {
        mk_body_for_induct(m, header, ind_val, aux_fun_name)
    }
}

/// `mkAuxFunction ctx i`: the `repr` function of the `i`th mutual type.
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
    let header = mk_repr_header(m, &ind_val)?;
    let mut body = mk_body(m, &header, &ind_val, &aux_fun_name)?;
    if ctx.use_partial() {
        let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
        let let_decls = u::mk_local_instance_let_decls(m, ctx, N_REPR_CLASS.get(), &arg_names)?;
        body = u::mk_let(m, &let_decls, body);
    }
    let binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(lean_obj::Value::into_obj(b.clone())))
        .collect();
    let q = mkq(m);
    let attr = q.node(
        &K_ATTR_INSTANCE,
        vec![
            q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
            q.node(
                &K_ATTR_SIMPLE,
                vec![
                    q.ident("no_expose", N_NO_EXPOSE.get(), vec![]),
                    q.null(vec![]),
                ],
            ),
        ],
    );
    let mut modifiers = vec![
        q.null(vec![]),
        q.null(vec![q.node(
            &K_ATTRIBUTES,
            vec![q.atom("@["), q.null(vec![attr]), q.atom("]")],
        )]),
    ];
    modifiers.extend((0..4).map(|_| q.null(vec![])));
    modifiers.push(if ctx.use_partial() {
        q.null(vec![q.node(&K_PARTIAL, vec![q.atom("partial")])])
    } else {
        q.null(vec![])
    });
    let format = qid(&q, "Format", &N_FORMAT, &N_STD_FORMAT, true);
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
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), format])]),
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

/// `mkMutualBlock ctx`.
pub fn mk_mutual_block(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<Syntax> {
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

/// `mkReprInstanceCmds declNames`: one block of `repr` functions for the mutual block of
/// `declNames`, and an instance for each.
pub fn mk_repr_instance_cmds(t: &mut TermM<'_>, decl_names: &[Name]) -> MetaResult<Vec<Syntax>> {
    let first = match decl_names.first() {
        Some(n) => n.clone(),
        None => {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        }
    };
    let ctx = u::mk_context(t, N_REPR_CLASS.get(), "repr", &first, true)?;
    let mut cmds = vec![mk_mutual_block(t.inner_mut(), &ctx)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        &ctx,
        N_REPR_CLASS.get(),
        decl_names,
        true,
    )?);
    super::refl_beq::trace_cmds(t.inner_mut(), N_TRACE_REPR.get(), &cmds)?;
    Ok(cmds)
}

/// `mkReprInstanceHandler declNames`.
pub fn mk_repr_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    super::util::cmd::derive_blocks(c, decl_names, mk_repr_instance_cmds)?;
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkReprInstanceHandler", boxed)]
    pub fn mk_repr_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_repr_instance_handler(c, &names)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(s))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkReprHeader", boxed)]
    pub fn mk_repr_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_repr_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkBodyForStruct", boxed)]
    pub fn mk_body_for_struct(
        t: &mut TermM<'_>,
        header: &Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_body_for_struct(meta(t), header, &ind_val)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkBodyForInduct", boxed)]
    pub fn mk_body_for_induct(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_body_for_induct(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkBody", boxed)]
    pub fn mk_body(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_body(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkAuxFunction", boxed)]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: &Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_function(meta(t), ctx, nat(i))?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.Repr.mkMutualBlock", boxed)]
    pub fn mk_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_mutual_block(meta(t), ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Repr.0.Lean.Elab.Deriving.Repr.mkReprInstanceCmds",
        boxed
    )]
    pub fn mk_repr_instance_cmds(
        t: &mut TermM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        Ok(LArray::from_vec(super::mk_repr_instance_cmds(t, &names)?))
    }
}
