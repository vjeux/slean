//! Port of Lean v4.37.0's `Lean.Elab.Deriving.BEq` (Lean/Elab/Deriving/BEq.lean): the `BEq`
//! deriving handler's code generation.

use super::util::{self as u, K_APP, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_EXPLICIT_BINDER, K_TERMINATION_SUFFIX};
use super::util::{K_MATCH_DISCR, K_TYPE_SPEC};
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_c_ident, mk_ident};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::elab::deriving::util::{Context, ContextApi, Header, HeaderApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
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
    K_INACCESSIBLE = ["Lean", "Parser", "Term", "inaccessible"];
    K_AND = ["term_&&_"];
    K_BEQ = ["term_==_"];
    K_DEP_IF = ["termDepIfThenElse"];
    K_BINDER_IDENT = ["Lean", "binderIdent"];
    K_BY_TACTIC = ["Lean", "Parser", "Term", "byTactic"];
    K_TACTIC_SEQ = ["Lean", "Parser", "Tactic", "tacticSeq"];
    K_TACTIC_SEQ1_INDENTED = ["Lean", "Parser", "Tactic", "tacticSeq1Indented"];
    K_CASES = ["Lean", "Parser", "Tactic", "cases"];
    K_ELIM_TARGET = ["Lean", "Parser", "Tactic", "elimTarget"];
    K_EXACT = ["Lean", "Parser", "Tactic", "exact"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_TUPLE = ["Lean", "Parser", "Term", "tuple"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_FUN = ["Lean", "Parser", "Term", "fun"];
    K_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    K_DOT_IDENT = ["Lean", "Parser", "Term", "dotIdent"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    K_SET_OPTION = ["Lean", "Parser", "Command", "set_option"];
    K_ATTRIBUTE = ["Lean", "Parser", "Command", "attribute"];
    K_ATTR_INSTANCE = ["Lean", "Parser", "Term", "attrInstance"];
    K_ATTR_SIMPLE = ["Lean", "Parser", "Attr", "simple"];
    N_METHOD_SPECS = ["method_specs"];
    N_BOOL_FALSE = ["Bool", "false"];
    N_BOOL_TRUE = ["Bool", "true"];
    N_FALSE = ["false"];
    N_TRUE = ["true"];
    N_H = ["h"];
    N_EQ_OF_BEQ = ["eq_of_beq"];
    N_LAWFUL_EQ_OF_BEQ = ["LawfulBEq", "eq_of_beq"];
    N_RFL = ["rfl"];
    N_NAT_DEC_EQ = ["Nat", "decEq"];
    N_IS_TRUE = ["isTrue"];
    N_IS_FALSE = ["isFalse"];
    N_DECIDABLE_IS_TRUE = ["Decidable", "isTrue"];
    N_DECIDABLE_IS_FALSE = ["Decidable", "isFalse"];
    N_BOOL = ["Bool"];
    N_LEAN_BOOL = ["Lean", "Bool"];
    N_MATCH_IGNORE_UNUSED_ALTS = ["match", "ignoreUnusedAlts"];
    N_PARSER_TERM_MATCH = ["Lean", "Parser", "Term", "match"];
    N_X = ["x"];
    N_Y = ["y"];
    N_X_CTOR_IDX = ["x", "ctorIdx"];
    N_Y_CTOR_IDX = ["y", "ctorIdx"];
    N_A = ["a"];
    N_B = ["b"];
    N_BEQ_CLASS = ["BEq"];
    N_MATCH_ON_SAME_CTOR = ["match_on_same_ctor"];
    NS_BEQ = ["Lean", "Elab", "Deriving", "BEq"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    OPT_LINEAR_THRESHOLD = ["deriving", "beq", "linear_construction_threshold"];
    N_TRACE_BEQ = ["Elab", "Deriving", "beq"];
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

fn hole(m: &MetaM<'_>) -> Syntax {
    let q = mkq(m);
    q.node(&K_HOLE, vec![q.atom("_")])
}

fn false_ident(q: &Q) -> Syntax {
    q.ident("false", N_FALSE.get(), vec![decl(N_BOOL_FALSE.get())])
}

fn lparen(q: &Q) -> Syntax {
    q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_BEQ.get().clone(),
                    NS_META.get().clone(),
                    NS_PARSER_TERM.get().clone(),
                ],
            ),
        ],
    )
}

fn paren(q: &Q, inner: Syntax) -> Syntax {
    q.node(&K_PAREN, vec![lparen(q), inner, q.atom(")")])
}

/// `` `($a == $b) ``.
fn beq_term(q: &Q, a: &Syntax, b: &Syntax) -> Syntax {
    q.node(&K_BEQ, vec![a.clone(), q.atom("=="), b.clone()])
}

/// `` `($x && $rhs) ``.
fn and_term(q: &Q, x: Syntax, rhs: Syntax) -> Syntax {
    q.node(&K_AND, vec![x, q.atom("&&"), rhs])
}

/// `` `($f:ident $a:ident $b:ident) ``.
fn app2(q: &Q, f: &Name, a: &Syntax, b: &Syntax) -> Syntax {
    q.node(
        &K_APP,
        vec![mk_ident(f), q.null(vec![a.clone(), b.clone()])],
    )
}

/// `` `(if h : $a:ident == $b:ident then by cases (eq_of_beq h); exact $rhs else false) ``.
fn dep_if(q: &Q, a: &Syntax, b: &Syntax, rhs: Syntax) -> Syntax {
    let h = || q.ident("h", N_H.get(), vec![]);
    let eq_of_beq = q.ident(
        "eq_of_beq",
        N_EQ_OF_BEQ.get(),
        vec![decl(N_LAWFUL_EQ_OF_BEQ.get())],
    );
    let target = paren(q, q.node(&K_APP, vec![eq_of_beq, q.null(vec![h()])]));
    let cases = q.node(
        &K_CASES,
        vec![
            q.atom("cases"),
            q.null(vec![q.node(&K_ELIM_TARGET, vec![q.null(vec![]), target])]),
            q.null(vec![]),
            q.null(vec![]),
        ],
    );
    let exact = q.node(&K_EXACT, vec![q.atom("exact"), rhs]);
    let by = q.node(
        &K_BY_TACTIC,
        vec![
            q.atom("by"),
            q.node(
                &K_TACTIC_SEQ,
                vec![q.node(
                    &K_TACTIC_SEQ1_INDENTED,
                    vec![q.null(vec![cases, q.null(vec![]), exact])],
                )],
            ),
        ],
    );
    q.node(
        &K_DEP_IF,
        vec![
            q.atom("if"),
            q.node(&K_BINDER_IDENT, vec![h()]),
            q.atom(":"),
            beq_term(q, a, b),
            q.atom("then"),
            by,
            q.atom("else"),
            false_ident(q),
        ],
    )
}

/// `` `(@$(mkIdent ctorName):ident $args:term*) ``.
fn ctor_pattern(m: &MetaM<'_>, ctor_name: &Name, args: Vec<Syntax>) -> Syntax {
    let q = mkq(m);
    q.node(
        &K_APP,
        vec![
            q.node(&K_EXPLICIT, vec![q.atom("@"), mk_ident(ctor_name)]),
            q.null(args),
        ],
    )
}

/// `` `(matchAltExpr| | $[$patterns:term],* => $rhs:term) ``.
fn match_alt(m: &MetaM<'_>, patterns: Vec<Syntax>, rhs: Syntax) -> Syntax {
    let q = mkq(m);
    let pats = sep_by(&q, patterns, ",");
    q.node(
        &K_MATCH_ALT,
        vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs],
    )
}

/// `occursOrInType lctx e t` (Lean/Meta/SameCtorUtils.lean): `e` occurs in `t`, or in the type of
/// a free variable of `t`.
fn occurs_or_in_type(m: &MetaM<'_>, e: &Expr, t: &Expr) -> bool {
    let caps = vec![m.lctx().clone().into_obj(), e.clone().into_obj()];
    let pred = Closure::from_fn_with(caps, 1, |c, mut args| {
        let lctx = lean_types::lean::local_context::LocalContext::cast_ref(&c[0]);
        let e = Expr::cast_ref(&c[1]);
        let s = Expr::from_obj(args.pop().unwrap());
        let r = match s.view() {
            ExprView::Fvar { fvar_id } => {
                match crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone()).get()
                {
                    Some(decl) => {
                        crate::tactic::calls::expr_eqv(&s, e)
                            || crate::data::util::find_expr::occurs(
                                e.clone(),
                                &crate::data::vocab::local_context::ty(decl),
                            )
                    }
                    None => crate::tactic::calls::expr_eqv(&s, e),
                }
            }
            _ => crate::tactic::calls::expr_eqv(&s, e),
        };
        Obj::boxed(r as usize)
    });
    crate::data::util::find_expr::find_q(&pred.into_obj(), t)
        .get()
        .is_some()
}

fn is_app_of(e: &Expr, n: &Name) -> bool {
    matches!(e.get_app_fn().view(), ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, n))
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

fn nat(n: &Nat) -> usize {
    crate::tactic::calls::nat_to_usize(n)
}

fn fresh(m: &mut MetaM<'_>, n: &Name) -> MetaResult<Syntax> {
    Ok(mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut(),
        n.clone(),
    )?))
}

/// `mkBEqHeader indVal`.
pub fn mk_beq_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    u::mk_header(m, N_BEQ_CLASS.get(), 2, ind_val)
}

/// The right-hand side of a field comparison, shared by both constructions: `rhs` with `a == b`
/// (or the recursive call, or a dependent `if`) added in front.
fn add_field(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    pos: usize,
    ind_name: &Name,
    aux_fun_name: &Name,
    a: &Syntax,
    b: &Syntax,
    rhs: &mut Syntax,
    rhs_empty: &mut bool,
) -> MetaResult<()> {
    let x = &xs[pos];
    let x_type = m.infer_type(x.clone())?;
    if crate::tactic::calls::is_prop(m, x_type.clone())? {
        return Ok(());
    }
    let q = mkq(m);
    if is_app_of(&x_type, ind_name) {
        let call = app2(&q, aux_fun_name, a, b);
        *rhs = if *rhs_empty {
            call
        } else {
            and_term(&q, call, rhs.clone())
        };
        *rhs_empty = false;
        return Ok(());
    }
    let ExprView::Fvar { fvar_id } = x.view() else {
        unreachable!("a telescope variable")
    };
    let fvar_id = fvar_id.clone();
    let mut depends = false;
    for y in &xs[pos + 1..] {
        let ty = m.infer_type(y.clone())?;
        if crate::data::vocab::expr2::contains_fvar(&ty, &fvar_id) {
            depends = true;
            break;
        }
    }
    let q = mkq(m);
    if depends {
        *rhs = dep_if(&q, a, b, rhs.clone());
        *rhs_empty = false;
    } else if *rhs_empty {
        *rhs = beq_term(&q, a, b);
        *rhs_empty = false;
    } else {
        *rhs = and_term(&q, beq_term(&q, a, b), rhs.clone());
    }
    Ok(())
}

/// `mkMatchOld.mkElseAlt`: `| _, …, _, _ => false`.
fn mk_else_alt(m: &MetaM<'_>, ind_val: &InductiveVal) -> Syntax {
    let mut patterns = Vec::new();
    for _ in 0..nat(ind_val.num_indices()) {
        patterns.push(hole(m));
    }
    patterns.push(hole(m));
    patterns.push(hole(m));
    let q = mkq(m);
    let rhs = false_ident(&q);
    match_alt(m, patterns, rhs)
}

/// `mkMatchOld.mkAlts`: an alternative per constructor comparing its fields, then `_, _ =>
/// false`.
fn mk_alts_old(
    m: &mut MetaM<'_>,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Vec<Syntax>> {
    let ind_name = ind_val.to_constant_val().name().clone();
    let num_params = nat(ind_val.num_params());
    let num_indices = nat(ind_val.num_indices());
    let mut alts = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut rhs = {
                let q = mkq(m);
                q.ident("true", N_TRUE.get(), vec![decl(N_BOOL_TRUE.get())])
            };
            let mut rhs_empty = true;
            for i in 0..num_fields {
                let pos = num_params + num_fields - i - 1;
                let x = xs[pos].clone();
                if occurs_or_in_type(m, &x, &ty) {
                    let a = fresh(m, N_A.get())?;
                    args1.push(a.clone());
                    let q = mkq(m);
                    args2.push(q.node(&K_INACCESSIBLE, vec![q.atom(".("), a, q.atom(")")]));
                } else {
                    let a = fresh(m, N_A.get())?;
                    let b = fresh(m, N_B.get())?;
                    args1.push(a.clone());
                    args2.push(b.clone());
                    add_field(
                        m,
                        xs,
                        pos,
                        &ind_name,
                        aux_fun_name,
                        &a,
                        &b,
                        &mut rhs,
                        &mut rhs_empty,
                    )?;
                }
            }
            for _ in 0..num_params {
                args1.push(hole(m));
                args2.push(hole(m));
            }
            args1.reverse();
            args2.reverse();
            patterns.push(ctor_pattern(m, ctor_name, args1));
            patterns.push(ctor_pattern(m, ctor_name, args2));
            Ok(match_alt(m, patterns, rhs))
        })?;
        alts.push(alt);
    }
    alts.push(mk_else_alt(m, ind_val));
    Ok(alts)
}

/// `` `(match $[$discrs],* with $alts:matchAlt*) ``.
fn match_term(q: &Q, discrs: Vec<Syntax>, alts: Vec<Syntax>) -> Syntax {
    let discrs = sep_by(q, discrs, ",");
    q.node(
        &K_MATCH,
        vec![
            q.atom("match"),
            q.null(vec![]),
            q.null(vec![]),
            q.null(discrs),
            q.atom("with"),
            q.node(&K_MATCH_ALTS, vec![q.null(alts)]),
        ],
    )
}

/// `mkMatchOld header indVal auxFunName`: the quadratic construction, one alternative per
/// constructor.
pub fn mk_match_old(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let alts = mk_alts_old(m, ind_val, aux_fun_name)?;
    let q = mkq(m);
    Ok(match_term(&q, discrs, alts))
}

/// `mkMatchNew header indVal auxFunName`: the linear construction through a `casesOn` on two
/// values of the same constructor.
pub fn mk_match_new(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Syntax> {
    let targets: Vec<Name> = header.target_names().iter().cloned().collect();
    if targets.len() != 2 {
        crate::tactic::calls::lean_panic("assertion violation: header.targetNames.size == 2");
    }
    let target = |i: usize| {
        targets
            .get(i)
            .cloned()
            .unwrap_or_else(crate::tactic::names::anonymous)
    };
    let x1 = mk_ident(&target(0));
    let x2 = mk_ident(&target(1));
    let ind_name = ind_val.to_constant_val().name().clone();
    let ctor_idx_name =
        crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx_name(ind_name.clone());
    let cases_on_same_ctor_name = crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut(),
        crate::tactic::calls::name_append(&ind_name, N_MATCH_ON_SAME_CTOR.get()),
    )?;
    crate::meta_match::constructions::cases_on_same_ctor::exports::mk_cases_on_same_ctor(
        m,
        cases_on_same_ctor_name.clone(),
        ind_name.clone(),
    )?;
    let num_params = nat(ind_val.num_params());
    let ctors: Vec<Name> = ind_val.ctors().iter().cloned().collect();
    let num_ctors = ind_val.ctors().iter().count();
    let mut alts = Vec::with_capacity(num_ctors);
    for ctor_idx in 0..num_ctors {
        let ctor_name = ctors.get(ctor_idx).cloned().unwrap_or_else(|| {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        });
        let ci = ctor_info(m, &ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut rhs = {
                let q = mkq(m);
                q.ident("true", N_TRUE.get(), vec![decl(N_BOOL_TRUE.get())])
            };
            let mut rhs_empty = true;
            for i in 0..num_fields {
                let pos = num_params + num_fields - i - 1;
                let x = xs[pos].clone();
                let ExprView::Fvar { fvar_id } = x.view() else {
                    unreachable!("a telescope variable")
                };
                let fvar_id = fvar_id.clone();
                if crate::data::vocab::expr2::contains_fvar(&ty, &fvar_id) {
                    args1.push(hole(m));
                } else {
                    let decl = m.get_fvar_local_decl(&x)?;
                    let user_name = crate::data::vocab::local_context::user_name(&decl);
                    let a = fresh(m, &user_name)?;
                    let primed = slean_init::core_data::init::meta::defs::name_append_after(
                        user_name,
                        lean_obj::LString::new("'"),
                    );
                    let b = fresh(m, &primed)?;
                    args1.push(a.clone());
                    args2.push(b.clone());
                    add_field(
                        m,
                        xs,
                        pos,
                        &ind_name,
                        aux_fun_name,
                        &a,
                        &b,
                        &mut rhs,
                        &mut rhs_empty,
                    )?;
                }
            }
            if args1.is_empty() {
                let q = mkq(m);
                args1.push(q.node(&K_TUPLE, vec![lparen(&q), q.null(vec![]), q.atom(")")]));
            }
            args1.reverse();
            args2.reverse();
            let q = mkq(m);
            let mut binders = args1;
            binders.extend(args2);
            Ok(q.node(
                &K_EXPLICIT,
                vec![
                    q.atom("@"),
                    q.node(
                        &K_FUN,
                        vec![
                            q.atom("fun"),
                            q.node(
                                &K_BASIC_FUN,
                                vec![q.null(binders), q.null(vec![]), q.atom("=>"), rhs],
                            ),
                        ],
                    ),
                ],
            ))
        })?;
        alts.push(alt);
    }
    let q = mkq(m);
    if num_ctors == 1 {
        let mut args = vec![x1, x2, q.ident("rfl", N_RFL.get(), vec![decl(N_RFL.get())])];
        args.extend(alts);
        return Ok(q.node(
            &K_APP,
            vec![mk_c_ident(&cases_on_same_ctor_name), q.null(args)],
        ));
    }
    let ctor_idx_of = |x: &Syntax| {
        paren(
            &q,
            q.node(
                &K_APP,
                vec![mk_c_ident(&ctor_idx_name), q.null(vec![x.clone()])],
            ),
        )
    };
    let dec_eq = q.node(
        &K_APP,
        vec![
            q.ident(
                "Nat.decEq",
                N_NAT_DEC_EQ.get(),
                vec![
                    decl(N_NAT_DEC_EQ.get()),
                    Preresolved::namespace(N_NAT_DEC_EQ.get().clone()),
                ],
            ),
            q.null(vec![ctor_idx_of(&x1), ctor_idx_of(&x2)]),
        ],
    );
    let discr = q.node(&K_MATCH_DISCR, vec![q.null(vec![]), dec_eq]);
    let dot = |raw: &str, n: &LeanStatic<Name>, full: &LeanStatic<Name>| {
        q.node(
            &K_DOT_IDENT,
            vec![q.atom("."), q.ident(raw, n.get(), vec![decl(full.get())])],
        )
    };
    let h = q.ident("h", N_H.get(), vec![]);
    let mut true_args = vec![x1.clone(), x2.clone(), h.clone()];
    true_args.extend(alts);
    let alt_true = q.node(
        &K_MATCH_ALT,
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![q.node(
                &K_APP,
                vec![
                    dot("isTrue", &N_IS_TRUE, &N_DECIDABLE_IS_TRUE),
                    q.null(vec![h]),
                ],
            )])]),
            q.atom("=>"),
            q.node(
                &K_APP,
                vec![mk_c_ident(&cases_on_same_ctor_name), q.null(true_args)],
            ),
        ],
    );
    let alt_false = q.node(
        &K_MATCH_ALT,
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![q.node(
                &K_APP,
                vec![
                    dot("isFalse", &N_IS_FALSE, &N_DECIDABLE_IS_FALSE),
                    q.null(vec![q.node(&K_HOLE, vec![q.atom("_")])]),
                ],
            )])]),
            q.atom("=>"),
            false_ident(&q),
        ],
    );
    Ok(match_term(&q, vec![discr], vec![alt_true, alt_false]))
}

/// `mkMatch header indVal auxFunName`: the linear construction from
/// `deriving.beq.linear_construction_threshold` constructors on.
pub fn mk_match(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
    aux_fun_name: &Name,
) -> MetaResult<Syntax> {
    let num_ctors = ind_val.ctors().iter().count();
    let threshold = crate::core::rt::options::get_nat(m.options(), OPT_LINEAR_THRESHOLD.get(), 10);
    if num_ctors >= threshold.saturating_usize() {
        mk_match_new(m, header, ind_val, aux_fun_name)
    } else {
        mk_match_old(m, header, ind_val, aux_fun_name)
    }
}

fn bool_ident(q: &Q) -> Syntax {
    q.ident(
        "Bool",
        N_BOOL.get(),
        vec![
            decl(N_BOOL.get()),
            Preresolved::namespace(N_LEAN_BOOL.get().clone()),
        ],
    )
}

/// `def $name $binders* : Bool := $body` (`partial` when asked).
fn bool_def(q: &Q, name: &Name, binders: Vec<Syntax>, body: Syntax, partial: bool) -> Syntax {
    let mut modifiers: Vec<Syntax> = (0..6).map(|_| q.null(vec![])).collect();
    modifiers.push(if partial {
        q.null(vec![q.node(&K_PARTIAL, vec![q.atom("partial")])])
    } else {
        q.null(vec![])
    });
    q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, modifiers),
            q.node(
                &K_DEFINITION,
                vec![
                    q.atom("def"),
                    q.node(&K_DECL_ID, vec![mk_ident(name), q.null(vec![])]),
                    q.node(
                        &K_OPT_DECL_SIG,
                        vec![
                            q.null(binders),
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), bool_ident(q)])]),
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
    )
}

/// `mkAuxFunction ctx i`: the equality function of the `i`th mutual type.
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
    let header = mk_beq_header(m, &ind_val)?;
    let mut body = mk_match(m, &header, &ind_val, &aux_fun_name)?;
    if ctx.use_partial() {
        let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
        let let_decls = u::mk_local_instance_let_decls(m, ctx, N_BEQ_CLASS.get(), &arg_names)?;
        body = u::mk_let(m, &let_decls, body);
    }
    let binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let q = mkq(m);
    Ok(bool_def(
        &q,
        &aux_fun_name,
        binders,
        body,
        ctx.use_partial(),
    ))
}

/// `mkMutualBlock ctx`: the equality functions in a `mutual` block, with
/// `match.ignoreUnusedAlts` set.
pub fn mk_mutual_block(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let n = ctx.type_infos().iter().count();
    let mut aux_defs = Vec::with_capacity(n);
    for i in 0..n {
        aux_defs.push(mk_aux_function(m, ctx, i)?);
    }
    let q = mkq(m);
    let set_option = q.node(
        &K_SET_OPTION,
        vec![
            q.atom("set_option"),
            q.ident(
                "match.ignoreUnusedAlts",
                N_MATCH_IGNORE_UNUSED_ALTS.get(),
                vec![Preresolved::decl(
                    N_PARSER_TERM_MATCH.get().clone(),
                    lean_types::List::from_vec(vec![lean_obj::LString::new("ignoreUnusedAlts")]),
                )],
            ),
            q.null(vec![]),
            q.atom("true"),
        ],
    );
    let mut cmds = vec![set_option];
    cmds.extend(aux_defs);
    Ok(q.node(
        &K_MUTUAL,
        vec![q.atom("mutual"), q.null(cmds), q.atom("end")],
    ))
}

/// `mkBEqInstanceCmds ctx declNames`: the equality functions and the instance commands of
/// `declNames`.
pub fn mk_beq_instance_cmds(
    t: &mut TermM<'_>,
    ctx: &Context,
    decl_names: &[Name],
) -> MetaResult<Vec<Syntax>> {
    let mut cmds = vec![mk_mutual_block(t.inner_mut(), ctx)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        ctx,
        N_BEQ_CLASS.get(),
        decl_names,
        true,
    )?);
    super::refl_beq::trace_cmds(t.inner_mut(), N_TRACE_BEQ.get(), &cmds)?;
    Ok(cmds)
}

/// `mkBEqEnumFun ctx name`: `def aux (x y : T) : Bool := x.ctorIdx == y.ctorIdx`.
pub fn mk_beq_enum_fun(m: &mut MetaM<'_>, ctx: &Context, name: &Name) -> MetaResult<Syntax> {
    let aux_fun_name = ctx.aux_fun_names().get(0).cloned().unwrap_or_else(|| {
        crate::tactic::calls::lean_panic("index out of bounds");
        crate::tactic::names::anonymous()
    });
    let q = mkq(m);
    let binder = q.node(
        &K_EXPLICIT_BINDER,
        vec![
            q.atom("("),
            q.null(vec![
                q.ident("x", N_X.get(), vec![]),
                q.ident("y", N_Y.get(), vec![]),
            ]),
            q.null(vec![q.atom(":"), mk_c_ident(name)]),
            q.null(vec![]),
            q.atom(")"),
        ],
    );
    let body = beq_term(
        &q,
        &q.ident("x.ctorIdx", N_X_CTOR_IDX.get(), vec![]),
        &q.ident("y.ctorIdx", N_Y_CTOR_IDX.get(), vec![]),
    );
    Ok(bool_def(&q, &aux_fun_name, vec![binder], body, false))
}

/// `mkBEqEnumCmd ctx name`.
pub fn mk_beq_enum_cmd(t: &mut TermM<'_>, ctx: &Context, name: &Name) -> MetaResult<Vec<Syntax>> {
    let mut cmds = vec![mk_beq_enum_fun(t.inner_mut(), ctx, name)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        ctx,
        N_BEQ_CLASS.get(),
        &[name.clone()],
        true,
    )?);
    super::refl_beq::trace_cmds(t.inner_mut(), N_TRACE_BEQ.get(), &cmds)?;
    Ok(cmds)
}

/// `mkBEqInstance declNames`: `BEq` derived for `declNames`, which belong to the same mutual
/// block: the commands, then `attribute [method_specs]` on each instance unless it is partial.
pub fn mk_beq_instance(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<()> {
    let names = LArray::from_vec(decl_names.to_vec());
    let n = match decl_names.first() {
        Some(n) => n.clone(),
        None => {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        }
    };
    let cont: std::rc::Rc<dyn Fn(&mut lean_types::monad::CommandM<'_>) -> MetaResult<Obj>> =
        std::rc::Rc::new(move |c| {
            let ctx: Context =
                super::util::cmd::lift_term(c, vec![n.clone().into_obj()], |t, caps| {
                    u::mk_context(t, N_BEQ_CLASS.get(), "beq", Name::cast_ref(&caps[0]), true)
                })?;
            let is_enum = super::util::cmd::is_enum_type(c, &n);
            let caps = vec![
                ctx.clone().into_obj(),
                n.clone().into_obj(),
                names.clone().into_obj(),
            ];
            let cmds = super::util::cmd::lift_term(c, caps, move |t, caps| {
                let (ctx2, n3) = (Context::cast_ref(&caps[0]), Name::cast_ref(&caps[1]));
                let names: Vec<Name> = LArray::<Name>::cast_ref(&caps[2]).iter().cloned().collect();
                Ok(LArray::from_vec(if is_enum {
                    mk_beq_enum_cmd(t, ctx2, n3)?
                } else {
                    mk_beq_instance_cmds(t, ctx2, &names)?
                }))
            })?;
            // `mkInstName` picks names still free, so compute them before adding the instances.
            let inst_names: LArray<Name> =
                super::util::cmd::lift_term(c, vec![names.clone().into_obj()], |t, caps| {
                    let mut out = Vec::new();
                    for n in LArray::<Name>::cast_ref(&caps[0]).iter() {
                        out.push(u::mk_inst_name(t, N_BEQ_CLASS.get(), n)?);
                    }
                    Ok(LArray::from_vec(out))
                })?;
            super::util::cmd::elab_commands(c, &cmds)?;
            if !ctx.use_partial() {
                for inst_name in inst_names.iter() {
                    let q = Q::from_command(c);
                    let attr = q.node(
                        &K_ATTR_INSTANCE,
                        vec![
                            q.node(&super::util::K_ATTR_KIND, vec![q.null(vec![])]),
                            q.node(
                                &K_ATTR_SIMPLE,
                                vec![
                                    q.ident("method_specs", N_METHOD_SPECS.get(), vec![]),
                                    q.null(vec![]),
                                ],
                            ),
                        ],
                    );
                    let stx = q.node(
                        &K_ATTRIBUTE,
                        vec![
                            q.atom("attribute"),
                            q.atom("["),
                            q.null(vec![attr]),
                            q.atom("]"),
                            q.null(vec![mk_ident(inst_name)]),
                        ],
                    );
                    crate::elab::command::elab_command(c, stx)?;
                }
            }
            Ok(super::util::cmd::unit())
        });
    super::util::cmd::without_expose_from_ctors_all(c, decl_names, cont).map(drop)
}

/// `mkBEqInstanceHandler declNames`.
pub fn mk_beq_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for block in super::util::cmd::group_by_mutual_block(c, decl_names)? {
        mk_beq_instance(c, &block)?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqInstanceHandler",
        boxed
    )]
    pub fn mk_beq_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_beq_instance_handler(c, &names)
    }
<<<<<<< branch
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqInstance",
        boxed
    )]
    pub fn mk_beq_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: LArray<Name>,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_beq_instance(c, &names)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqHeader",
        boxed
    )]
    pub fn mk_beq_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_beq_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatchOld",
        boxed
    )]
    pub fn mk_match_old(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_old(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatchNew",
        boxed
    )]
    pub fn mk_match_new(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_new(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatch",
        boxed
    )]
    pub fn mk_match(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkAuxFunction",
        boxed
    )]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: &Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_function(meta(t), ctx, nat(i))?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMutualBlock",
        boxed
    )]
    pub fn mk_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_mutual_block(meta(t), ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqInstanceCmds",
        boxed
    )]
    pub fn mk_beq_instance_cmds(
        t: &mut TermM<'_>,
        ctx: &Context,
        decl_names: &LArray<Name>,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        Ok(LArray::from_vec(super::mk_beq_instance_cmds(
            t, ctx, &names,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqEnumFun", boxed, red_arg(x0 borrowed, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_beq_enum_fun(t: &mut TermM<'_>, ctx: &Context, name: Name) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_beq_enum_fun(meta(t), ctx, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqEnumCmd",
        boxed
    )]
    pub fn mk_beq_enum_cmd(
        t: &mut TermM<'_>,
        ctx: &Context,
        name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_beq_enum_cmd(t, ctx, &name)?))
    }
||||||| base
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqInstance",
        boxed
    )]
    pub fn mk_beq_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_beq_instance(c, &decl_name)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqHeader",
        boxed
    )]
    pub fn mk_beq_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_beq_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatchOld",
        boxed
    )]
    pub fn mk_match_old(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_old(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatchNew",
        boxed
    )]
    pub fn mk_match_new(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_new(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMatch",
        boxed
    )]
    pub fn mk_match(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
        aux_fun_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match(
            meta(t),
            &header,
            &ind_val,
            &aux_fun_name,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkAuxFunction",
        boxed
    )]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: &Context,
        i: &Nat,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_function(meta(t), ctx, nat(i))?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkMutualBlock",
        boxed
    )]
    pub fn mk_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_mutual_block(meta(t), ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqInstanceCmds",
        boxed
    )]
    pub fn mk_beq_instance_cmds(
        t: &mut TermM<'_>,
        ctx: Context,
        decl_name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_beq_instance_cmds(
            meta(t),
            &ctx,
            &decl_name,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqEnumFun", boxed, red_arg(x0 borrowed, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_beq_enum_fun(t: &mut TermM<'_>, ctx: &Context, name: Name) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_beq_enum_fun(meta(t), ctx, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.BEq.0.Lean.Elab.Deriving.BEq.mkBEqEnumCmd",
        boxed
    )]
    pub fn mk_beq_enum_cmd(
        t: &mut TermM<'_>,
        ctx: Context,
        name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_beq_enum_cmd(
            meta(t),
            &ctx,
            &name,
        )?))
    }
=======
>>>>>>> main
}
