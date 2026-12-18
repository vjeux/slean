//! Port of Lean v4.37.0's `Lean.Elab.Deriving.DecEq` (Lean/Elab/Deriving/DecEq.lean): the
//! `DecidableEq` deriving handler's code generation.
//!
//! Not ported yet (the compiled originals run): the CommandElabM functions (`mkDecEq`,
//! `mkDecEqEnum`, `mkDecEqInstance`, `mkDecEqInstanceHandler`).

use super::util::{self as u, K_APP, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_LET, K_LET_CONFIG, K_LET_DECL, K_LET_ID};
use super::util::{K_LET_ID_DECL, K_MATCH_DISCR, K_TERMINATION_SUFFIX, K_TYPE_SPEC};
use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_c_ident, mk_ident, with_fresh_macro_scope};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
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
    K_INACCESSIBLE = ["Lean", "Parser", "Term", "inaccessible"];
    K_ELLIPSIS = ["Lean", "Parser", "Term", "ellipsis"];
    K_HAVE = ["Lean", "Parser", "Term", "have"];
    K_EQ = ["term_=_"];
    K_DEP_IF = ["termDepIfThenElse"];
    K_BINDER_IDENT = ["Lean", "binderIdent"];
    K_BY_TACTIC = ["Lean", "Parser", "Term", "byTactic"];
    K_TACTIC_SEQ = ["Lean", "Parser", "Tactic", "tacticSeq"];
    K_TACTIC_SEQ1_INDENTED = ["Lean", "Parser", "Tactic", "tacticSeq1Indented"];
    K_SUBST = ["Lean", "Parser", "Tactic", "subst"];
    K_EXACT = ["Lean", "Parser", "Tactic", "exact"];
    K_INTRO = ["Lean", "Parser", "Tactic", "intro"];
    K_INJECTION = ["Lean", "Parser", "Tactic", "injection"];
    K_APPLY = ["Lean", "Parser", "Tactic", "apply"];
    K_ASSUMPTION = ["Lean", "Parser", "Tactic", "assumption"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_TUPLE = ["Lean", "Parser", "Term", "tuple"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_FUN = ["Lean", "Parser", "Term", "fun"];
    K_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    K_DOT_IDENT = ["Lean", "Parser", "Term", "dotIdent"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    K_TERMINATION_BY = ["Lean", "Parser", "Termination", "terminationBy"];
    K_TACTIC_HAVE = ["Lean", "Parser", "Tactic", "tacticHave__"];
    K_RW_SEQ = ["Lean", "Parser", "Tactic", "rwSeq"];
    K_OPT_CONFIG = ["Lean", "Parser", "Tactic", "optConfig"];
    K_RW_RULE_SEQ = ["Lean", "Parser", "Tactic", "rwRuleSeq"];
    K_RW_RULE = ["Lean", "Parser", "Tactic", "rwRule"];
    K_LOCATION = ["Lean", "Parser", "Tactic", "location"];
    K_LOCATION_HYP = ["Lean", "Parser", "Tactic", "locationHyp"];
    K_FIRST = ["Lean", "Parser", "Tactic", "first"];
    K_GROUP = ["group"];
    K_TACTIC_RFL = ["Lean", "Parser", "Tactic", "tacticRfl"];
    K_CONTRADICTION = ["Lean", "Parser", "Tactic", "contradiction"];
    K_INSTANCE = ["Lean", "Parser", "Command", "instance"];
    K_DECL_SIG = ["Lean", "Parser", "Command", "declSig"];
    N_AUX = ["aux"];
    N_Y_VAR = ["y"];
    N_X_CTOR_IDX = ["x", "ctorIdx"];
    N_Y_CTOR_IDX = ["y", "ctorIdx"];
    N_IS_TRUE = ["isTrue"];
    N_IS_FALSE = ["isFalse"];
    N_DECIDABLE_IS_TRUE = ["Decidable", "isTrue"];
    N_DECIDABLE_IS_FALSE = ["Decidable", "isFalse"];
    N_RFL = ["rfl"];
    N_H = ["h"];
    N_H_PRIME = ["h'"];
    N_N = ["n"];
    N_INST = ["inst"];
    N_DEC_EQ = ["decEq"];
    N_CONGR_ARG = ["congrArg"];
    N_DECIDABLE = ["Decidable"];
    N_A = ["a"];
    N_B = ["b"];
    N_N_VAR = ["n"];
    N_X_VAR = ["x"];
    N_NAT = ["Nat"];
    N_EQ = ["Eq"];
    N_EQ_REFL = ["Eq", "refl"];
    N_OF_NAT = ["ofNat"];
    N_OF_NAT_CTOR_IDX = ["ofNat_ctorIdx"];
    N_DECIDABLE_EQ = ["DecidableEq"];
    N_MATCH_ON_SAME_CTOR = ["match_on_same_ctor"];
    NS_DEC_EQ = ["Lean", "Elab", "Deriving", "DecEq"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    OPT_LINEAR_THRESHOLD = ["deriving", "decEq", "linear_construction_threshold"];
    N_TRACE_DEC_EQ = ["Elab", "Deriving", "decEq"];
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

fn hole_q(q: &Q) -> Syntax {
    q.node(&K_HOLE, vec![q.atom("_")])
}

fn hole(m: &MetaM<'_>) -> Syntax {
    hole_q(&mkq(m))
}

fn lparen(q: &Q) -> Syntax {
    q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_DEC_EQ.get().clone(),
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

fn by(q: &Q, tactics: Vec<Syntax>) -> Syntax {
    q.node(
        &K_BY_TACTIC,
        vec![
            q.atom("by"),
            q.node(
                &K_TACTIC_SEQ,
                vec![q.node(
                    &K_TACTIC_SEQ1_INDENTED,
                    vec![q.null(sep_by(q, tactics, ";"))],
                )],
            ),
        ],
    )
}

fn is_false_ident(q: &Q) -> Syntax {
    q.ident(
        "isFalse",
        N_IS_FALSE.get(),
        vec![decl(N_DECIDABLE_IS_FALSE.get())],
    )
}

fn explicit(q: &Q, a: &Syntax) -> Syntax {
    q.node(&K_EXPLICIT, vec![q.atom("@"), a.clone()])
}

/// `@$a = @$b`.
fn explicit_eq(q: &Q, a: &Syntax, b: &Syntax) -> Syntax {
    q.node(&K_EQ, vec![explicit(q, a), q.atom("="), explicit(q, b)])
}

/// `by subst h; exact $rhs`.
fn subst_exact(q: &Q, rhs: Syntax) -> Syntax {
    let h = q.ident("h", N_H.get(), vec![]);
    by(
        q,
        vec![
            q.node(&K_SUBST, vec![q.atom("subst"), q.null(vec![h])]),
            q.node(&K_EXACT, vec![q.atom("exact"), rhs]),
        ],
    )
}

/// One field's step of `mkSameCtorRhs`.
pub(crate) struct Todo {
    a: Syntax,
    b: Syntax,
    rec_field: Option<Name>,
    is_proof: bool,
}

/// `mkSameCtorRhs todo`: `isTrue rfl` once every field is equal; each field compared under its
/// own fresh macro scope.
fn mk_same_ctor_rhs(m: &mut MetaM<'_>, todo: &[Todo]) -> MetaResult<Syntax> {
    let Some((t, rest)) = todo.split_first() else {
        let q = mkq(m);
        return Ok(q.node(
            &K_APP,
            vec![
                q.ident(
                    "isTrue",
                    N_IS_TRUE.get(),
                    vec![decl(N_DECIDABLE_IS_TRUE.get())],
                ),
                q.null(vec![q.ident("rfl", N_RFL.get(), vec![decl(N_RFL.get())])]),
            ],
        ));
    };
    with_fresh_macro_scope(m, |m| {
        let rhs = if t.is_proof {
            let inner = mk_same_ctor_rhs(m, rest)?;
            let q = mkq(m);
            let h = q.ident("h", N_H.get(), vec![]);
            q.node(
                &K_HAVE,
                vec![
                    q.atom("have"),
                    q.node(&K_LET_CONFIG, vec![q.null(vec![])]),
                    q.node(
                        &K_LET_DECL,
                        vec![q.node(
                            &K_LET_ID_DECL,
                            vec![
                                q.node(&K_LET_ID, vec![h]),
                                q.null(vec![]),
                                q.null(vec![q.node(
                                    &K_TYPE_SPEC,
                                    vec![q.atom(":"), explicit_eq(&q, &t.a, &t.b)],
                                )]),
                                q.atom(":="),
                                q.ident("rfl", N_RFL.get(), vec![decl(N_RFL.get())]),
                            ],
                        )],
                    ),
                    q.atom(";"),
                    subst_exact(&q, inner),
                ],
            )
        } else {
            let same_ctor = mk_same_ctor_rhs(m, rest)?;
            let q = mkq(m);
            let h = || q.ident("h", N_H.get(), vec![]);
            let n = || q.ident("n", N_N.get(), vec![]);
            let neg = by(
                &q,
                vec![
                    q.node(&K_INTRO, vec![q.atom("intro"), q.null(vec![n()])]),
                    q.node(&K_INJECTION, vec![q.atom("injection"), n(), q.null(vec![])]),
                    q.node(
                        &K_APPLY,
                        vec![
                            q.atom("apply"),
                            q.node(&K_APP, vec![h(), q.null(vec![hole_q(&q)])]),
                        ],
                    ),
                    q.node(&K_ASSUMPTION, vec![q.atom("assumption")]),
                ],
            );
            q.node(
                &K_DEP_IF,
                vec![
                    q.atom("if"),
                    q.node(&K_BINDER_IDENT, vec![h()]),
                    q.atom(":"),
                    explicit_eq(&q, &t.a, &t.b),
                    q.atom("then"),
                    subst_exact(&q, same_ctor),
                    q.atom("else"),
                    q.node(
                        &K_APP,
                        vec![is_false_ident(&q), q.null(vec![paren(&q, neg)])],
                    ),
                ],
            )
        };
        match &t.rec_field {
            Some(aux) => {
                let q = mkq(m);
                Ok(q.node(
                    &K_LET,
                    vec![
                        q.atom("let"),
                        q.node(&K_LET_CONFIG, vec![q.null(vec![])]),
                        q.node(
                            &K_LET_DECL,
                            vec![q.node(
                                &K_LET_ID_DECL,
                                vec![
                                    q.node(&K_LET_ID, vec![q.ident("inst", N_INST.get(), vec![])]),
                                    q.null(vec![]),
                                    q.null(vec![]),
                                    q.atom(":="),
                                    q.node(
                                        &K_APP,
                                        vec![
                                            mk_ident(aux),
                                            q.null(vec![explicit(&q, &t.a), explicit(&q, &t.b)]),
                                        ],
                                    ),
                                ],
                            )],
                        ),
                        q.atom(";"),
                        rhs,
                    ],
                ))
            }
            None => Ok(rhs),
        }
    })
}

/// `occursOrInType lctx e t` (Lean/Meta/SameCtorUtils.lean).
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

/// `compatibleCtors c₁ c₂` (Lean/Meta/Inductive.lean): same inductive type and unifiable
/// result types.
fn compatible_ctors(m: &mut MetaM<'_>, c1: &Name, c2: &Name) -> MetaResult<bool> {
    let i1 = ctor_info(m, c1)?;
    let i2 = ctor_info(m, c2)?;
    if !crate::tactic::calls::name_beq(i1.induct(), i2.induct()) {
        return Ok(false);
    }
    let t1 = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m,
        i1.to_constant_val().r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )?;
    let t2 = crate::meta::meta_telescope::exports::forall_meta_telescope(
        m,
        i2.to_constant_val().r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::Natural,
    )?;
    m.is_def_eq(t1.snd().snd().clone(), t2.snd().snd().clone())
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

fn ctor_pattern(m: &MetaM<'_>, ctor_name: &Name, args: Vec<Syntax>) -> Syntax {
    let q = mkq(m);
    q.node(
        &K_APP,
        vec![explicit(&q, &mk_ident(ctor_name)), q.null(args)],
    )
}

fn match_alt(m: &MetaM<'_>, patterns: Vec<Syntax>, rhs: Syntax) -> Syntax {
    let q = mkq(m);
    let pats = sep_by(&q, patterns, ",");
    q.node(
        &K_MATCH_ALT,
        vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs],
    )
}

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

/// The recursive call for a field whose type is one of the mutual types.
fn rec_field(m: &mut MetaM<'_>, ctx: &Context, x: &Expr) -> MetaResult<(Option<Name>, bool)> {
    let x_type = m.infer_type(x.clone())?;
    let idx = ctx.type_infos().iter().position(|iv| {
        let n = iv.to_constant_val().name().clone();
        matches!(x_type.get_app_fn().view(), ExprView::Const { decl_name, .. } if crate::tactic::calls::name_beq(decl_name, &n))
    });
    let rec = idx.map(|k| {
        ctx.aux_fun_names().get(k).cloned().unwrap_or_else(|| {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        })
    });
    let is_proof = crate::tactic::calls::is_prop(m, x_type)?;
    Ok((rec, is_proof))
}

/// `mkDecEqHeader indVal`.
pub fn mk_dec_eq_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    u::mk_header(m, N_DECIDABLE_EQ.get(), 2, ind_val)
}

/// `mkMatchOld ctx header indVal`: an alternative per pair of compatible constructors.
pub fn mk_match_old(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let num_params = nat(ind_val.num_params());
    let num_indices = nat(ind_val.num_indices());
    let ctors: Vec<Name> = ind_val.ctors().iter().cloned().collect();
    let mut alts = Vec::new();
    for c1 in &ctors {
        let ci = ctor_info(m, c1)?;
        for c2 in &ctors {
            let mut patterns = Vec::new();
            for _ in 0..num_indices {
                patterns.push(hole(m));
            }
            if crate::tactic::calls::name_beq(c1, c2) {
                let num_fields = nat(ci.num_fields());
                let ty = ci.to_constant_val().r#type().clone();
                let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
                    let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
                    let mut patterns = patterns.clone();
                    let mut args1 = Vec::new();
                    let mut args2 = Vec::new();
                    for _ in 0..num_params {
                        args1.push(hole(m));
                        args2.push(hole(m));
                    }
                    let mut todo = Vec::new();
                    for i in 0..num_fields {
                        let x = xs[num_params + i].clone();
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
                            let (rec_field, is_proof) = rec_field(m, ctx, &x)?;
                            todo.push(Todo {
                                a,
                                b,
                                rec_field,
                                is_proof,
                            });
                        }
                    }
                    patterns.push(ctor_pattern(m, c1, args1));
                    patterns.push(ctor_pattern(m, c1, args2));
                    let rhs = mk_same_ctor_rhs(m, &todo)?;
                    Ok(match_alt(m, patterns, rhs))
                })?;
                alts.push(alt);
            } else if compatible_ctors(m, c1, c2)? {
                let q = mkq(m);
                let dots = |c: &Name| {
                    q.node(
                        &K_APP,
                        vec![
                            mk_ident(c),
                            q.null(vec![q.node(&K_ELLIPSIS, vec![q.atom("..")])]),
                        ],
                    )
                };
                patterns.push(dots(c1));
                patterns.push(dots(c2));
                let h = || q.ident("h", N_H.get(), vec![]);
                let neg = by(
                    &q,
                    vec![
                        q.node(&K_INTRO, vec![q.atom("intro"), q.null(vec![h()])]),
                        q.node(&K_INJECTION, vec![q.atom("injection"), h(), q.null(vec![])]),
                    ],
                );
                let rhs = q.node(
                    &K_APP,
                    vec![is_false_ident(&q), q.null(vec![paren(&q, neg)])],
                );
                alts.push(match_alt(m, patterns, rhs));
            }
        }
    }
    let q = mkq(m);
    Ok(match_term(&q, discrs, alts))
}

/// `mkMatchNew ctx header indVal`: the linear construction through `casesOn` on two values of the
/// same constructor, after deciding the constructor indices equal.
pub fn mk_match_new(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    ind_val: &InductiveVal,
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
    let mut alts = Vec::with_capacity(ctors.len());
    for ctor_name in &ctors {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut todo = Vec::new();
            for i in 0..num_fields {
                let x = xs[num_params + i].clone();
                let ExprView::Fvar { fvar_id } = x.view() else {
                    unreachable!("a telescope variable")
                };
                if crate::data::vocab::expr2::contains_fvar(&ty, fvar_id) {
                    args1.push(hole(m));
                } else {
                    let a = fresh(m, N_A.get())?;
                    let b = fresh(m, N_B.get())?;
                    args1.push(a.clone());
                    args2.push(b.clone());
                    let (rec_field, is_proof) = rec_field(m, ctx, &x)?;
                    todo.push(Todo {
                        a,
                        b,
                        rec_field,
                        is_proof,
                    });
                }
            }
            if args1.is_empty() {
                let q = mkq(m);
                args1.push(q.node(&K_TUPLE, vec![lparen(&q), q.null(vec![]), q.atom(")")]));
            }
            let rhs = mk_same_ctor_rhs(m, &todo)?;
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
    if ctors.len() == 1 {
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
            q.ident("decEq", N_DEC_EQ.get(), vec![decl(N_DEC_EQ.get())]),
            q.null(vec![ctor_idx_of(&x1), ctor_idx_of(&x2)]),
        ],
    );
    let discr = q.node(&K_MATCH_DISCR, vec![q.null(vec![]), dec_eq]);
    let h = || q.ident("h", N_H.get(), vec![]);
    let h2 = || q.ident("h'", N_H_PRIME.get(), vec![]);
    let dot = |raw: &str, n: &LeanStatic<Name>, full: &LeanStatic<Name>| {
        q.node(
            &K_DOT_IDENT,
            vec![q.atom("."), q.ident(raw, n.get(), vec![decl(full.get())])],
        )
    };
    let mut true_args = vec![x1.clone(), x2.clone(), h()];
    true_args.extend(alts);
    let alt_true = q.node(
        &K_MATCH_ALT,
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![q.node(
                &K_APP,
                vec![
                    dot("isTrue", &N_IS_TRUE, &N_DECIDABLE_IS_TRUE),
                    q.null(vec![h()]),
                ],
            )])]),
            q.atom("=>"),
            q.node(
                &K_APP,
                vec![mk_c_ident(&cases_on_same_ctor_name), q.null(true_args)],
            ),
        ],
    );
    let congr = q.node(
        &K_APP,
        vec![
            q.ident("congrArg", N_CONGR_ARG.get(), vec![decl(N_CONGR_ARG.get())]),
            q.null(vec![mk_c_ident(&ctor_idx_name), h2()]),
        ],
    );
    let lam = q.node(
        &K_FUN,
        vec![
            q.atom("fun"),
            q.node(
                &K_BASIC_FUN,
                vec![
                    q.null(vec![h2()]),
                    q.null(vec![]),
                    q.atom("=>"),
                    q.node(&K_APP, vec![h(), q.null(vec![paren(&q, congr)])]),
                ],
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
                    q.null(vec![h()]),
                ],
            )])]),
            q.atom("=>"),
            q.node(
                &K_APP,
                vec![is_false_ident(&q), q.null(vec![paren(&q, lam)])],
            ),
        ],
    );
    Ok(match_term(&q, vec![discr], vec![alt_true, alt_false]))
}

/// `mkMatch ctx header indVal`.
pub fn mk_match(
    m: &mut MetaM<'_>,
    ctx: &Context,
    header: &Header,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let num_ctors = ind_val.ctors().iter().count();
    let threshold = crate::core::rt::options::get_nat(m.options(), OPT_LINEAR_THRESHOLD.get(), 10);
    if num_ctors >= threshold {
        mk_match_new(m, ctx, header, ind_val)
    } else {
        mk_match_old(m, ctx, header, ind_val)
    }
}

/// `mkAuxFunction ctx auxFunName indVal`: `def aux binders : Decidable (x₁ = x₂) := body`,
/// structural on `x₁` for a recursive type.
pub fn mk_aux_function(
    m: &mut MetaM<'_>,
    ctx: &Context,
    aux_fun_name: &Name,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let header = mk_dec_eq_header(m, ind_val)?;
    let body = mk_match(m, ctx, &header, ind_val)?;
    let binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let target = |i: usize| {
        mk_ident(&header.target_names().get(i).cloned().unwrap_or_else(|| {
            crate::tactic::calls::lean_panic("index out of bounds");
            crate::tactic::names::anonymous()
        }))
    };
    let (t1, t2) = (target(0), target(1));
    let q = mkq(m);
    let term_suffix = if ind_val.is_rec() {
        q.node(
            &K_TERMINATION_SUFFIX,
            vec![
                q.null(vec![q.node(
                    &K_TERMINATION_BY,
                    vec![
                        q.atom("termination_by"),
                        q.null(vec![q.atom("structural")]),
                        q.null(vec![]),
                        t1.clone(),
                    ],
                )]),
                q.null(vec![]),
            ],
        )
    } else {
        q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])])
    };
    let ty = q.node(
        &K_APP,
        vec![
            q.ident(
                "Decidable",
                N_DECIDABLE.get(),
                vec![
                    decl(N_DECIDABLE.get()),
                    Preresolved::namespace(N_DECIDABLE.get().clone()),
                ],
            ),
            q.null(vec![paren(&q, q.node(&K_EQ, vec![t1, q.atom("="), t2]))]),
        ],
    );
    let modifiers: Vec<Syntax> = (0..7).map(|_| q.null(vec![])).collect();
    Ok(q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, modifiers),
            q.node(
                &K_DEFINITION,
                vec![
                    q.atom("def"),
                    q.node(&K_DECL_ID, vec![mk_ident(aux_fun_name), q.null(vec![])]),
                    q.node(
                        &K_OPT_DECL_SIG,
                        vec![
                            q.null(binders),
                            q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])]),
                        ],
                    ),
                    q.node(
                        &K_DECL_VAL_SIMPLE,
                        vec![q.atom(":="), body, term_suffix, q.null(vec![])],
                    ),
                    q.null(vec![]),
                ],
            ),
        ],
    ))
}

/// `mkAuxFunctions ctx`: `` `(command| mutual $[$res:command]* end) ``.
pub fn mk_aux_functions(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<Syntax> {
    let names: Vec<Name> = ctx.aux_fun_names().iter().cloned().collect();
    let mut res = Vec::with_capacity(names.len());
    for (i, aux) in names.iter().enumerate() {
        let ind_val = ctx
            .type_infos()
            .get(i)
            .cloned()
            .expect("a mutual type of the context");
        res.push(mk_aux_function(m, ctx, aux, &ind_val)?);
    }
    let q = mkq(m);
    Ok(q.node(
        &K_MUTUAL,
        vec![q.atom("mutual"), q.null(res), q.atom("end")],
    ))
}

/// `mkDecEqCmds indVal`: the decision functions and the instance commands.
pub fn mk_dec_eq_cmds(t: &mut TermM<'_>, ind_val: &InductiveVal) -> MetaResult<Vec<Syntax>> {
    let name = ind_val.to_constant_val().name().clone();
    let ctx = u::mk_context(t, N_DECIDABLE_EQ.get(), "decEq", &name, true)?;
    let mut cmds = vec![mk_aux_functions(t.inner_mut(), &ctx)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        &ctx,
        N_DECIDABLE_EQ.get(),
        &[name],
        false,
    )?);
    let m: &mut MetaM<'_> = t.inner_mut();
    super::refl_beq::trace_cmds(m, N_TRACE_DEC_EQ.get(), &cmds)?;
    Ok(cmds)
}

fn level_params(ind_val: &InductiveVal) -> Vec<lean_types::lean::level::Level> {
    ind_val
        .to_constant_val()
        .level_params()
        .iter()
        .map(|n| lean_types::lean::level::Level::param(n.clone()))
        .collect()
}

fn cnst(n: &Name, us: &[lean_types::lean::level::Level]) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::from_vec(us.to_vec()))
}

fn mk_str(n: &Name, s: &str) -> Name {
    lean_types::init::prelude::NameApi::str(n.clone(), lean_obj::LString::new(s))
}

/// `mkEnumOfNat declName`: `T.ofNat : Nat → T`, a lookup table of the constructors.
pub fn mk_enum_of_nat(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<()> {
    let ind_val = u::get_const_info_induct(m, decl_name)?;
    let levels = level_params(&ind_val);
    let enum_type = cnst(decl_name, &levels);
    let ctors: Vec<Expr> = ind_val.ctors().iter().map(|c| cnst(c, &levels)).collect();
    let nat = cnst(N_NAT.get(), &[]);
    let lps = ind_val.to_constant_val().level_params().clone();
    m.with_local_decl(
        N_N_VAR.get().clone(),
        lean_types::lean::expr::BinderInfo::Default,
        nat.clone(),
        |m, n| {
            let value = crate::meta::small_utils::exports::mk_nat_lookup_table(
                m,
                n.clone(),
                enum_type.clone(),
                &LArray::from_vec(ctors.clone()),
            )?;
            let value = crate::tactic::calls::mk_lambda_fvars(m, &[n.clone()], value)?;
            let ty =
                crate::env::core_m_ops::mk_arrow(m.inner_mut(), nat.clone(), enum_type.clone())?;
            let decl = lean_types::lean::declaration::Declaration::defn_decl(
                lean_types::lean::declaration::DefinitionVal::mk(
                    lean_types::lean::declaration::ConstantVal::mk(
                        mk_str(decl_name, "ofNat"),
                        lps.clone(),
                        ty,
                    ),
                    value,
                    lean_types::lean::declaration::ReducibilityHints::abbrev(),
                    lean_types::lean::declaration::DefinitionSafety::Safe,
                    // `all := [name]`.
                    lean_types::List::from_vec(vec![mk_str(decl_name, "ofNat")]),
                ),
            );
            crate::env::add_decl::add_and_compile(m.inner_mut(), decl, true, false)?;
            Ok(())
        },
    )
}

/// `mkEnumOfNatThm declName`: `T.ofNat_ctorIdx : ∀ x, T.ofNat x.ctorIdx = x`, by cases.
pub fn mk_enum_of_nat_thm(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<()> {
    let ind_val = u::get_const_info_induct(m, decl_name)?;
    let levels = level_params(&ind_val);
    let ctor_idx = cnst(
        &crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx_name(decl_name.clone()),
        &levels,
    );
    let of_nat = cnst(&mk_str(decl_name, "ofNat"), &levels);
    let enum_type = cnst(decl_name, &levels);
    let u = crate::tactic::calls::get_level(m, enum_type.clone())?;
    let eq_enum = Expr::app(cnst(N_EQ.get(), &[u.clone()]), enum_type.clone());
    let rfl_enum = Expr::app(cnst(N_EQ_REFL.get(), &[u]), enum_type.clone());
    let ctors: Vec<Name> = ind_val.ctors().iter().cloned().collect();
    let lps = ind_val.to_constant_val().level_params().clone();
    m.with_local_decl(
        N_X_VAR.get().clone(),
        lean_types::lean::expr::BinderInfo::Default,
        enum_type,
        |m, x| {
            let result_type = Expr::app(
                Expr::app(
                    eq_enum.clone(),
                    Expr::app(of_nat.clone(), Expr::app(ctor_idx.clone(), x.clone())),
                ),
                x.clone(),
            );
            let motive =
                crate::tactic::calls::mk_lambda_fvars(m, &[x.clone()], result_type.clone())?;
            let mut cases_levels = vec![lean_types::lean::level::Level::zero()];
            cases_levels.extend(levels.iter().cloned());
            let cases_on = cnst(
                &crate::core::aux_recursor::mk_cases_on_name(decl_name.clone()),
                &cases_levels,
            );
            let mut value = Expr::app(Expr::app(cases_on, motive), x.clone());
            for ctor in &ctors {
                value = Expr::app(value, Expr::app(rfl_enum.clone(), cnst(ctor, &levels)));
            }
            let value = crate::tactic::calls::mk_lambda_fvars(m, &[x.clone()], value)?;
            let ty = crate::tactic::calls::mk_forall_fvars(m, &[x.clone()], result_type)?;
            let decl = lean_types::lean::declaration::Declaration::thm_decl(
                lean_types::lean::declaration::TheoremVal::mk(
                    lean_types::lean::declaration::ConstantVal::mk(
                        mk_str(decl_name, "ofNat_ctorIdx"),
                        lps.clone(),
                        ty,
                    ),
                    value,
                    // `all := [name]`.
                    lean_types::List::from_vec(vec![mk_str(decl_name, "ofNat_ctorIdx")]),
                ),
            );
            crate::env::add_decl::add_and_compile(m.inner_mut(), decl, true, false)?;
            Ok(())
        },
    )
}

/// `withEnableInfoTree flag x` in `CommandElabM`: `x` with info trees enabled or not, the old
/// setting restored afterwards (also when `x` throws).
fn with_enable_info_tree<R>(
    c: &mut lean_types::monad::CommandM<'_>,
    flag: bool,
    x: impl FnOnce(&mut lean_types::monad::CommandM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_types::lean::elab::command::StateApi;
    use lean_types::lean::elab::info_tree::types::InfoStateApi;
    let set = |c: &mut lean_types::monad::CommandM<'_>, b: bool| {
        c.state().update(|s| {
            let st = s.info_state().clone().with_enabled(b);
            s.with_info_state(st)
        })
    };
    let saved = c.with_state(|s| s.info_state().enabled());
    set(c, flag);
    let r = x(c);
    set(c, saved);
    r
}

/// `mkDecEq declName`: `false` for a nested inductive type, else the commands of `mkDecEqCmds`,
/// elaborated without info trees.
pub fn mk_dec_eq(c: &mut lean_types::monad::CommandM<'_>, decl_name: &Name) -> MetaResult<bool> {
    let ind_val: InductiveVal =
        super::util::cmd::lift_term(c, vec![decl_name.clone().into_obj()], |t, caps| {
            u::get_const_info_induct(t.inner_mut(), Name::cast_ref(&caps[0]))
        })?;
    if crate::tactic::calls::nat_to_usize(ind_val.num_nested()) != 0 {
        return Ok(false);
    }
    let cmds = super::util::cmd::lift_term(c, vec![ind_val.clone().into_obj()], |t, caps| {
        Ok(LArray::from_vec(mk_dec_eq_cmds(
            t,
            InductiveVal::cast_ref(&caps[0]),
        )?))
    })?;
    with_enable_info_tree(c, false, |c| super::util::cmd::elab_commands(c, &cmds))?;
    Ok(true)
}

/// `mkDecEqEnum declName`: `T.ofNat`, `T.ofNat_ctorIdx`, and an instance deciding through
/// `ctorIdx`.
pub fn mk_dec_eq_enum(c: &mut lean_types::monad::CommandM<'_>, decl_name: &Name) -> MetaResult<()> {
    let cmd: Syntax =
        super::util::cmd::lift_term(c, vec![decl_name.clone().into_obj()], |t, caps| {
            let n = Name::cast_ref(&caps[0]);
            let m: &mut MetaM<'_> = t.inner_mut();
            mk_enum_of_nat(m, n)?;
            mk_enum_of_nat_thm(m, n)?;
            let of_nat_ident = mk_ident(&mk_str(n, "ofNat"));
            let aux_thm_ident = mk_ident(&mk_str(n, "ofNat_ctorIdx"));
            Ok(dec_eq_enum_instance(
                &mkq(m),
                n,
                &of_nat_ident,
                &aux_thm_ident,
            ))
        })?;
    let c2: &mut lean_types::monad::CommandM<'_> = c;
    super::util::cmd::lift_term(c2, vec![cmd.clone().into_obj()], |t, caps| {
        let cmd2 = Syntax::cast_ref(&caps[0]);
        crate::core::rt::trace::trace(t.inner_mut(), N_TRACE_DEC_EQ.get(), || {
            crate::m!("\n", crate::core::rt::message::of_syntax(cmd2))
        })?;
        Ok(super::util::cmd::unit())
    })?;
    crate::elab::command::elab_command(c, cmd)?;
    Ok(())
}

/// The instance `mkDecEqEnum` elaborates:
/// `instance : DecidableEq T := fun x y => if h : x.ctorIdx = y.ctorIdx then isTrue (by first
/// | have aux := congrArg ofNat h; rw [thm, thm] at aux; assumption | rfl) else isFalse fun h =>
/// by subst h; contradiction`.
fn dec_eq_enum_instance(q: &Q, decl_name: &Name, of_nat: &Syntax, aux_thm: &Syntax) -> Syntax {
    let h = || q.ident("h", N_H.get(), vec![]);
    let aux = || q.ident("aux", N_AUX.get(), vec![]);
    let tseq = |tacs: Vec<Syntax>| {
        q.node(
            &K_TACTIC_SEQ,
            vec![q.node(&K_TACTIC_SEQ1_INDENTED, vec![q.null(sep_by(q, tacs, ";"))])],
        )
    };
    let have = q.node(
        &K_TACTIC_HAVE,
        vec![
            q.atom("have"),
            q.node(&K_LET_CONFIG, vec![q.null(vec![])]),
            q.node(
                &K_LET_DECL,
                vec![q.node(
                    &K_LET_ID_DECL,
                    vec![
                        q.node(&K_LET_ID, vec![aux()]),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.atom(":="),
                        q.node(
                            &K_APP,
                            vec![
                                q.ident(
                                    "congrArg",
                                    N_CONGR_ARG.get(),
                                    vec![decl(N_CONGR_ARG.get())],
                                ),
                                q.null(vec![of_nat.clone(), h()]),
                            ],
                        ),
                    ],
                )],
            ),
        ],
    );
    let rw_rule = || q.node(&K_RW_RULE, vec![q.null(vec![]), aux_thm.clone()]);
    let rw = q.node(
        &K_RW_SEQ,
        vec![
            q.atom("rw"),
            q.node(&K_OPT_CONFIG, vec![q.null(vec![])]),
            q.node(
                &K_RW_RULE_SEQ,
                vec![
                    q.atom("["),
                    q.null(vec![rw_rule(), q.atom(","), rw_rule()]),
                    q.atom("]"),
                ],
            ),
            q.null(vec![q.node(
                &K_LOCATION,
                vec![
                    q.atom("at"),
                    q.node(&K_LOCATION_HYP, vec![q.null(vec![aux()])]),
                ],
            )]),
        ],
    );
    let first = q.node(
        &K_FIRST,
        vec![
            q.atom("first"),
            q.null(vec![
                q.node(
                    &K_GROUP,
                    vec![
                        q.atom("|"),
                        tseq(vec![
                            have,
                            rw,
                            q.node(&K_ASSUMPTION, vec![q.atom("assumption")]),
                        ]),
                    ],
                ),
                q.node(
                    &K_GROUP,
                    vec![
                        q.atom("|"),
                        tseq(vec![q.node(&K_TACTIC_RFL, vec![q.atom("rfl")])]),
                    ],
                ),
            ]),
        ],
    );
    let by_first = q.node(&K_BY_TACTIC, vec![q.atom("by"), tseq(vec![first])]);
    let then_branch = q.node(
        &K_APP,
        vec![
            q.ident(
                "isTrue",
                N_IS_TRUE.get(),
                vec![decl(N_DECIDABLE_IS_TRUE.get())],
            ),
            q.null(vec![paren(q, by_first)]),
        ],
    );
    let by_contra = q.node(
        &K_BY_TACTIC,
        vec![
            q.atom("by"),
            tseq(vec![
                q.node(&K_SUBST, vec![q.atom("subst"), q.null(vec![h()])]),
                q.node(&K_CONTRADICTION, vec![q.atom("contradiction")]),
            ]),
        ],
    );
    let else_branch = q.node(
        &K_APP,
        vec![
            is_false_ident(q),
            q.null(vec![q.node(
                &K_FUN,
                vec![
                    q.atom("fun"),
                    q.node(
                        &K_BASIC_FUN,
                        vec![q.null(vec![h()]), q.null(vec![]), q.atom("=>"), by_contra],
                    ),
                ],
            )]),
        ],
    );
    let cond = q.node(
        &K_EQ,
        vec![
            q.ident("x.ctorIdx", N_X_CTOR_IDX.get(), vec![]),
            q.atom("="),
            q.ident("y.ctorIdx", N_Y_CTOR_IDX.get(), vec![]),
        ],
    );
    let ite = q.node(
        &K_DEP_IF,
        vec![
            q.atom("if"),
            q.node(&K_BINDER_IDENT, vec![h()]),
            q.atom(":"),
            cond,
            q.atom("then"),
            then_branch,
            q.atom("else"),
            else_branch,
        ],
    );
    let lam = q.node(
        &K_FUN,
        vec![
            q.atom("fun"),
            q.node(
                &K_BASIC_FUN,
                vec![
                    q.null(vec![
                        q.ident("x", N_X_VAR.get(), vec![]),
                        q.ident("y", N_Y_VAR.get(), vec![]),
                    ]),
                    q.null(vec![]),
                    q.atom("=>"),
                    ite,
                ],
            ),
        ],
    );
    let ty = q.node(
        &K_APP,
        vec![
            q.ident(
                "DecidableEq",
                N_DECIDABLE_EQ.get(),
                vec![decl(N_DECIDABLE_EQ.get())],
            ),
            q.null(vec![mk_c_ident(decl_name)]),
        ],
    );
    q.node(
        &K_DECLARATION,
        vec![
            q.node(&K_DECL_MODIFIERS, (0..7).map(|_| q.null(vec![])).collect()),
            q.node(
                &K_INSTANCE,
                vec![
                    q.node(&super::util::K_ATTR_KIND, vec![q.null(vec![])]),
                    q.atom("instance"),
                    q.null(vec![]),
                    q.null(vec![]),
                    q.node(
                        &K_DECL_SIG,
                        vec![q.null(vec![]), q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])],
                    ),
                    q.node(
                        &K_DECL_VAL_SIMPLE,
                        vec![
                            q.atom(":="),
                            lam,
                            q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                            q.null(vec![]),
                        ],
                    ),
                ],
            ),
        ],
    )
}

/// `mkDecEqInstance declName`.
pub fn mk_dec_eq_instance(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_name: &Name,
) -> MetaResult<bool> {
    let n = decl_name.clone();
    let r: lean_types::Boxed<bool> =
        super::util::cmd::without_expose_from_ctors(c, decl_name, move |c| {
            let b = if super::util::cmd::is_enum_type(c, &n) {
                mk_dec_eq_enum(c, &n)?;
                true
            } else {
                mk_dec_eq(c, &n)?
            };
            Ok(lean_types::Boxed::new(b))
        })?;
    Ok(r.get())
}

/// `mkDecEqInstanceHandler declNames`: stops at the first type it cannot handle.
pub fn mk_dec_eq_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    let mut b = true;
    for n in decl_names {
        b = if b { mk_dec_eq_instance(c, n)? } else { false };
    }
    Ok(b)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEq",
        boxed
    )]
    pub fn mk_dec_eq(c: &mut lean_types::monad::CommandM<'_>, decl_name: Name) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::mk_dec_eq(c, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEqEnum",
        boxed
    )]
    pub fn mk_dec_eq_enum(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_dec_eq_enum(c, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEqInstance",
        boxed
    )]
    pub fn mk_dec_eq_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::mk_dec_eq_instance(c, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEqInstanceHandler",
        boxed
    )]
    pub fn mk_dec_eq_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_dec_eq_instance_handler(c, &names)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEqHeader",
        boxed
    )]
    pub fn mk_dec_eq_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_dec_eq_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkMatchOld",
        boxed
    )]
    pub fn mk_match_old(
        t: &mut TermM<'_>,
        ctx: Context,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_old(meta(t), &ctx, &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkMatchNew",
        boxed
    )]
    pub fn mk_match_new(
        t: &mut TermM<'_>,
        ctx: Context,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_new(meta(t), &ctx, &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkMatch",
        boxed
    )]
    pub fn mk_match(
        t: &mut TermM<'_>,
        ctx: Context,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match(meta(t), &ctx, &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkAuxFunction",
        boxed
    )]
    pub fn mk_aux_function(
        t: &mut TermM<'_>,
        ctx: Context,
        aux_fun_name: Name,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_function(
            meta(t),
            &ctx,
            &aux_fun_name,
            &ind_val,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkAuxFunctions",
        boxed
    )]
    pub fn mk_aux_functions(
        t: &mut TermM<'_>,
        ctx: Context,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_aux_functions(meta(t), &ctx)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkDecEqCmds",
        boxed
    )]
    pub fn mk_dec_eq_cmds(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_dec_eq_cmds(t, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkEnumOfNat",
        boxed
    )]
    pub fn mk_enum_of_nat(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_enum_of_nat(m, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.DecEq.0.Lean.Elab.Deriving.DecEq.mkEnumOfNatThm",
        boxed
    )]
    pub fn mk_enum_of_nat_thm(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_enum_of_nat_thm(m, &decl_name)
    }
}
