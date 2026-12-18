//! Port of Lean v4.37.0's `Lean.Elab.Deriving.Ord` (Lean/Elab/Deriving/Ord.lean): the `Ord`
//! deriving handler's code generation.
//!
//! Not ported yet (the compiled originals run): `mkOrdInstance` and `mkOrdInstanceHandler`
//! (CommandElabM).

use super::util::{self as u, K_APP, K_ATTR_KIND, K_DECL_ID, K_DECL_MODIFIERS, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_EXPLICIT_BINDER, K_TERMINATION_SUFFIX};
use super::util::{K_MATCH_DISCR, K_TYPE_SPEC};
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
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_TUPLE = ["Lean", "Parser", "Term", "tuple"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_FUN = ["Lean", "Parser", "Term", "fun"];
    K_BASIC_FUN = ["Lean", "Parser", "Term", "basicFun"];
    K_DEFINITION = ["Lean", "Parser", "Command", "definition"];
    K_OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    K_PARTIAL = ["Lean", "Parser", "Command", "partial"];
    K_MUTUAL = ["Lean", "Parser", "Command", "mutual"];
    K_SET_OPTION = ["Lean", "Parser", "Command", "set_option"];
    K_ATTRIBUTE = ["Lean", "Parser", "Command", "attribute"];
    K_ATTR_INSTANCE = ["Lean", "Parser", "Term", "attrInstance"];
    K_ATTR_SIMPLE = ["Lean", "Parser", "Attr", "simple"];
    N_ORDERING_THEN = ["Ordering", "then"];
    N_ORDERING_EQ = ["Ordering", "eq"];
    N_ORDERING_LT = ["Ordering", "lt"];
    N_ORDERING_GT = ["Ordering", "gt"];
    N_ORDERING = ["Ordering"];
    N_COMPARE = ["compare"];
    N_ORD_COMPARE = ["Ord", "compare"];
    N_H = ["h"];
    N_RFL = ["rfl"];
    N_COMPARE_EQ_EQ_MP = ["Nat", "compare_eq_eq", "mp"];
    N_COMPARE_EQ_EQ = ["Nat", "compare_eq_eq"];
    N_MATCH_IGNORE_UNUSED_ALTS = ["match", "ignoreUnusedAlts"];
    N_PARSER_TERM_MATCH = ["Lean", "Parser", "Term", "match"];
    N_METHOD_SPECS = ["method_specs"];
    N_X = ["x"];
    N_Y = ["y"];
    N_X_CTOR_IDX = ["x", "ctorIdx"];
    N_Y_CTOR_IDX = ["y", "ctorIdx"];
    N_A = ["a"];
    N_B = ["b"];
    N_ORD_CLASS = ["Ord"];
    N_MATCH_ON_SAME_CTOR = ["match_on_same_ctor"];
    NS_ORD = ["Lean", "Elab", "Deriving", "Ord"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    OPT_LINEAR_THRESHOLD = ["deriving", "ord", "linear_construction_threshold"];
    N_TRACE_ORD = ["Elab", "Deriving", "ord"];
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

/// An identifier of the quotation resolving to `full` and the namespace of the same name.
fn ordering(q: &Q, raw: &str, n: &LeanStatic<Name>) -> Syntax {
    q.ident(
        raw,
        n.get(),
        vec![decl(n.get()), Preresolved::namespace(n.get().clone())],
    )
}

fn compare_ident(q: &Q) -> Syntax {
    q.ident("compare", N_COMPARE.get(), vec![decl(N_ORD_COMPARE.get())])
}

fn lparen(q: &Q) -> Syntax {
    q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_ORD.get().clone(),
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

/// `` `(Ordering.then (compare $a $b) $rhs) `` for each compared field, the first outermost,
/// around `Ordering.eq`.
fn then_chain(m: &MetaM<'_>, pairs: &[(Syntax, Syntax)]) -> Syntax {
    let q = mkq(m);
    let mut rhs = ordering(&q, "Ordering.eq", &N_ORDERING_EQ);
    for (a, b) in pairs.iter().rev() {
        let cmp = q.node(
            &K_APP,
            vec![compare_ident(&q), q.null(vec![a.clone(), b.clone()])],
        );
        rhs = q.node(
            &K_APP,
            vec![
                ordering(&q, "Ordering.then", &N_ORDERING_THEN),
                q.null(vec![paren(&q, cmp), rhs]),
            ],
        );
    }
    rhs
}

fn match_alt(m: &MetaM<'_>, patterns: Vec<Syntax>, rhs: Syntax) -> Syntax {
    let q = mkq(m);
    let pats = sep_by(&q, patterns, ",");
    q.node(
        &K_MATCH_ALT,
        vec![q.atom("|"), q.null(vec![q.null(pats)]), q.atom("=>"), rhs],
    )
}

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

fn nat(n: &Nat) -> usize {
    crate::tactic::calls::nat_to_usize(n)
}

fn fresh(m: &mut MetaM<'_>, n: &Name) -> MetaResult<Syntax> {
    Ok(mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
        m.inner_mut(),
        n.clone(),
    )?))
}

/// `mkOrdHeader indVal`.
pub fn mk_ord_header(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Header> {
    u::mk_header(m, N_ORD_CLASS.get(), 2, ind_val)
}

/// `mkMatchOld.mkAlts`: per constructor, the comparison of its fields and the `lt`/`gt` cases
/// against the later constructors (the last constructor's two dropped).
fn mk_alts_old(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Vec<Syntax>> {
    let num_params = nat(ind_val.num_params());
    let num_indices = nat(ind_val.num_indices());
    let mut alts = Vec::new();
    for ctor_name in ind_val.ctors().iter() {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let three = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
            let mut ind_patterns = Vec::new();
            for _ in 0..num_indices {
                ind_patterns.push(hole(m));
            }
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut pairs = Vec::new();
            for _ in 0..num_params {
                args1.push(hole(m));
                args2.push(hole(m));
            }
            for i in 0..num_fields {
                let x = xs[num_params + i].clone();
                if crate::meta::infer_type::exports::is_proof(m, x.clone())? {
                    args1.push(hole(m));
                    args2.push(hole(m));
                } else if occurs_or_in_type(m, &x, &ty) {
                    let a = fresh(m, N_A.get())?;
                    args1.push(a.clone());
                    let q = mkq(m);
                    args2.push(q.node(&K_INACCESSIBLE, vec![q.atom(".("), a, q.atom(")")]));
                } else {
                    let a = fresh(m, N_A.get())?;
                    let b = fresh(m, N_B.get())?;
                    args1.push(a.clone());
                    args2.push(b.clone());
                    pairs.push((a, b));
                }
            }
            let l_pat = ctor_pattern(m, ctor_name, args1);
            let r_pat = ctor_pattern(m, ctor_name, args2);
            let mut patterns = ind_patterns.clone();
            patterns.push(l_pat.clone());
            patterns.push(r_pat);
            let mut lt_patterns = ind_patterns.clone();
            lt_patterns.push(l_pat.clone());
            lt_patterns.push(hole(m));
            let mut gt_patterns = ind_patterns;
            gt_patterns.push(hole(m));
            gt_patterns.push(l_pat);
            let rhs = then_chain(m, &pairs);
            let q = mkq(m);
            Ok(vec![
                match_alt(m, patterns, rhs),
                match_alt(m, lt_patterns, ordering(&q, "Ordering.lt", &N_ORDERING_LT)),
                match_alt(m, gt_patterns, ordering(&q, "Ordering.gt", &N_ORDERING_GT)),
            ])
        })?;
        alts.extend(three);
    }
    alts.pop();
    alts.pop();
    Ok(alts)
}

/// `mkMatchOld header indVal`: the quadratic construction.
pub fn mk_match_old(
    m: &mut MetaM<'_>,
    header: &Header,
    ind_val: &InductiveVal,
) -> MetaResult<Syntax> {
    let discrs = u::mk_discrs(m, header, ind_val);
    let alts = mk_alts_old(m, ind_val)?;
    let q = mkq(m);
    Ok(match_term(&q, discrs, alts))
}

/// `mkMatchNew header indVal`: the linear construction through `casesOn` on two values of the
/// same constructor, after comparing the constructor indices.
pub fn mk_match_new(
    m: &mut MetaM<'_>,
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
    let num_ctors = ctors.len();
    let mut alts = Vec::with_capacity(num_ctors);
    for ctor_name in &ctors {
        let ci = ctor_info(m, ctor_name)?;
        let num_fields = nat(ci.num_fields());
        let ty = ci.to_constant_val().r#type().clone();
        let alt = m.forall_telescope_reducing(ty, false, false, |m, xs, ty| {
            let ty = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ty)?;
            let mut args1 = Vec::new();
            let mut args2 = Vec::new();
            let mut pairs = Vec::new();
            for i in 0..num_fields {
                let x = xs[num_params + i].clone();
                if occurs_or_in_type(m, &x, &ty) {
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
                    let x_type = m.infer_type(x.clone())?;
                    if crate::tactic::calls::is_prop(m, x_type)? {
                        continue;
                    }
                    pairs.push((a, b));
                }
            }
            let rhs = then_chain(m, &pairs);
            if args1.is_empty() {
                let q = mkq(m);
                args1.push(q.node(&K_TUPLE, vec![lparen(&q), q.null(vec![]), q.atom(")")]));
            }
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
    let h = || q.ident("h", N_H.get(), vec![]);
    let cmp = q.node(
        &K_APP,
        vec![
            compare_ident(&q),
            q.null(vec![ctor_idx_of(&x1), ctor_idx_of(&x2)]),
        ],
    );
    let discr = q.node(&K_MATCH_DISCR, vec![q.null(vec![h(), q.atom(":")]), cmp]);
    let simple_alt = |raw: &str, n: &LeanStatic<Name>| {
        q.node(
            &K_MATCH_ALT,
            vec![
                q.atom("|"),
                q.null(vec![q.null(vec![ordering(&q, raw, n)])]),
                q.atom("=>"),
                ordering(&q, raw, n),
            ],
        )
    };
    let mp = q.node(
        &K_APP,
        vec![
            q.ident(
                "Nat.compare_eq_eq.mp",
                N_COMPARE_EQ_EQ_MP.get(),
                vec![Preresolved::decl(
                    N_COMPARE_EQ_EQ.get().clone(),
                    lean_types::List::from_vec(vec![lean_obj::LString::new("mp")]),
                )],
            ),
            q.null(vec![h()]),
        ],
    );
    let mut eq_args = vec![x1.clone(), x2.clone(), paren(&q, mp)];
    eq_args.extend(alts);
    let eq_alt = q.node(
        &K_MATCH_ALT,
        vec![
            q.atom("|"),
            q.null(vec![q.null(vec![ordering(
                &q,
                "Ordering.eq",
                &N_ORDERING_EQ,
            )])]),
            q.atom("=>"),
            q.node(
                &K_APP,
                vec![mk_c_ident(&cases_on_same_ctor_name), q.null(eq_args)],
            ),
        ],
    );
    Ok(match_term(
        &q,
        vec![discr],
        vec![
            simple_alt("Ordering.lt", &N_ORDERING_LT),
            simple_alt("Ordering.gt", &N_ORDERING_GT),
            eq_alt,
        ],
    ))
}

/// `mkMatch header indVal`: the linear construction from
/// `deriving.ord.linear_construction_threshold` constructors on.
pub fn mk_match(m: &mut MetaM<'_>, header: &Header, ind_val: &InductiveVal) -> MetaResult<Syntax> {
    let num_ctors = ind_val.ctors().iter().count();
    let threshold = crate::core::rt::options::get_nat(m.options(), OPT_LINEAR_THRESHOLD.get(), 10);
    if num_ctors >= threshold {
        mk_match_new(m, header, ind_val)
    } else {
        mk_match_old(m, header, ind_val)
    }
}

fn ordering_def(q: &Q, name: &Name, binders: Vec<Syntax>, body: Syntax, partial: bool) -> Syntax {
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
                            q.null(vec![q.node(
                                &K_TYPE_SPEC,
                                vec![q.atom(":"), ordering(q, "Ordering", &N_ORDERING)],
                            )]),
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

/// `mkAuxFunction ctx i`: the comparison function of the `i`th mutual type.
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
    let header = mk_ord_header(m, &ind_val)?;
    let mut body = mk_match(m, &header, &ind_val)?;
    if ctx.use_partial() {
        let arg_names: Vec<Name> = header.arg_names().iter().cloned().collect();
        let let_decls = u::mk_local_instance_let_decls(m, ctx, N_ORD_CLASS.get(), &arg_names)?;
        body = u::mk_let(m, &let_decls, body);
    }
    let binders: Vec<Syntax> = header
        .binders()
        .iter()
        .map(|b| Syntax::from_obj(b.clone().into_obj()))
        .collect();
    let q = mkq(m);
    Ok(ordering_def(
        &q,
        &aux_fun_name,
        binders,
        body,
        ctx.use_partial(),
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

/// `mkOrdInstanceCmds declName`: the comparison functions, the instance commands and, unless
/// partial, `attribute [method_specs]` on the instance.
pub fn mk_ord_instance_cmds(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Vec<Syntax>> {
    let ctx = u::mk_context(t, N_ORD_CLASS.get(), "ord", decl_name, false)?;
    let mut cmds = vec![mk_mutual_block(t.inner_mut(), &ctx)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        &ctx,
        N_ORD_CLASS.get(),
        &[decl_name.clone()],
        true,
    )?);
    let m: &mut MetaM<'_> = t.inner_mut();
    if !ctx.use_partial() {
        let q = mkq(m);
        let attr = q.node(
            &K_ATTR_INSTANCE,
            vec![
                q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
                q.node(
                    &K_ATTR_SIMPLE,
                    vec![
                        q.ident("method_specs", N_METHOD_SPECS.get(), vec![]),
                        q.null(vec![]),
                    ],
                ),
            ],
        );
        cmds.push(q.node(
            &K_ATTRIBUTE,
            vec![
                q.atom("attribute"),
                q.atom("["),
                q.null(vec![attr]),
                q.atom("]"),
                q.null(vec![mk_ident(ctx.inst_name())]),
            ],
        ));
    }
    super::refl_beq::trace_cmds(m, N_TRACE_ORD.get(), &cmds)?;
    Ok(cmds)
}

/// `mkOrdEnumFun ctx name`: `def aux (x y : T) : Ordering := compare x.ctorIdx y.ctorIdx`.
pub fn mk_ord_enum_fun(m: &mut MetaM<'_>, ctx: &Context, name: &Name) -> MetaResult<Syntax> {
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
    let body = q.node(
        &K_APP,
        vec![
            compare_ident(&q),
            q.null(vec![
                q.ident("x.ctorIdx", N_X_CTOR_IDX.get(), vec![]),
                q.ident("y.ctorIdx", N_Y_CTOR_IDX.get(), vec![]),
            ]),
        ],
    );
    Ok(ordering_def(&q, &aux_fun_name, vec![binder], body, false))
}

/// `mkOrdEnumCmd name`.
pub fn mk_ord_enum_cmd(t: &mut TermM<'_>, name: &Name) -> MetaResult<Vec<Syntax>> {
    let ctx = u::mk_context(t, N_ORD_CLASS.get(), "ord", name, true)?;
    let mut cmds = vec![mk_ord_enum_fun(t.inner_mut(), &ctx, name)?];
    cmds.extend(u::mk_instance_cmds(
        t,
        &ctx,
        N_ORD_CLASS.get(),
        &[name.clone()],
        true,
    )?);
    let m: &mut MetaM<'_> = t.inner_mut();
    super::refl_beq::trace_cmds(m, N_TRACE_ORD.get(), &cmds)?;
    Ok(cmds)
}

/// `mkOrdInstance declName`: the enumeration or general construction.
pub fn mk_ord_instance(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_name: &Name,
) -> MetaResult<()> {
    let mk: fn(&mut TermM<'_>, &Name) -> MetaResult<Vec<Syntax>> =
        if super::util::cmd::is_enum_type(c, decl_name) {
            mk_ord_enum_cmd
        } else {
            mk_ord_instance_cmds
        };
    super::util::cmd::derive_each(c, decl_name, mk)
}

/// `mkOrdInstanceHandler declNames`.
pub fn mk_ord_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        mk_ord_instance(c, n)?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdInstanceHandler",
        boxed
    )]
    pub fn mk_ord_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_ord_instance_handler(c, &names)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdInstance",
        boxed
    )]
    pub fn mk_ord_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_ord_instance(c, &decl_name)
    }

    fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
        t.inner_mut()
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdHeader",
        boxed
    )]
    pub fn mk_ord_header(t: &mut TermM<'_>, ind_val: InductiveVal) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_ord_header(meta(t), &ind_val)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkMatchOld",
        boxed
    )]
    pub fn mk_match_old(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_old(meta(t), &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkMatchNew",
        boxed
    )]
    pub fn mk_match_new(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match_new(meta(t), &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkMatch",
        boxed
    )]
    pub fn mk_match(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_match(meta(t), &header, &ind_val)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkAuxFunction",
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
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkMutualBlock",
        boxed
    )]
    pub fn mk_mutual_block(t: &mut TermM<'_>, ctx: &Context) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_mutual_block(meta(t), ctx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdInstanceCmds",
        boxed
    )]
    pub fn mk_ord_instance_cmds(t: &mut TermM<'_>, decl_name: Name) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_ord_instance_cmds(
            t, &decl_name,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdEnumFun", boxed, red_arg(x0 borrowed, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_ord_enum_fun(t: &mut TermM<'_>, ctx: &Context, name: Name) -> MetaResult<Syntax> {
        crate::tactic::init_ports();
        super::mk_ord_enum_fun(meta(t), ctx, &name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Ord.0.Lean.Elab.Deriving.Ord.mkOrdEnumCmd",
        boxed
    )]
    pub fn mk_ord_enum_cmd(t: &mut TermM<'_>, name: Name) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_ord_enum_cmd(t, &name)?))
    }
}
