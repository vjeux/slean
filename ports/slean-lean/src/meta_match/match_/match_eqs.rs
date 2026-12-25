//! Port of Lean v4.37.0's `Lean.Meta.Match.MatchEqs` (`Lean/Meta/Match/MatchEqs.lean`): the
//! equation theorems, splitters and congruence equations of matchers, realized on demand (each
//! congruence equation on its own; the match equations as their instances), with the `String`
//! literal machinery (`strLitCodes`, `strLitChain`) and `splitDiteTree` for value patterns.

use crate::core::rt::message::{indent_expr, of_list as msg_of_list};
use crate::data::vocab::expr_odb::get_arg;
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::basic_misc::or_else;
use crate::meta_match::match_::alt_telescopes::{forall_alt_telescope, forall_alt_vars_telescope};
use crate::meta_match::match_::matcher_info::{
    get_matcher_info_core_q, get_num_discr_eqs, get_num_eqs_from_discr_infos, overlaps_is_empty,
    overlaps_overlapping,
};
use crate::meta_match::match_::named_patterns::{is_named_pattern, unfold_named_pattern};
use crate::meta_match::match_::simp_h::simp_h_q;
use crate::meta_match::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{
    ConstantValApi, Declaration, DefinitionSafety, DefinitionVal, DefinitionValApi,
    ReducibilityHints, TheoremVal, TheoremValApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::r#match::match_eqs_ext::{MatchEqns, MatchEqnsApi};
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, MatcherInfo, MatcherInfoApi,
};
use lean_types::lean::meta::tactic::cases::ByCasesSubgoalApi;
use lean_types::prelude::*;

names! {
    MATCH_EQS = "Meta.Match.matchEqs";
    NAT_INTERNAL_ELIM_OFFSET = "Nat.Internal.elimOffset";
    FALSE = "False";
    HEQ = "heq";
}

fn expr_list_msg(es: &[Expr]) -> lean_types::lean::message::MessageData {
    msg_of_list(list(
        es.iter().map(crate::core::rt::message::of_expr).collect(),
    ))
}

/// `mkAppDiscrEqs alt heqs numDiscrEqs`: `alt` applied to the equations of `heqs` it expects.
pub fn mk_app_discr_eqs(
    m: &mut MetaM<'_>,
    alt: &Expr,
    heqs: &[Expr],
    num_discr_eqs: usize,
) -> R<Expr> {
    let ty = infer_type(m, alt)?;
    mk_app_discr_eqs_go(m, alt, heqs, num_discr_eqs, alt.clone(), ty, 0)
}

/// `mkAppDiscrEqs.go e ty i`: the remaining equalities applied, from the `i`th.
fn mk_app_discr_eqs_go(
    m: &mut MetaM<'_>,
    alt: &Expr,
    heqs: &[Expr],
    num_discr_eqs: usize,
    e: Expr,
    ty: Expr,
    i: usize,
) -> R<Expr> {
    let (mut e, mut ty, mut i) = (e, ty, i);
    'outer: while i < num_discr_eqs {
        let ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            ..
        } = ty.view()
        else {
            return throw_error(
                m,
                m!(
                    "expecting ",
                    num_discr_eqs,
                    " equalities, but found type",
                    indent_expr(alt)
                ),
            );
        };
        let (n, d, b) = (n.clone(), d.clone(), b.clone());
        for heq in heqs {
            let t = infer_type(m, heq)?;
            if is_def_eq(m, &t, &d)? {
                e = Expr::app(e, heq.clone());
                ty = slean_leanobj::instantiate::instantiate1(&b, heq);
                i += 1;
                continue 'outer;
            }
        }
        return throw_error(
            m,
            m!(
                "Could not find equation ",
                n,
                " : ",
                d,
                " among ",
                expr_list_msg(heqs)
            ),
        );
    }
    Ok(e)
}

/// `substSomeVar mvarId`.
fn subst_some_var(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<Vec<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        for local_decl in lctx_decls(m.lctx()) {
            if let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_q(m, local_decl.type_())?
                && is_fvar(&lhs)
                && !depends_on(m, &rhs, &fvar_id_of(&lhs))?
                && let Some(mvar_id) = crate::meta::meta_tactic::subst::exports::subst_q(
                    m,
                    mvar_id.clone(),
                    fvar_id_of(&lhs),
                )?
                .get()
            {
                return Ok(vec![mvar_id.clone()]);
            }
        }
        throw_error(m, m!("substSomeVar failed"))
    })
}

fn name_eq_closure(n: &Name) -> Obj {
    let n = lean_obj::Shared::new(n.clone());
    Closure::from_fn(1, move |mut args: Vec<Obj>| {
        let x = Name::from_obj(args.pop().expect("one argument"));
        Obj::boxed((x == *n.get()) as usize)
    })
    .into_obj()
}

/// `unfoldElimOffset mvarId`.
fn unfold_elim_offset(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<MVarId> {
    let target = get_mvar_type(m, mvar_id)?;
    let p = Closure::from_fn(1, |mut args: Vec<Obj>| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        Obj::boxed(is_const_of(&e, NAT_INTERNAL_ELIM_OFFSET.get()) as usize)
    });
    if crate::data::util::find_expr::find_q(&p.into_obj(), &target)
        .get()
        .is_none()
    {
        return throw_error(
            m,
            m!("goal's target does not contain `Nat.Internal.elimOffset`"),
        );
    }
    crate::meta::meta_tactic::delta::exports::delta_target(
        m,
        mvar_id.clone(),
        name_eq_closure(NAT_INTERNAL_ELIM_OFFSET.get()),
    )
}

// ----- `String` literals: codes, `dite` rewriting and chains of tests (v4.37) -----

names! {
    STR_LIT_CODES = "strLitCodes";
    STR_LIT_CHAIN = "strLitChain";
    STRING_INTERNAL_CODE = "String.Internal.code";
    STRING_INTERNAL_NE_OF_CODE = "String.Internal.ne_of_code";
    EQ_NAME = "Eq";
    EQ_REFL = "Eq.refl";
    NAT_NAME = "Nat";
    BOOL_NAME = "Bool";
    BOOL_FALSE = "Bool.false";
    AND_NAME = "And";
    AND_INTRO = "And.intro";
    STRING_NAME = "String";
    DITE = "dite";
    DITE_EQ_LEFT = "dite_eq_left";
    DITE_EQ_OF_NOT = "dite_eq_of_not";
    DITE_NDREC_SYMM_CASES = "dite_ndrec_symm_cases";
    EQ_NDREC_SYMM = "Eq.ndrec_symm";
    CONGR_FUN = "congrFun";
    HEQ_NAME = "HEq";
    HEQ_OF_EQ = "heq_of_eq";
    UNIT_UNIT = "Unit.unit";
    NOT_NAME = "Not";
    H_NAME = "h";
    R_NAME = "r";
    CONTRADICTION = "contradiction";
}

/// `StrLitCodes` (private): a `String` literal ↦ the numeral `n` with `String.Internal.code s = n`
/// and a proof of this equation (see `getStrLitCodes`).
type StrLitCodes = std::collections::HashMap<String, (Expr, Expr)>;

/// The string of a `String` literal (`.lit (.strVal s)`).
fn str_lit_of(e: &Expr) -> Option<lean_obj::LString> {
    crate::meta::lit_values::get_string_value_q(e)
}

/// `hasStrLitCode e`: a `String` literal with at most `256` characters (the kernel evaluates
/// `String.Internal.codeOfList` with one multiplication per character, on a growing number).
fn has_str_lit_code(e: &Expr) -> bool {
    str_lit_of(e).is_some_and(|s| s.as_str().chars().count() <= 256)
}

/// `minStrLits` (private): the minimum number of `String` literals of a matcher for which the
/// auxiliary theorems `strLitCodes` and `strLitChain` are generated.
const MIN_STR_LITS: usize = 32;

/// `ForEachExpr.visit g e`'s cache: the subterms already visited, up to structural equality.
#[derive(Default)]
struct VisitedExprs(std::collections::HashMap<u32, Vec<Expr>>);

impl VisitedExprs {
    fn contains(&self, e: &Expr) -> bool {
        self.0
            .get(&(e.data() as u32))
            .is_some_and(|v| v.iter().any(|x| expr_eqv(x, e)))
    }
    fn insert(&mut self, e: &Expr) {
        self.0.entry(e.data() as u32).or_default().push(e.clone());
    }
}

/// `e.forEach' g` (`Lean.Util.ForEachExpr`): `g` on each subterm (each structurally different one
/// once), entering the children of those for which it returns `true`: binder domains then bodies,
/// a `let`'s type, value and body, an application's function then argument, the term of metadata
/// and projections.
fn for_each_expr_prime(e: &Expr, g: &mut dyn FnMut(&Expr) -> bool) {
    fn visit(e: &Expr, g: &mut dyn FnMut(&Expr) -> bool, cache: &mut VisitedExprs) {
        if cache.contains(e) {
            return;
        }
        if g(e) {
            match e.view() {
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    visit(binder_type, g, cache);
                    visit(body, g, cache);
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    visit(r#type, g, cache);
                    visit(value, g, cache);
                    visit(body, g, cache);
                }
                ExprView::App { r#fn, arg } => {
                    visit(r#fn, g, cache);
                    visit(arg, g, cache);
                }
                ExprView::Mdata { expr, .. } => visit(expr, g, cache),
                ExprView::Proj { r#struct, .. } => visit(r#struct, g, cache),
                _ => {}
            }
        }
        cache.insert(e);
    }
    visit(e, g, &mut VisitedExprs::default());
}

/// `hasMinStrLits e`: at least `minStrLits` different `String` literals with a code occur in `e`.
fn has_min_str_lits(e: &Expr) -> bool {
    let mut lits: std::collections::HashSet<String> = std::collections::HashSet::new();
    for_each_expr_prime(e, &mut |e| {
        if lits.len() >= MIN_STR_LITS {
            return false;
        }
        if has_str_lit_code(e) {
            let s = str_lit_of(e).expect("a string literal");
            lits.insert(s.as_str().to_string());
        }
        true
    });
    lits.len() >= MIN_STR_LITS
}

/// `collectStrLits e`: the `String` literals with a code occurring in `e`, without duplicates, in
/// traversal order.
fn collect_str_lits(e: &Expr) -> Vec<String> {
    let mut lits: Vec<String> = Vec::new();
    let mut visited: std::collections::HashSet<String> = std::collections::HashSet::new();
    for_each_expr_prime(e, &mut |e| {
        if has_str_lit_code(e)
            && let Some(s) = str_lit_of(e)
        {
            let s = s.as_str().to_string();
            if visited.insert(s.clone()) {
                lits.push(s);
            }
        }
        true
    });
    lits
}

/// `Expr.cleanupAnnotations e`, the discriminant of `let_expr`/`match_expr`.
fn cleanup(e: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e.clone())
}

/// `mkAnd p q`.
fn mk_and(p: Expr, q: Expr) -> Expr {
    mk_app_n(mk_const0(AND_NAME.get()), &[p, q])
}

/// `mkNot p`.
fn mk_not(p: Expr) -> Expr {
    Expr::app(mk_const0(NOT_NAME.get()), p)
}

/// `@Eq.{1} α a b`.
fn mk_eq1(alpha: Expr, a: Expr, b: Expr) -> Expr {
    mk_app_n(
        mk_const(
            EQ_NAME.get().clone(),
            list(vec![lean_types::lean::level::Level::succ(
                lean_types::lean::level::Level::zero(),
            )]),
        ),
        &[alpha, a, b],
    )
}

/// `mkStrLit s`.
fn mk_str_lit(s: &str) -> Expr {
    crate::data::vocab::expr::mk_str_lit(lean_obj::LString::new(s))
}

/// The value of a definition or theorem (`ConstantInfo.value?` without opaque definitions).
fn const_value_q(ci: &lean_types::lean::declaration::ConstantInfo) -> Option<Expr> {
    crate::data::vocab::declaration::value_q(ci.clone(), false)
        .get()
        .cloned()
}

/// `getStrLitCodes matchDeclName`: the codes of the `String` literals of the matcher's definition
/// (only those with at most `256` characters), empty when there are fewer than `minStrLits`
/// different ones. They are computed once, in the auxiliary theorem
/// `matchDeclName.strLitCodes : code "a" = n₁ ∧ code "b" = n₂ ∧ …` (private), and each proof is a
/// projection of it.
fn get_str_lit_codes(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<StrLitCodes> {
    let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
        return Ok(StrLitCodes::new());
    };
    if crate::meta_match::match_::matcher_info::num_alts(&match_info) < MIN_STR_LITS {
        return Ok(StrLitCodes::new());
    }
    let ci = crate::core::rt::monad_env::get_const_info(m, match_decl_name.clone())?;
    let Some(value) = const_value_q(&ci) else {
        return Ok(StrLitCodes::new());
    };
    if !has_min_str_lits(&value) {
        return Ok(StrLitCodes::new());
    }
    let thm_name = name_append(
        &crate::core::modifiers::mk_private_name(&m.env(), match_decl_name.clone()),
        STR_LIT_CODES.get(),
    );
    {
        let value = lean_obj::Shared::new(value);
        let thm_name2 = lean_obj::Shared::new(thm_name.clone());
        let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
            let mk_fact = |lit: &str| -> (Expr, Expr) {
                let (n, h) = crate::meta::string_lit_proof::mk_string_lit_code_proof(lit);
                let code = Expr::app(mk_const0(STRING_INTERNAL_CODE.get()), mk_str_lit(lit));
                (mk_eq1(mk_const0(NAT_NAME.get()), code, n), h)
            };
            let lits = collect_str_lits(value.get());
            let (last, init) = lits.split_last().expect("at least `minStrLits` literals");
            let (ty, val) = init.iter().rev().fold(mk_fact(last), |(ty, val), lit| {
                let (fact, h) = mk_fact(lit);
                (
                    mk_and(fact.clone(), ty.clone()),
                    mk_app_n(mk_const0(AND_INTRO.get()), &[fact, ty, h, val]),
                )
            });
            add_decl(m, thm_decl(thm_name2.get().clone(), List::nil(), ty, val))
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj)
        });
        crate::meta::realize::exports::realize_const(
            m,
            match_decl_name.clone(),
            thm_name.clone(),
            realize.into_obj(),
        )?;
    }
    // The literals and their codes, from the statement of the theorem (`code lit = n`).
    let get_code = |fact: &Expr| -> (String, Expr) {
        match app_arg(&app_fn(fact)).view() {
            ExprView::App { arg, .. } if str_lit_of(arg).is_some() => (
                str_lit_of(arg)
                    .expect("a string literal")
                    .as_str()
                    .to_string(),
                app_arg(fact),
            ),
            _ => unreachable!("`strLitCodes` states `code lit = n`"),
        }
    };
    let mut codes = StrLitCodes::new();
    let thm_ci = crate::core::rt::monad_env::get_const_info(m, thm_name.clone())?;
    let mut ty = crate::data::vocab::declaration::to_constant_val(&thm_ci)
        .r#type()
        .clone();
    let mut proof = mk_const0(&thm_name);
    loop {
        let t = cleanup(&ty);
        if !is_app_of_arity(&t, AND_NAME.get(), 2) {
            break;
        }
        let (fact, rest) = (get_arg(&t, 0), get_arg(&t, 1));
        let (lit, n) = get_code(&fact);
        codes.insert(
            lit,
            (
                n,
                Expr::proj(AND_NAME.get().clone(), Nat::small(0), proof.clone()),
            ),
        );
        ty = rest;
        proof = Expr::proj(AND_NAME.get().clone(), Nat::small(1), proof);
    }
    let (lit, n) = get_code(&ty);
    codes.insert(lit, (n, proof));
    Ok(codes)
}

/// `mkStrLitNeProof codes a b s₁ s₂`: a proof of `¬ a = b` for the different `String` literals
/// `a` (`s₁`) and `b` (`s₂`): their codes compared when both have one, else their characters at
/// the first position where they differ (`mkStringLitNeProof`).
fn mk_str_lit_ne_proof(
    m: &mut MetaM<'_>,
    codes: &StrLitCodes,
    a: &Expr,
    b: &Expr,
    s1: &str,
    s2: &str,
) -> R<Expr> {
    if let (Some((n1, h1)), Some((n2, h2))) = (codes.get(s1), codes.get(s2)) {
        let h = mk_app_n(
            mk_const(
                EQ_REFL.get().clone(),
                list(vec![lean_types::lean::level::Level::succ(
                    lean_types::lean::level::Level::zero(),
                )]),
            ),
            &[mk_const0(BOOL_NAME.get()), mk_const0(BOOL_FALSE.get())],
        );
        return Ok(mk_app_n(
            mk_const0(STRING_INTERNAL_NE_OF_CODE.get()),
            &[
                a.clone(),
                b.clone(),
                n1.clone(),
                n2.clone(),
                h1.clone(),
                h2.clone(),
                h,
            ],
        ));
    }
    // `mkCharNeProof`.
    let p = crate::meta::string_lit_proof::mk_string_lit_ne_proof(m, s1, s2)?;
    Ok(crate::meta::app_builder::mk_expected_prop_hint(
        p,
        mk_not(mk_eq1(mk_const0(STRING_NAME.get()), a.clone(), b.clone())),
    ))
}

/// `e.beta args` for one argument.
fn beta1(f: &Expr, a: &Expr) -> Expr {
    crate::data::vocab::expr2::beta(f.clone(), LArray::from_vec(vec![a.clone()]))
}

/// `rwStringLitDite? codes mvarId`: a goal `dite (a = b) t e = rhs` on `String` literals `a`, `b`
/// rewritten to the selected branch (distinct literals proved distinct by `mkStrLitNeProof`).
fn rw_string_lit_dite_q(
    m: &mut MetaM<'_>,
    codes: &StrLitCodes,
    mvar_id: &MVarId,
) -> R<Option<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let target = get_mvar_type(m, mvar_id)?;
        if !is_app_of_arity(&target, EQ_NAME.get(), 3) {
            return Ok(None);
        }
        let (lhs, rhs) = (cleanup(&get_arg(&target, 1)), get_arg(&target, 2));
        if !is_app_of_arity(&lhs, DITE.get(), 5) {
            return Ok(None);
        }
        let dite = get_app_fn(&lhs).clone();
        let args = get_app_args(&lhs);
        let (alpha, c, h, t, e) = (
            args[0].clone(),
            args[1].clone(),
            args[2].clone(),
            args[3].clone(),
            args[4].clone(),
        );
        let c_clean = cleanup(&c);
        if !is_app_of_arity(&c_clean, EQ_NAME.get(), 3) {
            return Ok(None);
        }
        let (a, b) = (get_arg(&c_clean, 1), get_arg(&c_clean, 2));
        let Some(s1) = str_lit_of(&a) else {
            return Ok(None);
        };
        let Some(s2) = str_lit_of(&b) else {
            return Ok(None);
        };
        let us = const_levels(&dite);
        let tag = get_tag(m, mvar_id)?;
        if s1.as_str() == s2.as_str() {
            let hc = mk_eq_refl(m, a.clone())?;
            let proof = mk_app_n(
                mk_const(DITE_EQ_LEFT.get().clone(), us),
                &[c, h, hc.clone(), alpha, t.clone(), e],
            );
            let new_ty = mk_eq(m, beta1(&t, &hc), rhs)?;
            let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, new_ty, tag)?;
            let val = crate::meta::app_builder::mk_eq_trans(m, proof, mvar_new.clone())?;
            assign(m, mvar_id, val);
            Ok(Some(mvar_id_of(&mvar_new)))
        } else {
            let hc = mk_str_lit_ne_proof(m, codes, &a, &b, s1.as_str(), s2.as_str())?;
            // The new goal is `e hc = rhs`, under the binder `dite_eq_of_not` expects without
            // abstracting `hc` (`e h` and `e hc` are definitionally equal by proof irrelevance).
            let new_ty = mk_eq(m, beta1(&e, &hc), rhs.clone())?;
            let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, new_ty, tag)?;
            let proof = Expr::lam(
                H_NAME.get().clone(),
                mk_not(c.clone()),
                mvar_new.clone(),
                lean_types::lean::expr::BinderInfo::Default,
            );
            assign(
                m,
                mvar_id,
                mk_app_n(
                    mk_const(DITE_EQ_OF_NOT.get().clone(), us),
                    &[c, h, alpha, t, e, rhs, hc, proof],
                ),
            );
            Ok(Some(mvar_id_of(&mvar_new)))
        }
    })
}

/// `stripDiscrEqProofs matchDeclName mvarId`: the proofs of the discriminant equalities the
/// matcher applies its tests to (`match h : x with …`) removed from both sides of the goal, so
/// that `rwStringLitDite?` and `splitDiteTree` see bare `dite`s: the goal `f p₁ … pₙ = g q₁ … qₙ`
/// is replaced by `f = g` (its original assigned `congrFun (… (congrFun ?h p₁) …) pₙ`).
fn strip_discr_eq_proofs(m: &mut MetaM<'_>, match_decl_name: &Name, mvar_id: MVarId) -> R<MVarId> {
    let mv = mvar_id.clone();
    m.with_mvar_context(&mv, |m| {
        let Some(info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
            return Ok(mvar_id);
        };
        let n = get_num_discr_eqs(&info);
        if n == 0 {
            return Ok(mvar_id);
        }
        let mvar_id = crate::meta::meta_tactic::replace::exports::modify_target_eq_lhs(
            m,
            mvar_id,
            whnf_core_closure(),
        )?;
        let target = cleanup(&get_mvar_type(m, &mvar_id)?);
        if !is_app_of_arity(&target, EQ_NAME.get(), 3) {
            return Ok(mvar_id);
        }
        let eq = get_app_fn(&target).clone();
        let (lhs, rhs) = (get_arg(&target, 1), get_arg(&target, 2));
        let lhs_args = get_app_args(&lhs);
        let rhs_args = get_app_args(&rhs);
        if !(lhs_args.len() >= n && rhs_args.len() >= n) {
            return Ok(mvar_id);
        }
        let ps = lhs_args[lhs_args.len() - n..].to_vec();
        let qs = rhs_args[rhs_args.len() - n..].to_vec();
        for p in ps.iter().chain(qs.iter()) {
            if !crate::meta::infer_type::is_proof(m, p)? {
                return Ok(mvar_id);
            }
        }
        let f = crate::data::vocab::expr::get_app_prefix(&lhs, &nat(lhs_args.len() - n));
        let g = crate::data::vocab::expr::get_app_prefix(&rhs, &nat(rhs_args.len() - n));
        let f_type = infer_type(m, &f)?;
        let g_type = infer_type(m, &g)?;
        if !is_def_eq(m, &f_type, &g_type)? {
            return Ok(mvar_id);
        }
        // `fType` is in the universe of `lhs`'s type: the removed arguments are proofs.
        let us = const_levels(&eq);
        let tag = get_tag(m, &mvar_id)?;
        let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(
            m,
            mk_app_n(eq, &[f_type.clone(), f.clone(), g.clone()]),
            tag,
        )?;
        let congr_fun = mk_const(
            CONGR_FUN.get().clone(),
            List::cons(lean_types::lean::level::Level::zero(), us),
        );
        let mut proof = mvar_new.clone();
        let (mut f, mut g, mut f_type) = (f, g, f_type);
        for p in &ps {
            let ft = crate::meta::whnf::exports::whnf_core(m, f_type.clone())?;
            let ExprView::ForallE {
                binder_name: x,
                binder_type: alpha,
                body: beta,
                ..
            } = ft.view()
            else {
                return Ok(mvar_id);
            };
            let (x, alpha, beta) = (x.clone(), alpha.clone(), beta.clone());
            proof = mk_app_n(
                congr_fun.clone(),
                &[
                    alpha.clone(),
                    Expr::lam(
                        x,
                        alpha,
                        beta.clone(),
                        lean_types::lean::expr::BinderInfo::Default,
                    ),
                    f.clone(),
                    g.clone(),
                    proof,
                    p.clone(),
                ],
            );
            f = Expr::app(f, p.clone());
            g = Expr::app(g, p.clone());
            f_type = slean_leanobj::instantiate::instantiate1(&beta, p);
        }
        assign(m, &mvar_id, proof);
        Ok(mvar_id_of(&mvar_new))
    })
}

/// `StrLitChain` (private): a matcher whose definition starts with a chain of tests on `String`
/// literals `dite (x = "a₁") (Eq.ndrec_symm (alt₁ ())) fun _ => dite (x = "a₂") … e`, `x` its only
/// discriminant.
struct StrLitChain {
    /// The number of arguments of the matcher.
    arity: usize,
    /// The position of the discriminant in the arguments of the matcher.
    discr_pos: usize,
    /// The literals tested by the chain.
    lits: Vec<String>,
    /// `alt_pos[i]`: the position, in the arguments of the matcher, of the alternative for
    /// `lits[i]`.
    alt_pos: Vec<usize>,
    /// The term after the last test, under `arity` binders (the matcher's arguments).
    rest: Expr,
}

/// `hasLooseBVarLt e n`: `e` has a loose bound variable with index smaller than `n`. No term has a variable as far out as
/// the largest `usize`, which `n` and `offset + n` are where they don't fit.
fn has_loose_bvar_lt(e: &Expr, n: usize) -> bool {
    fn go(e: &Expr, offset: usize, n: usize) -> bool {
        if (e.loose_bvar_range() as usize) <= offset {
            return false;
        }
        match e.view() {
            ExprView::Bvar { de_bruijn_index } => small(de_bruijn_index) < offset.saturating_add(n),
            ExprView::App { r#fn, arg } => go(r#fn, offset, n) || go(arg, offset, n),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(binder_type, offset, n) || go(body, offset + 1, n),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, offset, n) || go(value, offset, n) || go(body, offset + 1, n),
            ExprView::Mdata { expr, .. } => go(expr, offset, n),
            ExprView::Proj { r#struct, .. } => go(r#struct, offset, n),
            _ => false,
        }
    }
    go(e, 0, n)
}

/// `getStrLitChain? matchDeclName`: the chain of tests on `String` literals at the beginning of
/// the matcher's definition, when it has at least `minStrLits` tests. The `else` branches' `h :
/// ¬ x = "aᵢ"` are unused in a chain (`getStrLitChainThm` relies on it).
fn get_str_lit_chain_q(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<Option<StrLitChain>> {
    let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
        return Ok(None);
    };
    if !(small(match_info.num_discrs()) == 1 && get_num_discr_eqs(&match_info) == 0) {
        return Ok(None);
    }
    let ci = crate::core::rt::monad_env::get_const_info(m, match_decl_name.clone())?;
    let Some(value) = const_value_q(&ci) else {
        return Ok(None);
    };
    let arity = crate::meta_match::match_::matcher_info::arity(&match_info);
    let discr_pos = small(match_info.num_params()) + 1;
    let mut e = value;
    for _ in 0..arity {
        let ExprView::Lam { body, .. } = e.view() else {
            return Ok(None);
        };
        e = body.clone();
    }
    // `e` is under `arity + lits.len()` binders: the matcher's arguments, then one hypothesis per
    // failed test (the bound variables with index smaller than `lits.len()`).
    let mut lits: Vec<String> = Vec::new();
    let mut alt_pos: Vec<usize> = Vec::new();
    loop {
        let depth = arity + lits.len();
        let e_clean = cleanup(&e);
        if !is_app_of_arity(&e_clean, DITE.get(), 5) {
            break;
        }
        let args = get_app_args(&e_clean);
        let (alpha, c, inst, t, e2) = (&args[0], &args[1], &args[2], &args[3], &args[4]);
        let c = cleanup(c);
        if !is_app_of_arity(&c, EQ_NAME.get(), 3) {
            break;
        }
        let (x, v) = (get_arg(&c, 1), get_arg(&c, 2));
        let t = cleanup(t);
        if !is_app_of_arity(&t, EQ_NDREC_SYMM.get(), 5) {
            break;
        }
        let (motive, mm) = (get_arg(&t, 2), get_arg(&t, 3));
        let Some(lit) = str_lit_of(&v) else {
            break;
        };
        let ExprView::Lam { body: rest, .. } = e2.view() else {
            break;
        };
        let ExprView::App {
            r#fn: alt_fn,
            arg: unit,
        } = mm.view()
        else {
            break;
        };
        let ExprView::Bvar { de_bruijn_index } = alt_fn.view() else {
            break;
        };
        let alt_idx = small(de_bruijn_index);
        let is_discr = matches!(x.view(), ExprView::Bvar { de_bruijn_index: i } if depth >= 1 + discr_pos && small(i) == depth - 1 - discr_pos);
        if !(is_discr && is_const_of(unit, UNIT_UNIT.get())) {
            break;
        }
        if !(lits.len() <= alt_idx && alt_idx < depth) {
            break;
        }
        if has_loose_bvar_lt(alpha, lits.len())
            || has_loose_bvar_lt(inst, lits.len())
            || has_loose_bvar_lt(&motive, lits.len())
        {
            break;
        }
        lits.push(lit.as_str().to_string());
        alt_pos.push(depth - 1 - alt_idx);
        e = rest.clone();
    }
    if lits.len() < MIN_STR_LITS || has_loose_bvar_lt(&e, lits.len()) {
        return Ok(None);
    }
    let n = lits.len() as u32;
    let rest = slean_leanobj::loose_bvars::lower_loose_bvars(&e, n, n);
    Ok(Some(StrLitChain {
        arity,
        discr_pos,
        lits,
        alt_pos,
        rest,
    }))
}

/// `getStrLitChainThm matchDeclName chain`: the name of the auxiliary theorem
/// `matchDeclName.strLitChain : ∀ params motive x alts (r : motive x), r = matchDeclName params
/// motive x alts → (x = "a₁" → r ≍ alt₁ ()) ∧ (¬ x = "a₁" → (x = "a₂" → r ≍ alt₂ ()) ∧ (… → r ≍
/// e))` (private), proved with one traversal of the chain.
fn get_str_lit_chain_thm(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    chain: &StrLitChain,
) -> R<Name> {
    let thm_name = name_append(
        &crate::core::modifiers::mk_private_name(&m.env(), match_decl_name.clone()),
        STR_LIT_CHAIN.get(),
    );
    let (a, b) = (
        lean_obj::Shared::new(match_decl_name.clone()),
        lean_obj::Shared::new(thm_name.clone()),
    );
    let (arity, num_lits) = (chain.arity, chain.lits.len());
    let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        get_str_lit_chain_thm_go(m, a.get(), b.get(), arity, num_lits)
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    crate::meta::realize::exports::realize_const(
        m,
        match_decl_name.clone(),
        thm_name.clone(),
        realize.into_obj(),
    )?;
    Ok(thm_name)
}

/// `getStrLitChainThm`'s realization: the theorem's statement and proof.
fn get_str_lit_chain_thm_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    thm_name: &Name,
    arity: usize,
    num_lits: usize,
) -> R<()> {
    let info = crate::core::rt::monad_env::get_const_info(m, match_decl_name.clone())?;
    let cval = crate::data::vocab::declaration::to_constant_val(&info);
    let us: List<lean_types::lean::level::Level> = list(
        vec_of(cval.level_params())
            .into_iter()
            .map(lean_types::lean::level::Level::param)
            .collect(),
    );
    let level_params = cval.level_params().clone();
    m.forall_telescope_reducing_aux(
        cval.r#type().clone(),
        Some(arity),
        false,
        false,
        |m, xs, _| {
            let app = mk_app_n(mk_const(match_decl_name.clone(), us.clone()), xs);
            let tests = crate::data::vocab::expr2::beta(
                crate::env::environment::instantiate_value_level_params_bang(&info, &us, false),
                LArray::from_vec(xs.to_vec()),
            );
            let app_ty = infer_type(m, &app)?;
            with_local_decl_d(m, R_NAME.get().clone(), app_ty, |m, r| {
                let (stmt, proof) = mk_str_lit_chain_cases(m, &r, &tests, num_lits)?;
                let mut xs_r = xs.to_vec();
                xs_r.push(r.clone());
                let eq = mk_eq(m, r.clone(), app.clone())?;
                let ty = mk_forall_fvars(
                    m,
                    &xs_r,
                    Expr::forall_e(
                        H_NAME.get().clone(),
                        eq,
                        stmt,
                        lean_types::lean::expr::BinderInfo::Default,
                    ),
                )?;
                let value = mk_lambda_fvars(m, &xs_r, proof)?;
                add_decl(
                    m,
                    thm_decl(thm_name.clone(), level_params.clone(), ty, value),
                )
            })
        },
    )
}

/// `getStrLitChainThm.mkCases r tests n`: the statement of the cases of the first `n` tests of
/// `tests`, and a proof of `r = tests → statement`.
fn mk_str_lit_chain_cases(m: &mut MetaM<'_>, r: &Expr, tests: &Expr, n: usize) -> R<(Expr, Expr)> {
    if n == 0 {
        let heq = crate::meta::app_builder::exports::mk_heq(m, r.clone(), tests.clone())?;
        let proof = crate::meta::app_builder::mk_app_opt_m(
            m,
            HEQ_OF_EQ.get(),
            &[None, Some(r.clone()), Some(tests.clone())],
        )?;
        return Ok((heq, proof));
    }
    // `tests` is `dite c inst t e` with `c := @Eq α b a`, `t := Eq.ndrec_symm .. motive m ..`.
    let args = get_app_args(&cleanup(tests));
    let (c, inst, t, e) = (&args[1], &args[2], &args[3], &args[4]);
    let c_clean = cleanup(c);
    let (alpha, b, a) = (
        get_arg(&c_clean, 0),
        get_arg(&c_clean, 1),
        get_arg(&c_clean, 2),
    );
    let t_clean = cleanup(t);
    let ndrec = get_app_fn(&t_clean).clone();
    let (motive, mm) = (get_arg(&t_clean, 2), get_arg(&t_clean, 3));
    let ExprView::Lam { body: rest, .. } = e.view() else {
        unreachable!("`getStrLitChain?` checked the chain")
    };
    let us = vec_of(&const_levels(&ndrec));
    let (u1, u2) = (us[0].clone(), us[1].clone());
    let (q, h) = mk_str_lit_chain_cases(m, r, rest, n - 1)?;
    let heq = mk_app_n(
        mk_const(HEQ_NAME.get().clone(), list(vec![u1.clone()])),
        &[beta1(&motive, &b), r.clone(), beta1(&motive, &a), mm],
    );
    let bi = lean_types::lean::expr::BinderInfo::Default;
    let stmt = mk_and(
        Expr::forall_e(H_NAME.get().clone(), c.clone(), heq, bi.clone()),
        Expr::forall_e(
            H_NAME.get().clone(),
            mk_not(c.clone()),
            q.clone(),
            bi.clone(),
        ),
    );
    let h = Expr::lam(H_NAME.get().clone(), mk_not(c.clone()), h, bi);
    let proof = mk_app_n(
        mk_const(DITE_NDREC_SYMM_CASES.get().clone(), list(vec![u2, u1])),
        &[
            alpha,
            a,
            b,
            inst.clone(),
            motive,
            get_arg(&t_clean, 3),
            e.clone(),
            r.clone(),
            q,
            h,
        ],
    );
    Ok((stmt, proof))
}

/// `proveUsingStrLitChain? matchDeclName mvarId`: a goal `matchDeclName params motive a alts ≍
/// rhs` proved by `matchDeclName.strLitChain` when the matcher has a chain, and `a` is a literal
/// `"aᵢ"` of the chain with `rhs = altᵢ ()` (case `i`, selected with proofs that `"aᵢ"` differs
/// from the preceding literals), or a variable `x` with `rhs` the term after the last test and a
/// hypothesis `x = "aᵢ" → False` for every literal of the chain (the last case).
fn prove_using_str_lit_chain_q(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    mvar_id: &MVarId,
) -> R<bool> {
    m.with_mvar_context(mvar_id, |m| {
        let Some(chain) = get_str_lit_chain_q(m, match_decl_name)? else {
            return Ok(false);
        };
        let target = get_mvar_type(m, mvar_id)?;
        if !is_app_of_arity(&target, HEQ_NAME.get(), 4) {
            return Ok(false);
        }
        let (lhs, rhs) = (get_arg(&target, 1), get_arg(&target, 3));
        if !is_app_of_arity(&lhs, match_decl_name, chain.arity) {
            return Ok(false);
        }
        let args = get_app_args(&lhs);
        let a = args[chain.discr_pos].clone();
        let mk_chain_thm = |m: &mut MetaM<'_>| -> R<Expr> {
            let thm_name = get_str_lit_chain_thm(m, match_decl_name, &chain)?;
            let refl = mk_eq_refl(m, lhs.clone())?;
            let mut all = args.clone();
            all.push(lhs.clone());
            all.push(refl);
            Ok(mk_app_n(
                mk_const(thm_name, const_levels(get_app_fn(&lhs))),
                &all,
            ))
        };
        match a.view() {
            ExprView::Lit { .. } if str_lit_of(&a).is_some() => {
                let lit = str_lit_of(&a).expect("a string literal");
                let Some(i) = chain.lits.iter().position(|l| l == lit.as_str()) else {
                    return Ok(false);
                };
                let expected =
                    Expr::app(args[chain.alt_pos[i]].clone(), mk_const0(UNIT_UNIT.get()));
                if rhs != expected {
                    return Ok(false);
                }
                let mut proof = mk_chain_thm(m)?;
                // The first case does not need the codes of the literals.
                let codes = if i == 0 {
                    StrLitCodes::new()
                } else {
                    get_str_lit_codes(m, match_decl_name)?
                };
                for j in 0..i {
                    let lit2 = &chain.lits[j];
                    let ne =
                        mk_str_lit_ne_proof(m, &codes, &a, &mk_str_lit(lit2), lit.as_str(), lit2)?;
                    proof = Expr::app(Expr::proj(AND_NAME.get().clone(), Nat::small(1), proof), ne);
                }
                let refl = mk_eq_refl(m, a.clone())?;
                assign(
                    m,
                    mvar_id,
                    Expr::app(
                        Expr::proj(AND_NAME.get().clone(), Nat::small(0), proof),
                        refl,
                    ),
                );
                Ok(true)
            }
            ExprView::Fvar { .. } => {
                let expected =
                    slean_leanobj::instantiate::instantiate_rev(&chain.rest, &larray(&args));
                if rhs != expected {
                    return Ok(false);
                }
                // The hypotheses `a = "aᵢ" → False`.
                let mut hyps: std::collections::HashMap<String, Expr> =
                    std::collections::HashMap::new();
                for local_decl in lctx_decls(m.lctx()) {
                    let ExprView::ForallE {
                        binder_type: d,
                        body: b,
                        ..
                    } = local_decl.type_().view()
                    else {
                        continue;
                    };
                    let d = cleanup(d);
                    if !is_app_of_arity(&d, EQ_NAME.get(), 3) {
                        continue;
                    }
                    let (x, v) = (get_arg(&d, 1), get_arg(&d, 2));
                    let Some(lit) = str_lit_of(&v) else {
                        continue;
                    };
                    if x == a && is_const_of(b, FALSE.get()) {
                        hyps.insert(lit.as_str().to_string(), local_decl_to_expr(&local_decl));
                    }
                }
                let mut hs = Vec::with_capacity(chain.lits.len());
                for lit in &chain.lits {
                    let Some(h) = hyps.get(lit) else {
                        return Ok(false);
                    };
                    hs.push(h.clone());
                }
                let mut proof = mk_chain_thm(m)?;
                for h in hs {
                    proof = Expr::app(Expr::proj(AND_NAME.get().clone(), Nat::small(1), proof), h);
                }
                assign(m, mvar_id, proof);
                Ok(true)
            }
            _ => Ok(false),
        }
    })
}

/// `contradictionForEqns mvarId`: `contradiction` for the goals of `proveCondEqThm`: a
/// disequality between definitionally equal terms, a generalized disequality
/// (`processGenDiseq`), or an element of an empty inductive type, without searching for pairs of
/// hypotheses `p`/`¬ p` (the goals have one hypothesis per alternative).
fn contradiction_for_eqns(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<()> {
    m.with_mvar_context(mvar_id, |m| {
        crate::meta::tactic_util::check_not_assigned(m, mvar_id, CONTRADICTION.get())?;
        // `({} : Contradiction.Config).searchFuel`.
        let fuel = Nat::small(16);
        for local_decl in lctx_decls(m.lctx()) {
            if local_decl.is_implementation_detail() {
                continue;
            }
            if let Some((_, lhs, rhs)) = crate::meta::match_util::match_ne_q(m, local_decl.type_())?
                && is_def_eq(m, &lhs, &rhs)?
            {
                let target = get_mvar_type(m, mvar_id)?;
                let refl = mk_eq_refl(m, lhs.clone())?;
                let val = crate::meta::app_builder::mk_absurd(
                    m,
                    target,
                    refl,
                    local_decl_to_expr(&local_decl),
                )?;
                assign(m, mvar_id, val);
                return Ok(());
            }
            if crate::simp::rewrite::is_eqn_thm_hypothesis(local_decl.type_())
                && crate::tactic::meta::tactic::contradiction::exports::process_gen_diseq(
                    m,
                    mvar_id.clone(),
                    local_decl.clone(),
                )?
            {
                return Ok(());
            }
            if crate::meta::match_util::match_eq_q(m, local_decl.type_())?.is_none()
                && crate::meta::match_util::match_heq_q(m, local_decl.type_())?.is_none()
                && crate::tactic::meta::tactic::contradiction::exports::elim_empty_inductive(
                    m,
                    mvar_id.clone(),
                    local_decl.fvar_id().clone(),
                    fuel.clone(),
                )?
            {
                return Ok(());
            }
        }
        throw_tactic_ex(m, CONTRADICTION.get(), mvar_id, None)
    })
}

/// `proveCondEqThm.unfoldAndProve matchDeclName mvarId`: by the matcher's chain of `String`
/// literal tests if it has one, else the matcher unfolded and the goal proved by `go`.
fn prove_cond_eq_thm_unfold_and_prove(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    mvar_id: &MVarId,
) -> R<()> {
    if prove_using_str_lit_chain_q(m, match_decl_name, mvar_id)? {
        return Ok(());
    }
    let mvar_id = crate::meta::meta_tactic::delta::exports::delta_target(
        m,
        mvar_id.clone(),
        name_eq_closure(match_decl_name),
    )?;
    let mvar_id = crate::meta::meta_tactic::refl::exports::heq_of_eq(m, mvar_id)?;
    let codes = get_str_lit_codes(m, match_decl_name)?;
    let mvar_id = strip_discr_eq_proofs(m, match_decl_name, mvar_id)?;
    prove_cond_eq_thm_go(m, match_decl_name, &codes, mvar_id, 0)
}

fn whnf_core_closure() -> Obj {
    Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(1, |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        crate::meta::whnf::exports::whnf_core(m, e)
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
    .into_obj()
}

/// `proveCondEqThm.go codes mvarId depth`.
fn prove_cond_eq_thm_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    codes: &StrLitCodes,
    mvar_id: MVarId,
    depth: usize,
) -> R<()> {
    m.with_inc_rec_depth(|m| {
        trace(m, MATCH_EQS.get(), || m!("proveCondEqThm.go ", of_goal(&mvar_id)))?;
        let mvar_id = crate::meta::meta_tactic::replace::exports::modify_target_eq_lhs(m, mvar_id.clone(), whnf_core_closure())?;
        let mv = &mvar_id;
        let subgoals: Vec<MVarId> = or_else(
            m,
            |m| match rw_string_lit_dite_q(m, codes, mv)? {
                Some(g) => Ok(vec![g]),
                None => throw_error(m, m!("no `String` literal `dite`")),
            },
            |m| or_else(
            m,
            |m| crate::meta::meta_tactic::refl::exports::refl(m, mv.clone(), true).map(|_| Vec::new()),
            |m| {
                or_else(
                    m,
                    |m| contradiction_for_eqns(m, mv).map(|_| Vec::new()),
                    |m| {
                        or_else(
                            m,
                            |m| crate::meta_match::match_::dite_tree::split_dite_tree(m, mv.clone()),
                            |m| or_else(
                            m,
                            |m| Ok(vec![unfold_elim_offset(m, mv)?]),
                            |m| {
                                or_else(
                                    m,
                                    |m| Ok(vec_of_array(&crate::tactic::meta::tactic::cases_on_stuck_lhs::exports::cases_on_stuck_lhs(m, mv.clone())?)),
                                    |m| {
                                        or_else(
                                            m,
                                            |m| Ok(vec_of_array(&crate::meta::split_sparse_cases_on::exports::reduce_sparse_cases_on(m, mv.clone())?)),
                                            |m| {
                                                or_else(
                                                    m,
                                                    |m| Ok(vec_of_array(&crate::meta::split_sparse_cases_on::exports::split_sparse_cases_on(m, mv.clone())?)),
                                                    |m| prove_cond_eq_thm_go_rest(m, match_decl_name, mv),
                                                )
                                            },
                                        )
                                    },
                                )
                            },
                            ),
                        )
                    },
                )
            },
            ),
        )?;
        for s in subgoals {
            prove_cond_eq_thm_go(m, match_decl_name, codes, s, depth + 1)?;
        }
        Ok(())
    })
}

/// The `simpIfTarget`, `splitIfTarget?`, `substSomeVar` and failure alternatives of
/// `proveCondEqThm.go`.
fn prove_cond_eq_thm_go_rest(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    mv: &MVarId,
) -> R<Vec<MVarId>> {
    or_else(
        m,
        |m| {
            let mvar_id2 = crate::tactic::meta::tactic::split_if::exports::simp_if_target(
                m,
                mv.clone(),
                true,
                true,
            )?;
            if mvar_id2 == *mv {
                return throw_error(m, m!("simpIf failed"));
            }
            Ok(vec![mvar_id2])
        },
        |m| {
            or_else(
                m,
                |m| match crate::tactic::meta::tactic::split_if::exports::split_if_target_q(
                    m,
                    mv.clone(),
                    lean_types::Option::none(),
                    true,
                )?
                .get()
                {
                    Some(r) => {
                        let (s1, s2) = (r.fst(), r.snd());
                        let mvar_id1 = crate::meta::meta_tactic::subst::exports::try_subst(
                            m,
                            s1.mvar_id().clone(),
                            s1.fvar_id().clone(),
                        )?;
                        Ok(vec![mvar_id1, s2.mvar_id().clone()])
                    }
                    None => throw_error(m, m!("spliIf failed")),
                },
                |m| {
                    or_else(
                        m,
                        |m| subst_some_var(m, mv),
                        |m| {
                            throw_error(
                                m,
                                m!(
                                    "failed to generate equality theorems for `match` expression `",
                                    match_decl_name,
                                    "`\n",
                                    of_goal(mv)
                                ),
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `proveCondEqThm matchDeclName type heqPos heqNum`: a proof of the conditional equation
/// theorem `type` of an alternative of `matchDeclName`.
pub fn prove_cond_eq_thm(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    ty: &Expr,
    heq_pos: &Nat,
    heq_num: usize,
) -> R<Expr> {
    {
        let lctx = crate::data::vocab::local_context::mk_empty(Obj::boxed(0));
        m.with_local_context(lctx, LArray::new(), |m| {
            let ty = instantiate_mvars(m, ty.clone());
            let mvar0 =
                mk_fresh_expr_synthetic_opaque_mvar(m, ty, crate::meta_match::names::anonymous())?;
            trace(m, MATCH_EQS.get(), || {
                m!("proveCondEqThm ", of_goal(&mvar_id_of(&mvar0)))
            })?;
            let mut mvar_id = mvar_id_of(&mvar0);
            if heq_num > 0 {
                mvar_id = crate::meta::meta_tactic::intro::exports::intro_n(
                    m,
                    mvar_id,
                    heq_pos.clone(),
                    List::nil(),
                    false,
                )?
                .snd()
                .clone();
                for _ in 0..heq_num {
                    mvar_id = crate::meta::meta_tactic::subst::exports::intro_subst_eq(
                        m, mvar_id, false,
                    )?
                    .snd()
                    .clone();
                }
                trace(m, MATCH_EQS.get(), || {
                    m!("proveCondEqThm after subst", of_goal(&mvar_id))
                })?;
            }
            mvar_id = crate::meta::meta_tactic::intro::exports::intros(m, mvar_id)?
                .snd()
                .clone();
            let mv = mvar_id.clone();
            // The target of a congruence equation is a `HEq`.
            let is_heq = is_app_of_arity(&get_mvar_type(m, &mv)?, HEQ_NAME.get(), 4);
            crate::meta::meta_tactic::refl::refl_or_prove(
                m,
                &mut |m| {
                    if is_heq {
                        crate::meta::meta_tactic::refl::hrefl(m, &mv)
                    } else {
                        crate::meta::meta_tactic::refl::refl(m, &mv, true)
                    }
                },
                &mut |m| prove_cond_eq_thm_unfold_and_prove(m, match_decl_name, &mv),
            )?;
            Ok(instantiate_mvars(m, mvar0))
        })
    }
}

/// `withNewAlts numDiscrEqs discrs patterns alts k`: `k` with alternatives whose types have
/// `discrs` replaced by `patterns`.
fn with_new_alts<T>(
    m: &mut MetaM<'_>,
    num_discr_eqs: usize,
    discrs: &[Expr],
    patterns: &[Expr],
    alts: &[Expr],
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    if num_discr_eqs == 0 {
        return k(m, alts.to_vec());
    }
    with_new_alts_go(
        m,
        &larray(discrs),
        &larray(patterns),
        alts,
        0,
        Vec::new(),
        k,
    )
}

/// `withNewAlts.go discrs patterns alts k i altsNew`.
#[allow(clippy::too_many_arguments)]
fn with_new_alts_go<T>(
    m: &mut MetaM<'_>,
    discrs: &LArray<Expr>,
    patterns: &LArray<Expr>,
    alts: &[Expr],
    i: usize,
    alts_new: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    if let Some(alt) = alts.get(i) {
        let alt_local_decl = m.get_fvar_local_decl(alt)?;
        let type_new =
            crate::data::vocab::expr2::replace_fvars(alt_local_decl.type_(), discrs, patterns);
        m.with_local_decl(
            local_decl_user_name(&alt_local_decl),
            alt_local_decl.binder_info(),
            type_new,
            |m, alt_new| {
                let mut alts_new = alts_new;
                alts_new.push(alt_new);
                with_new_alts_go(m, discrs, patterns, alts, i + 1, alts_new, k)
            },
        )
    } else {
        k(m, alts_new)
    }
}

fn eta_none_config(m: &MetaM<'_>) -> crate::meta::imports::MetaConfig {
    use lean_types::lean::meta::basic::ConfigApi;
    crate::meta::imports::context_config(m.context())
        .with_eta_struct(lean_types::init::meta_types::EtaStructMode::None)
}

fn thm_decl(name: Name, level_params: List<Name>, ty: Expr, value: Expr) -> Declaration {
    let cval = lean_types::lean::declaration::ConstantVal::mk(name.clone(), level_params, ty);
    Declaration::thm_decl(TheoremVal::mk(cval, value, List::cons(name, List::nil())))
}

fn add_decl(m: &mut MetaM<'_>, decl: Declaration) -> R<()> {
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false).map(drop)
}

struct MatchDeclParts {
    params: Vec<Expr>,
    motive: Expr,
    alts: Vec<Expr>,
    discrs: Vec<Expr>,
}

fn split_matcher_args(xs: &[Expr], info: &MatcherInfo) -> MatchDeclParts {
    let num_params = small(info.num_params());
    let params = xs[..num_params.min(xs.len())].to_vec();
    let motive = xs
        .get(crate::meta_match::match_::matcher_info::get_motive_pos(
            info,
        ))
        .cloned()
        .unwrap_or_else(default_expr);
    let num_alts = crate::meta_match::match_::matcher_info::num_alts(info);
    let alts = xs[xs.len().saturating_sub(num_alts)..].to_vec();
    let first = crate::meta_match::match_::matcher_info::get_first_discr_pos(info);
    let end = crate::meta_match::match_::matcher_info::get_first_alt_pos(info);
    let discrs = xs[first.min(xs.len())..end.min(xs.len())].to_vec();
    MatchDeclParts {
        params,
        motive,
        alts,
        discrs,
    }
}

/// `mkArrow`s of `discr = pattern` for each pair, closed over `discrs ++ vars` (the `notAlt` of an
/// alternative).
fn mk_not_alt(m: &mut MetaM<'_>, discrs: &[Expr], patterns: &[Expr], vars: &[Expr]) -> R<Expr> {
    let mut not_alt = mk_const0(FALSE.get());
    for (discr, pattern) in discrs.iter().rev().zip(patterns.iter().rev()) {
        let eq = mk_eq_heq(m, discr.clone(), pattern.clone())?;
        not_alt = mk_arrow(m, eq, not_alt)?;
    }
    let mut all = discrs.to_vec();
    all.extend(vars.iter().cloned());
    mk_forall_fvars(m, &all, not_alt)
}

fn overlap_hyps(
    m: &mut MetaM<'_>,
    info: &MatcherInfo,
    i: usize,
    not_alts: &[Expr],
    patterns: &[Expr],
) -> R<Vec<Expr>> {
    let mut hs = Vec::new();
    for overlapped_by in overlaps_overlapping(info.overlaps(), &nat(i)) {
        let not_alt = not_alts
            .get(small(&overlapped_by))
            .cloned()
            .unwrap_or_else(default_expr);
        let h =
            crate::meta::basic_misc::exports::instantiate_forall(m, not_alt, &larray(patterns))?;
        if let Some(h) = simp_h_q(m, &h, patterns.len())? {
            hs.push(h);
        }
    }
    trace(m, MATCH_EQS.get(), || m!("hs: ", expr_list_msg(&hs)))?;
    Ok(hs)
}

fn concat(parts: &[&[Expr]]) -> Vec<Expr> {
    parts.iter().flat_map(|p| p.iter().cloned()).collect()
}

/// `proveEqThm matchDeclName altIdx numDiscrs numOverlaps type` (private): the match equation
/// `type` of the alternative `altIdx`, by `rfl`, else as an instance of the alternative's
/// congruence equation with `discrs := patterns` (`eq_of_heq (congr_eq params motive patterns alts
/// ys rfl .. hs)`), so that the two theorems share one proof.
fn prove_eq_thm(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    alt_idx: usize,
    num_discrs: usize,
    num_overlaps: usize,
    ty: &Expr,
) -> R<Expr> {
    let lctx = crate::data::vocab::local_context::mk_empty(Obj::boxed(0));
    m.with_local_context(lctx, LArray::new(), |m| {
        let ty = instantiate_mvars(m, ty.clone());
        let mvar0 =
            mk_fresh_expr_synthetic_opaque_mvar(m, ty, crate::meta_match::names::anonymous())?;
        let (fvar_ids, mvar_id) = crate::meta::meta_tactic::intro::intros(m, &mvar_id_of(&mvar0))?;
        let overlap_hyps = fvar_ids[fvar_ids.len().saturating_sub(num_overlaps)..].to_vec();
        crate::meta::meta_tactic::refl::refl_or_prove(
            m,
            &mut |m| crate::meta::meta_tactic::refl::refl(m, &mvar_id, true),
            &mut |m| {
                prove_eq_thm_use_congr_eqn(
                    m,
                    match_decl_name,
                    alt_idx,
                    num_discrs,
                    num_overlaps,
                    &mvar_id,
                    &overlap_hyps,
                )
            },
        )?;
        Ok(instantiate_mvars(m, mvar0))
    })
}

/// `proveEqThm.useCongrEqn mvarId overlapHyps`: the congruence equation instantiated with fresh
/// metavariables, its `discrs = patterns` hypotheses closed by reflexivity (which assigns `ys`),
/// its overlap hypotheses unified with the goal's.
fn prove_eq_thm_use_congr_eqn(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    alt_idx: usize,
    num_discrs: usize,
    num_overlaps: usize,
    mvar_id: &MVarId,
    overlap_hyps: &[lean_types::lean::expr::FVarId],
) -> R<()> {
    m.with_mvar_context(mvar_id, |m| {
        let target = get_mvar_type(m, mvar_id)?;
        if !is_app_of_arity(&target, EQ_NAME.get(), 3) {
            return throw_error(m, m!("equality expected", indent_expr(&target)));
        }
        let lhs = get_arg(&target, 1);
        let congr_eqn = gen_match_congr_eqn_impl(m, match_decl_name, &Nat::small(alt_idx))?;
        let h = mk_app_n(
            mk_const(congr_eqn.clone(), const_levels(get_app_fn(&lhs))),
            &get_app_args(&lhs),
        );
        let h_ty = infer_type(m, &h)?;
        let (args, _, _) = crate::meta::meta_telescope::forall_meta_telescope_reducing_aux(
            m,
            h_ty,
            false,
            None,
            lean_types::lean::metavar_context::MetavarKind::Natural,
        )?;
        let num_alt_vars = args.len() - num_discrs - num_overlaps;
        // Reflexivity assigns `ys`.
        for arg in &args[num_alt_vars..num_alt_vars + num_discrs] {
            let arg_ty = infer_type(m, arg)?;
            if is_app_of_arity(&arg_ty, HEQ_NAME.get(), 4) {
                crate::meta::meta_tactic::refl::hrefl(m, &mvar_id_of(arg))?;
            } else {
                crate::meta::meta_tactic::refl::refl(m, &mvar_id_of(arg), true)?;
            }
        }
        for (arg, overlap_hyp) in args[num_alt_vars + num_discrs..]
            .iter()
            .zip(overlap_hyps.iter())
        {
            if !is_def_eq(m, arg, &mk_fvar(overlap_hyp))? {
                return throw_error(
                    m,
                    m!(
                        "failed to prove match equation using `",
                        of_const_name(&congr_eqn),
                        "`, overlap hypothesis mismatch",
                        indent_expr(&target)
                    ),
                );
            }
        }
        let inst = instantiate_mvars(m, mk_app_n(h, &args));
        let proof = crate::meta::app_builder::mk_eq_of_heq(m, inst, true)?;
        let proof_ty = infer_type(m, &proof)?;
        if !is_def_eq(m, &target, &proof_ty)? {
            return throw_error(
                m,
                m!(
                    "failed to prove match equation using `",
                    of_const_name(&congr_eqn),
                    "`",
                    indent_expr(&target)
                ),
            );
        }
        assign(m, mvar_id, proof);
        Ok(())
    })
}

/// `getEquationsForImpl.go matchDeclName baseName splitterName`: the equation theorems and the
/// splitter of `matchDeclName`, registered in `matchEqnsExt`.
pub fn get_equations_for_impl_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    base_name: &Name,
    splitter_name: &Name,
) -> R<()> {
    let cfg = eta_none_config(m);
    crate::meta::imports::with_config(m, cfg, |m| {
        let const_info = crate::core::rt::monad_env::get_const_info(m, (match_decl_name).clone())?;
        let cval = crate::data::vocab::declaration::to_constant_val(&const_info);
        let us: List<lean_types::lean::level::Level> = list(
            vec_of(cval.level_params())
                .into_iter()
                .map(lean_types::lean::level::Level::param)
                .collect(),
        );
        let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
            return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
        };
        let num_discr_eqs = get_num_eqs_from_discr_infos(match_info.discr_infos());
        m.forall_telescope_reducing(cval.r#type().clone(), false, false, |m, xs, _| {
            let parts = split_matcher_args(xs, &match_info);
            let mut eqn_names = Vec::new();
            let mut not_alts: Vec<Expr> = Vec::new();
            let mut idx = 1;
            let mut splitter_alt_infos = Vec::new();
            for i in 0..parts.alts.len() {
                let alt_info = match_info
                    .alt_infos()
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| AltParamInfo::mk(Nat::small(0), Nat::small(0), false));
                let thm_name = append_index_after(
                    &Name::str(base_name.clone(), lean_obj::LString::new("eq")),
                    idx,
                );
                eqn_names.push(thm_name.clone());
                let alt_type = infer_type(m, &parts.alts[i])?;
                let (not_alt, splitter_alt_info) = forall_alt_telescope(
                    m,
                    &alt_type,
                    &alt_info,
                    num_discr_eqs,
                    &mut |m, ys, _eqs, rhs_args, _arg_mask, alt_result_type| {
                        let patterns = get_app_args(&alt_result_type);
                        let hs = overlap_hyps(m, &match_info, i, &not_alts, &patterns)?;
                        let has_unit_thunk = ys.is_empty() && hs.is_empty() && num_discr_eqs == 0;
                        let splitter_alt_info =
                            AltParamInfo::mk(nat(ys.len()), nat(hs.len()), has_unit_thunk);
                        let not_alt = mk_not_alt(m, &parts.discrs, &patterns, &ys)?;
                        with_new_alts(
                            m,
                            num_discr_eqs,
                            &parts.discrs,
                            &patterns,
                            &parts.alts,
                            &mut |m, alts| {
                                let alt = alts.get(i).cloned().unwrap_or_else(default_expr);
                                let lhs = mk_app_n(
                                    mk_const(cval.name().clone(), us.clone()),
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &patterns,
                                        &alts,
                                    ]),
                                );
                                let rhs = mk_app_n(alt, &rhs_args);
                                let thm_type = mk_eq(m, lhs, rhs)?;
                                let thm_type = mk_arrow_n(m, &hs, thm_type)?;
                                let thm_type = mk_forall_fvars(
                                    m,
                                    &concat(&[
                                        &parts.params,
                                        std::slice::from_ref(&parts.motive),
                                        &ys,
                                        &alts,
                                    ]),
                                    thm_type,
                                )?;
                                let thm_type = unfold_named_pattern(m, &thm_type)?;
                                let thm_val = prove_eq_thm(
                                    m,
                                    match_decl_name,
                                    i,
                                    parts.discrs.len(),
                                    hs.len(),
                                    &thm_type,
                                )?;
                                add_decl(
                                    m,
                                    thm_decl(
                                        thm_name.clone(),
                                        cval.level_params().clone(),
                                        thm_type,
                                        thm_val,
                                    ),
                                )?;
                                Ok((not_alt.clone(), splitter_alt_info.clone()))
                            },
                        )
                    },
                )?;
                not_alts.push(not_alt);
                splitter_alt_infos.push(splitter_alt_info);
                idx += 1;
            }
            let splitter_match_info = match_info
                .clone()
                .with_alt_infos(LArray::from_vec(splitter_alt_infos));
            let named = Closure::from_fn(1, |mut args: Vec<Obj>| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                Obj::boxed(is_named_pattern(&e) as usize)
            });
            let needs_splitter = !overlaps_is_empty(match_info.overlaps())
                || crate::data::util::find_expr::find_q(&named.into_obj(), cval.r#type())
                    .get()
                    .is_some();
            if needs_splitter {
                crate::meta_match::match_::match_::with_mk_matcher_input(
                    m,
                    match_decl_name,
                    true,
                    |m, input| {
                        use lean_types::lean::meta::r#match::r#match::MkMatcherInputApi;
                        let input = input
                            .with_matcher_name(splitter_name.clone())
                            .with_is_splitter(lean_types::Option::some(
                                match_info.overlaps().clone(),
                            ));
                        let res = crate::meta_match::match_::match_::mk_matcher(m, &input)?;
                        use lean_types::lean::meta::r#match::basic::MatcherResultApi;
                        Closure::from_obj(res.add_matcher().clone())
                            .into_call(m, Vec::new())
                            .map(drop)
                            .map_err(Exception::from_obj)
                    },
                )?;
            } else {
                let decl = Declaration::defn_decl(DefinitionVal::mk(
                    lean_types::lean::declaration::ConstantVal::mk(
                        splitter_name.clone(),
                        cval.level_params().clone(),
                        cval.r#type().clone(),
                    ),
                    mk_const(match_decl_name.clone(), us.clone()),
                    ReducibilityHints::abbrev(),
                    DefinitionSafety::Safe,
                    List::cons(splitter_name.clone(), List::nil()),
                ));
                add_decl(m, decl.clone())?;
                crate::meta::basic_misc::exports::set_inline_attribute(
                    m,
                    splitter_name.clone(),
                    lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(0),
                )?;
                crate::env::core_m_ops::compile_decl(m.inner_mut(), decl, false)?;
            }
            let result = MatchEqns::mk(
                LArray::from_vec(eqn_names),
                splitter_name.clone(),
                splitter_match_info,
            );
            crate::meta_match::match_::match_eqs_ext::exports::register_match_eqns(
                m.inner_mut(),
                match_decl_name.clone(),
                result,
            )?;
            Ok(())
        })
    })
}

/// `realizeMatchCongrEqn.go matchDeclName altIdx thmName`: the congruence equation of the
/// alternative `altIdx`: an unrestricted left-hand side (arbitrary discriminants) and the
/// equations relating the discriminants to the patterns as hypotheses (`HEq`, since the motive
/// depends on the discriminants), the overlap hypotheses from the patterns of the overlapping
/// alternatives.
fn realize_match_congr_eqn_go(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    alt_idx: usize,
    thm_name: &Name,
) -> R<()> {
    let cfg = eta_none_config(m);
    crate::meta::imports::with_config(m, cfg, |m| {
        let const_info = crate::core::rt::monad_env::get_const_info(m, (match_decl_name).clone())?;
        let cval = crate::data::vocab::declaration::to_constant_val(&const_info);
        let us: List<lean_types::lean::level::Level> = list(
            vec_of(cval.level_params())
                .into_iter()
                .map(lean_types::lean::level::Level::param)
                .collect(),
        );
        let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
            return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
        };
        let num_discr_eqs = get_num_discr_eqs(&match_info);
        m.forall_telescope_reducing(cval.r#type().clone(), false, false, |m, xs, _| {
            let parts = split_matcher_args(xs, &match_info);
            let alt_info_of = |i: usize| {
                let none = || AltParamInfo::mk(Nat::small(0), Nat::small(0), false);
                crate::data::panic::elem(match_info.alt_infos().as_slice(), i, none)
            };
            // `∀ discrs altVars, discrs = patterns → False` for the alternative `i`.
            let mk_not_alt_of = |m: &mut MetaM<'_>, i: usize| -> R<Expr> {
                let alt = crate::data::panic::slice_elem(&parts.alts, i, default_expr);
                let alt_type = infer_type(m, &alt)?;
                forall_alt_vars_telescope(
                    m,
                    &alt_type,
                    &alt_info_of(i),
                    &mut |m, alt_vars, _args, _mask, alt_result_type| {
                        let patterns =
                            m.forall_telescope(alt_result_type.clone(), false, |_, _, t| {
                                Ok(get_app_args(&t))
                            })?;
                        mk_not_alt(m, &parts.discrs, &patterns, &alt_vars)
                    },
                )
            };
            let alt = crate::data::panic::slice_elem(&parts.alts, alt_idx, default_expr);
            let alt_type = infer_type(m, &alt)?;
            forall_alt_vars_telescope(
                m,
                &alt_type,
                &alt_info_of(alt_idx),
                &mut |m, alt_vars, args, _mask, alt_result_type| {
                    let patterns =
                        m.forall_telescope(alt_result_type.clone(), false, |_, _, t| {
                            Ok(get_app_args(&t))
                        })?;
                    let mut heqs_types = Vec::new();
                    for (discr, pattern) in parts.discrs.iter().zip(patterns.iter()) {
                        let heq_type = mk_eq_heq(m, discr.clone(), pattern.clone())?;
                        heqs_types.push((
                            append_index_after(HEQ.get(), heqs_types.len() + 1),
                            heq_type,
                        ));
                    }
                    with_local_decls_dnd(m, &heqs_types, &mut |m, heqs| {
                        let rhs = mk_app_discr_eqs(
                            m,
                            &mk_app_n(alt.clone(), &args),
                            &heqs,
                            num_discr_eqs,
                        )?;
                        let mut hs = Vec::new();
                        for overlapped_by in
                            overlaps_overlapping(match_info.overlaps(), &nat(alt_idx))
                        {
                            let not_alt = mk_not_alt_of(m, small(&overlapped_by))?;
                            let h = crate::meta::basic_misc::exports::instantiate_forall(
                                m,
                                not_alt,
                                &larray(&patterns),
                            )?;
                            if let Some(h) = simp_h_q(m, &h, patterns.len())? {
                                hs.push(h);
                            }
                        }
                        trace(m, MATCH_EQS.get(), || m!("hs: ", expr_list_msg(&hs)))?;
                        let lhs = mk_app_n(
                            mk_const(cval.name().clone(), us.clone()),
                            &concat(&[
                                &parts.params,
                                std::slice::from_ref(&parts.motive),
                                &parts.discrs,
                                &parts.alts,
                            ]),
                        );
                        let thm_type = crate::meta::app_builder::exports::mk_heq(m, lhs, rhs)?;
                        let thm_type = mk_arrow_n(m, &hs, thm_type)?;
                        let thm_type = mk_forall_fvars(
                            m,
                            &concat(&[
                                &parts.params,
                                std::slice::from_ref(&parts.motive),
                                &parts.discrs,
                                &parts.alts,
                                &alt_vars,
                                &heqs,
                            ]),
                            thm_type,
                        )?;
                        let thm_type = unfold_named_pattern(m, &thm_type)?;
                        let heq_pos = parts.params.len()
                            + 1
                            + parts.discrs.len()
                            + parts.alts.len()
                            + alt_vars.len();
                        // The proof may create auxiliary definitions (e.g. a sparse `casesOn`):
                        // `thmName` is realized in every module that needs it, so they are
                        // private to the realizing module.
                        let aux =
                            crate::core::modifiers::mk_private_name(&m.env(), thm_name.clone());
                        let thm_val =
                            crate::elab::pre_definition::basic::with_decl_name_for_aux_naming_meta(
                                m,
                                aux,
                                |m| {
                                    prove_cond_eq_thm(
                                        m,
                                        match_decl_name,
                                        &thm_type,
                                        &nat(heq_pos),
                                        heqs.len(),
                                    )
                                },
                            )?;
                        add_decl(
                            m,
                            thm_decl(
                                thm_name.clone(),
                                cval.level_params().clone(),
                                thm_type,
                                thm_val,
                            ),
                        )
                    })
                },
            )
        })
    })
}

/// `withLocalDeclsDND declInfos k`.
fn with_local_decls_dnd<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    fn go<T>(
        m: &mut MetaM<'_>,
        decls: &[(Name, Expr)],
        i: usize,
        acc: Vec<Expr>,
        k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
    ) -> R<T> {
        match decls.get(i) {
            Some((n, t)) => with_local_decl_d(m, n.clone(), t.clone(), |m, x| {
                let mut acc = acc;
                acc.push(x);
                go(m, decls, i + 1, acc, k)
            }),
            None => k(m, acc),
        }
    }
    go(m, decls, 0, Vec::new(), k)
}

/// The splitter's name, `` baseName ++ `splitter `` (`base_name`: the matcher's, made private).
/// `Name.append` puts it before the macro scopes of a matcher a macro or a deriving handler named.
pub fn splitter_name(base_name: &Name) -> Name {
    name_append(base_name, &crate::data::names::name(&["splitter"]))
}

/// `getEquationsForImpl matchDeclName` (`@[export lean_get_match_equations_for]`): realizes the
/// equations and splitter of `matchDeclName` and reads them back from `matchEqnsExt`.
pub fn get_equations_for_impl(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<MatchEqns> {
    {
        use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi};
        use lean_types::lean::meta::r#match::match_eqs_ext::{
            MatchEqnsExtState, MatchEqnsExtStateApi,
        };
        let base_name = crate::core::modifiers::mk_private_name(&m.env(), match_decl_name.clone());
        let splitter_name = splitter_name(&base_name);
        let (a, b, c) = (
            lean_obj::Shared::new(match_decl_name.clone()),
            lean_obj::Shared::new(base_name),
            lean_obj::Shared::new(splitter_name.clone()),
        );
        let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
            get_equations_for_impl_go(m, a.get(), b.get(), c.get())
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj)
        });
        crate::meta::realize::exports::realize_const(
            m,
            match_decl_name.clone(),
            splitter_name.clone(),
            realize.into_obj(),
        )?;
        let ext = crate::lean_globals::lean::meta::r#match::match_eqs_ext::MATCH_EQNS_EXT.get();
        let inst =
        crate::lean_globals::lean::meta::r#match::match_eqs_ext::INST_INHABITED_MATCH_EQNS_EXT_STATE.get();
        let mode = AsyncMode::r#async(AsyncBranch::AsyncEnv);
        let s: MatchEqnsExtState = crate::env::typed::env_ext_get_state_unsafe(
            inst,
            ext,
            m.env().clone(),
            &mode,
            splitter_name,
            false,
        );
        let map: lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, MatchEqns> =
            Value::from_obj(s.map().clone());
        let found = crate::data::data::persistent_hash_map::find_q(
            slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone(),
            slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .clone(),
            &map,
            match_decl_name.clone(),
        );
        match found.get() {
            Some(eqns) => Ok(eqns.clone()),
            None => throw_error(
                m,
                m!(
                    "failed to retrieve match equations for `",
                    match_decl_name,
                    "` after realization"
                ),
            ),
        }
    }
}

/// `realizeMatchCongrEqn matchDeclName altIdx` (private): the congruence equation of the
/// alternative `altIdx` realized on its own (`matchDeclName.congr_eq_<altIdx+1>`), and its name.
pub(crate) fn realize_match_congr_eqn(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    alt_idx: &Nat,
) -> R<Name> {
    let thm_name = slean_init::core_data::init::meta::defs::name_append_index_after(
        Name::str(match_decl_name.clone(), lean_obj::LString::new("congr_eq")),
        alt_idx.add(&Nat::small(1)),
    );
    let alt_idx = alt_idx.saturating_usize();
    let (a, b) = (
        lean_obj::Shared::new(match_decl_name.clone()),
        lean_obj::Shared::new(thm_name.clone()),
    );
    let realize = Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        realize_match_congr_eqn_go(m, a.get(), alt_idx, b.get())
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    crate::meta::realize::exports::realize_const(
        m,
        match_decl_name.clone(),
        thm_name.clone(),
        realize.into_obj(),
    )?;
    Ok(thm_name)
}

/// `genMatchCongrEqnImpl matchDeclName altIdx` (`@[export lean_get_congr_match_equation_for]`):
/// the congruence equation of the alternative `altIdx`, realized.
pub fn gen_match_congr_eqn_impl(
    m: &mut MetaM<'_>,
    match_decl_name: &Name,
    alt_idx: &Nat,
) -> R<Name> {
    let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
        return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
    };
    if *alt_idx
        >= Nat::small(crate::meta_match::match_::matcher_info::num_alts(
            &match_info,
        ))
    {
        return throw_error(
            m,
            m!(
                "`",
                match_decl_name,
                "` does not have alternative ",
                alt_idx.add(&Nat::small(1)).to_string()
            ),
        );
    }
    realize_match_congr_eqn(m, match_decl_name, alt_idx)
}

/// `genMatchCongrEqnsImpl matchDeclName` (`@[export lean_get_congr_match_equations_for]`): the
/// congruence equations of all alternatives, each realized on its own.
pub fn gen_match_congr_eqns_impl(m: &mut MetaM<'_>, match_decl_name: &Name) -> R<Vec<Name>> {
    let Some(match_info) = get_matcher_info_core_q(&m.env(), match_decl_name) else {
        return throw_error(m, m!("`", match_decl_name, "` is not a matcher function"));
    };
    (0..crate::meta_match::match_::matcher_info::num_alts(&match_info))
        .map(|i| realize_match_congr_eqn(m, match_decl_name, &Nat::small(i)))
        .collect()
}

/// `isMatchCongrEqName? env n` (private): for `n = matchDeclName.congr_eq_<idx>` with
/// `matchDeclName` a matcher, `matchDeclName` and `idx`.
pub fn is_match_congr_eq_name_q(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<(Name, Nat)> {
    use lean_types::init::prelude::NameView;
    let NameView::Str { pre, str } = n.view() else {
        return None;
    };
    // `(← s.dropPrefix? congrEqnThmSuffixBasePrefix).toNat?`.
    let digits = str.as_str().strip_prefix("congr_eq_")?;
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let idx = digits.bytes().fold(Nat::small(0), |n, c| {
        n.mul(&Nat::small(10)).add(&Nat::small((c - b'0') as usize))
    });
    if !crate::meta_match::match_::matcher_info::is_matcher_core(env, pre) {
        return None;
    }
    Some((pre.clone(), idx))
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.mkAppDiscrEqs", boxed)]
    pub fn mk_app_discr_eqs(
        m: &mut MetaM<'_>,
        alt: Expr,
        heqs: LArray<Expr>,
        num_discr_eqs: Nat,
    ) -> R<Expr> {
        super::mk_app_discr_eqs(m, &alt, &vec_of_array(&heqs), small(&num_discr_eqs))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.proveCondEqThm", boxed)]
    pub fn prove_cond_eq_thm(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        ty: Expr,
        heq_pos: Nat,
        heq_num: Nat,
    ) -> R<Expr> {
        super::prove_cond_eq_thm(m, &match_decl_name, &ty, &heq_pos, small(&heq_num))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.getEquationsForImpl.go", owned_slots = [0], boxed)]
    pub fn get_equations_for_impl_go(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        base_name: Name,
        splitter_name: Name,
    ) -> R<()> {
        super::get_equations_for_impl_go(m, &match_decl_name, &base_name, &splitter_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.realizeMatchCongrEqn.go",
        boxed
    )]
    pub fn realize_match_congr_eqn_go(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        alt_idx: Nat,
        thm_name: Name,
    ) -> R<()> {
        super::realize_match_congr_eqn_go(m, &match_decl_name, small(&alt_idx), &thm_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.realizeMatchCongrEqn",
        boxed
    )]
    pub fn realize_match_congr_eqn(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        alt_idx: Nat,
    ) -> R<Name> {
        super::realize_match_congr_eqn(m, &match_decl_name, &alt_idx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.proveEqThm",
        boxed
    )]
    pub fn prove_eq_thm(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        alt_idx: Nat,
        num_discrs: Nat,
        num_overlaps: Nat,
        ty: Expr,
    ) -> R<Expr> {
        super::prove_eq_thm(
            m,
            &match_decl_name,
            small(&alt_idx),
            small(&num_discrs),
            small(&num_overlaps),
            &ty,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.contradictionForEqns",
        boxed
    )]
    pub fn contradiction_for_eqns(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<()> {
        super::contradiction_for_eqns(m, &mvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.stripDiscrEqProofs",
        boxed
    )]
    pub fn strip_discr_eq_proofs(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        mvar_id: MVarId,
    ) -> R<MVarId> {
        super::strip_discr_eq_proofs(m, &match_decl_name, mvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.proveUsingStrLitChain?",
        boxed
    )]
    pub fn prove_using_str_lit_chain_q(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        mvar_id: MVarId,
    ) -> R<bool> {
        super::prove_using_str_lit_chain_q(m, &match_decl_name, &mvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.proveCondEqThm.unfoldAndProve",
        boxed
    )]
    pub fn prove_cond_eq_thm_unfold_and_prove(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        mvar_id: MVarId,
    ) -> R<()> {
        super::prove_cond_eq_thm_unfold_and_prove(m, &match_decl_name, &mvar_id)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.hasStrLitCode",
        boxed
    )]
    pub fn has_str_lit_code(e: &Expr) -> bool {
        super::has_str_lit_code(e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.hasLooseBVarLt",
        boxed
    )]
    pub fn has_loose_bvar_lt(e: &Expr, n: &Nat) -> bool {
        super::has_loose_bvar_lt(e, small(n))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.minStrLits",
        module = "Lean.Meta.Match.MatchEqs"
    )]
    pub fn min_str_lits() -> Nat {
        nat(super::MIN_STR_LITS)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.genMatchCongrEqnImpl", symbol = "lean_get_congr_match_equation_for", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn gen_match_congr_eqn_impl(
        m: &mut MetaM<'_>,
        match_decl_name: Name,
        alt_idx: Nat,
    ) -> R<Name> {
        super::gen_match_congr_eqn_impl(m, &match_decl_name, &alt_idx)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.getEquationsForImpl", symbol = "lean_get_match_equations_for", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn get_equations_for_impl(m: &mut MetaM<'_>, match_decl_name: Name) -> R<MatchEqns> {
        super::get_equations_for_impl(m, &match_decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.genMatchCongrEqnsImpl", symbol = "lean_get_congr_match_equations_for", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn gen_match_congr_eqns_impl(m: &mut MetaM<'_>, match_decl_name: Name) -> R<LArray<Name>> {
        Ok(LArray::from_vec(super::gen_match_congr_eqns_impl(
            m,
            &match_decl_name,
        )?))
    }
}

/// The private helpers' compiled entries (Lean/Meta/Match/MatchEqs.lean).
pub mod private_entries {
    use super::*;
    use lean_types::init::prelude::NameView;

    fn nat_usize(n: &lean_obj::Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }
    fn vec_e(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }
    /// The continuation `k : Array Expr → MetaM α`, applied in the current context.
    fn call_k(m: &mut MetaM<'_>, k: Obj, xs: Vec<Expr>) -> R<Obj> {
        Closure::from_obj(k)
            .into_call(m, vec![LArray::from_vec(xs).into_obj()])
            .map_err(Value::from_obj)
    }
    /// `mkAppDiscrEqs.go alt heqs numDiscrEqs e ty i`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.mkAppDiscrEqs.go",
        boxed
    )]
    pub fn mk_app_discr_eqs_go_e(
        m: &mut MetaM<'_>,
        alt: Expr,
        heqs: LArray<Expr>,
        num_discr_eqs: lean_obj::Nat,
        e: Expr,
        ty: Expr,
        i: &lean_obj::Nat,
    ) -> R<Expr> {
        super::mk_app_discr_eqs_go(
            m,
            &alt,
            &vec_e(&heqs),
            nat_usize(&num_discr_eqs),
            e,
            ty,
            nat_usize(i),
        )
    }
    /// `withNewAlts numDiscrEqs discrs patterns alts k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.withNewAlts", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_new_alts_e(
        m: &mut MetaM<'_>,
        num_discr_eqs: &lean_obj::Nat,
        discrs: LArray<Expr>,
        patterns: LArray<Expr>,
        alts: LArray<Expr>,
        k: Obj,
    ) -> R<Obj> {
        super::with_new_alts(
            m,
            nat_usize(num_discr_eqs),
            &vec_e(&discrs),
            &vec_e(&patterns),
            &vec_e(&alts),
            &mut |m, xs| call_k(m, k.clone(), xs),
        )
    }
    /// `withNewAlts.go discrs patterns alts k i altsNew`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.withNewAlts.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_new_alts_go_e(
        m: &mut MetaM<'_>,
        discrs: LArray<Expr>,
        patterns: LArray<Expr>,
        alts: LArray<Expr>,
        k: Obj,
        i: lean_obj::Nat,
        alts_new: LArray<Expr>,
    ) -> R<Obj> {
        super::with_new_alts_go(
            m,
            &discrs,
            &patterns,
            &vec_e(&alts),
            nat_usize(&i),
            vec_e(&alts_new),
            &mut |m, xs| call_k(m, k.clone(), xs),
        )
    }

    /// `substSomeVar mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.substSomeVar",
        boxed
    )]
    pub fn subst_some_var(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<LArray<MVarId>> {
        Ok(LArray::from_vec(super::subst_some_var(m, &mvar_id)?))
    }
    /// `unfoldElimOffset mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.unfoldElimOffset",
        boxed
    )]
    pub fn unfold_elim_offset(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<MVarId> {
        super::unfold_elim_offset(m, &mvar_id)
    }
    /// `isMatchEqName? env n`: the matcher of an equation (or splitter) name, through its private
    /// prefix.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.isMatchEqName?")]
    pub fn is_match_eq_name_q(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> lean_types::Option<Name> {
        let NameView::Str { pre, str } = n.view() else {
            return lean_types::Option::none();
        };
        let s = str.as_str();
        if !(crate::meta::eqns::is_eqn_reserved_name_suffix(s) || s == "splitter") {
            return lean_types::Option::none();
        }
        let Some(p) = crate::core::private_name::private_to_user_name_q(pre.clone())
            .get()
            .cloned()
        else {
            return lean_types::Option::none();
        };
        if !crate::meta_match::match_::matcher_info::is_matcher_core(&env, &p) {
            return lean_types::Option::none();
        }
        lean_types::Option::some(p)
    }
    /// `isMatchCongrEqName? env n`: the matcher and the index of a congruence equation name
    /// `matchDeclName.congr_eq_<idx>`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.isMatchCongrEqName?"
    )]
    pub fn is_match_congr_eq_name_q(
        env: lean_types::lean::environment::LeanEnvironment,
        n: Name,
    ) -> lean_types::Option<lean_types::Prod<Name, Nat>> {
        match super::is_match_congr_eq_name_q(&env, &n) {
            Some((p, idx)) => lean_types::Option::some(lean_types::Prod::new(p, idx)),
            None => lean_types::Option::none(),
        }
    }
}
