//! `Lean.Meta.Match.Match` (Lean v4.38.0-rc2's `Lean/Meta/Match/Match.lean`): the backend of match compilation.
//! A `Problem` is processed by `process`, which tries its moves in order (leaf, ex falso,
//! independent patterns, first variable done, row-major reordering, value expansions, non-variable,
//! constructor, empty match, value and array literal splits). The `StateRefT State MetaM`
//! functions take the state as `&mut State`.

use crate::core::rt::message::{indent_d, indent_expr, of_name, of_str};
use crate::core::rt::options::{get_bool, get_nat};
use crate::core::rt::trace::{bool_trace_result, default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps, TransparencyMode};
use crate::meta_match::match_::basic::*;
use crate::meta_match::match_::case_array_sizes::{case_array_sizes, default_prefixes};
use crate::meta_match::match_::case_values::{case_values, default_h_name_prefix};
use crate::meta_match::match_::matcher_info::{
    overlaps_empty, overlaps_insert, overlaps_overlapping,
};
use crate::meta_match::match_::simp_h::simp_h_q;
use crate::meta_match::match_::solve_overlap::solve_overlap;
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveVal, InductiveValApi,
};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::{Exception, ExceptionView};
use lean_types::lean::expr::{Expr, ExprView, FVarId, Literal, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::basic::{
    Alt, AltApi, AltLHS, AltLHSApi, Example, ExampleApi, Pattern, PatternApi, PatternView, Problem,
    ProblemApi,
};
use lean_types::lean::meta::r#match::case_array_sizes::CaseArraySizesSubgoalApi;
use lean_types::lean::meta::r#match::case_values::CaseValuesSubgoalApi;
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, DiscrInfo, DiscrInfoApi, Overlaps, OverlapsApi,
};
use lean_types::lean::meta::tactic::cases::{CasesSubgoal, CasesSubgoalApi};
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_rt::containers::{HashMapExt, TreeSetExt};
use std::collections::HashSet;

crate::meta_match_name! {
    MATCH_MATCH = "Meta.Match.match",
    MATCH_DEBUG = "Meta.Match.debug",
    FLOAT = "Float",
    FLOAT32 = "Float32",
    NAT_ZERO = "Nat.zero",
    NAT_SUCC = "Nat.succ",
    INT_OF_NAT = "Int.ofNat",
    INT_NEG_SUCC = "Int.negSucc",
    FIN_MK = "Fin.mk",
    FIN = "Fin",
    FIN_INST_OF_NAT = "Fin.instOfNat",
    NAT_INST_NE_ZERO_SUCC = "Nat.instNeZeroSucc",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    BIT_VEC_OF_FIN = "BitVec.ofFin",
    FALSE = "False",
    UNIT_UNIT = "Unit.unit",
    H = "h",
    MOTIVE = "motive",
    CTOR_IDX = "ctorIdx",
    PUNIT = "PUnit",
    EQ = "Eq",
}

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

fn first_pattern(alt: &Alt) -> Option<&Pattern> {
    alt.patterns().iter().next()
}

fn tail_patterns(alt: &Alt) -> Vec<Pattern> {
    alt.patterns().iter().skip(1).cloned().collect()
}

fn opt_bool(
    o: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    m: &MetaM<'_>,
) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(o);
    get_bool(m.options(), &name, default)
}

/// `mkNatLit n` (`toExpr n`).
fn mk_nat_lit(n: &Nat) -> Expr {
    crate::data::vocab::expr::mk_nat_lit(n.clone())
}

fn mk_raw_nat_lit(n: &Nat) -> Expr {
    Expr::lit(Literal::nat_val(n.clone()))
}

/// `toExpr (a : Fin n)`.
fn fin_to_expr(n: &Nat, v: &Nat) -> Expr {
    let r = mk_raw_nat_lit(v);
    let zero = List::cons(Level::zero(), List::nil());
    let fin_n = Expr::app(mk_const0(FIN.get()), mk_nat_lit(n));
    let inst = mk_app_n(
        mk_const0(FIN_INST_OF_NAT.get()),
        &[
            mk_nat_lit(n),
            Expr::app(
                mk_const0(NAT_INST_NE_ZERO_SUCC.get()),
                mk_nat_lit(&n.sub(&Nat::small(1))),
            ),
            r.clone(),
        ],
    );
    mk_app_n(
        mk_const(OF_NAT_OF_NAT.get().clone(), zero),
        &[fin_n, r, inst],
    )
}

// ----- patterns count -----

/// `mkIncorrectNumberOfPatternsMsg discrepancyKind expected actual pats` (at `MessageData`).
fn mk_incorrect_number_of_patterns_msg(
    kind: &str,
    expected: usize,
    actual: usize,
    pats: Vec<MessageData>,
) -> MessageData {
    let patterns_msg = join_sep(pats, of_str(", "));
    m!(
        kind,
        " patterns in match alternative: Expected ",
        expected,
        ", but found ",
        actual,
        ":",
        indent_d(patterns_msg)
    )
}

/// `checkNumPatterns numDiscrs lhss`.
fn check_num_patterns(m: &mut MetaM<'_>, num_discrs: usize, lhss: &[AltLHS]) -> R<()> {
    for lhs in lhss {
        let n = lhs.patterns().len();
        let kind = if n < num_discrs {
            "Not enough"
        } else if n > num_discrs {
            "Too many"
        } else {
            continue;
        };
        let decls = vec_of(lhs.fvar_decls());
        m.with_existing_local_decls(&decls, |m| {
            let pats = lhs.patterns().iter().map(pattern_to_message_data).collect();
            let msg = mk_incorrect_number_of_patterns_msg(kind, num_discrs, n, pats);
            throw_error_at::<()>(m, lhs.r#ref(), msg)
        })?;
    }
    Ok(())
}

/// `withEqs.go i hs`.
fn with_eqs_go<T>(
    m: &mut MetaM<'_>,
    i: usize,
    lhs: &[Expr],
    rhs: &[Expr],
    discr_infos: &LArray<DiscrInfo>,
    hs: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    if i < lhs.len() {
        let h_name = discr_infos.get(i).and_then(|d| d.h_name_q().get().cloned());
        if let Some(h_name) = h_name {
            let ty = mk_eq_heq(
                m,
                lhs[i].clone(),
                rhs.get(i).cloned().unwrap_or_else(default_expr),
            )?;
            with_local_decl_d(m, h_name, ty, |m, h| {
                let mut hs = hs;
                hs.push(h);
                with_eqs_go(m, i + 1, lhs, rhs, discr_infos, hs, k)
            })
        } else {
            with_eqs_go(m, i + 1, lhs, rhs, discr_infos, hs, k)
        }
    } else {
        k(m, hs)
    }
}

/// `withEqs lhs rhs discrInfos k`: `k hs` with `h : lhs[i] = rhs[i]` for each annotated discriminant.
fn with_eqs<T>(
    m: &mut MetaM<'_>,
    lhs: &[Expr],
    rhs: &[Expr],
    discr_infos: &LArray<DiscrInfo>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    with_eqs_go(m, 0, lhs, rhs, discr_infos, Vec::new(), k)
}

// ----- withAlts -----

struct AltsCtx<'c> {
    motive: &'c Expr,
    discrs: &'c [Expr],
    discr_infos: &'c LArray<DiscrInfo>,
    lhss: &'c [AltLHS],
    is_splitter: Option<&'c Overlaps>,
    overlapping_alts: HashSet<usize>,
}

/// `withAlts.mkSplitterHyps idx lhs notAlts`.
fn mk_splitter_hyps(
    m: &mut MetaM<'_>,
    cx: &AltsCtx<'_>,
    idx: usize,
    lhs: &AltLHS,
    not_alts: &[Expr],
) -> R<(Vec<Expr>, Vec<usize>)> {
    let decls = vec_of(lhs.fvar_decls());
    m.with_existing_local_decls(&decls, |m| {
        let mut patterns = Vec::new();
        for p in lhs.patterns().iter() {
            patterns.push(pattern_to_expr(m, p, true)?);
        }
        let mut hs = Vec::new();
        let mut not_alt_idxs = Vec::new();
        let overlaps = cx.is_splitter.expect("isSplitter.get!");
        for overlapping_idx in overlaps_overlapping(overlaps, &nat(idx)) {
            let oi = small(&overlapping_idx);
            let not_alt = not_alts.get(oi).cloned().unwrap_or_else(default_expr);
            let h = crate::meta::basic_misc::exports::instantiate_forall(
                m,
                not_alt,
                &larray(&patterns),
            )?;
            if let Some(h) = simp_h_q(m, &h, patterns.len())? {
                not_alt_idxs.push(oi);
                hs.push(h);
            }
        }
        trace(m, MATCH_DEBUG.get(), || {
            m!("hs for ", lhs.r#ref(), ": ", of_expr_list(&hs))
        })?;
        Ok((hs, not_alt_idxs))
    })
}

/// `withAlts.mkMinorType xs lhs notAltHs`.
fn mk_minor_type(
    m: &mut MetaM<'_>,
    cx: &AltsCtx<'_>,
    xs: &[Expr],
    lhs: &AltLHS,
    not_alt_hs: &[Expr],
) -> R<Expr> {
    let decls = vec_of(lhs.fvar_decls());
    m.with_existing_local_decls(&decls, |m| {
        let mut args = Vec::new();
        for p in lhs.patterns().iter() {
            args.push(pattern_to_expr(m, p, true)?);
        }
        let minor_type = mk_app_n(cx.motive.clone(), &args);
        with_eqs(m, cx.discrs, &args, cx.discr_infos, &mut |m, eqs| {
            let mt = mk_forall_fvars(m, &eqs, minor_type.clone())?;
            let mt = mk_arrow_n(m, not_alt_hs, mt)?;
            mk_forall_fvars(m, xs, mt)
        })
    })
}

/// `withAlts.mkNotAlt xs lhs`.
fn mk_not_alt(m: &mut MetaM<'_>, cx: &AltsCtx<'_>, xs: &[Expr], lhs: &AltLHS) -> R<Expr> {
    let decls = vec_of(lhs.fvar_decls());
    m.with_existing_local_decls(&decls, |m| {
        let mut not_alt = mk_const0(FALSE.get());
        let pats = vec_of(lhs.patterns());
        for (discr, pattern) in cx.discrs.iter().rev().zip(pats.iter().rev()) {
            let pe = pattern_to_expr(m, pattern, false)?;
            let eq = mk_eq_heq(m, discr.clone(), pe)?;
            not_alt = mk_arrow(m, eq, not_alt)?;
        }
        let mut all = cx.discrs.to_vec();
        all.extend(xs.iter().cloned());
        mk_forall_fvars(m, &all, not_alt)
    })
}

#[allow(clippy::too_many_arguments)]
fn with_alts_loop<T>(
    m: &mut MetaM<'_>,
    cx: &AltsCtx<'_>,
    i: usize,
    alts: Vec<Alt>,
    minors: Vec<Expr>,
    alt_infos: Vec<AltParamInfo>,
    not_alts: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Alt>, Vec<Expr>, Vec<AltParamInfo>) -> R<T>,
) -> R<T> {
    let Some(lhs) = cx.lhss.get(i) else {
        return k(m, alts, minors, alt_infos);
    };
    let idx = not_alts.len();
    let xs: Vec<Expr> = lhs.fvar_decls().iter().map(local_decl_to_expr).collect();
    let (not_alt_hs, not_alt_idxs) = if cx.is_splitter.is_some() {
        mk_splitter_hyps(m, cx, idx, lhs, &not_alts)?
    } else {
        (Vec::new(), Vec::new())
    };
    let minor_type = mk_minor_type(m, cx, &xs, lhs, &not_alt_hs)?;
    let not_alt = if cx.overlapping_alts.contains(&idx) {
        mk_not_alt(m, cx, &xs, lhs)?
    } else {
        default_expr()
    };
    let has_params = !xs.is_empty()
        || !not_alt_hs.is_empty()
        || cx.discr_infos.iter().any(|d| d.h_name_q().get().is_some());
    let minor_type = if has_params {
        minor_type
    } else {
        crate::data::vocab::expr::mk_simple_thunk_type(minor_type)
    };
    let minor_name = append_index_after(H.get(), idx + 1);
    trace(m, MATCH_DEBUG.get(), || {
        m!("minor premise ", minor_name, " : ", minor_type)
    })?;
    with_local_decl_d(m, minor_name, minor_type, |m, minor| {
        let rhs = if has_params {
            mk_app_n(minor.clone(), &xs)
        } else {
            Expr::app(minor.clone(), mk_const0(UNIT_UNIT.get()))
        };
        let mut minors = minors;
        minors.push(minor);
        let mut alt_infos = alt_infos;
        alt_infos.push(AltParamInfo::mk(
            nat(xs.len()),
            nat(not_alt_hs.len()),
            !has_params,
        ));
        let fvar_decls: Vec<LocalDecl> = lhs
            .fvar_decls()
            .iter()
            .map(|d| instantiate_local_decl_mvars(m, d))
            .collect();
        let alt = Alt::mk(
            lhs.r#ref().clone(),
            nat(idx),
            rhs,
            list(fvar_decls),
            lhs.patterns().clone(),
            List::nil(),
            LArray::from_vec(not_alt_idxs.iter().map(|i| nat(*i)).collect()),
        );
        let mut alts = alts;
        alts.push(alt);
        let mut not_alts = not_alts;
        not_alts.push(not_alt);
        with_alts_loop(m, cx, i + 1, alts, minors, alt_infos, not_alts, k)
    })
}

/// `withAlts motive discrs discrInfos lhss isSplitter k`: a minor premise for each `AltLHS`, and
/// the `Alt`s.
fn with_alts<T>(
    m: &mut MetaM<'_>,
    motive: &Expr,
    discrs: &[Expr],
    discr_infos: &LArray<DiscrInfo>,
    lhss: &[AltLHS],
    is_splitter: Option<&Overlaps>,
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Alt>, Vec<Expr>, Vec<AltParamInfo>) -> R<T>,
) -> R<T> {
    let overlapping_alts: HashSet<usize> = match is_splitter {
        None => HashSet::new(),
        Some(o) => o.map().fold(HashSet::new(), |mut set, _, overlapping| {
            overlapping.foldl((), |(), n| {
                set.insert(small(n));
            });
            set
        }),
    };
    let cx = AltsCtx {
        motive,
        discrs,
        discr_infos,
        lhss,
        is_splitter,
        overlapping_alts,
    };
    with_alts_loop(m, &cx, 0, Vec::new(), Vec::new(), Vec::new(), Vec::new(), k)
}

// ----- the state and the predicates -----

/// `State`: the used alternatives, the overlaps found, and the counterexamples.
pub struct State {
    used: HashSet<usize>,
    overlaps: Option<Overlaps>,
    counter_examples: Vec<List<Example>>,
}

impl State {
    fn new() -> State {
        State {
            used: HashSet::new(),
            overlaps: Some(overlaps_empty()),
            counter_examples: Vec::new(),
        }
    }

    fn insert_overlap(&mut self, overlapping: &Nat, overlapped: &Nat) {
        let o = self.overlaps.take().unwrap_or_else(overlaps_empty);
        self.overlaps = Some(overlaps_insert(o, overlapping.clone(), overlapped.clone()));
    }
}

fn is_done(p: &Problem) -> bool {
    p.vars().is_nil()
}

fn is_next_var(p: &Problem) -> bool {
    p.vars().iter().next().is_some_and(is_fvar)
}

fn first_is(alt: &Alt, f: impl Fn(&PatternView<'_>) -> bool) -> bool {
    first_pattern(alt).is_some_and(|p| f(&p.view()))
}

fn has_ctor_pattern(p: &Problem) -> bool {
    p.alts()
        .iter()
        .any(|a| first_is(a, |v| matches!(v, PatternView::Ctor { .. })))
}

fn has_val_pattern(p: &Problem) -> bool {
    p.alts()
        .iter()
        .any(|a| first_is(a, |v| matches!(v, PatternView::Val { .. })))
}

fn has_inaccessible_pattern(p: &Problem) -> bool {
    p.alts()
        .iter()
        .any(|a| first_is(a, |v| matches!(v, PatternView::Inaccessible { .. })))
}

fn has_nat_val_pattern(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    for alt in p.alts().iter() {
        if let Some(PatternView::Val { e }) = first_pattern(alt).map(|p| p.view())
            && crate::meta::lit_values::get_nat_value_q(m, e)?.is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn has_int_val_pattern(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    for alt in p.alts().iter() {
        if let Some(PatternView::Val { e }) = first_pattern(alt).map(|p| p.view())
            && crate::meta::lit_values::get_int_value_q(m, e)?.is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn has_var_pattern(p: &Problem) -> bool {
    p.alts()
        .iter()
        .any(|a| first_is(a, |v| matches!(v, PatternView::Var { .. })))
}

fn has_array_lit_pattern(p: &Problem) -> bool {
    p.alts()
        .iter()
        .any(|a| first_is(a, |v| matches!(v, PatternView::ArrayLit { .. })))
}

/// `getInductiveVal? x`.
fn get_inductive_val_q(m: &mut MetaM<'_>, x: &Expr) -> R<Option<InductiveVal>> {
    let x_type = infer_type(m, x)?;
    let x_type = whnf_d(m, &x_type)?;
    match get_app_fn(&x_type).view() {
        ExprView::Const { decl_name, .. } => {
            let cinfo = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
            Ok(match cinfo.view() {
                ConstantInfoView::InductInfo { val } => Some(val.clone()),
                _ => None,
            })
        }
        _ => Ok(None),
    }
}

/// `isCurrVarInductive p`.
pub fn is_curr_var_inductive(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    match p.vars().iter().next() {
        None => Ok(false),
        Some(x) => with_goal_of(m, p, |m| Ok(get_inductive_val_q(m, x)?.is_some())),
    }
}

fn is_constructor_transition(m: &mut MetaM<'_>, p: &Problem, st: &State) -> R<bool> {
    if !is_curr_var_inductive(m, p)? {
        return Ok(false);
    }
    if p.alts().is_nil() {
        let (name, default) = crate::core::rt::imports::nat_option(
            crate::lean_globals::lean::meta::r#match::r#match::MAX_COUNTER_EXAMPLES.get(),
        );
        let max_cex = get_nat(m.options(), &name, default);
        Ok(st.counter_examples.len() < max_cex)
    } else {
        Ok(has_ctor_pattern(p)
            && p.alts().iter().all(|a| {
                first_is(a, |v| {
                    matches!(
                        v,
                        PatternView::Ctor { .. } | PatternView::Inaccessible { .. }
                    )
                })
            }))
    }
}

fn is_value_transition(p: &Problem) -> bool {
    has_val_pattern(p)
        && has_inaccessible_pattern(p)
        && p.alts().iter().all(|a| {
            first_is(a, |v| {
                matches!(
                    v,
                    PatternView::Val { .. } | PatternView::Inaccessible { .. }
                )
            })
        })
}

fn is_value_only_transition_core(
    m: &mut MetaM<'_>,
    p: &Problem,
    is_value: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> R<bool>,
) -> R<bool> {
    if has_var_pattern(p) {
        return Ok(false);
    }
    if !has_val_pattern(p) {
        return Ok(false);
    }
    for alt in p.alts().iter() {
        let ok = match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Val { e }) => is_value(m, e)?,
            Some(PatternView::Ctor { .. }) => true,
            _ => false,
        };
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_fin_value_transition(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    is_value_only_transition_core(m, p, &mut |m, e| {
        Ok(crate::meta::lit_values::get_fin_value_q(m, e)?.is_some())
    })
}

fn is_bit_vec_value_transition(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    is_value_only_transition_core(m, p, &mut |m, e| {
        Ok(crate::meta::lit_values::get_bit_vec_value_q(m, e)?.is_some())
    })
}

fn is_array_lit_transition(p: &Problem) -> bool {
    has_array_lit_pattern(p)
        && has_inaccessible_pattern(p)
        && p.alts().iter().all(|a| {
            first_is(a, |v| {
                matches!(
                    v,
                    PatternView::ArrayLit { .. } | PatternView::Inaccessible { .. }
                )
            })
        })
}

fn has_ctor(p: &Problem) -> bool {
    !is_next_var(p)
        || p.alts()
            .iter()
            .any(|a| first_is(a, |v| matches!(v, PatternView::Ctor { .. })))
}

fn is_nat_value_transition(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    Ok(has_nat_val_pattern(m, p)? && has_ctor(p))
}

fn is_int_value_transition(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    if !has_int_val_pattern(m, p)? {
        return Ok(false);
    }
    Ok(has_ctor(p) || !has_inaccessible_pattern(p))
}

// ----- constraints and leaves -----

/// `reorientCnstrs alt`: `e ≋ x` becomes `x ≋ e` when `x` is a pattern variable of `alt`, or `e`
/// is not a free variable.
fn reorient_cnstrs(alt: Alt) -> Alt {
    let cnstrs: Vec<Prod<Expr, Expr>> = alt
        .cnstrs()
        .iter()
        .map(|c| {
            let (lhs, rhs) = (c.fst(), c.snd());
            if (is_fvar(rhs) && alt_is_local_decl(&fvar_id_of(rhs), &alt))
                || (!is_fvar(lhs) && is_fvar(rhs))
            {
                pair(rhs.clone(), lhs.clone())
            } else {
                c.clone()
            }
        })
        .collect();
    alt.with_cnstrs(list(cnstrs))
}

/// `filterTrivialCnstrs alt`.
fn filter_trivial_cnstrs(m: &mut MetaM<'_>, alt: Alt) -> R<Alt> {
    let decls = vec_of(alt.fvar_decls());
    let cnstrs = m.with_existing_local_decls(&decls, |m| {
        let mut out = Vec::new();
        for c in alt.cnstrs().iter() {
            if is_def_eq_guarded(m, c.fst(), c.snd())? || is_fvar(c.fst()) {
                continue;
            }
            out.push(c.clone());
        }
        Ok(out)
    })?;
    Ok(alt.with_cnstrs(list(cnstrs)))
}

/// `solveSomeLocalFVarIdCnstr? alt`.
fn solve_some_local_fvar_id_cnstr_q(m: &mut MetaM<'_>, alt: &Alt) -> R<Option<Alt>> {
    let decls = vec_of(alt.fvar_decls());
    m.with_existing_local_decls(&decls, |m| {
        let cnstrs = vec_of(alt.cnstrs());
        let mut found = None;
        for (i, c) in cnstrs.iter().enumerate() {
            let (lhs, rhs) = (c.fst(), c.snd());
            if is_fvar(lhs) && alt_is_local_decl(&fvar_id_of(lhs), alt) {
                // Both nested actions run before the conjunction is tested.
                let dep = depends_on(m, rhs, &fvar_id_of(lhs))?;
                let lt = infer_type(m, lhs)?;
                let rt = infer_type(m, rhs)?;
                let eq = is_def_eq_guarded(m, &lt, &rt)?;
                if !dep && eq {
                    found = Some(i);
                    break;
                }
            }
        }
        let Some(i) = found else {
            return Ok(None);
        };
        let (fvar_id, val) = (fvar_id_of(cnstrs[i].fst()), cnstrs[i].snd().clone());
        trace(m, MATCH_MATCH.get(), || {
            m!("found cnstr to solve ", mk_fvar(&fvar_id), " ↦ ", val)
        })?;
        let rest: Vec<Prod<Expr, Expr>> = cnstrs[..i]
            .iter()
            .chain(cnstrs[i + 1..].iter())
            .cloned()
            .collect();
        Ok(Some(alt_replace_fvar_id(
            &fvar_id,
            &val,
            alt.clone().with_cnstrs(list(rest)),
        )))
    })
}

/// `solveCnstrs mvarId alt`: solves the pending constraints and overlap assumptions, then
/// assigns `mvarId := alt.rhs`.
fn solve_cnstrs(m: &mut MetaM<'_>, mvar_id: &MVarId, alt: Alt, st: &mut State) -> R<()> {
    solve_cnstrs_go(m, mvar_id, reorient_cnstrs(alt), st)
}

/// `solveCnstrs.go mvarId alt`.
fn solve_cnstrs_go(m: &mut MetaM<'_>, mvar_id: &MVarId, alt: Alt, st: &mut State) -> R<()> {
    let mut alt = alt;
    while let Some(a) = solve_some_local_fvar_id_cnstr_q(m, &alt)? {
        alt = a;
    }
    let alt = filter_trivial_cnstrs(m, alt)?;
    if alt.cnstrs().is_nil() {
        m.with_mvar_context(mvar_id, |m| {
            let e_type = infer_type(m, alt.rhs())?;
            let n = alt.not_alt_idxs().len();
            let r = crate::meta::meta_telescope::exports::forall_meta_bounded_telescope(m, e_type, nat(n), lean_types::lean::metavar_context::MetavarKind::from_repr(0))?;
            let not_alts_mvar_ids = vec_of_array(r.fst());
            let e_type = r.snd().snd().clone();
            if not_alts_mvar_ids.len() != n {
                return throw_error_at(
                    m,
                    alt.r#ref(),
                    m!(
                        "Incorrect number of overlap hypotheses in the right-hand-side, expected ",
                        n,
                        ":",
                        indent_expr(&e_type)
                    ),
                );
            }
            let target_type = get_mvar_type(m, mvar_id)?;
            if !is_def_eq_guarded(m, &target_type, &e_type)? {
                trace(m, MATCH_MATCH.get(), || {
                    m!("assignGoalOf failed ", e_type, " =?= ", target_type)
                })?;
                let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                    m,
                    e_type.clone(),
                    target_type.clone(),
                    lean_types::Option::none(),
                    &LArray::new(),
                )?;
                return throw_error_at(
                    m,
                    alt.r#ref(),
                    m!("Dependent elimination failed: Type mismatch when solving this alternative: it ", msg),
                );
            }
            for not_alt_mvar in &not_alts_mvar_ids {
                solve_overlap(m, &mvar_id_of(not_alt_mvar))?;
            }
            assign(m, mvar_id, mk_app_n(alt.rhs().clone(), &not_alts_mvar_ids));
            st.used.insert(small(alt.idx()));
            Ok(())
        })
    } else {
        trace_m(m, MATCH_MATCH.get(), |m| {
            Ok(m!(
                "alt has unsolved cnstrs:\n",
                alt_to_message_data(m, &alt)?
            ))
        })?;
        let mut msg = m!("Dependent match elimination failed: Could not solve constraints");
        for c in alt.cnstrs().iter() {
            msg = compose(msg, m!("\n  ", c.fst(), " ≋ ", c.snd()));
        }
        throw_error_at(m, alt.r#ref(), msg)
    }
}

/// `isCtorIdxHasNotBit? e`: `x` of a `ctorIdx x ≠ k`-style hypothesis.
fn is_ctor_idx_has_not_bit_q(e: &Expr) -> Option<FVarId> {
    let app = crate::meta::small_utils::exports::is_has_not_bit_q(e)
        .get()?
        .clone();
    if !is_app(&app) {
        return None;
    }
    let c = const_name(get_app_fn(&app))?;
    if !name_is_suffix_of(CTOR_IDX.get(), c) {
        return None;
    }
    let a = app_arg(&app);
    if !is_fvar(&a) {
        return None;
    }
    Some(fvar_id_of(&a))
}

fn default_contradiction_config() -> Config {
    Config::mk(true, true, Nat::small(16), false)
}

/// `contradiction mvarId` (the match compiler's): `contradictionCore`, then splitting
/// `ctorIdx` assumptions; the goal is admitted when it fails.
fn contradiction(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<bool> {
    m.with_mvar_context(mvar_id, |m| {
        with_trace_node(
            m,
            MATCH_MATCH.get(),
            bool_trace_result,
            |_, _| Ok(m!("Match.contradiction")),
            |m| {
                trace(m, MATCH_MATCH.get(), || {
                    m!("Match.contradiction:\n", of_goal(mvar_id))
                })?;
                if crate::tactic::meta::tactic::contradiction::exports::contradiction_core(
                    m,
                    mvar_id.clone(),
                    default_contradiction_config(),
                )? {
                    trace(m, MATCH_MATCH.get(), || m!("Contradiction found!"))?;
                    return Ok(true);
                }
                for local_decl in lctx_decls(m.lctx()) {
                    if let Some(fvar_id) = is_ctor_idx_has_not_bit_q(local_decl.type_()) {
                        trace(m, MATCH_MATCH.get(), || {
                            m!("splitting ctorIdx assumption ", local_decl.type_())
                        })?;
                        let subgoals = cases(m, mvar_id, &fvar_id, None)?;
                        let mut all_done = Vec::new();
                        for sg in &subgoals {
                            all_done.push(contradiction(m, &subgoal_mvar_id(sg))?);
                        }
                        return Ok(all_done.iter().all(|b| *b));
                    }
                }
                crate::meta::tactic_util::exports::admit(m, mvar_id.clone(), true)?;
                Ok(false)
            },
            true,
            "",
        )
    })
}

fn subgoal_mvar_id(sg: &CasesSubgoal) -> MVarId {
    sg.to_induction_subgoal().mvar_id().clone()
}

/// `mvarId.cases fvarId (interestingCtors? := interestingCtors?)`.
fn cases(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    interesting_ctors: Option<Vec<Name>>,
) -> R<Vec<CasesSubgoal>> {
    let r = crate::tactic::meta::tactic::cases::exports::mvar_cases(
        m,
        mvar_id.clone(),
        fvar_id.clone(),
        LArray::new(),
        false,
        lean_types::Option::from_option(interesting_ctors.map(LArray::from_vec)),
    )?;
    Ok(vec_of_array(&r))
}

/// `processLeaf p`: the first alternative whose constraints can be solved closes the goal.
fn process_leaf(m: &mut MetaM<'_>, p: &Problem, st: &mut State) -> R<()> {
    let p_mvar_id = p.mvar_id().clone();
    m.with_mvar_context(&p_mvar_id, |m| {
        trace_m(m, MATCH_MATCH.get(), |m| {
            let t = mk_fresh_type_mvar(m)?;
            Ok(m!(
                "local context at processLeaf:\n",
                of_goal(&mvar_id_of(&t))
            ))
        })?;
        process_leaf_go(m, p, &vec_of(p.alts()), st)
    })
}

/// `processLeaf.go p alts`.
fn process_leaf_go(m: &mut MetaM<'_>, p: &Problem, alts: &[Alt], st: &mut State) -> R<()> {
    let p_mvar_id = p.mvar_id().clone();
    match alts.split_first() {
        None => {
            let mvar_id = crate::meta::meta_tactic::apply::exports::exfalso(m, p_mvar_id.clone())?;
            if contradiction(m, &mvar_id)? {
                trace(m, MATCH_MATCH.get(), || m!("contradiction succeeded"))?;
            } else {
                trace(m, MATCH_MATCH.get(), || {
                    m!("contradiction failed, missing alternative")
                })?;
                st.counter_examples.push(p.examples().clone());
            }
        }
        Some((alt, overlapped)) => {
            solve_cnstrs(m, &p_mvar_id, alt.clone(), st)?;
            for other in overlapped {
                st.insert_overlap(alt.idx(), other.idx());
            }
            trace(m, MATCH_MATCH.get(), || m!("leaf closed"))?;
        }
    }
    Ok(())
}

fn has_recursive_type(m: &mut MetaM<'_>, x: &Expr) -> R<bool> {
    Ok(get_inductive_val_q(m, x)?.is_some_and(|v| v.is_rec()))
}

fn has_non_trivial_example(p: &Problem) -> bool {
    p.examples().iter().any(|e| {
        !matches!(
            e.view(),
            lean_types::lean::meta::r#match::basic::ExampleView::Underscore
        )
    })
}

/// `throwCasesException p ex`.
fn throw_cases_exception<T>(m: &mut MetaM<'_>, p: &Problem, ex: Exception) -> R<T> {
    let _ = m;
    match ex.view() {
        ExceptionView::Error { r#ref, msg } => {
            let example_msg = if has_non_trivial_example(p) {
                m!(
                    " after processing",
                    indent_d(examples_to_message_data(p.examples()))
                )
            } else {
                of_str("")
            };
            let tail = compose(
                compose(
                    compose(
                        compose(
                            m!(example_msg, "\n"),
                            of_str(
                                "the dependent pattern matcher can solve the following kinds of equations\n",
                            ),
                        ),
                        of_str("- <var> = <term> and <term> = <var>\n"),
                    ),
                    of_str("- <term> = <term> where the terms are definitionally equal\n"),
                ),
                of_str(
                    "- <constructor> = <constructor>, examples: List.cons x xs = List.cons y ys, and List.cons x xs = List.nil",
                ),
            );
            let msg = crate::data::vocab::message::compose_preserving_kind(msg.clone(), tail);
            Err(Exception::error(r#ref.clone(), msg))
        }
        _ => Err(ex),
    }
}

fn collect_ctors(p: &Problem) -> Vec<Name> {
    let mut ctors: Vec<Name> = Vec::new();
    for alt in p.alts().iter() {
        if let Some(PatternView::Ctor { ctor_name, .. }) = first_pattern(alt).map(|p| p.view())
            && !ctors.contains(ctor_name)
        {
            ctors.push(ctor_name.clone());
        }
    }
    ctors
}

/// `commitWhenSome? x`: the state before `x` restored unless it returns `some`.
fn commit_when_some<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<Option<T>>,
) -> R<Option<T>> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| match x(m)? {
            Some(a) => Ok(Some(a)),
            None => {
                m.restore(&s)?;
                Ok(None)
            }
        },
        |m, ex| {
            m.restore(&s)?;
            Err(ex)
        },
    )
}

fn split_vars(p: &Problem) -> (Expr, Vec<Expr>) {
    let vars = vec_of(p.vars());
    let (x, xs) = vars.split_first().expect("unreachable: no variables");
    (x.clone(), xs.to_vec())
}

fn inaccessibles(es: &[Expr]) -> Vec<Pattern> {
    es.iter()
        .map(|e| Pattern::inaccessible(e.clone()))
        .collect()
}

/// `processConstructor p`: the constructor step.
fn process_constructor(m: &mut MetaM<'_>, p: &Problem) -> R<Vec<Problem>> {
    trace(m, MATCH_MATCH.get(), || m!("constructor step"))?;
    let (x, xs) = split_vars(p);
    let interesting = if opt_bool(
        crate::lean_globals::lean::meta::r#match::r#match::SPARSE_CASES.get(),
        m,
    ) && has_inaccessible_pattern(p)
    {
        let ctors = collect_ctors(p);
        trace(m, MATCH_MATCH.get(), || {
            m!(
                "using sparse cases: ",
                of_list(ctors.iter().map(of_name).collect())
            )
        })?;
        Some(ctors)
    } else {
        None
    };
    let x_fvar = fvar_id_of(&x);
    let subgoals_q = commit_when_some(m, |m| {
        let r = lean_obj::except::try_catch(
            m,
            |m| cases(m, p.mvar_id(), &x_fvar, interesting.clone()).map(Some),
            |m, ex| {
                if p.alts().is_nil() {
                    Ok(None)
                } else {
                    throw_cases_exception(m, p, ex)
                }
            },
        )?;
        let Some(subgoals) = r else {
            return Ok(None);
        };
        if subgoals.is_empty() {
            Ok(Some(Vec::new()))
        } else if !p.alts().is_nil() {
            Ok(Some(subgoals))
        } else {
            let is_rec = with_goal_of(m, p, |m| has_recursive_type(m, &x))?;
            if is_rec { Ok(None) } else { Ok(Some(subgoals)) }
        }
    })?;
    let Some(subgoals) = subgoals_q else {
        return Ok(vec![p.clone().with_vars(list(xs))]);
    };
    let mut out = Vec::with_capacity(subgoals.len());
    for subgoal in &subgoals {
        let sg_mvar_id = subgoal_mvar_id(subgoal);
        let np = m.with_mvar_context(&sg_mvar_id, |m| {
            let subst = subgoal.to_induction_subgoal().subst().clone();
            if let Some(ctor_name) = subgoal.ctor_name().get() {
                let fields = vec_of_array(subgoal.to_induction_subgoal().fields());
                let new_vars: Vec<Expr> = fields
                    .iter()
                    .chain(xs.iter())
                    .map(|v| expr_apply_fvar_subst(&subst, v))
                    .collect();
                let subex = Example::ctor(
                    ctor_name.clone(),
                    list(
                        fields
                            .iter()
                            .map(|f| match f.view() {
                                ExprView::Fvar { fvar_id } => Example::var(fvar_id.clone()),
                                _ => Example::underscore(),
                            })
                            .collect(),
                    ),
                );
                let examples: Vec<Example> = p
                    .examples()
                    .iter()
                    .map(|e| example_replace_fvar_id(&x_fvar, &subex, e))
                    .map(|e| example_apply_fvar_subst(&subst, &e))
                    .collect();
                let mut new_alts = Vec::new();
                for alt in p.alts().iter() {
                    let keep = match first_pattern(alt).map(|p| p.view()) {
                        Some(PatternView::Ctor { ctor_name: n, .. }) => n == ctor_name,
                        Some(PatternView::Inaccessible { .. }) => true,
                        _ => unreachable!(),
                    };
                    if keep {
                        new_alts.push(alt_apply_fvar_subst(&subst, alt.clone()));
                    }
                }
                let new_alts: Vec<Alt> = new_alts
                    .into_iter()
                    .map(|alt| {
                        let ps = tail_patterns(&alt);
                        let mut pats: Vec<Pattern> = match first_pattern(&alt).map(|p| p.view()) {
                            Some(PatternView::Ctor {
                                fields: field_pats, ..
                            }) => vec_of(field_pats),
                            Some(PatternView::Inaccessible { .. }) => inaccessibles(&fields),
                            _ => unreachable!(),
                        };
                        pats.extend(ps);
                        alt.with_patterns(list(pats))
                    })
                    .collect();
                Ok(p.clone()
                    .with_mvar_id(sg_mvar_id.clone())
                    .with_vars(list(new_vars))
                    .with_alts(list(new_alts))
                    .with_examples(list(examples)))
            } else {
                trace(m, MATCH_MATCH.get(), || m!("constructor catch-all case"))?;
                let examples: Vec<Example> = p
                    .examples()
                    .iter()
                    .map(|e| example_apply_fvar_subst(&subst, e))
                    .collect();
                let new_vars: Vec<Expr> = p
                    .vars()
                    .iter()
                    .map(|v| expr_apply_fvar_subst(&subst, v))
                    .collect();
                let new_alts: Vec<Alt> = p
                    .alts()
                    .iter()
                    .filter(|a| !first_is(a, |v| matches!(v, PatternView::Ctor { .. })))
                    .map(|a| alt_apply_fvar_subst(&subst, a.clone()))
                    .collect();
                Ok(p.clone()
                    .with_mvar_id(sg_mvar_id.clone())
                    .with_alts(list(new_alts))
                    .with_vars(list(new_vars))
                    .with_examples(list(examples)))
            }
        })?;
        out.push(np);
    }
    Ok(out)
}

/// `processNonVariable p`.
fn process_non_variable(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let p2 = p.clone();
    with_goal_of(m, &p2, |m| {
        let (x, xs) = split_vars(&p);
        let r = m.with_transparency(TransparencyMode::Default, |m| {
            crate::meta::dec_level::constructor_app_prime_q(m, &x)
        })?;
        if let Some((ctor_val, x_args)) = r
            && has_ctor_pattern(&p)
        {
            let np = small(ctor_val.num_params()).min(x_args.len());
            let x_fields: Vec<Expr> = x_args[np..].to_vec();
            let mut alts = Vec::new();
            for alt in p.alts().iter() {
                let ps = tail_patterns(alt);
                match first_pattern(alt).map(|p| p.view()) {
                    Some(PatternView::Ctor {
                        ctor_name, fields, ..
                    }) => {
                        if ctor_name != ctor_val.to_constant_val().name() {
                            continue;
                        }
                        let mut pats = vec_of(fields);
                        pats.extend(ps);
                        alts.push(alt.clone().with_patterns(list(pats)));
                    }
                    Some(PatternView::Inaccessible { .. }) => {
                        let mut pats = inaccessibles(&x_fields);
                        pats.extend(ps);
                        alts.push(alt.clone().with_patterns(list(pats)));
                    }
                    _ => unreachable!(),
                }
            }
            let mut vars = x_fields;
            vars.extend(xs);
            return Ok(p.clone().with_alts(list(alts)).with_vars(list(vars)));
        }
        let mut alts = Vec::new();
        for alt in p.alts().iter() {
            let ps = tail_patterns(alt);
            match first_pattern(alt) {
                Some(pat) if matches!(pat.view(), PatternView::Inaccessible { .. }) => {
                    alts.push(alt.clone().with_patterns(list(ps)));
                }
                Some(pat) => {
                    let e = pattern_to_expr(m, pat, false)?;
                    let cnstrs = List::cons(pair(x.clone(), e), alt.cnstrs().clone());
                    alts.push(alt.clone().with_patterns(list(ps)).with_cnstrs(cnstrs));
                }
                None => unreachable!(),
            }
        }
        Ok(p.clone().with_alts(list(alts)).with_vars(list(xs)))
    })
}

fn collect_values(p: &Problem) -> Vec<Expr> {
    let mut values: Vec<Expr> = Vec::new();
    for alt in p.alts().iter() {
        if let Some(PatternView::Val { e }) = first_pattern(alt).map(|p| p.view())
            && !values.contains(e)
        {
            values.push(e.clone());
        }
    }
    values
}

fn is_first_pattern_inaccessible(alt: &Alt) -> bool {
    first_is(alt, |v| matches!(v, PatternView::Inaccessible { .. }))
}

/// `Pattern.isRefutable`.
fn pattern_is_refutable(p: &Pattern) -> bool {
    match p.view() {
        PatternView::Var { .. } | PatternView::Inaccessible { .. } => false,
        PatternView::As { p, .. } => pattern_is_refutable(p),
        _ => true,
    }
}

fn trivially_complete(p: &Problem) -> bool {
    match p.alts().iter().last() {
        None => false,
        Some(last) => last.patterns().iter().all(|q| !pattern_is_refutable(q)),
    }
}

fn subst_pairs(s: &FVarSubst) -> Vec<(FVarId, Expr)> {
    use lean_types::lean::data::assoc_list::AssocListView;
    let mut out = Vec::new();
    let mut l = s.map();
    while let AssocListView::Cons { key, value, tail } = l.view() {
        out.push((key.clone(), value.clone()));
        l = tail;
    }
    out
}

/// `unifyFloatValues x p` (private): each value pattern in the first column replaced by the first
/// value pattern of that column that denotes the same value (`normMatchValue`), so that values can
/// be compared syntactically. Only for a `Float`/`Float32` discriminant: normalization is costly in
/// matches with many values.
fn unify_float_values(m: &mut MetaM<'_>, x: &Expr, p: &Problem) -> R<Problem> {
    with_goal_of(m, p, |m| {
        let ty = infer_type(m, x)?;
        let ty = whnf_d(m, &ty)?;
        if !is_const_of(&ty, FLOAT.get()) && !is_const_of(&ty, FLOAT32.get()) {
            return Ok(p.clone());
        }
        let mut reps: Vec<(Expr, Expr)> = Vec::new();
        let mut alts = Vec::with_capacity(p.alts().len());
        for alt in p.alts().iter() {
            let Some(PatternView::Val { e: v }) = first_pattern(alt).map(|q| q.view()) else {
                alts.push(alt.clone());
                continue;
            };
            let key = crate::meta_match::match_::value::norm_match_value(m, v)?;
            if let Some((_, rep)) = reps.iter().find(|(k, _)| *k == key) {
                let mut ps = vec![Pattern::val(rep.clone())];
                ps.extend(tail_patterns(alt));
                alts.push(alt.clone().with_patterns(list(ps)));
            } else {
                reps.push((key, v.clone()));
                alts.push(alt.clone());
            }
        }
        Ok(p.clone().with_alts(list(alts)))
    })
}

/// `processValue p`: the value step.
fn process_value(m: &mut MetaM<'_>, p: &Problem) -> R<Vec<Problem>> {
    {
        trace(m, MATCH_MATCH.get(), || m!("value step"))?;
        let (x, xs) = split_vars(p);
        let p = &unify_float_values(m, &x, p)?;
        let x_fvar = fvar_id_of(&x);
        let values = collect_values(p);
        let need_hyps =
            !trivially_complete(p) || p.alts().iter().any(|a| !a.not_alt_idxs().is_empty());
        let subgoals = case_values(
            m,
            p.mvar_id(),
            &x_fvar,
            &values,
            default_h_name_prefix(),
            need_hyps,
        )?;
        let mut out = Vec::with_capacity(subgoals.len());
        for (i, subgoal) in subgoals.iter().enumerate() {
            trace(m, MATCH_MATCH.get(), || {
                m!("processValue subgoal\n", of_goal(subgoal.mvar_id()))
            })?;
            if let Some(value) = values.get(i) {
                let subst = subgoal.subst().clone();
                trace(m, MATCH_MATCH.get(), || {
                    let pairs = subst_pairs(&subst);
                    let a: Vec<Expr> = pairs.iter().map(|(k, _)| mk_fvar(k)).collect();
                    let b: Vec<Expr> = pairs.iter().map(|(_, v)| v.clone()).collect();
                    m!(
                        "processValue subst: ",
                        of_expr_list(&a),
                        ", ",
                        of_expr_list(&b)
                    )
                })?;
                let val_ex = Example::val(value.clone());
                let examples: Vec<Example> = p
                    .examples()
                    .iter()
                    .map(|e| example_replace_fvar_id(&x_fvar, &val_ex, e))
                    .map(|e| example_apply_fvar_subst(&subst, &e))
                    .collect();
                let mut new_alts = Vec::new();
                for alt in p.alts().iter() {
                    let keep = match first_pattern(alt).map(|p| p.view()) {
                        Some(PatternView::Val { e }) => e == value,
                        Some(PatternView::Inaccessible { .. }) => true,
                        _ => unreachable!(),
                    };
                    if keep {
                        let alt = alt_apply_fvar_subst(&subst, alt.clone());
                        let ps = tail_patterns(&alt);
                        new_alts.push(alt.with_patterns(list(ps)));
                    }
                }
                let new_vars: Vec<Expr> = xs
                    .iter()
                    .map(|v| expr_apply_fvar_subst(&subst, v))
                    .collect();
                out.push(
                    p.clone()
                        .with_mvar_id(subgoal.mvar_id().clone())
                        .with_vars(list(new_vars))
                        .with_alts(list(new_alts))
                        .with_examples(list(examples)),
                );
            } else {
                let new_alts: Vec<Alt> = p
                    .alts()
                    .iter()
                    .filter(|a| is_first_pattern_inaccessible(a))
                    .cloned()
                    .collect();
                out.push(
                    p.clone()
                        .with_mvar_id(subgoal.mvar_id().clone())
                        .with_alts(list(new_alts)),
                );
            }
        }
        Ok(out)
    }
}

fn collect_array_sizes(p: &Problem) -> Vec<usize> {
    let mut sizes: Vec<usize> = Vec::new();
    for alt in p.alts().iter() {
        if let Some(PatternView::ArrayLit { xs, .. }) = first_pattern(alt).map(|p| p.view()) {
            let sz = xs.len();
            if !sizes.contains(&sz) {
                sizes.push(sz);
            }
        }
    }
    sizes
}

/// `processArrayLit p`: the array literal step.
fn process_array_lit(m: &mut MetaM<'_>, p: &Problem) -> R<Vec<Problem>> {
    trace(m, MATCH_MATCH.get(), || m!("array literal step"))?;
    let (x, xs) = split_vars(p);
    let x_fvar = fvar_id_of(&x);
    let sizes = collect_array_sizes(p);
    let (x_prefix, h_prefix) = default_prefixes();
    let subgoals = case_array_sizes(m, p.mvar_id(), &x_fvar, &sizes, x_prefix, h_prefix)?;
    let mut out = Vec::with_capacity(subgoals.len());
    for (i, subgoal) in subgoals.iter().enumerate() {
        if let Some(size) = sizes.get(i) {
            let subst = subgoal.subst().clone();
            let elems = vec_of_array(subgoal.elems());
            let new_vars: Vec<Expr> = elems
                .iter()
                .map(mk_fvar)
                .chain(xs.iter().cloned())
                .map(|v| expr_apply_fvar_subst(&subst, &v))
                .collect();
            let subex = Example::array_lit(list(
                elems.iter().map(|e| Example::var(e.clone())).collect(),
            ));
            let examples: Vec<Example> = p
                .examples()
                .iter()
                .map(|e| example_replace_fvar_id(&x_fvar, &subex, e))
                .map(|e| example_apply_fvar_subst(&subst, &e))
                .collect();
            let mut new_alts = Vec::new();
            for alt in p.alts().iter() {
                let keep = match first_pattern(alt).map(|p| p.view()) {
                    Some(PatternView::ArrayLit { xs: ps, .. }) => ps.len() == *size,
                    Some(PatternView::Inaccessible { .. }) => true,
                    _ => unreachable!(),
                };
                if keep {
                    new_alts.push(alt_apply_fvar_subst(&subst, alt.clone()));
                }
            }
            let new_alts: Vec<Alt> = new_alts
                .into_iter()
                .map(|alt| {
                    let ps = tail_patterns(&alt);
                    let mut pats: Vec<Pattern> = match first_pattern(&alt).map(|p| p.view()) {
                        Some(PatternView::ArrayLit { xs: pats, .. }) => vec_of(pats),
                        Some(PatternView::Inaccessible { .. }) => elems
                            .iter()
                            .map(|e| Pattern::inaccessible(mk_fvar(e)))
                            .collect(),
                        _ => unreachable!(),
                    };
                    pats.extend(ps);
                    alt.with_patterns(list(pats))
                })
                .collect();
            out.push(
                p.clone()
                    .with_mvar_id(subgoal.mvar_id().clone())
                    .with_vars(list(new_vars))
                    .with_alts(list(new_alts))
                    .with_examples(list(examples)),
            );
        } else {
            let new_alts: Vec<Alt> = p
                .alts()
                .iter()
                .filter(|a| is_first_pattern_inaccessible(a))
                .cloned()
                .collect();
            out.push(
                p.clone()
                    .with_mvar_id(subgoal.mvar_id().clone())
                    .with_alts(list(new_alts)),
            );
        }
    }
    Ok(out)
}

fn with_first_pattern(alt: &Alt, first: Pattern) -> Alt {
    let mut pats = vec![first];
    pats.extend(tail_patterns(alt));
    alt.clone().with_patterns(list(pats))
}

fn ctor_pattern(name: &Name, params: Vec<Expr>, fields: Vec<Pattern>) -> Pattern {
    Pattern::ctor(name.clone(), List::nil(), list(params), list(fields))
}

/// `expandNatValuePattern p`.
fn expand_nat_value_pattern(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let mut alts = Vec::new();
    for alt in p.alts().iter() {
        let new = match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Val { e }) => match crate::meta::lit_values::get_nat_value_q(m, e)? {
                Some(n) if n.is_zero() => Some(with_first_pattern(
                    alt,
                    ctor_pattern(NAT_ZERO.get(), vec![], vec![]),
                )),
                Some(n) => {
                    let v = Pattern::val(mk_nat_lit(&n.sub(&Nat::small(1))));
                    Some(with_first_pattern(
                        alt,
                        ctor_pattern(NAT_SUCC.get(), vec![], vec![v]),
                    ))
                }
                None => None,
            },
            _ => None,
        };
        alts.push(new.unwrap_or_else(|| alt.clone()));
    }
    Ok(p.with_alts(list(alts)))
}

/// `expandIntValuePattern p`.
fn expand_int_value_pattern(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let mut alts = Vec::new();
    for alt in p.alts().iter() {
        let new = match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Val { e }) => match crate::meta::lit_values::get_int_value_q(m, e)? {
                Some(i) => {
                    if i >= lean_obj::Int::from_i64(0) {
                        let v = Pattern::val(mk_nat_lit(&i.to_nat()));
                        Some(with_first_pattern(
                            alt,
                            ctor_pattern(INT_OF_NAT.get(), vec![], vec![v]),
                        ))
                    } else {
                        let n = i.add(&lean_obj::Int::from_i64(1)).neg().to_nat();
                        let v = Pattern::val(mk_nat_lit(&n));
                        Some(with_first_pattern(
                            alt,
                            ctor_pattern(INT_NEG_SUCC.get(), vec![], vec![v]),
                        ))
                    }
                }
                None => None,
            },
            _ => None,
        };
        alts.push(new.unwrap_or_else(|| alt.clone()));
    }
    Ok(p.with_alts(list(alts)))
}

/// `expandFinValuePattern p`.
fn expand_fin_value_pattern(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let mut alts = Vec::new();
    for alt in p.alts().iter() {
        let new = match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Val { e }) => match crate::meta::lit_values::get_fin_value_q(m, e)? {
                Some((n, v)) => {
                    let lt = crate::meta::app_builder::exports::mk_lt(
                        m,
                        mk_nat_lit(&v),
                        mk_nat_lit(&n),
                    )?;
                    let h = crate::meta::app_builder::exports::mk_decide_proof(m, lt)?;
                    let pat = ctor_pattern(
                        FIN_MK.get(),
                        vec![mk_nat_lit(&n)],
                        vec![Pattern::val(mk_nat_lit(&v)), Pattern::inaccessible(h)],
                    );
                    Some(with_first_pattern(alt, pat))
                }
                None => None,
            },
            _ => None,
        };
        alts.push(new.unwrap_or_else(|| alt.clone()));
    }
    Ok(p.with_alts(list(alts)))
}

/// `expandBitVecValuePattern p`.
fn expand_bit_vec_value_pattern(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let mut alts = Vec::new();
    for alt in p.alts().iter() {
        let new = match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Val { e }) => {
                match crate::meta::lit_values::get_bit_vec_value_q(m, e)? {
                    Some((w, v)) => {
                        let size = Nat::small(1).shiftl(&w);
                        let pat = ctor_pattern(
                            BIT_VEC_OF_FIN.get(),
                            vec![],
                            vec![Pattern::val(fin_to_expr(&size, &v))],
                        );
                        Some(with_first_pattern(alt, pat))
                    }
                    None => None,
                }
            }
            _ => None,
        };
        alts.push(new.unwrap_or_else(|| alt.clone()));
    }
    Ok(p.with_alts(list(alts)))
}

fn trace_step(m: &mut MetaM<'_>, msg: &str) -> R<()> {
    trace(m, MATCH_MATCH.get(), || m!(msg, " step"))
}

fn trace_state(m: &mut MetaM<'_>, p: &Problem) -> R<()> {
    with_goal_of(m, p, |m| {
        trace_m(m, MATCH_MATCH.get(), |m| problem_to_message_data(m, p))
    })
}

fn throw_non_supported(m: &mut MetaM<'_>, p: &Problem) -> R<()> {
    with_goal_of(m, p, |m| {
        let msg = problem_to_message_data(m, p)?;
        throw_error(
            m,
            m!(
                "Failed to compile pattern matching: Stuck at",
                indent_d(msg)
            ),
        )
    })
}

fn check_next_pattern_types(m: &mut MetaM<'_>, p: &Problem) -> R<()> {
    let Some(x) = p.vars().iter().next().cloned() else {
        return Ok(());
    };
    with_goal_of(m, p, |m| {
        for alt in p.alts().iter() {
            with_ref(m, alt.r#ref(), |m| {
                let decls = vec_of(alt.fvar_decls());
                m.with_existing_local_decls(&decls, |m| {
                    let Some(pat) = first_pattern(alt) else {
                        return Ok(());
                    };
                    let e = pattern_to_expr(m, pat, false)?;
                    let x_type = infer_type(m, &x)?;
                    let e_type = infer_type(m, &e)?;
                    if !is_def_eq(m, &x_type, &e_type)? {
                        let msg = crate::meta::check::exports::mk_has_type_but_is_expected_msg(
                            m,
                            e_type,
                            x_type,
                            lean_types::Option::none(),
                            &LArray::new(),
                        )?;
                        return throw_error(
                            m,
                            m!(
                                "Type mismatch in pattern: Pattern",
                                indent_expr(&e),
                                "\n",
                                msg
                            ),
                        );
                    }
                    Ok(())
                })
            })?;
        }
        Ok(())
    })
}

fn list_move_to_front<T: lean_obj::Value + Clone>(xs: &List<T>, i: usize) -> List<T> {
    let mut v = vec_of(xs);
    let b = v.remove(i);
    v.insert(0, b);
    list(v)
}

/// `moveToFront p i`: variable `#i` first in `p.vars`.
fn move_to_front(p: Problem, i: usize) -> Problem {
    if i == 0 || i >= p.vars().len() {
        return p;
    }
    let vars = list_move_to_front(p.vars(), i);
    let alts: Vec<Alt> = p
        .alts()
        .iter()
        .map(|a| a.clone().with_patterns(list_move_to_front(a.patterns(), i)))
        .collect();
    p.with_vars(vars).with_alts(list(alts))
}

/// `natValue? e` (private): the value of the `Nat` term `e` when known without unfolding
/// definitions: `T.ctorIdx c` for a constructor application `c` of `T` (the constructor's index),
/// else `evalNat e`.
fn nat_value_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Nat>> {
    if let ExprView::Const { decl_name, .. } = get_app_fn(e).view()
        && let Some(ind_val) =
            crate::meta_match::constructions::ctor_idx::is_ctor_idx_q(m, decl_name)
        && get_app_num_args(e) == small(ind_val.num_params()) + small(ind_val.num_indices()) + 1
        && let Some(ctor_val) = crate::meta::dec_level::is_constructor_app_q(m, &app_arg(e))?
    {
        return Ok(Some(ctor_val.cidx().clone()));
    }
    crate::meta::offset::eval_nat(m, e)
}

/// `isInconsistentEq t s` (private): the equation `t = s` is inconsistent: constructor
/// applications of different constructors (or of the same one with an inconsistent pair of
/// fields), different `Nat` values (`natValue?`), or a `Nat` value `n` and an offset `x + k` with
/// `n < k`.
fn is_inconsistent_eq(m: &mut MetaM<'_>, t: &Expr, s: &Expr) -> R<bool> {
    if let Some(n) = nat_value_q(m, t)? {
        return is_nat_value_inconsistent(m, &n, s);
    }
    if let Some(n) = nat_value_q(m, s)? {
        return is_nat_value_inconsistent(m, &n, t);
    }
    let Some(t_ctor) = crate::meta::dec_level::is_constructor_app_q(m, t)? else {
        return Ok(false);
    };
    let Some(s_ctor) = crate::meta::dec_level::is_constructor_app_q(m, s)? else {
        return Ok(false);
    };
    if t_ctor.cidx() != s_ctor.cidx() {
        return Ok(true);
    }
    // The same constructor: some pair of fields must be inconsistent. The parameters are skipped.
    let t = crate::meta::lit_values::lit_to_ctor(m, t.clone())?;
    let s = crate::meta::lit_values::lit_to_ctor(m, s.clone())?;
    for i in small(t_ctor.num_params())..get_app_num_args(&t) {
        if is_inconsistent_eq(m, &get_arg(&t, i), &get_arg(&s, i))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `isInconsistentEq.isNatValueInconsistent n e`: a `Nat` term with value `n` cannot be equal to
/// `e`.
fn is_nat_value_inconsistent(m: &mut MetaM<'_>, n: &Nat, e: &Expr) -> R<bool> {
    if let Some(k) = nat_value_q(m, e)? {
        return Ok(*n != k);
    }
    if let Some((_, k)) = crate::meta::offset::is_offset_q(m, e)? {
        return Ok(*n < k);
    }
    Ok(false)
}

/// `isRefutingType type` (private): splitting a variable of type `type` (reduced with `whnfD`)
/// produces no subproblems: an inductive type without constructors, an inconsistent equation
/// (`isInconsistentEq`), or an inductive family each of whose constructors has an index
/// inconsistent with the actual one.
fn is_refuting_type(m: &mut MetaM<'_>, ty: &Expr) -> R<bool> {
    let ty = instantiate_mvars(m, ty.clone());
    let ty = whnf_d(m, &ty)?;
    if let Some((_, lhs, rhs)) = crate::meta::meta_tactic::calls::expr_eq_q(&ty) {
        return is_inconsistent_eq(m, &lhs, &rhs);
    }
    if let Some((alpha, lhs, beta, rhs)) = crate::meta::meta_tactic::calls::expr_heq_q(&ty) {
        return Ok(expr_eqv(&alpha, &beta) && is_inconsistent_eq(m, &lhs, &rhs)?);
    }
    let ExprView::Const { decl_name, us } = get_app_fn(&ty).view() else {
        return Ok(false);
    };
    let (decl_name, us) = (decl_name.clone(), us.clone());
    let Some(val) = env_find(m, &decl_name).and_then(|ci| match ci.view() {
        ConstantInfoView::InductInfo { val } => Some(val.clone()),
        _ => None,
    }) else {
        return Ok(false);
    };
    // `val.numCtors == 0`
    if val.ctors().is_nil() {
        return Ok(true);
    }
    if small(val.num_indices()) == 0 {
        return Ok(false);
    }
    // An inductive family `I ps is`: no constructor builds a value of this type if, for every
    // constructor, the equation between some index of its result type and the corresponding
    // index in `is` is inconsistent.
    let args = get_app_args(&ty);
    let num_params = small(val.num_params());
    let num_indices = small(val.num_indices());
    let params: Vec<Expr> = args.iter().take(num_params).cloned().collect();
    let indices: Vec<Expr> = args.iter().skip(num_params).cloned().collect();
    for ctor_name in val.ctors().iter() {
        let Some(ctor_val) = env_find(m, ctor_name).and_then(|ci| match ci.view() {
            ConstantInfoView::CtorInfo { val } => Some(val.clone()),
            _ => None,
        }) else {
            return Ok(false);
        };
        let ctor_ty = crate::meta::imports::instantiate_type_level_params(
            m,
            ctor_val.to_constant_val().clone(),
            us.clone(),
        )?;
        let ctor_ty =
            crate::meta::basic_misc::exports::instantiate_forall(m, ctor_ty, &larray(&params))?;
        // The constructor's fields become local variables, on which `isInconsistentEq` never
        // decides.
        let indices = indices.clone();
        let refuted = m.forall_telescope(ctor_ty, false, move |m, _, ctor_result_type| {
            let ctor_args = get_app_args(&ctor_result_type);
            let ctor_indices: Vec<Expr> = ctor_args
                .iter()
                .skip(num_params)
                .take(num_indices)
                .cloned()
                .collect();
            for (i, j) in indices.iter().zip(ctor_indices.iter()) {
                if is_inconsistent_eq(m, i, j)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })?;
        if !refuted {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `findRefutingVar? p` (private): the index of a variable of a problem without alternatives that
/// refutes the problem when split (`isRefutingType`). Splitting the variables before it first
/// would multiply the subproblems by the numbers of their constructors. Only the problem's
/// variables are inspected.
fn find_refuting_var_q(m: &mut MetaM<'_>, p: &Problem) -> R<Option<usize>> {
    with_goal_of(m, p, |m| {
        for (i, x) in p.vars().iter().enumerate() {
            if let ExprView::Fvar { fvar_id } = x.view() {
                let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
                if is_refuting_type(m, &ty)? {
                    return Ok(Some(i));
                }
            }
        }
        Ok(None)
    })
}

fn first_refutable_pattern(p: &Problem) -> Option<usize> {
    p.alts()
        .iter()
        .next()?
        .patterns()
        .iter()
        .position(pattern_is_refutable)
}

/// `isExFalsoTransition p`.
pub fn is_ex_falso_transition(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
    if p.alts().is_nil() {
        with_goal_of(m, p, |m| {
            let target_type = get_mvar_type(m, p.mvar_id())?;
            Ok(!crate::data::vocab::expr2::is_false(target_type))
        })
    } else {
        Ok(false)
    }
}

/// `processExFalso p`.
pub fn process_ex_falso(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let mvar_id = crate::meta::meta_tactic::apply::exports::exfalso(m, p.mvar_id().clone())?;
    Ok(p.with_mvar_id(mvar_id))
}

/// `hasIndependentPatterns p`: an alternative has a variable, inaccessible or as-pattern before
/// its first refutable pattern.
pub fn has_independent_patterns(p: &Problem) -> bool {
    p.alts().iter().any(|alt| {
        for (v, pat) in p.vars().iter().zip(alt.patterns().iter()) {
            match pat.view() {
                PatternView::Inaccessible { e } => {
                    if e == v {
                        continue;
                    }
                    return true;
                }
                PatternView::Var { .. } | PatternView::As { .. } => return true,
                _ => return false,
            }
        }
        false
    })
}

/// `processIndependentPatterns p`: one independent pattern per alternative.
pub fn process_independent_patterns(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
    let p2 = p.clone();
    with_goal_of(m, &p2, |m| {
        let vars = vec_of(p.vars());
        let mut alts2 = Vec::new();
        for alt in p.alts().iter() {
            let pats = vec_of(alt.patterns());
            let mut done_prefix = 0;
            for (var, pat) in vars.iter().zip(pats.iter()) {
                match pat.view() {
                    PatternView::Inaccessible { e } if e == var => done_prefix += 1,
                    _ => break,
                }
            }
            let Some(pat) = pats.get(done_prefix) else {
                alts2.push(alt.clone());
                continue;
            };
            let remaining: Vec<Pattern> = pats[done_prefix + 1..].to_vec();
            let v = vars.get(done_prefix).cloned().unwrap_or_else(default_expr);
            let done = |n: usize| -> Vec<Pattern> { inaccessibles(&vars[..n.min(vars.len())]) };
            match pat.view() {
                PatternView::Inaccessible { e } => {
                    trace(m, MATCH_MATCH.get(), || {
                        m!("processing inaccessible pattern")
                    })?;
                    let mut patterns = done(done_prefix + 1);
                    patterns.extend(remaining);
                    let cnstrs = List::cons(pair(v, e.clone()), alt.cnstrs().clone());
                    alts2.push(
                        alt.clone()
                            .with_patterns(list(patterns))
                            .with_cnstrs(cnstrs),
                    );
                }
                PatternView::Var { fvar_id } => {
                    trace(m, MATCH_MATCH.get(), || m!("processing variable pattern"))?;
                    let mut patterns = done(done_prefix + 1);
                    patterns.extend(remaining);
                    let decls = vec_of(alt.fvar_decls());
                    let alt2 = m.with_existing_local_decls(&decls, |m| {
                        let t1 = get_fvar_type(m, fvar_id)?;
                        let t2 = infer_type(m, &v)?;
                        if is_def_eq_guarded(m, &t1, &t2)? {
                            Ok(alt_replace_fvar_id(
                                fvar_id,
                                &v,
                                alt.clone().with_patterns(list(patterns)),
                            ))
                        } else {
                            let cnstrs =
                                List::cons(pair(mk_fvar(fvar_id), v.clone()), alt.cnstrs().clone());
                            Ok(alt
                                .clone()
                                .with_patterns(list(patterns))
                                .with_cnstrs(cnstrs))
                        }
                    })?;
                    alts2.push(alt2);
                }
                PatternView::As {
                    var_id,
                    p: pat,
                    h_id,
                } => {
                    let mut patterns = done(done_prefix);
                    patterns.push(pat.clone());
                    patterns.extend(remaining);
                    let r = mk_eq_refl(m, v.clone())?;
                    let a =
                        alt_replace_fvar_id(var_id, &v, alt.clone().with_patterns(list(patterns)));
                    alts2.push(alt_replace_fvar_id(h_id, &r, a));
                }
                _ => alts2.push(alt.clone()),
            }
        }
        Ok(p.clone().with_alts(list(alts2)))
    })
}

fn is_first_var_done_transition(p: &Problem) -> bool {
    if p.alts().is_nil() {
        return false;
    }
    let x = p.vars().iter().next().expect("unreachable: no variables");
    p.alts()
        .iter()
        .all(|alt| match first_pattern(alt).map(|p| p.view()) {
            Some(PatternView::Inaccessible { e }) => e == x,
            _ => false,
        })
}

fn process_first_var_done(p: Problem) -> Problem {
    let vars: Vec<Expr> = p.vars().iter().skip(1).cloned().collect();
    let alts: Vec<Alt> = p
        .alts()
        .iter()
        .map(|a| {
            let ps = tail_patterns(a);
            a.clone().with_patterns(list(ps))
        })
        .collect();
    p.with_vars(list(vars)).with_alts(list(alts))
}

fn traced_for_m(m: &mut MetaM<'_>, xs: Vec<Problem>, st: &mut State) -> R<()> {
    if xs.len() > 1 {
        let n = xs.len();
        for (i, x) in xs.into_iter().enumerate() {
            with_trace_node(
                m,
                MATCH_MATCH.get(),
                default_trace_result,
                |_, _| Ok(m!("subgoal ", i + 1, "/", n)),
                |m| process(m, x, st),
                true,
                "",
            )?;
        }
    } else {
        for x in xs {
            process(m, x, st)?;
        }
    }
    Ok(())
}

/// `process p`: the match compiler's main loop.
fn process(m: &mut MetaM<'_>, p: Problem, st: &mut State) -> R<()> {
    let mut p = p;
    loop {
        trace_state(m, &p)?;
        if is_done(&p) {
            trace_step(m, "leaf")?;
            return process_leaf(m, &p, st);
        }
        if is_ex_falso_transition(m, &p)? {
            trace_step(m, "ex falso")?;
            p = process_ex_falso(m, p)?;
            continue;
        }
        if p.alts().is_nil()
            && let Some(i) = find_refuting_var_q(m, &p)?
            && i > 0
        {
            trace_step(m, "move refuting variable to front")?;
            p = move_to_front(p, i);
            continue;
        }
        if has_independent_patterns(&p) {
            trace_step(m, "processing independent prefixes of patterns")?;
            p = process_independent_patterns(m, p)?;
            continue;
        }
        if is_first_var_done_transition(&p) {
            trace_step(m, "first var done")?;
            p = process_first_var_done(p);
            continue;
        }
        if opt_bool(
            crate::lean_globals::lean::meta::r#match::r#match::ROW_MAJOR.get(),
            m,
        ) {
            match first_refutable_pattern(&p) {
                Some(i) => {
                    if i > 0 {
                        trace_step(m, "move var to front")?;
                        p = move_to_front(p, i);
                        continue;
                    }
                }
                None => {
                    let alts = vec_of(p.alts());
                    if alts.len() >= 2 {
                        trace_step(m, "drop all but first alt")?;
                        let alt = alts[0].clone();
                        p = p.with_alts(list(vec![alt.clone()]));
                        for other in &alts[1..] {
                            st.insert_overlap(alt.idx(), other.idx());
                        }
                        continue;
                    }
                }
            }
        }
        if is_nat_value_transition(m, &p)? {
            trace_step(m, "nat value to constructor")?;
            p = expand_nat_value_pattern(m, p)?;
            continue;
        }
        if is_int_value_transition(m, &p)? {
            trace_step(m, "int value to constructor")?;
            p = expand_int_value_pattern(m, p)?;
            continue;
        }
        if is_fin_value_transition(m, &p)? {
            trace_step(m, "fin value to constructor")?;
            p = expand_fin_value_pattern(m, p)?;
            continue;
        }
        if is_bit_vec_value_transition(m, &p)? {
            trace_step(m, "bitvec value to constructor")?;
            p = expand_bit_vec_value_pattern(m, p)?;
            continue;
        }
        if !is_next_var(&p) {
            trace_step(m, "non variable")?;
            p = process_non_variable(m, p)?;
            continue;
        }
        if is_constructor_transition(m, &p, st)? {
            let ps = process_constructor(m, &p)?;
            return traced_for_m(m, ps, st);
        }
        if p.alts().is_nil() {
            trace_step(m, "empty match transition")?;
            let vars: Vec<Expr> = p.vars().iter().skip(1).cloned().collect();
            p = p.with_vars(list(vars));
            continue;
        }
        if is_value_transition(&p) {
            let ps = process_value(m, &p)?;
            return traced_for_m(m, ps, st);
        }
        if is_array_lit_transition(&p) {
            let ps = process_array_lit(m, &p)?;
            return traced_for_m(m, ps, st);
        }
        if has_nat_val_pattern(m, &p)? {
            trace_step(m, "nat value to constructor")?;
            p = expand_nat_value_pattern(m, p)?;
            continue;
        }
        check_next_pattern_types(m, &p)?;
        return throw_non_supported(m, &p);
    }
}

/// `getUElimPos? matcherLevels uElim`.
fn get_u_elim_pos_q(
    m: &mut MetaM<'_>,
    matcher_levels: &List<Level>,
    u_elim: &Level,
) -> R<Option<usize>> {
    if *u_elim == Level::zero() {
        return Ok(None);
    }
    match matcher_levels.iter().position(|l| l == u_elim) {
        None => throw_error(
            m,
            m!("Dependent match elimination failed: Universe level not found"),
        ),
        Some(pos) => Ok(Some(pos)),
    }
}

// ----- mkMatcher -----

use lean_types::lean::meta::r#match::basic::{MatcherResult, MatcherResultApi};
use lean_types::lean::meta::r#match::r#match::{MkMatcherInput, MkMatcherInputApi};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_info::{MatcherInfo, MatcherInfoApi};
use lean_types::lean::util::collect_f_vars::{State as CollectState, StateApi as CollectStateApi};
use lean_types::lean_std::data::tree_set::basic::TreeSet;

/// `input.numDiscrs`.
pub fn mk_matcher_input_num_discrs(input: &MkMatcherInput) -> usize {
    input.discr_infos().len()
}

fn collect_expr(m: &mut MetaM<'_>, s: CollectState, e: &Expr) -> CollectState {
    let e = instantiate_mvars(m, e.clone());
    crate::data::util::collect_fvars::collect_fvars(s, e)
}

fn collect_pattern(m: &mut MetaM<'_>, s: CollectState, p: &Pattern) -> CollectState {
    use crate::data::util::collect_fvars::state_add as add;
    match p.view() {
        PatternView::Inaccessible { e } | PatternView::Val { e } => collect_expr(m, s, e),
        PatternView::Ctor { params, fields, .. } => {
            let s = params.iter().fold(s, |s, e| collect_expr(m, s, e));
            fields.iter().fold(s, |s, f| collect_pattern(m, s, f))
        }
        PatternView::ArrayLit { r#type, xs } => {
            let s = collect_expr(m, s, r#type);
            xs.iter().fold(s, |s, x| collect_pattern(m, s, x))
        }
        PatternView::As { var_id, p, h_id } => {
            let s =
                crate::data::util::collect_fvars::state_add(add(s, var_id.clone()), h_id.clone());
            collect_pattern(m, s, p)
        }
        PatternView::Var { fvar_id } => {
            crate::data::util::collect_fvars::state_add(s, fvar_id.clone())
        }
        _ => unreachable!(),
    }
}

fn collect_local_decl(m: &mut MetaM<'_>, s: CollectState, d: &LocalDecl) -> CollectState {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } => collect_expr(m, s, r#type),
        LocalDeclView::Ldecl { r#type, value, .. } => {
            let s = collect_expr(m, s, r#type);
            collect_expr(m, s, value)
        }
        _ => unreachable!(),
    }
}

/// `input.collectDependencies`: the free variables `input` depends on.
pub fn collect_dependencies(m: &mut MetaM<'_>, input: &MkMatcherInput) -> R<TreeSet<FVarId>> {
    let mut s = crate::meta::imports::collect_fvars_state_default();
    s = collect_expr(m, s, input.match_type());
    for lhs in input.lhss().iter() {
        for d in lhs.fvar_decls().iter() {
            s = collect_local_decl(m, s, d);
        }
        for p in lhs.patterns().iter() {
            s = collect_pattern(m, s, p);
        }
    }
    let s = crate::meta::collect_fvars::exports::add_dependencies(m, s)?;
    Ok(s.fvar_set().clone())
}

/// `withCleanLCtxFor input k`: `k` in the local context of the declarations `input` depends on.
pub fn with_clean_lctx_for<T>(
    m: &mut MetaM<'_>,
    input: &MkMatcherInput,
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let s = collect_dependencies(m, input)?;
    let lctx0 = m.lctx().clone();
    let mut lctx = lctx0.clone();
    for d in lctx_decls(&lctx0).iter().rev() {
        if !s.contains(fvar_id_cmp, d.fvar_id()) {
            lctx = crate::data::vocab::local_context::erase(lctx, d.fvar_id());
        }
    }
    // `(← getLocalInstances).eraseAll (!s.contains ·)`.
    let local_insts =
        crate::data::vocab::metavar_context::local_instances_erase_all(m.local_instances(), |f| {
            !s.contains(fvar_id_cmp, f)
        });
    m.with_local_context(lctx, local_insts, k)
}

type MatcherCache = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
    lean_types::lean::meta::r#match::r#match::MatcherKey,
    Name,
>;

fn matcher_cache_state(env: &lean_types::lean::environment::LeanEnvironment) -> MatcherCache {
    use lean_types::lean::environment::EnvExtensionApi;
    let ext = crate::lean_globals::lean::meta::r#match::r#match::MATCHER_EXT.get();
    let empty: MatcherCache = ::lean_obj::retype(crate::data::data::persistent_hash_map::empty(
        ::lean_obj::retype_ref(
            crate::lean_globals::lean::meta::r#match::r#match::INST_B_EQ_MATCHER_KEY.get(),
        ),
        ::lean_obj::retype_ref(
            crate::lean_globals::lean::meta::r#match::r#match::INST_HASHABLE_MATCHER_KEY.get(),
        ),
    ));
    let inst: lean_types::init::prelude::Inhabited<lean_obj::Obj> =
        Value::from_obj(empty.into_obj());
    let s: lean_obj::Obj = crate::env::environment::get_state_unsafe(
        &inst,
        ext,
        env.clone(),
        ext.async_mode(),
        crate::meta_match::names::anonymous(),
        false,
    );
    MatcherCache::from_obj(s)
}

fn matcher_cache_find(
    s: &MatcherCache,
    key: &lean_types::lean::meta::r#match::r#match::MatcherKey,
) -> Option<Name> {
    crate::data::data::persistent_hash_map::find_q(
        crate::lean_globals::lean::meta::r#match::r#match::INST_B_EQ_MATCHER_KEY
            .get()
            .clone(),
        crate::lean_globals::lean::meta::r#match::r#match::INST_HASHABLE_MATCHER_KEY
            .get()
            .clone(),
        s,
        key.clone(),
    )
    .get()
    .cloned()
}

/// `mkMatcherAuxDefinition name type value isSplitter`: the matcher constant (reusing a cached
/// equal one unless `isSplitter`), and the action that adds it, given its `MatcherInfo`.
pub fn mk_matcher_aux_definition(
    m: &mut MetaM<'_>,
    name: &Name,
    ty: &Expr,
    value: &Expr,
    is_splitter: bool,
) -> R<(Expr, Option<lean_obj::Obj>)> {
    use lean_types::lean::meta::closure::MkValueTypeClosureResultApi;
    use lean_types::lean::meta::r#match::r#match::{MatcherKey, MatcherKeyApi};
    trace(m, MATCH_DEBUG.get(), || m!(name, " : ", ty, " := ", value))?;
    let compile = opt_bool(
        crate::lean_globals::lean::meta::r#match::r#match::GEN_MATCHER_CODE.get(),
        m,
    );
    let result =
        crate::meta::closure::exports::mk_value_type_closure(m, ty.clone(), value.clone(), false)?;
    let env = m.env().clone();
    let level_args = list(vec_of_array(result.level_args()));
    let expr_args = vec_of_array(result.expr_args());
    let mk_matcher_const = |n: Name| mk_app_n(mk_const(n, level_args.clone()), &expr_args);
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let is_private = crate::env::environment::header(&env).is_module() && is_private_name(name);
    let key = MatcherKey::mk(result.value().clone(), compile, is_private);
    let mut name_new = None;
    if !is_splitter {
        name_new = matcher_cache_find(&matcher_cache_state(&env), &key);
        if name_new.is_none() && is_private {
            name_new = matcher_cache_find(
                &matcher_cache_state(&env),
                &MatcherKey::mk(result.value().clone(), compile, false),
            );
        }
    }
    if let Some(n) = name_new {
        return Ok((mk_matcher_const(n), None));
    }
    let lps = list(vec_of_array(result.level_params()));
    let dv = crate::meta_match::constructions::mk_definition_val_inferring_unsafe(
        m,
        name.clone(),
        lps,
        result.r#type().clone(),
        result.value().clone(),
        lean_types::lean::declaration::ReducibilityHints::abbrev(),
    );
    let decl = lean_types::lean::declaration::Declaration::defn_decl(dv);
    trace(m, MATCH_DEBUG.get(), || {
        m!(name, " : ", result.r#type(), " := ", result.value())
    })?;
    let (s_decl, s_name, s_key) = (
        lean_obj::Shared::new(decl),
        lean_obj::Shared::new(name.clone()),
        lean_obj::Shared::new(key),
    );
    let add_matcher = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        1,
        move |m, mut args| {
            let (decl, name, key) = (
                s_decl.get().clone(),
                s_name.get().clone(),
                s_key.get().clone(),
            );
            let mi = lean_types::lean::meta::r#match::matcher_info::MatcherInfo::from_obj(
                args.pop().expect("one argument"),
            );
            let r = (|| -> R<()> {
                crate::meta_match::constructions::ctor_idx::with_exporting(m, true, |m| {
                    crate::meta_match::constructions::add_decl(m, decl.clone())
                })?;
                if !is_private_name(&name) {
                    crate::meta_match::constructions::set_reducibility_status(m, &name, 4);
                }
                if !is_splitter {
                    use lean_types::lean::environment::EnvExtensionApi;
                    // The key and the name are the closure's captures (spec 003 FR13): an
                    // asynchronous extension may run the update on another thread.
                    let caps = vec![key.clone().into_obj(), name.clone().into_obj()];
                    let f = lean_obj::closure::Closure::from_fn_with(
                        caps,
                        1,
                        |caps, mut args: Vec<lean_obj::Obj>| {
                            let s = MatcherCache::from_obj(args.pop().expect("one argument"));
                            crate::data::data::persistent_hash_map::insert(
                                crate::lean_globals::lean::meta::r#match::r#match::INST_B_EQ_MATCHER_KEY.get().clone(),
                                crate::lean_globals::lean::meta::r#match::r#match::INST_HASHABLE_MATCHER_KEY.get().clone(),
                                s,
                                lean_obj::Value::from_obj(caps[0].clone()),
                                Name::cast_ref(&caps[1]).clone(),
                            )
                            .into_obj()
                        },
                    );
                    let ext = crate::lean_globals::lean::meta::r#match::r#match::MATCHER_EXT
                        .get()
                        .clone();
                    crate::meta_match::constructions::modify_env(m, |env| {
                        let mode = ext.async_mode().clone();
                        crate::env::environment::env_ext_modify_state(
                            ext,
                            env,
                            f.into_obj(),
                            &mode,
                            crate::meta_match::names::anonymous(),
                            true,
                            lean_types::lean::environment::WriteLog::missing(),
                        )
                    });
                    let (n, mi) = (name.clone(), mi.clone());
                    crate::meta_match::constructions::modify_env(m, |env| {
                        crate::meta_match::match_::matcher_info::env_entries::extension_add_matcher_info(
                            env, n, mi,
                        )
                    });
                }
                if compile {
                    crate::meta_match::constructions::ctor_idx::set_inline_attribute(m, &name, 0)?;
                }
                crate::meta_match::constructions::enable_realizations_for_const(m, &name)?;
                if compile {
                    crate::meta_match::constructions::ctor_idx::compile_decl(m, decl.clone())?;
                }
                Ok(())
            })();
            r.map(|()| lean_obj::Obj::boxed(0)).map_err(Value::into_obj)
        },
    );
    Ok((mk_matcher_const(name.clone()), Some(add_matcher.into_obj())))
}

fn pure_unit_meta() -> lean_obj::Obj {
    use lean_obj::closure::Closure;
    Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, |_, _| Ok(lean_obj::Obj::boxed(0)))
        .into_obj()
}

/// `mkMatcher.mkMatcher type val altInfos s` (the inner one).
#[allow(clippy::too_many_arguments)]
fn mk_matcher_result(
    m: &mut MetaM<'_>,
    input: &MkMatcherInput,
    num_discrs: usize,
    u_elim: &Level,
    u_elim_gen: &Level,
    ty: Expr,
    val: Expr,
    alt_infos: Vec<AltParamInfo>,
    st: State,
) -> R<MatcherResult> {
    trace(m, MATCH_DEBUG.get(), || {
        m!("matcher value: ", val, "\ntype: ", ty)
    })?;
    let (matcher, add_matcher) = mk_matcher_aux_definition(
        m,
        input.matcher_name(),
        &ty,
        &val,
        input.is_splitter().get().is_some(),
    )?;
    let levels = const_levels(get_app_fn(&matcher));
    trace(m, MATCH_DEBUG.get(), || {
        m!(
            "matcher levels: ",
            of_list(
                levels
                    .iter()
                    .map(crate::core::rt::message::of_level)
                    .collect()
            ),
            ", uElim: ",
            u_elim_gen
        )
    })?;
    let u_elim_pos = get_u_elim_pos_q(m, &levels, u_elim_gen)?;
    let _ =
        crate::meta::meta_basic::exports::is_level_def_eq(m, u_elim_gen.clone(), u_elim.clone())?;
    let overlaps = st.overlaps.clone().unwrap_or_else(overlaps_empty);
    let add_matcher = match add_matcher {
        Some(f) => {
            let info = MatcherInfo::mk(
                nat(get_app_num_args(&matcher)),
                nat(num_discrs),
                LArray::from_vec(alt_infos),
                lean_types::Option::from_option(u_elim_pos.map(nat)),
                input.discr_infos().clone(),
                overlaps,
            );
            lean_obj::closure::Closure::from_obj(f).apply1(info.into_obj())
        }
        None => pure_unit_meta(),
    };
    trace(m, MATCH_DEBUG.get(), || m!("matcher: ", matcher))?;
    let n = input.lhss().len();
    let unused: Vec<Nat> = (0..n).filter(|i| !st.used.contains(i)).map(nat).collect();
    Ok(MatcherResult::mk(
        matcher,
        LArray::from_vec(st.counter_examples),
        list(unused),
        add_matcher,
    ))
}

fn initial_problem(mvar: &Expr, vars: &[Expr], alts: Vec<Alt>) -> Problem {
    let examples: Vec<Example> = vars.iter().map(|d| Example::var(fvar_id_of(d))).collect();
    Problem::mk(
        mvar_id_of(mvar),
        larray_list(vars),
        list(alts),
        list(examples),
    )
}

fn larray_list(xs: &[Expr]) -> List<Expr> {
    list(xs.to_vec())
}

/// `mkMatcher input`: a dependent matcher for `input.matchType`.
pub fn mk_matcher(m: &mut MetaM<'_>, input: &MkMatcherInput) -> R<MatcherResult> {
    with_clean_lctx_for(m, input, |m| {
        let match_type = input.match_type().clone();
        let discr_infos = input.discr_infos().clone();
        let lhss = vec_of(input.lhss());
        let is_splitter = input.is_splitter().get().cloned();
        let num_discrs = discr_infos.len();
        check_num_patterns(m, num_discrs, &lhss)?;
        m.forall_telescope_reducing_aux(
            match_type.clone(),
            Some(num_discrs),
            false,
            false,
            |m, discrs, match_type_body| {
                let discrs = discrs.to_vec();
                let u_elim = get_level(m, &match_type_body)?;
                let u_elim_gen = if u_elim == Level::zero() {
                    Level::zero()
                } else {
                    m.mk_fresh_level_mvar()?
                };
                let motive_type = mk_forall_fvars(m, &discrs, Expr::sort(u_elim_gen.clone()))?;
                trace(m, MATCH_DEBUG.get(), || m!("motiveType: ", motive_type))?;
                with_local_decl_d(m, MOTIVE.get().clone(), motive_type, |m, motive| {
                    if discr_infos.iter().any(|d| d.h_name_q().get().is_some()) {
                        m.forall_telescope_reducing_aux(
                            match_type.clone(),
                            Some(num_discrs),
                            false,
                            false,
                            |m, discrs2, _| {
                                let discrs2 = discrs2.to_vec();
                                let (mvar_type, is_eq_mask) =
                                    with_eqs(m, &discrs, &discrs2, &discr_infos, &mut |m, eqs| {
                                        let mvar_type = mk_forall_fvars(
                                            m,
                                            &eqs,
                                            mk_app_n(motive.clone(), &discrs2),
                                        )?;
                                        let mut mask = Vec::new();
                                        for eq in &eqs {
                                            let t = infer_type(m, eq)?;
                                            mask.push(is_app_of_arity(&t, EQ.get(), 3));
                                        }
                                        Ok((mvar_type, mask))
                                    })?;
                                trace(m, MATCH_DEBUG.get(), || m!("target: ", mvar_type))?;
                                with_alts(
                                    m,
                                    &motive,
                                    &discrs,
                                    &discr_infos,
                                    &lhss,
                                    is_splitter.as_ref(),
                                    &mut |m, alts, minors, alt_infos| {
                                        let mvar = mk_fresh_expr_mvar(
                                            m,
                                            Some(mvar_type.clone()),
                                            lean_types::lean::metavar_context::MetavarKind::Natural,
                                            crate::meta_match::names::anonymous(),
                                        )?;
                                        trace(m, MATCH_DEBUG.get(), || {
                                            m!("goal\n", of_goal(&mvar_id_of(&mvar)))
                                        })?;
                                        let mut st = State::new();
                                        process(
                                            m,
                                            initial_problem(&mvar, &discrs2, alts),
                                            &mut st,
                                        )?;
                                        let val = mk_lambda_fvars(m, &discrs2, mvar.clone())?;
                                        trace_m(m, MATCH_DEBUG.get(), |m| {
                                            let t = infer_type(m, &val)?;
                                            Ok(m!("matcher\nvalue: ", val, "\ntype: ", t))
                                        })?;
                                        let mut rfls = Vec::new();
                                        let mut is_eq_mask_idx = 0;
                                        for (discr, info) in discrs.iter().zip(discr_infos.iter()) {
                                            if info.h_name_q().get().is_some() {
                                                if is_eq_mask
                                                    .get(is_eq_mask_idx)
                                                    .copied()
                                                    .unwrap_or(false)
                                                {
                                                    rfls.push(mk_eq_refl(m, discr.clone())?);
                                                } else {
                                                    rfls.push(mk_heq_refl(m, discr.clone())?);
                                                }
                                                is_eq_mask_idx += 1;
                                            }
                                        }
                                        let val = mk_app_n(mk_app_n(val, &discrs), &rfls);
                                        let mut args = vec![motive.clone()];
                                        args.extend(discrs.iter().cloned());
                                        args.extend(minors.iter().cloned());
                                        let val = mk_lambda_fvars(m, &args, val)?;
                                        let ty = mk_forall_fvars(
                                            m,
                                            &args,
                                            mk_app_n(motive.clone(), &discrs),
                                        )?;
                                        mk_matcher_result(
                                            m,
                                            input,
                                            num_discrs,
                                            &u_elim,
                                            &u_elim_gen,
                                            ty,
                                            val,
                                            alt_infos,
                                            st,
                                        )
                                    },
                                )
                            },
                        )
                    } else {
                        let mvar_type = mk_app_n(motive.clone(), &discrs);
                        trace(m, MATCH_DEBUG.get(), || m!("target: ", mvar_type))?;
                        with_alts(
                            m,
                            &motive,
                            &discrs,
                            &discr_infos,
                            &lhss,
                            is_splitter.as_ref(),
                            &mut |m, alts, minors, alt_infos| {
                                let mvar = mk_fresh_expr_mvar(
                                    m,
                                    Some(mvar_type.clone()),
                                    lean_types::lean::metavar_context::MetavarKind::Natural,
                                    crate::meta_match::names::anonymous(),
                                )?;
                                let mut st = State::new();
                                process(m, initial_problem(&mvar, &discrs, alts), &mut st)?;
                                let mut args = vec![motive.clone()];
                                args.extend(discrs.iter().cloned());
                                args.extend(minors.iter().cloned());
                                let ty = mk_forall_fvars(m, &args, mvar_type.clone())?;
                                let val = mk_lambda_fvars(m, &args, mvar.clone())?;
                                mk_matcher_result(
                                    m,
                                    input,
                                    num_discrs,
                                    &u_elim,
                                    &u_elim_gen,
                                    ty,
                                    val,
                                    alt_infos,
                                    st,
                                )
                            },
                        )
                    }
                })
            },
        )
    })
}

/// `getMkMatcherInputInContext matcherApp unfoldNamed`.
pub fn get_mk_matcher_input_in_context(
    m: &mut MetaM<'_>,
    ma: &MatcherApp,
    unfold_named: bool,
) -> R<MkMatcherInput> {
    let matcher_name = ma.matcher_name().clone();
    let Some(info) =
        crate::meta_match::match_::matcher_info::get_matcher_info_core_q(&m.env(), &matcher_name)
    else {
        return throw_error(
            m,
            m!(
                "Internal error during match expression elaboration: Could not find a matcher named `",
                matcher_name,
                "`"
            ),
        );
    };
    let matcher_const = crate::data::vocab::declaration::to_constant_val(
        &crate::core::rt::monad_env::get_const_info(m, (&matcher_name).clone())?,
    );
    let us = list(vec_of_array(ma.matcher_levels()));
    let matcher_type = crate::env::core_m_ops::instantiate_type_level_params(
        m.inner_mut(),
        matcher_const.clone(),
        us,
    )?;
    let mut ps = vec_of_array(ma.params());
    ps.push(ma.motive().clone());
    let matcher_type =
        crate::meta::basic_misc::exports::instantiate_forall(m, matcher_type, &larray(&ps))?;
    let u = match info.u_elim_pos_q().get() {
        Some(idx) => {
            let lps = vec_of(matcher_const.level_params());
            Level::param(
                lps.get(small(idx))
                    .cloned()
                    .unwrap_or_else(crate::meta_match::names::anonymous),
            )
        }
        None => Level::zero(),
    };
    let nd = small(info.num_discrs());
    let match_type = m.forall_telescope_reducing_aux(
        matcher_type.clone(),
        Some(nd),
        false,
        false,
        |m, discrs, _| {
            mk_forall_fvars(
                m,
                discrs,
                mk_const(PUNIT.get().clone(), List::cons(u.clone(), List::nil())),
            )
        },
    )?;
    let matcher_type =
        crate::meta::basic_misc::exports::instantiate_forall(m, matcher_type, ma.discrs())?;
    let lhss = m.forall_telescope_reducing_aux(
        matcher_type,
        Some(ma.alts().len()),
        false,
        false,
        |m, alts, _| {
            let mut out = Vec::new();
            for alt in alts {
                let ty = infer_type(m, alt)?;
                let ty = if unfold_named {
                    crate::meta_match::match_::named_patterns::unfold_named_pattern(m, &ty)?
                } else {
                    ty
                };
                out.push(m.forall_telescope(ty, false, |m, xs, body| {
                    let mut ys = Vec::new();
                    for x in xs {
                        if depends_on(m, &body, &fvar_id_of(x))? {
                            ys.push(x.clone());
                        }
                    }
                    let args = get_app_args(&body);
                    let lctx = m.lctx().clone();
                    let local_decls: Vec<LocalDecl> = ys
                        .iter()
                        .map(|x| {
                            crate::data::vocab::local_context::get_bang(lctx.clone(), fvar_id_of(x))
                        })
                        .collect();
                    let mut patterns = Vec::new();
                    for a in &args {
                        patterns.push(to_pattern(m, a)?);
                    }
                    Ok(AltLHS::mk(
                        syntax_missing(),
                        list(local_decls),
                        list(patterns),
                    ))
                })?);
            }
            Ok(out)
        },
    )?;
    Ok(MkMatcherInput::mk(
        matcher_name,
        match_type,
        info.discr_infos().clone(),
        list(lhss),
        lean_types::Option::none(),
    ))
}

fn syntax_missing() -> Syntax {
    lean_obj::Value::from_obj(lean_obj::Obj::boxed(0))
}

/// `withMkMatcherInput matcherName unfoldNamed k`.
pub fn with_mk_matcher_input<T>(
    m: &mut MetaM<'_>,
    matcher_name: &Name,
    unfold_named: bool,
    k: impl FnOnce(&mut MetaM<'_>, MkMatcherInput) -> R<T>,
) -> R<T> {
    let Some(info) =
        crate::meta_match::match_::matcher_info::get_matcher_info_core_q(&m.env(), matcher_name)
    else {
        return throw_error(
            m,
            m!(
                "withMkMatcherInput: ",
                of_const_name(matcher_name),
                " is not a matcher"
            ),
        );
    };
    let cinfo = crate::core::rt::monad_env::get_const_info(m, (matcher_name).clone())?;
    let cval = crate::data::vocab::declaration::to_constant_val(&cinfo);
    let arity = crate::meta_match::match_::matcher_info::arity(&info);
    m.forall_telescope_reducing_aux(
        cval.r#type().clone(),
        Some(arity),
        false,
        false,
        |m, xs, _| {
            let us = list(
                vec_of(cval.level_params())
                    .into_iter()
                    .map(Level::param)
                    .collect(),
            );
            let app = mk_app_n(mk_const(cval.name().clone(), us), xs);
            let Some(ma) =
                crate::meta_match::match_::matcher_app::basic::match_matcher_app_q(m, &app, false)?
            else {
                return throw_error(
                    m,
                    m!(
                        "withMkMatcherInput: ",
                        of_const_name(matcher_name),
                        " does not produce a matcher application"
                    ),
                );
            };
            let input = get_mk_matcher_input_in_context(m, &ma, unfold_named)?;
            k(m, input)
        },
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.isCurrVarInductive", boxed)]
    pub fn is_curr_var_inductive(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::is_curr_var_inductive(m, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.isExFalsoTransition", boxed)]
    pub fn is_ex_falso_transition(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::is_ex_falso_transition(m, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.processExFalso", boxed)]
    pub fn process_ex_falso(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::process_ex_falso(m, p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.hasIndependentPatterns", boxed)]
    pub fn has_independent_patterns(p: Problem) -> bool {
        super::has_independent_patterns(&p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.processIndependentPatterns", boxed)]
    pub fn process_independent_patterns(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::process_independent_patterns(m, p)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MkMatcherInput.numDiscrs", boxed)]
    pub fn num_discrs(input: &MkMatcherInput) -> Nat {
        nat(super::mk_matcher_input_num_discrs(input))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.MkMatcherInput.collectDependencies", boxed)]
    pub fn collect_dependencies(m: &mut MetaM<'_>, input: MkMatcherInput) -> R<TreeSet<FVarId>> {
        super::collect_dependencies(m, &input)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.mkMatcher", boxed)]
    pub fn mk_matcher(m: &mut MetaM<'_>, input: MkMatcherInput) -> R<MatcherResult> {
        super::mk_matcher(m, &input)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.getMkMatcherInputInContext", boxed)]
    pub fn get_mk_matcher_input_in_context(
        m: &mut MetaM<'_>,
        ma: MatcherApp,
        unfold_named: bool,
    ) -> R<MkMatcherInput> {
        super::get_mk_matcher_input_in_context(m, &ma, unfold_named)
    }

    #[lean_obj::lean_export("Lean.Meta.Match.mkMatcherAuxDefinition", boxed)]
    pub fn mk_matcher_aux_definition(
        m: &mut MetaM<'_>,
        name: Name,
        ty: Expr,
        value: Expr,
        is_splitter: bool,
    ) -> R<Prod<Expr, lean_types::Option<lean_obj::Obj>>> {
        let (e, a) = super::mk_matcher_aux_definition(m, &name, &ty, &value, is_splitter)?;
        Ok(pair(e, lean_types::Option::from_option(a)))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.withCleanLCtxFor", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_clean_lctx_for(
        m: &mut MetaM<'_>,
        input: MkMatcherInput,
        k: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let k = lean_obj::closure::Closure::from_obj(k);
        super::with_clean_lctx_for(m, &input, |m| {
            k.call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Meta.Match.withMkMatcherInput", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_mk_matcher_input(
        m: &mut MetaM<'_>,
        matcher_name: Name,
        unfold_named: bool,
        k: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        let k = lean_obj::closure::Closure::from_obj(k);
        super::with_mk_matcher_input(m, &matcher_name, unfold_named, |m, input| {
            k.call(m, vec![input.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
}

/// The entries of the pattern-count errors (their `ToMessageData α` instance a compiled
/// dictionary).
pub mod pattern_count_entries {
    use super::*;

    fn pattern_msgs(
        inst: &lean_obj::Obj,
        pats: &lean_types::List<lean_obj::Obj>,
    ) -> Vec<MessageData> {
        pats.iter()
            .map(|p| {
                MessageData::from_obj(lean_obj::closure::Closure::cast_ref(inst).apply1(p.clone()))
            })
            .collect()
    }

    /// `throwIncorrectNumberOfPatternsAt ref discrepancyKind expected actual pats`.
    #[lean_obj::lean_export("Lean.Meta.Match.throwIncorrectNumberOfPatternsAt", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn throw_incorrect_number_of_patterns_at(
        m: &mut MetaM<'_>,
        inst: lean_types::lean::message::ToMessageData<lean_obj::Obj>,
        r: lean_types::init::prelude::Syntax,
        kind: lean_obj::LString,
        expected: &Nat,
        actual: &Nat,
        pats: lean_types::List<lean_obj::Obj>,
    ) -> R<()> {
        let expected = expected.clone();
        let actual = actual.clone();
        let msg = mk_incorrect_number_of_patterns_msg(
            kind.as_str(),
            small(&expected),
            small(&actual),
            pattern_msgs(&inst.into_obj(), &pats),
        );
        throw_error_at(m, &r, msg)
    }

    /// `logIncorrectNumberOfPatternsAt ref discrepancyKind expected actual pats` (`logErrorAt`).
    #[lean_obj::lean_export("Lean.Meta.Match.logIncorrectNumberOfPatternsAt", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn log_incorrect_number_of_patterns_at(
        m: &mut MetaM<'_>,
        inst: lean_types::lean::message::ToMessageData<lean_obj::Obj>,
        r: lean_types::init::prelude::Syntax,
        kind: lean_obj::LString,
        expected: &Nat,
        actual: &Nat,
        pats: lean_types::List<lean_obj::Obj>,
    ) -> R<()> {
        let expected = expected.clone();
        let actual = actual.clone();
        let msg = mk_incorrect_number_of_patterns_msg(
            kind.as_str(),
            small(&expected),
            small(&actual),
            pattern_msgs(&inst.into_obj(), &pats),
        );
        crate::core::rt::log::log_at(
            m,
            &r,
            msg,
            lean_types::lean::message::MessageSeverity::Error,
            false,
        )
    }
}

/// The match compiler's private helpers as compiled entries (Lean/Meta/Match/Match.lean): the Rust
/// ports above, at the compiled signatures. Those over the compiler's `StateRefT State MetaM`
/// (`process`, `processLeaf`, `solveCnstrs`, `isConstructorTransition`, `traceStep`, `tracedForM`)
/// stay with their callers.
pub mod private_entries {
    use super::*;
    use lean_obj::{LString, Obj};
    use lean_types::lean::message::ToMessageData;
    use lean_types::monad::MatchM;

    type LOption<T> = lean_types::Option<T>;

    fn usize_of(n: &Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }
    fn arr<T: Value + Clone>(v: Vec<T>) -> LArray<T> {
        LArray::from_vec(v)
    }

    /// `mkIncorrectNumberOfPatternsMsg discrepancyKind expected actual pats` (over `ToMessageData`).
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.mkIncorrectNumberOfPatternsMsg", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5), red_arg_boxed)]
    pub fn mk_incorrect_number_of_patterns_msg_e(
        inst: ToMessageData<Obj>,
        kind: LString,
        expected: &Nat,
        actual: &Nat,
        pats: List<Obj>,
    ) -> MessageData {
        let expected = expected.clone();
        let actual = actual.clone();
        let f = lean_obj::closure::Closure::cast_ref(inst.as_obj());
        let pats: Vec<MessageData> = vec_of(&pats)
            .into_iter()
            .map(|p| MessageData::from_obj(f.apply1(p)))
            .collect();
        super::mk_incorrect_number_of_patterns_msg(
            kind.as_str(),
            usize_of(&expected),
            usize_of(&actual),
            pats,
        )
    }
    /// `checkNumPatterns numDiscrs lhss`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.checkNumPatterns",
        boxed
    )]
    pub fn check_num_patterns_e(m: &mut MetaM<'_>, num_discrs: Nat, lhss: &List<AltLHS>) -> R<()> {
        super::check_num_patterns(m, usize_of(&num_discrs), &vec_of(lhss))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isDone", boxed)]
    pub fn is_done_e(p: &Problem) -> bool {
        super::is_done(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isNextVar", boxed)]
    pub fn is_next_var_e(p: &Problem) -> bool {
        super::is_next_var(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasCtorPattern",
        boxed
    )]
    pub fn has_ctor_pattern_e(p: &Problem) -> bool {
        super::has_ctor_pattern(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasValPattern",
        boxed
    )]
    pub fn has_val_pattern_e(p: &Problem) -> bool {
        super::has_val_pattern(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasInaccessiblePattern",
        boxed
    )]
    pub fn has_inaccessible_pattern_e(p: &Problem) -> bool {
        super::has_inaccessible_pattern(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasNatValPattern",
        boxed
    )]
    pub fn has_nat_val_pattern_e(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
        super::has_nat_val_pattern(m, p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasIntValPattern",
        boxed
    )]
    pub fn has_int_val_pattern_e(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::has_int_val_pattern(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasVarPattern",
        boxed
    )]
    pub fn has_var_pattern_e(p: &Problem) -> bool {
        super::has_var_pattern(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasArrayLitPattern",
        boxed
    )]
    pub fn has_array_lit_pattern_e(p: &Problem) -> bool {
        super::has_array_lit_pattern(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.getInductiveVal?",
        boxed
    )]
    pub fn get_inductive_val_q_e(m: &mut MetaM<'_>, x: Expr) -> R<LOption<InductiveVal>> {
        Ok(LOption::from_option(super::get_inductive_val_q(m, &x)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isValueTransition",
        boxed
    )]
    pub fn is_value_transition_e(p: &Problem) -> bool {
        super::is_value_transition(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isFinValueTransition",
        boxed
    )]
    pub fn is_fin_value_transition_e(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::is_fin_value_transition(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isBitVecValueTransition",
        boxed
    )]
    pub fn is_bit_vec_value_transition_e(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::is_bit_vec_value_transition(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isArrayLitTransition",
        boxed
    )]
    pub fn is_array_lit_transition_e(p: &Problem) -> bool {
        super::is_array_lit_transition(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasCtor", boxed)]
    pub fn has_ctor_e(p: &Problem) -> bool {
        super::has_ctor(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isNatValueTransition",
        boxed
    )]
    pub fn is_nat_value_transition_e(m: &mut MetaM<'_>, p: &Problem) -> R<bool> {
        super::is_nat_value_transition(m, p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isIntValueTransition",
        boxed
    )]
    pub fn is_int_value_transition_e(m: &mut MetaM<'_>, p: Problem) -> R<bool> {
        super::is_int_value_transition(m, &p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.reorientCnstrs")]
    pub fn reorient_cnstrs_e(alt: Alt) -> Alt {
        super::reorient_cnstrs(alt)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.filterTrivialCnstrs",
        boxed
    )]
    pub fn filter_trivial_cnstrs_e(m: &mut MetaM<'_>, alt: Alt) -> R<Alt> {
        super::filter_trivial_cnstrs(m, alt)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.solveSomeLocalFVarIdCnstr?",
        boxed
    )]
    pub fn solve_some_local_fvar_id_cnstr_q_e(m: &mut MetaM<'_>, alt: Alt) -> R<LOption<Alt>> {
        Ok(LOption::from_option(
            super::solve_some_local_fvar_id_cnstr_q(m, &alt)?,
        ))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isCtorIdxHasNotBit?",
        boxed
    )]
    pub fn is_ctor_idx_has_not_bit_q_e(e: &Expr) -> LOption<FVarId> {
        LOption::from_option(super::is_ctor_idx_has_not_bit_q(e))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.contradiction",
        boxed
    )]
    pub fn contradiction_e(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<bool> {
        super::contradiction(m, &mvar_id)
    }
    /// `inLocalDecls localDecls fvarId`: whether a declaration of the list is `fvarId`'s.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.inLocalDecls", boxed)]
    pub fn in_local_decls_e(local_decls: &List<LocalDecl>, fvar_id: &FVarId) -> bool {
        vec_of(local_decls).iter().any(|d| *d.fvar_id() == *fvar_id)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasRecursiveType",
        boxed
    )]
    pub fn has_recursive_type_e(m: &mut MetaM<'_>, x: Expr) -> R<bool> {
        super::has_recursive_type(m, &x)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.hasNonTrivialExample",
        boxed
    )]
    pub fn has_non_trivial_example_e(p: &Problem) -> bool {
        super::has_non_trivial_example(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.throwCasesException", erased = [0], boxed, red_arg(x1, x2, void), red_arg_boxed)]
    pub fn throw_cases_exception_e(m: &mut MetaM<'_>, p: Problem, ex: Exception) -> R<Obj> {
        super::throw_cases_exception(m, &p, ex)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.collectCtors")]
    pub fn collect_ctors_e(p: Problem) -> LArray<Name> {
        arr(super::collect_ctors(&p))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processConstructor",
        boxed
    )]
    pub fn process_constructor_e(m: &mut MetaM<'_>, p: Problem) -> R<LArray<Problem>> {
        Ok(arr(super::process_constructor(m, &p)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processNonVariable",
        boxed
    )]
    pub fn process_non_variable_e(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::process_non_variable(m, p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.collectValues")]
    pub fn collect_values_e(p: Problem) -> LArray<Expr> {
        arr(super::collect_values(&p))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isFirstPatternInaccessible",
        boxed
    )]
    pub fn is_first_pattern_inaccessible_e(alt: &Alt) -> bool {
        super::is_first_pattern_inaccessible(alt)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.Pattern.isRefutable",
        boxed
    )]
    pub fn pattern_is_refutable_e(p: &Pattern) -> bool {
        super::pattern_is_refutable(p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.triviallyComplete",
        boxed
    )]
    pub fn trivially_complete_e(p: &Problem) -> bool {
        super::trivially_complete(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processValue", boxed)]
    pub fn process_value_e(m: &mut MetaM<'_>, p: Problem) -> R<LArray<Problem>> {
        Ok(arr(super::process_value(m, &p)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.unifyFloatValues",
        boxed
    )]
    pub fn unify_float_values_e(m: &mut MetaM<'_>, x: Expr, p: Problem) -> R<Problem> {
        super::unify_float_values(m, &x, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.collectArraySizes",
        boxed
    )]
    pub fn collect_array_sizes_e(p: &Problem) -> LArray<Nat> {
        arr(super::collect_array_sizes(p)
            .into_iter()
            .map(|n| Nat::from_u64(n as u64))
            .collect())
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processArrayLit",
        boxed
    )]
    pub fn process_array_lit_e(m: &mut MetaM<'_>, p: Problem) -> R<LArray<Problem>> {
        Ok(arr(super::process_array_lit(m, &p)?))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.expandNatValuePattern",
        boxed
    )]
    pub fn expand_nat_value_pattern_e(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::expand_nat_value_pattern(m, p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.expandIntValuePattern",
        boxed
    )]
    pub fn expand_int_value_pattern_e(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::expand_int_value_pattern(m, p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.expandFinValuePattern",
        boxed
    )]
    pub fn expand_fin_value_pattern_e(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::expand_fin_value_pattern(m, p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.expandBitVecValuePattern",
        boxed
    )]
    pub fn expand_bit_vec_value_pattern_e(m: &mut MetaM<'_>, p: Problem) -> R<Problem> {
        super::expand_bit_vec_value_pattern(m, p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.traceState", boxed)]
    pub fn trace_state_e(m: &mut MetaM<'_>, p: Problem) -> R<()> {
        super::trace_state(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.throwNonSupported",
        boxed
    )]
    pub fn throw_non_supported_e(m: &mut MetaM<'_>, p: Problem) -> R<()> {
        super::throw_non_supported(m, &p)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.checkNextPatternTypes",
        boxed
    )]
    pub fn check_next_pattern_types_e(m: &mut MetaM<'_>, p: Problem) -> R<()> {
        super::check_next_pattern_types(m, &p)
    }
    /// `List.moveToFront as i` (its `Inhabited` only for `as[i]!`'s panic).
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.List.moveToFront", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
    pub fn list_move_to_front_e(
        _inh: lean_types::init::prelude::Inhabited<Obj>,
        xs: List<Obj>,
        i: &Nat,
    ) -> List<Obj> {
        super::list_move_to_front(&xs, usize_of(i))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.moveToFront", boxed)]
    pub fn move_to_front_e(p: Problem, i: &Nat) -> Problem {
        super::move_to_front(p, usize_of(i))
    }
    /// `List.moveToFront.loop as i`: `as[i]` and the rest; past the end, `unreachable!` (its
    /// default with the whole list, as the compiled recursion rebuilds it).
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.List.moveToFront.loop", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
    pub fn list_move_to_front_loop_e(
        inh: lean_types::init::prelude::Inhabited<Obj>,
        xs: List<Obj>,
        i: &Nat,
    ) -> lean_types::Prod<Obj, List<Obj>> {
        use lean_types::ProdApi;
        let mut v = vec_of(&xs);
        let i = usize_of(i);
        if i < v.len() {
            let b = v.remove(i);
            return lean_types::Prod::new(b, list(v));
        }
        static MSG: lean_obj::LeanLazy<LString> = lean_obj::LeanLazy::new(|| {
            slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Meta.Match.Match"),
                &LString::new(
                    "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.List.moveToFront.loop",
                ),
                Nat::from_u64(840),
                Nat::from_u64(20),
                &LString::new("unreachable code has been reached"),
            )
        });
        // `Inhabited α` is its default value.
        let d = lean_types::Prod::<Obj, List<Obj>>::new(inh.into_obj(), List::nil());
        let r: lean_types::Prod<Obj, List<Obj>> = lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::from_obj(d.into_obj()),
            MSG.get().clone(),
        );
        lean_types::Prod::new(r.fst().clone(), list(v))
    }

    fn to_vec<T: Value + Clone>(xs: &LArray<T>) -> Vec<T> {
        xs.iter().cloned().collect()
    }
    /// The context `withAlts`' helpers read: only the fields each one uses are filled.
    fn alts_ctx<'c>(
        motive: &'c Expr,
        discrs: &'c [Expr],
        discr_infos: &'c LArray<DiscrInfo>,
        is_splitter: Option<&'c Overlaps>,
    ) -> AltsCtx<'c> {
        AltsCtx {
            motive,
            discrs,
            discr_infos,
            lhss: &[],
            is_splitter,
            overlapping_alts: Default::default(),
        }
    }
    /// The Lean continuation `Array Expr → MetaM α`, applied in the current context.
    fn cont1(k: &Obj) -> impl FnMut(&mut MetaM<'_>, Vec<Expr>) -> R<Obj> + '_ {
        move |m, xs| {
            lean_obj::closure::Closure::cast_ref(k)
                .call(m, vec![LArray::from_vec(xs).into_obj()])
                .map_err(Value::from_obj)
        }
    }
    /// `withEqs lhs rhs discrInfos k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withEqs", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_eqs_e(
        m: &mut MetaM<'_>,
        lhs: LArray<Expr>,
        rhs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        k: Obj,
    ) -> R<Obj> {
        super::with_eqs(
            m,
            &to_vec(&lhs),
            &to_vec(&rhs),
            &discr_infos,
            &mut cont1(&k),
        )
    }
    /// `withEqs.go lhs rhs discrInfos k i hs`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withEqs.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_eqs_go_e(
        m: &mut MetaM<'_>,
        lhs: LArray<Expr>,
        rhs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        k: Obj,
        i: Nat,
        hs: LArray<Expr>,
    ) -> R<Obj> {
        super::with_eqs_go(
            m,
            usize_of(&i),
            &to_vec(&lhs),
            &to_vec(&rhs),
            &discr_infos,
            to_vec(&hs),
            &mut cont1(&k),
        )
    }
    /// `withAlts.mkMinorType motive discrs discrInfos xs lhs notAltHs`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withAlts.mkMinorType",
        boxed
    )]
    pub fn with_alts_mk_minor_type_e(
        m: &mut MetaM<'_>,
        motive: Expr,
        discrs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        xs: LArray<Expr>,
        lhs: AltLHS,
        not_alt_hs: LArray<Expr>,
    ) -> R<Expr> {
        let discrs = to_vec(&discrs);
        let cx = alts_ctx(&motive, &discrs, &discr_infos, None);
        super::mk_minor_type(m, &cx, &to_vec(&xs), &lhs, &to_vec(&not_alt_hs))
    }
    /// `withAlts.mkNotAlt discrs xs lhs`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withAlts.mkNotAlt",
        boxed
    )]
    pub fn with_alts_mk_not_alt_e(
        m: &mut MetaM<'_>,
        discrs: LArray<Expr>,
        xs: LArray<Expr>,
        lhs: AltLHS,
    ) -> R<Expr> {
        let discrs = to_vec(&discrs);
        let (motive, infos) = (default_expr(), LArray::new());
        let cx = alts_ctx(&motive, &discrs, &infos, None);
        super::mk_not_alt(m, &cx, &to_vec(&xs), &lhs)
    }
    /// The Lean continuation of `withAlts` (`List Alt → Array Expr → Array AltParamInfo → MetaM α`),
    /// applied in the current context.
    fn alts_cont(
        k: &Obj,
    ) -> impl FnMut(&mut MetaM<'_>, Vec<Alt>, Vec<Expr>, Vec<AltParamInfo>) -> R<Obj> + '_ {
        move |m, alts, minors, alt_infos| {
            lean_obj::closure::Closure::cast_ref(k)
                .call(
                    m,
                    vec![
                        list(alts).into_obj(),
                        LArray::from_vec(minors).into_obj(),
                        LArray::from_vec(alt_infos).into_obj(),
                    ],
                )
                .map_err(Value::from_obj)
        }
    }
    // ----- the `StateRefT CollectFVars.State MetaM` collectors (spec 016's `CollectFVarsM`) -----

    /// `f` over the handle's `CollectFVars.State` (read, then written back).
    fn with_collect_state(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, CollectState) -> CollectState,
    ) -> R<()> {
        let s = m.get_state();
        let s = f(m.inner_mut(), s);
        m.state().set(s);
        Ok(())
    }
    /// `Pattern.collectFVars p`.
    #[lean_obj::lean_export("Lean.Meta.Match.Pattern.collectFVars", boxed)]
    pub fn pattern_collect_fvars_e(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        p: Pattern,
    ) -> R<()> {
        with_collect_state(m, |m, s| super::collect_pattern(m, s, &p))
    }
    /// `AltLHS.collectFVars altLHS`: its declarations, then its patterns.
    #[lean_obj::lean_export("Lean.Meta.Match.AltLHS.collectFVars", boxed)]
    pub fn alt_lhs_collect_fvars_e(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        lhs: AltLHS,
    ) -> R<()> {
        with_collect_state(m, |m, s| alt_lhs_collect(m, s, &lhs))
    }
    fn alt_lhs_collect(m: &mut MetaM<'_>, s: CollectState, lhs: &AltLHS) -> CollectState {
        let s = lhs
            .fvar_decls()
            .iter()
            .fold(s, |s, d| super::collect_local_decl(m, s, d));
        lhs.patterns()
            .iter()
            .fold(s, |s, p| super::collect_pattern(m, s, p))
    }
    /// `MkMatcherInput.collectFVars input`: the match type, then each alternative.
    #[lean_obj::lean_export("Lean.Meta.Match.MkMatcherInput.collectFVars", boxed)]
    pub fn mk_matcher_input_collect_fvars_e(
        m: &mut lean_types::monad::CollectFVarsM<'_>,
        input: MkMatcherInput,
    ) -> R<()> {
        with_collect_state(m, |m, s| {
            let s = super::collect_expr(m, s, input.match_type());
            input
                .lhss()
                .iter()
                .fold(s, |s, lhs| alt_lhs_collect(m, s, lhs))
        })
    }

    // ----- the `StateRefT State MetaM` steps (spec 016's `MatchM`) -----

    type LState = lean_types::lean::meta::r#match::r#match::State;

    /// The handle's state as the Rust steps keep it.
    fn state_from_lean(s: &LState) -> State {
        use lean_types::lean::meta::r#match::r#match::StateApi;
        use slean_rt::containers::HashSetExt;
        State {
            used: s.used().fold(HashSet::new(), |mut u, n| {
                u.insert(usize_of(n));
                u
            }),
            overlaps: Some(s.overlaps().clone()),
            counter_examples: s.counter_examples().iter().cloned().collect(),
        }
    }
    /// The Rust steps' state back as the handle's (`used` only answers `contains`, so its
    /// insertion order is the indices', ascending).
    fn state_to_lean(st: &State) -> LState {
        use lean_types::lean::meta::r#match::r#match::StateApi;
        use slean_rt::containers::HashSetExt;
        let mut used: Vec<usize> = st.used.iter().copied().collect();
        used.sort_unstable();
        let used = used.into_iter().fold(
            lean_types::lean_std::data::hash_set::basic::HashSet::<Nat>::empty(),
            |s, i| s.insert(nat(i)),
        );
        LState::mk(
            used,
            st.overlaps.clone().unwrap_or_else(overlaps_empty),
            LArray::from_vec(st.counter_examples.clone()),
        )
    }
    /// `f` over the handle's state: read before, written back after (also when `f` throws, as
    /// the `ST.Ref` keeps what the steps did).
    fn with_match_state<T>(
        m: &mut MatchM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &mut State) -> R<T>,
    ) -> R<T> {
        let mut st = state_from_lean(&m.get_state());
        let r = f(m.inner_mut(), &mut st);
        m.state().set(state_to_lean(&st));
        r
    }
    /// `isConstructorTransition p`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isConstructorTransition",
        boxed
    )]
    pub fn is_constructor_transition_e(m: &mut MatchM<'_>, p: Problem) -> R<bool> {
        with_match_state(m, |m, st| super::is_constructor_transition(m, &p, st))
    }
    /// `solveCnstrs mvarId alt`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.solveCnstrs", boxed)]
    pub fn solve_cnstrs_e(m: &mut MatchM<'_>, mvar_id: MVarId, alt: Alt) -> R<()> {
        with_match_state(m, |m, st| super::solve_cnstrs(m, &mvar_id, alt, st))
    }
    /// `solveCnstrs.go mvarId alt`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.solveCnstrs.go",
        boxed
    )]
    pub fn solve_cnstrs_go_e(m: &mut MatchM<'_>, mvar_id: MVarId, alt: Alt) -> R<()> {
        with_match_state(m, |m, st| super::solve_cnstrs_go(m, &mvar_id, alt, st))
    }
    /// `processLeaf p`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processLeaf", boxed)]
    pub fn process_leaf_e(m: &mut MatchM<'_>, p: Problem) -> R<()> {
        with_match_state(m, |m, st| super::process_leaf(m, &p, st))
    }
    /// `processLeaf.go p alts`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processLeaf.go",
        boxed
    )]
    pub fn process_leaf_go_e(m: &mut MatchM<'_>, p: Problem, alts: List<Alt>) -> R<()> {
        with_match_state(m, |m, st| super::process_leaf_go(m, &p, &vec_of(&alts), st))
    }
    /// `traceStep msg`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.traceStep", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn trace_step_e(m: &mut MatchM<'_>, msg: LString) -> R<()> {
        super::trace_step(m.inner_mut(), msg.as_str())
    }
    /// `process p`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.process", boxed)]
    pub fn process_e(m: &mut MatchM<'_>, p: Problem) -> R<()> {
        with_match_state(m, |m, st| super::process(m, p, st))
    }
    /// `tracedForM xs process`: `process` (the compiled `α → StateRefT State MetaM Unit`) on
    /// each of `xs`, under a `subgoal i/n` trace node when there are several (as
    /// [`super::traced_for_m`]). The trace node is taken at the handle itself, its state the
    /// `ST.Ref` the closures share.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.tracedForM", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn traced_for_m_e(m: &mut MatchM<'_>, xs: &LArray<Obj>, process: Obj) -> R<()> {
        let run = |m: &mut MatchM<'_>, x: &Obj| -> R<()> {
            lean_obj::closure::Closure::cast_ref(&process)
                .call(m, vec![x.clone()])
                .map(|_| ())
                .map_err(Exception::from_obj)
        };
        if xs.len() > 1 {
            let n = xs.len();
            for (i, x) in xs.iter().enumerate() {
                with_trace_node(
                    m,
                    MATCH_MATCH.get(),
                    default_trace_result,
                    |_, _| Ok(m!("subgoal ", i + 1, "/", n)),
                    |m| run(m, x),
                    true,
                    "",
                )?;
            }
        } else {
            for x in xs.iter() {
                run(m, x)?;
            }
        }
        Ok(())
    }

    /// `isValueOnlyTransitionCore p isValue`: `isValue`, the compiled `Expr → MetaM Bool`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isValueOnlyTransitionCore",
        boxed
    )]
    pub fn is_value_only_transition_core_e(
        m: &mut MetaM<'_>,
        p: Problem,
        is_value: Obj,
    ) -> R<bool> {
        super::is_value_only_transition_core(m, &p, &mut |m, e| {
            lean_obj::closure::Closure::cast_ref(&is_value)
                .call(m, vec![e.clone().into_obj()])
                .map(|b| b.unbox() == Some(1))
                .map_err(Value::from_obj)
        })
    }
    /// `solveSomeLocalFVarIdCnstr?.go alt cnstrs`: the first constraint `x ≡ v` on a local `x` of
    /// `alt` that `v` does not depend on, with the same type, and the other constraints.
    #[allow(clippy::type_complexity)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.solveSomeLocalFVarIdCnstr?.go",
        boxed
    )]
    pub fn solve_some_local_fvar_id_cnstr_q_go_e(
        m: &mut MetaM<'_>,
        alt: &Alt,
        cnstrs: List<Prod<Expr, Expr>>,
    ) -> R<Prod<LOption<Prod<FVarId, Expr>>, List<Prod<Expr, Expr>>>> {
        let cs = vec_of(&cnstrs);
        for (i, c) in cs.iter().enumerate() {
            let (lhs, rhs) = (c.fst(), c.snd());
            if is_fvar(lhs) && alt_is_local_decl(&fvar_id_of(lhs), alt) {
                // Both nested actions run before the conjunction is tested.
                let dep = depends_on(m, rhs, &fvar_id_of(lhs))?;
                let lt = infer_type(m, lhs)?;
                let rt = infer_type(m, rhs)?;
                let eq = is_def_eq_guarded(m, &lt, &rt)?;
                if !dep && eq {
                    let rest: Vec<Prod<Expr, Expr>> =
                        cs[..i].iter().chain(cs[i + 1..].iter()).cloned().collect();
                    return Ok(Prod::new(
                        LOption::some(Prod::new(fvar_id_of(lhs), rhs.clone())),
                        list(rest),
                    ));
                }
            }
        }
        Ok(Prod::new(LOption::none(), cnstrs))
    }
    /// `withAlts motive discrs discrInfos lhss isSplitter k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withAlts", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_alts_e(
        m: &mut MetaM<'_>,
        motive: Expr,
        discrs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        lhss: List<AltLHS>,
        is_splitter: LOption<Overlaps>,
        k: Obj,
    ) -> R<Obj> {
        let (discrs, lhss) = (to_vec(&discrs), vec_of(&lhss));
        super::with_alts(
            m,
            &motive,
            &discrs,
            &discr_infos,
            &lhss,
            is_splitter.get(),
            &mut alts_cont(&k),
        )
    }
    /// `withAlts.loop lhss alts minors altInfos notAlts overlappingAlts` (`alts` newest first, as
    /// Lean accumulates them).
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withAlts.loop", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, void), red_arg_boxed)]
    pub fn with_alts_loop_e(
        m: &mut MetaM<'_>,
        motive: Expr,
        discrs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        is_splitter: LOption<Overlaps>,
        k: Obj,
        lhss: List<AltLHS>,
        alts: List<Alt>,
        minors: LArray<Expr>,
        alt_infos: LArray<AltParamInfo>,
        not_alts: LArray<Expr>,
        overlapping_alts: lean_types::lean_std::data::hash_set::basic::HashSet<Nat>,
    ) -> R<Obj> {
        use slean_rt::containers::HashSetExt;
        let (discrs, lhss) = (to_vec(&discrs), vec_of(&lhss));
        let mut cx = alts_ctx(&motive, &discrs, &discr_infos, is_splitter.get());
        cx.lhss = &lhss;
        cx.overlapping_alts = overlapping_alts.fold(Default::default(), |mut s, n| {
            s.insert(usize_of(n));
            s
        });
        let mut alts = vec_of(&alts);
        alts.reverse();
        super::with_alts_loop(
            m,
            &cx,
            0,
            alts,
            to_vec(&minors),
            to_vec(&alt_infos),
            to_vec(&not_alts),
            &mut alts_cont(&k),
        )
    }
    /// `<= v4.34` trampoline for `withAlts.loop` (before `overlappingAlts` was added in v4.35; spec 036 FR4).
    #[allow(dead_code, clippy::too_many_arguments)]
    pub fn with_alts_loop_e_v434(
        m: &mut MetaM<'_>,
        motive: Expr,
        discrs: LArray<Expr>,
        discr_infos: LArray<DiscrInfo>,
        is_splitter: LOption<Overlaps>,
        k: Obj,
        lhss: List<AltLHS>,
        alts: List<Alt>,
        minors: LArray<Expr>,
        alt_infos: LArray<AltParamInfo>,
        not_alts: LArray<Expr>,
    ) -> R<Obj> {
        use slean_rt::containers::HashSetExt as _;
        with_alts_loop_e(
            m,
            motive,
            discrs,
            discr_infos,
            is_splitter,
            k,
            lhss,
            alts,
            minors,
            alt_infos,
            not_alts,
            lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
        )
    }
    /// `withAlts.mkSplitterHyps isSplitter idx lhs notAlts`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.withAlts.mkSplitterHyps",
        boxed
    )]
    pub fn with_alts_mk_splitter_hyps_e(
        m: &mut MetaM<'_>,
        is_splitter: LOption<Overlaps>,
        idx: Nat,
        lhs: AltLHS,
        not_alts: LArray<Expr>,
    ) -> R<lean_types::Prod<LArray<Expr>, LArray<Nat>>> {
        let (motive, infos) = (default_expr(), LArray::new());
        let cx = alts_ctx(&motive, &[], &infos, is_splitter.get());
        let (hs, idxs) = super::mk_splitter_hyps(m, &cx, usize_of(&idx), &lhs, &to_vec(&not_alts))?;
        Ok(lean_types::Prod::new(
            LArray::from_vec(hs),
            LArray::from_vec(idxs.into_iter().map(|i| Nat::from_u64(i as u64)).collect()),
        ))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.firstRefutablePattern",
        boxed
    )]
    pub fn first_refutable_pattern_e(p: &Problem) -> LOption<Nat> {
        LOption::from_option(super::first_refutable_pattern(p).map(|i| Nat::from_u64(i as u64)))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.isFirstVarDoneTransition",
        boxed
    )]
    pub fn is_first_var_done_transition_e(p: &Problem) -> bool {
        super::is_first_var_done_transition(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.processFirstVarDone")]
    pub fn process_first_var_done_e(p: Problem) -> Problem {
        super::process_first_var_done(p)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.getUElimPos?", boxed)]
    pub fn get_u_elim_pos_q_e(
        m: &mut MetaM<'_>,
        levels: &List<Level>,
        u_elim: &Level,
    ) -> R<LOption<Nat>> {
        Ok(LOption::from_option(
            super::get_u_elim_pos_q(m, levels, u_elim)?.map(|i| Nat::from_u64(i as u64)),
        ))
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "match_/derived.rs"]
pub mod derived;
