//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Linear/Search.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0), in part: the bounds of a variable under the
//! candidate assignment, the values its disequalities exclude, the choice of an integer or a
//! rational between its bounds, the resolution of a lower/upper bound conflict, and the search
//! loop: `processVar`, the disequality splits (`DiseqCnstr.split`, `mkCase` from SearchM.lean,
//! `resolveLowerDiseqConflict`), the decision stack (`findCase`, `resolveConflict`,
//! `resetDecisionStack`), `assignElimVars`, `searchAssignmentMain` and `searchAssignment`.
//! `check` stays Lean's (under `profileitM "grind linarith"`; it calls `searchAssignment`).
//!
//! Safe code over lean-types handles; entries from
//! export!.

use super::ineq_cnstr::ineq_cnstr_assert;
use super::linear_m::{get_struct, get_var, modify_struct_with, poly_eval_q};
use super::var::{diseq_cnstr_denote_expr, eq_cnstr_denote_expr, ineq_cnstr_denote_expr};
use crate::core::rt::message::of_text;
use crate::grind::handles::{Res, panic_m, throw_error, trace};
use crate::m;
use crate::name;
use lean_obj::{Int, LArray, Nat, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::grind::ordered::linarith::PolyView;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstr, EqCnstr, IneqCnstr, IneqCnstrProof, Struct,
};
use lean_types::monad::LinearM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::arith::init::data::rat::basic as rat;
use slean_init::tactics::init::grind::ordered::linarith::{combine, mul};
use slean_rt::containers::PersistentArrayExt;

name! {
    CLS_ASSIGN = "grind.debug.linarith.search.assign",
    CLS_CONFLICT = "grind.debug.linarith.search.conflict",
}

fn zero() -> Rat {
    rat::of_int(Int::from_i64(0))
}

fn of_int(k: &Int) -> Rat {
    rat::of_int(k.clone())
}

fn rat_lt(a: &Rat, b: &Rat) -> bool {
    rat::inst_decidable_lt(a.clone(), b.clone())
}

fn rat_eq(a: &Rat, b: &Rat) -> bool {
    ::lean_types::init::data::rat::basic::inst_decidable_eq_rat_dec_eq::<crate::data::derive_rt::Rt>(
        a, b,
    )
}

/// `toString (v : Rat)`: `num` when integral, else `num/den`.
fn rat_to_string(v: &Rat) -> String {
    if *v.den() == Nat::small(1) {
        format!("{}", v.num())
    } else {
        format!("{}/{}", v.num(), v.den())
    }
}

/// `throwError "… unexpected{indentD (← c.denoteExpr)}"` (`IneqCnstr.throwUnexpected`).
fn throw_unexpected_ineq<T>(m: &mut LinearM<'_>, c: &IneqCnstr) -> Res<T> {
    let e = ineq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            crate::core::rt::message::indent_d(m!(e))
        ),
    )
}

/// `DiseqCnstr.throwUnexpected`.
fn throw_unexpected_diseq<T>(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<T> {
    let e = diseq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            crate::core::rt::message::indent_d(m!(e))
        ),
    )
}

/// `EqCnstr.throwUnexpected`.
pub fn throw_unexpected_eq<T>(m: &mut LinearM<'_>, c: &EqCnstr) -> Res<T> {
    let e = eq_cnstr_denote_expr(m, c)?;
    throw_error(
        m.inner_mut(),
        m!(
            "`grind linarith` internal error, unexpected",
            crate::core::rt::message::indent_d(m!(e))
        ),
    )
}

fn assignment_size(s: &Struct) -> usize {
    PersistentArrayExt::size(PersistentArray::<Rat>::cast_ref(s.assignment()))
}

/// `checkIsNextVar x` (private).
fn check_is_next_var(m: &mut LinearM<'_>, x: &Nat) -> Res<()> {
    if *x != Nat::small(assignment_size(&get_struct(m)?)) {
        return throw_error(
            m.inner_mut(),
            m!("`grind linarith` internal error, assigning variable out of order"),
        );
    }
    Ok(())
}

/// `traceAssignment x v` (private).
fn trace_assignment(m: &mut LinearM<'_>, x: &Nat, v: &Rat) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(m.inner_mut(), CLS_ASSIGN.get()) {
        return Ok(());
    }
    let xe = get_var(m, x)?;
    let q = crate::grind::arith::util::quote_if_arith_term(xe);
    let vs = rat_to_string(v);
    trace(m.inner_mut(), CLS_ASSIGN.get(), |_| {
        Ok(m!(q, " := ", of_text(&vs)))
    })
}

/// `setAssignment x v` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.setAssignment",
    boxed
)]
pub fn set_assignment(m: &mut LinearM<'_>, x: &Nat, v: Rat) -> Res<()> {
    check_is_next_var(m, x)?;
    trace_assignment(m, x, &v)?;
    modify_struct_with(m, move |s: Struct| {
        let a = PersistentArray::<Rat>::cast_ref(s.assignment())
            .clone()
            .push(v);
        s.with_assignment(a.into_obj())
    });
    Ok(())
}

fn cnstrs_at<T: Value>(arr: &lean_obj::Obj, x: &Nat) -> Res<Vec<T>> {
    let a = PersistentArray::<PersistentArray<T>>::cast_ref(arr);
    match x.to_small().and_then(|i| a.get(i)) {
        Some(cs) => Ok(cs.foldl(Vec::new(), |mut v, c| {
            v.push(c.clone());
            v
        })),
        None => panic_m("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    }
}

/// `getBestLower? x`: the largest lower bound of `x` (strict preferred on ties) and its
/// constraint.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getBestLower?", boxed)]
pub fn get_best_lower_q(m: &mut LinearM<'_>, x: &Nat) -> Res<LOption<Prod<Rat, IneqCnstr>>> {
    let s = get_struct(m)?;
    let mut best: Option<(Rat, IneqCnstr)> = None;
    for c2 in cnstrs_at::<IneqCnstr>(s.lowers(), x)? {
        let PolyView::Add { k, p, .. } = c2.p().view() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let lower2 = rat::div(&v, of_int(&k.neg()));
        match &best {
            Some((lower, c)) => {
                if rat_lt(lower, &lower2) || (rat_eq(&lower2, lower) && c2.strict() && !c.strict())
                {
                    best = Some((lower2, c2));
                }
            }
            None => best = Some((lower2, c2)),
        }
    }
    Ok(LOption::from_option(best.map(|(r, c)| Prod::new(r, c))))
}

/// `getBestUpper? x`: the smallest upper bound of `x` (strict preferred on ties).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getBestUpper?", boxed)]
pub fn get_best_upper_q(m: &mut LinearM<'_>, x: &Nat) -> Res<LOption<Prod<Rat, IneqCnstr>>> {
    let s = get_struct(m)?;
    let mut best: Option<(Rat, IneqCnstr)> = None;
    for c2 in cnstrs_at::<IneqCnstr>(s.uppers(), x)? {
        let PolyView::Add { k, p, .. } = c2.p().view() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_ineq(m, &c2);
        };
        let upper2 = rat::div(&rat::neg(v), of_int(&k));
        match &best {
            Some((upper, c)) => {
                if rat_lt(&upper2, upper) || (rat_eq(&upper2, upper) && c2.strict() && !c.strict())
                {
                    best = Some((upper2, c2));
                }
            }
            None => best = Some((upper2, c2)),
        }
    }
    Ok(LOption::from_option(best.map(|(r, c)| Prod::new(r, c))))
}

/// `getDiseqValues x`: the values of `x` its disequalities exclude.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.getDiseqValues", boxed)]
pub fn get_diseq_values(m: &mut LinearM<'_>, x: &Nat) -> Res<LArray<Prod<Rat, DiseqCnstr>>> {
    let s = get_struct(m)?;
    let mut r = Vec::new();
    for c in cnstrs_at::<DiseqCnstr>(s.diseqs(), x)? {
        let PolyView::Add { k, p, .. } = c.p().view() else {
            return throw_unexpected_diseq(m, &c);
        };
        let (k, p) = (k.clone(), p.clone());
        let Some(v) = poly_eval_q(m, &p)?.get().cloned() else {
            return throw_unexpected_diseq(m, &c);
        };
        r.push(Prod::new(rat::div(&rat::neg(v), of_int(&k)), c));
    }
    Ok(LArray::from_vec(r))
}

/// `findDiseq? v dvals`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.findDiseq?", boxed)]
pub fn find_diseq_q(v: &Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> LOption<DiseqCnstr> {
    LOption::from_option(
        dvals
            .iter()
            .find(|p| rat_eq(p.fst(), v))
            .map(|p| p.snd().clone()),
    )
}

/// `inDiseqValues v dvals`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.inDiseqValues", boxed)]
pub fn in_diseq_values(v: &Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> bool {
    dvals.iter().any(|p| rat_eq(p.fst(), v))
}

/// `geAvoiding v dvals`: the first of `v, v+1, …` not excluded.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.geAvoiding", boxed)]
pub fn ge_avoiding(v: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut v = v;
    while in_diseq_values(&v, dvals) {
        v = rat::add(v, of_int(&Int::from_i64(1)));
    }
    v
}

/// `leAvoiding v dvals`: the first of `v, v-1, …` not excluded.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.leAvoiding", boxed)]
pub fn le_avoiding(v: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut v = v;
    while in_diseq_values(&v, dvals) {
        v = rat::sub(v, of_int(&Int::from_i64(1)));
    }
    v
}

/// `resolveLowerUpperConflict c₁ c₂`: the combination of conflicting bounds asserted.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.resolveLowerUpperConflict", boxed)]
pub fn resolve_lower_upper_conflict(m: &mut LinearM<'_>, c1: IneqCnstr, c2: IneqCnstr) -> Res<()> {
    if crate::grind::handles::is_tracing_enabled(m.inner_mut(), CLS_CONFLICT.get()) {
        let e1 = ineq_cnstr_denote_expr(m, &c1)?;
        let e2 = ineq_cnstr_denote_expr(m, &c2)?;
        trace(m.inner_mut(), CLS_CONFLICT.get(), |_| Ok(m!(e1, ", ", e2)))?;
    }
    let PolyView::Add { k: a1, p: p1, .. } = c1.p().view() else {
        return throw_unexpected_ineq(m, &c1);
    };
    let PolyView::Add { k: a2, p: p2, .. } = c2.p().view() else {
        return throw_unexpected_ineq(m, &c2);
    };
    let p = combine(
        mul(p1.clone(), &a2.nat_abs().to_int()),
        mul(p2.clone(), &a1.nat_abs().to_int()),
    );
    let strict = c1.strict() || c2.strict();
    let c = IneqCnstr::mk(p, strict, IneqCnstrProof::combine(c1.clone(), c2.clone()));
    ineq_cnstr_assert(m, c)
}

/// `findInt? lower lowerStrict upper upperStrict dvals`: the first integer strictly/weakly between
/// the bounds that no disequality excludes.
pub fn find_int_q(
    lower: &Rat,
    lower_strict: bool,
    upper: &Rat,
    upper_strict: bool,
    dvals: &LArray<Prod<Rat, DiseqCnstr>>,
) -> LOption<Rat> {
    let one = Int::from_i64(1);
    let start = rat::ceil(lower.clone());
    let start = if rat_eq(&of_int(&start), lower) && lower_strict {
        start.add(&one)
    } else {
        start
    };
    let stop = rat::floor(upper.clone());
    let stop = if rat_eq(&of_int(&stop), upper) && upper_strict {
        stop.sub(&one)
    } else {
        stop
    };
    let mut v = start;
    loop {
        if v > stop {
            return LOption::none();
        }
        if in_diseq_values(&of_int(&v), dvals) {
            v = v.add(&one);
            continue;
        }
        return LOption::some(of_int(&v));
    }
}

/// `findRat lower upper dvals`: the midpoint, moved toward `upper` while excluded.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.findRat", boxed)]
pub fn find_rat(lower: Rat, upper: Rat, dvals: &LArray<Prod<Rat, DiseqCnstr>>) -> Rat {
    let mut lower = lower;
    loop {
        let mid = rat::div(
            &rat::add(lower.clone(), upper.clone()),
            of_int(&Int::from_i64(2)),
        );
        if in_diseq_values(&mid, dvals) {
            lower = mid;
            continue;
        }
        return mid;
    }
}

/// `hasAssignment`: every variable has a value.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.hasAssignment", boxed)]
pub fn has_assignment(m: &mut LinearM<'_>) -> Res<bool> {
    let s = get_struct(m)?;
    Ok(
        PersistentArrayExt::size(PersistentArray::<lean_types::lean::expr::Expr>::cast_ref(
            s.vars(),
        )) == assignment_size(&s),
    )
}

#[allow(dead_code)]
fn _z() -> Rat {
    zero()
}

/// `findInt?`'s C entry signature (the bounds owned).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.findInt?", boxed)]
pub fn entry_find_int_q(
    lower: Rat,
    lower_strict: bool,
    upper: Rat,
    upper_strict: bool,
    dvals: &LArray<Prod<Rat, DiseqCnstr>>,
) -> LOption<Rat> {
    find_int_q(&lower, lower_strict, &upper, upper_strict, dvals)
}

// ---------------------------------------------------------------------------------------------
// The search loop (`Search.lean`'s second half and `SearchM.lean`'s `mkCase`). `check` stays
// Lean's: it runs under `profileitM "grind linarith"` and calls `searchAssignment` per structure.
// ---------------------------------------------------------------------------------------------

use lean_obj::monad::{MonadHandle, StateLayer};
use lean_types::lean::expr::{FVarId, FVarIdApi};
use lean_types::lean::meta::tactic::grind::arith::linear::search_m::{
    Case, CaseApi, State as SearchState, StateApi as SearchStateApi,
};
use lean_types::lean::meta::tactic::grind::arith::linear::types::{
    DiseqCnstrApi, DiseqCnstrProof, DiseqCnstrProofApi, EqCnstrApi, IneqCnstrApi,
    IneqCnstrProofApi, StructApi, UnsatProof,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::LinearSearchM;
use slean_rt::containers::TreeSetExt;

name! {
    CLS_SEARCH = "grind.debug.linarith.search",
    CLS_SPLIT = "grind.debug.linarith.search.split",
    CLS_BACKTRACK = "grind.debug.linarith.search.backtrack",
}

/// `FVarIdSet`'s order (`Name.quickCmp` on the names).
fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

fn fvar_set_to_vec(s: &TreeSet<FVarId>) -> Vec<FVarId> {
    s.foldl(Vec::new(), |mut acc, k| {
        acc.push(k.clone());
        acc
    })
}

fn cases_pa(s: &SearchState) -> &PersistentArray<Case> {
    PersistentArray::<Case>::cast_ref(s.cases())
}

fn names_msg(ids: &[FVarId]) -> lean_types::lean::message::MessageData {
    let ms = ids
        .iter()
        .map(|f| crate::core::rt::message::of_name(f.name()))
        .collect();
    crate::core::rt::message::of_list(lean_types::List::from_vec(ms))
}

fn rats_msg(vs: &[Rat]) -> lean_types::lean::message::MessageData {
    let ms = vs.iter().map(|v| of_text(&rat_to_string(v))).collect();
    crate::core::rt::message::of_list(lean_types::List::from_vec(ms))
}

/// `trace[cls] msg` in `SearchM`, the message built only when the class is enabled.
fn trace_s(
    m: &mut LinearSearchM<'_>,
    cls: &lean_types::init::prelude::Name,
    msg: impl FnOnce(&mut LinearSearchM<'_>) -> Res<lean_types::lean::message::MessageData>,
) -> Res<()> {
    if !crate::grind::handles::is_tracing_enabled(m.inner_mut().inner_mut(), cls) {
        return Ok(());
    }
    let msg = msg(m)?;
    trace(m.inner_mut().inner_mut(), cls, |_| Ok(msg))
}

/// `mkFreshFVarId` (`mkFreshId` in `CoreM`).
fn mk_fresh_fvar_id(m: &mut LinearSearchM<'_>) -> FVarId {
    use lean_types::init::meta_types::NameGeneratorApi;
    use lean_types::lean::core_m::StateApi as CoreStateApi;
    let core = crate::grind::handles::core(m.inner_mut().inner_mut());
    let mut out = None;
    core.state().update(|s| {
        let g = s.ngen().clone();
        out = Some(lean_types::init::prelude::Name::num(
            g.name_prefix().clone(),
            g.idx().clone(),
        ));
        let next = g.idx().add(&Nat::small(1));
        s.with_ngen(g.with_idx(next))
    });
    FVarId::mk(out.expect("set by the update"))
}

/// `mkCase c` (`SearchM.lean`): a decision variable for splitting `c`, the structure saved.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.mkCase", boxed)]
pub fn mk_case(m: &mut LinearSearchM<'_>, c: DiseqCnstr) -> Res<FVarId> {
    let fvar_id = mk_fresh_fvar_id(m);
    let saved = get_struct(m.inner_mut())?;
    let f = fvar_id.clone();
    // In place: `cases` (field 0) and `decVars` (field 1) taken out of the exclusive state.
    m.state().update(move |s| {
        use crate::core::rt::fields::modify_field;
        let s = modify_field(s, 0, |s| s.cases(), |cs| {
            PersistentArray::<Case>::from_obj(cs)
                .push(Case::mk(c, f.clone(), saved))
                .into_obj()
        });
        modify_field(
            s,
            1,
            |s| lean_obj::Value::as_obj(s.dec_vars()),
            |d| {
                let d = <lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId> as lean_obj::Value>::from_obj(d);
                lean_obj::Value::into_obj(d.insert(fvar_cmp, f))
            },
        )
    });
    modify_struct_with(m.inner_mut(), |s: Struct| s.with_case_splits(true));
    Ok(fvar_id)
}

/// `Linarith.Poly`'s `Hashable`/`BEq`.
struct PolyOps;

impl slean_rt::containers::key::KeyOps for PolyOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        crate::derived::lean_meta_grind_arith_linear_inst_hashable_poly_lean_hash(
            lean_types::init::grind::ordered::linarith::Poly::cast_ref(k),
        )
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        use lean_types::init::grind::ordered::linarith::Poly;
        ::lean_types::init::grind::ordered::linarith::lean_grind_linarith_inst_beq_poly_beq::<
            crate::data::derive_rt::Rt,
        >(Poly::cast_ref(a), Poly::cast_ref(b))
    }
}

/// `DiseqCnstr.split c`: the strict inequality of `c`'s case split (its decision variable reused
/// when `c`'s polynomial was split before).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.split", boxed)]
pub fn diseq_cnstr_split(m: &mut LinearSearchM<'_>, c: DiseqCnstr) -> Res<IneqCnstr> {
    let s = get_struct(m.inner_mut())?;
    let key = c.p().clone().into_obj();
    let h = slean_rt::containers::key::KeyOps::hash(&PolyOps, &key);
    let found =
        slean_rt::containers::phash_map::raw::find_entry_aux(&PolyOps, s.diseq_splits(), h, &key)
            .map(|(_, v)| FVarId::cast_ref(v).clone());
    let fvar_id = if let Some(fvar_id) = found {
        let (cc, f) = (c.clone(), fvar_id.clone());
        trace_s(m, CLS_SPLIT.get(), |m| {
            let e = diseq_cnstr_denote_expr(m.inner_mut(), &cc)?;
            Ok(m!(
                e,
                ", reusing ",
                crate::core::rt::message::of_name(f.name())
            ))
        })?;
        fvar_id
    } else {
        let fvar_id = mk_case(m, c.clone())?;
        let (cc, f) = (c.clone(), fvar_id.clone());
        trace_s(m, CLS_SPLIT.get(), |m| {
            let e = diseq_cnstr_denote_expr(m.inner_mut(), &cc)?;
            Ok(m!(e, ", ", crate::core::rt::message::of_name(f.name())))
        })?;
        let (k, v) = (key.clone(), fvar_id.clone());
        modify_struct_with(m.inner_mut(), move |s: Struct| {
            let map = s.diseq_splits().clone();
            let s = s.with_diseq_splits(lean_obj::Obj::boxed(0));
            let map = slean_rt::containers::phash_map::raw::insert_aux(
                &PolyOps,
                map,
                h,
                1,
                k,
                v.into_obj(),
            );
            s.with_diseq_splits(map)
        });
        fvar_id
    };
    Ok(IneqCnstr::mk(
        c.p().clone(),
        true,
        IneqCnstrProof::dec(fvar_id),
    ))
}

/// `resolveLowerDiseqConflict c₁ c`: `c` split (with a positive leading coefficient) and its
/// upper bound resolved with the lower bound `c₁`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.resolveLowerDiseqConflict", boxed)]
pub fn resolve_lower_diseq_conflict(
    m: &mut LinearSearchM<'_>,
    c1: IneqCnstr,
    c: DiseqCnstr,
) -> Res<()> {
    let c = if slean_init::tactics::init::grind::ordered::linarith::lead_coeff(c.p())
        < Int::from_i64(0)
    {
        let p = mul(c.p().clone(), &Int::from_i64(-1));
        DiseqCnstr::mk(p, DiseqCnstrProof::neg(c))
    } else {
        c
    };
    let c2 = diseq_cnstr_split(m, c)?;
    resolve_lower_upper_conflict(m.inner_mut(), c1, c2)
}

/// `processVar x`: `x`'s value under its bounds and disequalities, or the bounds' conflict.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.processVar", boxed)]
pub fn process_var(m: &mut LinearSearchM<'_>, x: &Nat) -> Res<()> {
    let x = x.clone();
    let lower = get_best_lower_q(m.inner_mut(), &x)?.get().cloned();
    let upper = get_best_upper_q(m.inner_mut(), &x)?.get().cloned();
    let dvals = get_diseq_values(m.inner_mut(), &x)?;
    let dv: Vec<Rat> = dvals.iter().map(|p| p.fst().clone()).collect();
    match (lower, upper) {
        (None, None) => {
            let v = ge_avoiding(zero(), &dvals);
            let vv = v.clone();
            trace_s(m, CLS_SEARCH.get(), |_| {
                Ok(m!(
                    "v: ",
                    of_text(&rat_to_string(&vv)),
                    ", diseqs: ",
                    rats_msg(&dv)
                ))
            })?;
            set_assignment(m.inner_mut(), &x, v)
        }
        (Some(lo), None) => {
            let lower = lo.fst().clone();
            let start = rat::add(of_int(&rat::ceil(lower.clone())), of_int(&Int::from_i64(1)));
            let v = ge_avoiding(start, &dvals);
            let vv = v.clone();
            trace_s(m, CLS_SEARCH.get(), |_| {
                Ok(m!(
                    "v: ",
                    of_text(&rat_to_string(&vv)),
                    ", lower: ",
                    of_text(&rat_to_string(&lower)),
                    ", diseqs: ",
                    rats_msg(&dv)
                ))
            })?;
            set_assignment(m.inner_mut(), &x, v)
        }
        (None, Some(up)) => {
            let upper = up.fst().clone();
            let start = rat::sub(
                of_int(&rat::floor(upper.clone())),
                of_int(&Int::from_i64(1)),
            );
            let v = ge_avoiding(start, &dvals);
            let vv = v.clone();
            trace_s(m, CLS_SEARCH.get(), |_| {
                Ok(m!(
                    "v: ",
                    of_text(&rat_to_string(&vv)),
                    ", upper: ",
                    of_text(&rat_to_string(&upper)),
                    ", diseqs: ",
                    rats_msg(&dv)
                ))
            })?;
            set_assignment(m.inner_mut(), &x, v)
        }
        (Some(lo), Some(up)) => {
            let (lower, c1) = (lo.fst().clone(), lo.snd().clone());
            let (upper, c2) = (up.fst().clone(), up.snd().clone());
            if rat_lt(&upper, &lower) || (rat_eq(&lower, &upper) && (c1.strict() || c2.strict())) {
                resolve_lower_upper_conflict(m.inner_mut(), c1, c2)
            } else if rat_eq(&lower, &upper) {
                if let Some(d) = find_diseq_q(&lower, &dvals).get().cloned() {
                    let linear = super::linear_m::is_linear_order(m.inner_mut())?
                        && super::linear_m::has_lawful_lt(m.inner_mut())?;
                    if linear {
                        resolve_lower_diseq_conflict(m, c1, d)
                    } else {
                        let diseq = diseq_cnstr_denote_expr(m.inner_mut(), &d)?;
                        modify_struct_with(m.inner_mut(), move |s: Struct| {
                            let ign = PersistentArray::<lean_types::lean::expr::Expr>::cast_ref(
                                s.ignored(),
                            )
                            .clone()
                            .push(diseq);
                            s.with_ignored(ign.into_obj())
                        });
                        let lv = lower.clone();
                        trace_s(m, CLS_SEARCH.get(), |_| {
                            let l = rat_to_string(&lv);
                            Ok(m!(
                                "v: ",
                                of_text(&l),
                                ", lower, upper: ",
                                of_text(&l),
                                ", **ignore diseq**, diseqs: ",
                                rats_msg(&dv)
                            ))
                        })?;
                        set_assignment(m.inner_mut(), &x, lower)
                    }
                } else {
                    let lv = lower.clone();
                    trace_s(m, CLS_SEARCH.get(), |_| {
                        let l = rat_to_string(&lv);
                        Ok(m!(
                            "v: ",
                            of_text(&l),
                            ", lower, upper: ",
                            of_text(&l),
                            ", diseqs: ",
                            rats_msg(&dv)
                        ))
                    })?;
                    set_assignment(m.inner_mut(), &x, lower)
                }
            } else {
                let v = match find_int_q(&lower, c1.strict(), &upper, c2.strict(), &dvals).get() {
                    Some(v) => v.clone(),
                    None => find_rat(lower.clone(), upper.clone(), &dvals),
                };
                let vv = v.clone();
                trace_s(m, CLS_SEARCH.get(), |_| {
                    Ok(m!(
                        "v: ",
                        of_text(&rat_to_string(&vv)),
                        ", lower: ",
                        of_text(&rat_to_string(&lower)),
                        ", upper: ",
                        of_text(&rat_to_string(&upper)),
                        ", diseqs: ",
                        rats_msg(&dv)
                    ))
                })?;
                set_assignment(m.inner_mut(), &x, v)
            }
        }
    }
}

/// `findCase decVars` (private): the innermost case the conflict depends on, the others popped.
fn find_case(m: &mut LinearSearchM<'_>, dec_vars: &TreeSet<FVarId>) -> Res<Case> {
    loop {
        let s = m.with_state(|s| s.clone());
        let n = PersistentArrayExt::size(cases_pa(&s));
        if n == 0 {
            return throw_error(
                m.inner_mut().inner_mut(),
                m!("`grind linarith` internal cases, cases stack is empty"),
            );
        }
        let case = cases_pa(&s).get(n - 1).cloned().expect("in bounds");
        m.state().update(|s| {
            let cases = crate::data::data::persistent_array::pop(::lean_obj::Value::from_obj(
                ::lean_obj::Value::into_obj(cases_pa(&s).clone()),
            ));
            let dv = s.dec_vars().clone();
            SearchState::mk(cases.into_obj(), dv)
        });
        if dec_vars.contains(fvar_cmp, case.fvar_id()) {
            return Ok(case);
        }
        let f = case.fvar_id().clone();
        trace_s(m, CLS_BACKTRACK.get(), |_| {
            Ok(m!("skipping ", crate::core::rt::message::of_name(f.name())))
        })?;
    }
}

/// `CollectDecVarsM.run (h.collectDecVars) decVars`: the decisions `h` depends on, as an `FVarIdSet`.
fn collect_dec_vars(h: &UnsatProof, _dec_vars: &TreeSet<FVarId>) -> TreeSet<FVarId> {
    crate::grind::arith::linear::proof::unsat_proof_collect_dec_vars(h)
        .into_iter()
        .fold(<TreeSet<FVarId> as TreeSetExt<FVarId>>::empty(), |s, x| {
            s.insert(fvar_cmp, x)
        })
}

/// `resolveConflict h`: the goal closed when `h` depends on no decision, else the innermost
/// decision it depends on flipped.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.resolveConflict", boxed)]
pub fn resolve_conflict(m: &mut LinearSearchM<'_>, h: UnsatProof) -> Res<()> {
    trace_s(m, CLS_BACKTRACK.get(), |m| {
        let s = m.with_state(|s| s.clone());
        let pa = cases_pa(&s);
        let ids: Vec<FVarId> = (0..PersistentArrayExt::size(pa))
            .filter_map(|i| pa.get(i).map(|c| c.fvar_id().clone()))
            .collect();
        Ok(m!("resolve conflict, decision stack: ", names_msg(&ids)))
    })?;
    let cur = m.with_state(|s| s.dec_vars().clone());
    let dec_vars = collect_dec_vars(&h, &cur);
    let dv = fvar_set_to_vec(&dec_vars);
    trace_s(m, CLS_BACKTRACK.get(), |_| {
        Ok(m!("dec vars: ", names_msg(&dv)))
    })?;
    if dec_vars.is_empty() {
        let proof =
            crate::grind::arith::linear::proof::unsat_proof_to_expr_proof(m.inner_mut(), h)?;
        return crate::grind::types_misc::close_goal(m.inner_mut().inner_mut(), proof);
    }
    let c = find_case(m, &dec_vars)?;
    let saved = c.saved().clone();
    modify_struct_with(m.inner_mut(), move |_| saved);
    let f = c.fvar_id().clone();
    trace_s(m, CLS_BACKTRACK.get(), |_| {
        Ok(m!(
            "backtracking ",
            crate::core::rt::message::of_name(f.name())
        ))
    })?;
    let dec_vars = dec_vars.erase(fvar_cmp, c.fvar_id());
    let dec_vars = LArray::from_vec(fvar_set_to_vec(&dec_vars));
    let p2 = mul(c.c().p().clone(), &Int::from_i64(-1));
    let c2 = IneqCnstr::mk(
        p2,
        true,
        IneqCnstrProof::of_diseq_split(c.c().clone(), c.fvar_id().clone(), h, dec_vars),
    );
    let cc = c2.clone();
    trace_s(m, CLS_BACKTRACK.get(), |m| {
        let e = ineq_cnstr_denote_expr(m.inner_mut(), &cc)?;
        Ok(m!("resolved diseq split: ", e))
    })?;
    ineq_cnstr_assert(m.inner_mut(), c2)
}

/// `resetDecisionStack` (private): the structure as before the first decision, its assignment
/// kept.
fn reset_decision_stack(m: &mut LinearSearchM<'_>) -> Res<()> {
    let s = m.with_state(|s| s.clone());
    let Some(first) = cases_pa(&s).get(0).cloned() else {
        return Ok(());
    };
    modify_struct_with(m.inner_mut(), move |s: Struct| {
        let a = s.assignment().clone();
        first.saved().clone().with_assignment(a)
    });
    Ok(())
}

/// `assignElimVars` (private): the eliminated variables assigned from their equations.
fn assign_elim_vars(m: &mut LinearSearchM<'_>) -> Res<()> {
    if super::linear_m::inconsistent(m.inner_mut())? {
        return Ok(());
    }
    let xs: Vec<Nat> = get_struct(m.inner_mut())?
        .elim_stack()
        .iter()
        .cloned()
        .collect();
    for x in xs {
        let s = get_struct(m.inner_mut())?;
        let elim = PersistentArray::<lean_types::Option<EqCnstr>>::cast_ref(s.elim_eqs());
        let c = x
            .to_u64()
            .and_then(|i| elim.get(i as usize))
            .and_then(|o| o.get().cloned());
        let Some(c) = c else {
            return throw_error(
                m.inner_mut().inner_mut(),
                m!(
                    "`grind` internal error, eliminated variable must have equation associated with it"
                ),
            );
        };
        let a = slean_init::tactics::init::grind::ordered::linarith::coeff(c.p(), &x);
        if a == Int::from_i64(0) {
            return throw_unexpected_eq(m.inner_mut(), &c);
        }
        let xi = x.clone();
        modify_struct_with(m.inner_mut(), move |s: Struct| {
            let asg = PersistentArray::<Rat>::cast_ref(s.assignment()).clone();
            let asg = crate::data::data::persistent_array::set(asg, &xi, zero());
            s.with_assignment(asg.into_obj())
        });
        let Some(v) = poly_eval_q(m.inner_mut(), c.p())?.get().cloned() else {
            return throw_unexpected_eq(m.inner_mut(), &c);
        };
        let v = rat::div(&rat::neg(v), of_int(&a));
        trace_assignment(m.inner_mut(), &x, &v)?;
        let xi = x.clone();
        modify_struct_with(m.inner_mut(), move |s: Struct| {
            let asg = PersistentArray::<Rat>::cast_ref(s.assignment()).clone();
            let asg = crate::data::data::persistent_array::set(asg, &xi, v);
            s.with_assignment(asg.into_obj())
        });
    }
    Ok(())
}

/// `searchAssignmentMain` (private): decide variables in order, resolving conflicts, until the
/// assignment is complete or the goal is closed.
fn search_assignment_main(m: &mut LinearSearchM<'_>) -> Res<()> {
    loop {
        trace_s(m, CLS_SEARCH.get(), |_| Ok(m!("main loop")))?;
        crate::env::core_m_ops::check_system(
            crate::grind::handles::core(m.inner_mut().inner_mut()),
            lean_obj::LString::new("linarith"),
        )?;
        if has_assignment(m.inner_mut())? {
            trace_s(m, CLS_SEARCH.get(), |_| Ok(m!("found assignment")))?;
            return assign_elim_vars(m);
        }
        if crate::grind::goal_types::is_inconsistent(m.inner_mut().inner_mut())? {
            return Ok(());
        }
        let s = get_struct(m.inner_mut())?;
        if let Some(c) = s.conflict_q().get().cloned() {
            resolve_conflict(m, c)?;
        } else {
            let x = Nat::small(assignment_size(&s));
            let xx = x.clone();
            trace_s(m, CLS_SEARCH.get(), |m| {
                let v = get_var(m.inner_mut(), &xx)?;
                let s = get_struct(m.inner_mut())?;
                let a = PersistentArray::<Rat>::cast_ref(s.assignment());
                let vals: Vec<Rat> = (0..PersistentArrayExt::size(a))
                    .filter_map(|i| a.get(i).cloned())
                    .collect();
                Ok(m!(
                    "next var: ",
                    v,
                    ", ",
                    of_text(&xx.to_string()),
                    ", ",
                    rats_msg(&vals)
                ))
            })?;
            process_var(m, &x)?;
        }
    }
}

/// `searchAssignment` (private): the search run from an empty decision stack, its changes
/// (except the assignment) backtracked.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.searchAssignment",
    boxed
)]
pub fn search_assignment(m: &mut LinearM<'_>) -> Res<()> {
    let init = SearchState::mk(
        <PersistentArray<Case> as PersistentArrayExt<Case>>::empty().into_obj(),
        <TreeSet<FVarId> as TreeSetExt<FVarId>>::empty(),
    );
    let (r, _) = StateLayer::run(init, m.reborrow(), |sl| -> Res<()> {
        let mut sm = sl.reborrow();
        search_assignment_main(&mut sm)?;
        reset_decision_stack(&mut sm)
    });
    r
}

/// `assignElimVars`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.assignElimVars",
    boxed
)]
pub fn entry_assign_elim_vars(m: &mut LinearSearchM<'_>) -> Res<()> {
    assign_elim_vars(m)
}

/// `searchAssignmentMain`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.searchAssignmentMain",
    boxed
)]
pub fn entry_search_assignment_main(m: &mut LinearSearchM<'_>) -> Res<()> {
    search_assignment_main(m)
}

/// `resetDecisionStack`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.resetDecisionStack", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_reset_decision_stack(m: &mut LinearSearchM<'_>) -> Res<()> {
    reset_decision_stack(m)
}

/// `findCase`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Arith.Linear.Search.0.Lean.Meta.Grind.Arith.Linear.findCase",
    boxed
)]
pub fn entry_find_case(m: &mut LinearSearchM<'_>, dec_vars: &TreeSet<FVarId>) -> Res<Case> {
    find_case(m, dec_vars)
}

/// `check`: an assignment searched for every structure without one, under `profileitM
/// "grind linarith"`; whether any work was done (an assignment built or an inconsistency found).
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.check", boxed)]
pub fn check(g: &mut lean_types::monad::GoalM<'_>) -> Res<bool> {
    crate::grind::handles::profileit_goal(g, "grind linarith", |g| {
        let n = {
            use lean_types::lean::meta::tactic::grind::arith::linear::types::StateApi;
            let st = super::linear_m::get_prime(g)?;
            st.structs().len()
        };
        let mut progress = false;
        for struct_id in 0..n {
            let r = super::linear_m::run(g, Nat::small(struct_id), |m| {
                if has_assignment(m)? {
                    return Ok(false);
                }
                search_assignment(m)?;
                Ok(true)
            })?;
            progress = progress || r;
            if crate::grind::goal_types::is_inconsistent(g)? {
                return Ok(lean_types::Boxed::new(true));
            }
        }
        Ok(lean_types::Boxed::new(progress))
    })
    .map(|b| b.get())
}

/// `IneqCnstr.throwUnexpected`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.IneqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_ineq_throw_unexpected(m: &mut LinearM<'_>, c: &IneqCnstr) -> Res<lean_obj::Obj> {
    throw_unexpected_ineq(m, c)
}

/// `DiseqCnstr.throwUnexpected`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.DiseqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_diseq_throw_unexpected(m: &mut LinearM<'_>, c: &DiseqCnstr) -> Res<lean_obj::Obj> {
    throw_unexpected_diseq(m, c)
}

/// `EqCnstr.throwUnexpected`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.EqCnstr.throwUnexpected", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_eq_throw_unexpected(m: &mut LinearM<'_>, c: &EqCnstr) -> Res<lean_obj::Obj> {
    throw_unexpected_eq(m, c)
}
