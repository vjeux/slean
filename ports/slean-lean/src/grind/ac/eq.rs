//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Eq.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the AC solver's completion procedure. Equalities and
//! disequalities are normalized, simplified by the basis (`gen_cnstr_fns`' functions, for both
//! kinds of constraint), oriented, superposed (with the AC, A and idempotent rules), queued by
//! `EqCnstr.compare`, and moved to the basis; `check` runs it per operator and propagates the
//! equalities it finds. Also `src/Lean/Meta/Tactic/Grind/AC/DenoteExpr.lean`'s denotations, for the traces.
//!
//! Safe code over lean-types handles; entries from
//! export!.

use crate::grind::ac::seq::{
    compare as seq_compare, contains, first_var, is_var, last_var, length, shares_var, subseq,
    subset,
};
use crate::grind::ac::util::{
    check_max_steps, get_struct, get_term_op_ids, has_neutral, inc_steps, is_commutative,
    is_idempotent, modify_struct_with, run as acm_run,
};
use crate::grind::handles::{Res, panic_m};
use crate::m;
use crate::name;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::grind::ac::{Expr as AcExpr, ExprView as AcExprView, Seq, SeqApi, SeqView};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::seq::{
    SubseqResult, SubseqResultView, SubsetResult, SubsetResultView,
};
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr, DiseqCnstrApi, DiseqCnstrProof, DiseqCnstrProofApi, EqCnstr, EqCnstrApi,
    EqCnstrProof, EqCnstrProofApi, Struct, StructApi,
};
use lean_types::monad::{ACM, GoalM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_init::tactics::init::grind::ac as lac;
use slean_rt::containers::PersistentArrayExt;
use std::cmp::Ordering;

name! {
    CLS_DEBUG_AC_SIMPLIFY = "grind.debug.ac.simplify",
    CLS_DEBUG_AC_SIMP = "grind.debug.ac.simp",
    CLS_AC_ASSERT = "grind.ac.assert",
    CLS_DEBUG_AC_QUEUE = "grind.debug.ac.queue",
    CLS_DEBUG_AC_SUPERPOSE = "grind.debug.ac.superpose",
    CLS_AC_BASIS = "grind.ac.basis",
    CLS_DEBUG_AC_CHECK = "grind.debug.ac.check",
    CLS_DEBUG_AC_EQ = "grind.debug.ac.eq",
    EQ = "Eq",
    NE = "Ne",
}

fn goal<'b, 'a>(m: &'b mut ACM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

fn tracing(m: &mut ACM<'_>, cls: &Name) -> bool {
    crate::grind::handles::is_tracing_enabled(goal(m), cls)
}

fn trace_m(m: &mut ACM<'_>, cls: &Name, msg: lean_types::lean::message::MessageData) -> Res<()> {
    crate::grind::handles::trace(goal(m), cls, |_| Ok(msg.clone()))
}

fn trace_goal_m(
    m: &mut ACM<'_>,
    cls: &Name,
    msg: lean_types::lean::message::MessageData,
) -> Res<()> {
    crate::grind::handles::trace_goal(goal(m), cls, |_| Ok(msg.clone()))
}

// ---------------------------------------------------------------------------------------------
// AC/DenoteExpr.lean

pub(crate) fn struct_var(s: &Struct, x: &Nat) -> Res<Expr> {
    let vars = PersistentArray::<Expr>::cast_ref(s.vars());
    let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
    match vars.get(i) {
        Some(v) => Ok(v.clone()),
        None => panic_m("Error: index out of bounds"),
    }
}

/// `Seq.denoteExpr s`: `s` as an application of the operator.
pub fn seq_denote_expr(m: &mut ACM<'_>, s: &Seq) -> Res<Expr> {
    let st = get_struct(m)?;
    match s.view() {
        SeqView::Var { x } => struct_var(&st, x),
        SeqView::Cons { x, s } => {
            let v = struct_var(&st, x)?;
            let rest = seq_denote_expr(m, s)?;
            Ok(Expr::app(Expr::app(st.op().clone(), v), rest))
        }
        _ => panic_m("Seq: no other constructor"),
    }
}

/// `Expr.denoteExpr e`.
pub fn ac_expr_denote_expr(m: &mut ACM<'_>, e: &AcExpr) -> Res<Expr> {
    let st = get_struct(m)?;
    match e.view() {
        AcExprView::Var { x } => struct_var(&st, x),
        AcExprView::Op { lhs, rhs } => {
            let (l, r) = (lhs.clone(), rhs.clone());
            let l = ac_expr_denote_expr(m, &l)?;
            let r = ac_expr_denote_expr(m, &r)?;
            Ok(Expr::app(Expr::app(st.op().clone(), l), r))
        }
        _ => panic_m("AC.Expr: no other constructor"),
    }
}

fn denote_rel(m: &mut ACM<'_>, rel: &Name, lhs: &Seq, rhs: &Seq) -> Res<Expr> {
    let st = get_struct(m)?;
    let l = seq_denote_expr(m, lhs)?;
    let r = seq_denote_expr(m, rhs)?;
    let head = Expr::r#const(rel.clone(), List::from_vec(vec![st.u().clone()]));
    Ok([st.r#type().clone(), l, r]
        .into_iter()
        .fold(head, Expr::app))
}

/// `EqCnstr.denoteExpr c`.
pub fn eq_cnstr_denote_expr(m: &mut ACM<'_>, c: &EqCnstr) -> Res<Expr> {
    denote_rel(m, EQ.get(), c.c_lhs(), c.c_rhs())
}

/// `DiseqCnstr.denoteExpr c`.
pub fn diseq_cnstr_denote_expr(m: &mut ACM<'_>, c: &DiseqCnstr) -> Res<Expr> {
    denote_rel(m, NE.get(), c.c_lhs(), c.c_rhs())
}

// ---------------------------------------------------------------------------------------------
// AC/Eq.lean

/// `withExprs a b k`: `k` for each operator both terms belong to.
pub fn with_exprs(
    g: &mut GoalM<'_>,
    a: &Expr,
    b: &Expr,
    mut k: impl FnMut(&mut ACM<'_>) -> Res<()>,
) -> Res<()> {
    let ids1: Vec<Nat> = get_term_op_ids(g, a)?.iter().cloned().collect();
    if ids1.is_empty() {
        return Ok(());
    }
    let ids2: Vec<Nat> = get_term_op_ids(g, b)?.iter().cloned().collect();
    let (mut i, mut j) = (0, 0);
    while i < ids1.len() && j < ids2.len() {
        match ids1[i].cmp(&ids2[j]) {
            Ordering::Equal => {
                acm_run(g, ids1[i].clone(), &mut k)?;
                i += 1;
                j += 1;
            }
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
        }
    }
    Ok(())
}

/// `asACExpr e`: `e`'s reified expression, or its variable.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.asACExpr", boxed)]
pub fn as_ac_expr(m: &mut ACM<'_>, e: &Expr) -> Res<AcExpr> {
    let st = get_struct(m)?;
    let key = lean_types::lean::meta::sym::expr_ptr::ExprPtr::mk(e.clone());
    let denote = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        AcExpr,
    >::cast_ref(st.denote());
    if let Some(e2) = slean_rt::containers::PersistentHashMapExt::find(denote, &key) {
        return Ok(e2.clone());
    }
    let var_map = lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        Nat,
    >::cast_ref(st.var_map());
    match slean_rt::containers::PersistentHashMapExt::find(var_map, &key) {
        Some(x) => Ok(AcExpr::var(x.clone())),
        None => {
            // `Option.get!` on `none`: Lean's panic message, then the default variable `0`.
            let none = lean_types::init::prelude::Inhabited::mk(Obj::boxed(0));
            let _ = slean_init::core_data::init::prelude::panic(
                &none,
                lean_obj::LString::new(
                    "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
                ),
            );
            Ok(AcExpr::var(Nat::small(0)))
        }
    }
}

/// `norm e`: `e`'s sequence, without neutral elements and sorted as the operator allows.
pub fn norm(m: &mut ACM<'_>, e: &AcExpr) -> Res<Seq> {
    let comm = is_commutative(m)?;
    let neutral = has_neutral(m)?;
    let s = lac::to_seq(e.clone());
    Ok(match (comm, neutral) {
        (true, true) => lac::sort(lac::erase0(s)),
        (true, false) => lac::sort(s),
        (false, true) => lac::erase0(s),
        (false, false) => s,
    })
}

fn basis(m: &mut ACM<'_>) -> Res<Vec<EqCnstr>> {
    Ok(get_struct(m)?.basis().iter().cloned().collect())
}

/// `Seq.findSimpA? s` (private): the first basis equation whose left-hand side is a subsequence.
fn find_simp_a(m: &mut ACM<'_>, s: &Seq) -> Res<Option<(EqCnstr, SubseqResult)>> {
    for c in basis(m)? {
        let r = subseq(c.c_lhs(), s);
        if !matches!(r.view(), SubseqResultView::False) {
            return Ok(Some((c, r)));
        }
    }
    Ok(None)
}

/// `Seq.findSimpAC? s` (private): the first basis equation whose left-hand side is a subset.
fn find_simp_ac(m: &mut ACM<'_>, s: &Seq) -> Res<Option<(EqCnstr, SubsetResult)>> {
    for c in basis(m)? {
        let r = subset(c.c_lhs(), s);
        if !matches!(r.view(), SubsetResultView::False) {
            return Ok(Some((c, r)));
        }
    }
    Ok(None)
}

fn seq_eq(a: &Seq, b: &Seq) -> bool {
    ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<crate::data::derive_rt::Rt>(
        a, b,
    )
}

fn append(a: &Seq, b: &Seq) -> Seq {
    lac::concat(a.clone(), b.clone())
}

/// The operations `gen_cnstr_fns` instantiates for `EqCnstr` and for `DiseqCnstr`.
trait Cnstr: Sized + Clone {
    fn c_lhs(&self) -> &Seq;
    fn c_rhs(&self) -> &Seq;
    fn with_sides(self, lhs: Seq, rhs: Seq, h: Self::Proof) -> Self;
    fn c_with_lhs(self, lhs: Seq, h: Self::Proof) -> Self;
    fn c_with_rhs(self, rhs: Seq, h: Self::Proof) -> Self;
    type Proof;
    fn erase_dup_h(c: Self) -> Self::Proof;
    fn erase0_h(c: Self) -> Self::Proof;
    fn simp_exact_h(lhs: bool, c1: EqCnstr, c2: Self) -> Self::Proof;
    fn simp_ac_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> Self::Proof;
    fn simp_suffix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> Self::Proof;
    fn simp_prefix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> Self::Proof;
    fn simp_middle_h(lhs: bool, s1: Seq, s2: Seq, c1: EqCnstr, c2: Self) -> Self::Proof;
    fn denote(&self, m: &mut ACM<'_>) -> Res<Expr>;
}

impl Cnstr for EqCnstr {
    type Proof = EqCnstrProof;
    fn c_lhs(&self) -> &Seq {
        EqCnstrApi::lhs(self)
    }
    fn c_rhs(&self) -> &Seq {
        EqCnstrApi::rhs(self)
    }
    fn with_sides(self, lhs: Seq, rhs: Seq, h: EqCnstrProof) -> Self {
        EqCnstrApi::with_rhs(EqCnstrApi::with_lhs(self, lhs), rhs).with_h(h)
    }
    fn c_with_lhs(self, lhs: Seq, h: EqCnstrProof) -> Self {
        EqCnstrApi::with_lhs(self, lhs).with_h(h)
    }
    fn c_with_rhs(self, rhs: Seq, h: EqCnstrProof) -> Self {
        EqCnstrApi::with_rhs(self, rhs).with_h(h)
    }
    fn erase_dup_h(c: Self) -> EqCnstrProof {
        EqCnstrProof::erase_dup(c)
    }
    fn erase0_h(c: Self) -> EqCnstrProof {
        EqCnstrProof::erase0(c)
    }
    fn simp_exact_h(lhs: bool, c1: EqCnstr, c2: Self) -> EqCnstrProof {
        EqCnstrProof::simp_exact(lhs, c1, c2)
    }
    fn simp_ac_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> EqCnstrProof {
        EqCnstrProof::simp_ac(lhs, s, c1, c2)
    }
    fn simp_suffix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> EqCnstrProof {
        EqCnstrProof::simp_suffix(lhs, s, c1, c2)
    }
    fn simp_prefix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> EqCnstrProof {
        EqCnstrProof::simp_prefix(lhs, s, c1, c2)
    }
    fn simp_middle_h(lhs: bool, s1: Seq, s2: Seq, c1: EqCnstr, c2: Self) -> EqCnstrProof {
        EqCnstrProof::simp_middle(lhs, s1, s2, c1, c2)
    }
    fn denote(&self, m: &mut ACM<'_>) -> Res<Expr> {
        eq_cnstr_denote_expr(m, self)
    }
}

impl Cnstr for DiseqCnstr {
    type Proof = DiseqCnstrProof;
    fn c_lhs(&self) -> &Seq {
        DiseqCnstrApi::lhs(self)
    }
    fn c_rhs(&self) -> &Seq {
        DiseqCnstrApi::rhs(self)
    }
    fn with_sides(self, lhs: Seq, rhs: Seq, h: DiseqCnstrProof) -> Self {
        DiseqCnstrApi::with_lhs(self, lhs).with_rhs(rhs).with_h(h)
    }
    fn c_with_lhs(self, lhs: Seq, h: DiseqCnstrProof) -> Self {
        DiseqCnstrApi::with_lhs(self, lhs).with_h(h)
    }
    fn c_with_rhs(self, rhs: Seq, h: DiseqCnstrProof) -> Self {
        DiseqCnstrApi::with_rhs(self, rhs).with_h(h)
    }
    fn erase_dup_h(c: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::erase_dup(c)
    }
    fn erase0_h(c: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::erase0(c)
    }
    fn simp_exact_h(lhs: bool, c1: EqCnstr, c2: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::simp_exact(lhs, c1, c2)
    }
    fn simp_ac_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::simp_ac(lhs, s, c1, c2)
    }
    fn simp_suffix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::simp_suffix(lhs, s, c1, c2)
    }
    fn simp_prefix_h(lhs: bool, s: Seq, c1: EqCnstr, c2: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::simp_prefix(lhs, s, c1, c2)
    }
    fn simp_middle_h(lhs: bool, s1: Seq, s2: Seq, c1: EqCnstr, c2: Self) -> DiseqCnstrProof {
        DiseqCnstrProof::simp_middle(lhs, s1, s2, c1, c2)
    }
    fn denote(&self, m: &mut ACM<'_>) -> Res<Expr> {
        diseq_cnstr_denote_expr(m, self)
    }
}

/// `eraseDup c`.
fn erase_dup<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    if !is_idempotent(m)? {
        return Ok(c);
    }
    let lhs = lac::erase_dup(c.c_lhs().clone());
    let rhs = lac::erase_dup(c.c_rhs().clone());
    if seq_eq(c.c_lhs(), &lhs) && seq_eq(c.c_rhs(), &rhs) {
        return Ok(c);
    }
    let h = C::erase_dup_h(c.clone());
    Ok(c.with_sides(lhs, rhs, h))
}

/// `erase0 c`.
fn erase0<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    if !has_neutral(m)? {
        return Ok(c);
    }
    let lhs = lac::erase0(c.c_lhs().clone());
    let rhs = lac::erase0(c.c_rhs().clone());
    if seq_eq(c.c_lhs(), &lhs) && seq_eq(c.c_rhs(), &rhs) {
        return Ok(c);
    }
    let h = C::erase0_h(c.clone());
    Ok(c.with_sides(lhs, rhs, h))
}

/// `cleanup c`.
fn cleanup<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    let c = erase_dup(m, c)?;
    erase0(m, c)
}

/// `simplifyLhsWithA c c' r` / `simplifyRhsWithA c c' r`.
fn simplify_side_with_a<C: Cnstr>(c: C, c2: &EqCnstr, r: &SubseqResult, on_lhs: bool) -> C {
    let new = |side: Seq, h: C::Proof, c: C| {
        if on_lhs {
            c.c_with_lhs(side, h)
        } else {
            c.c_with_rhs(side, h)
        }
    };
    match r.view() {
        SubseqResultView::Exact => {
            let h = C::simp_exact_h(on_lhs, c2.clone(), c.clone());
            new(c2.rhs().clone(), h, c)
        }
        SubseqResultView::Prefix { s } => {
            let h = C::simp_prefix_h(on_lhs, s.clone(), c2.clone(), c.clone());
            new(append(c2.rhs(), s), h, c)
        }
        SubseqResultView::Suffix { s } => {
            let h = C::simp_suffix_h(on_lhs, s.clone(), c2.clone(), c.clone());
            new(append(s, c2.rhs()), h, c)
        }
        SubseqResultView::Middle { p, s } => {
            let h = C::simp_middle_h(on_lhs, p.clone(), s.clone(), c2.clone(), c.clone());
            new(append(&append(p, c2.rhs()), s), h, c)
        }
        _ => c,
    }
}

/// `simplifyLhsWithAC c c' r` / `simplifyRhsWithAC c c' r`.
fn simplify_side_with_ac<C: Cnstr>(c: C, c2: &EqCnstr, r: &SubsetResult, on_lhs: bool) -> C {
    let new = |side: Seq, h: C::Proof, c: C| {
        if on_lhs {
            c.c_with_lhs(side, h)
        } else {
            c.c_with_rhs(side, h)
        }
    };
    match r.view() {
        SubsetResultView::Exact => {
            let h = C::simp_exact_h(on_lhs, c2.clone(), c.clone());
            new(c2.rhs().clone(), h, c)
        }
        SubsetResultView::Strict { s } => {
            let h = C::simp_ac_h(on_lhs, s.clone(), c2.clone(), c.clone());
            new(lac::union(c2.rhs().clone(), s.clone()), h, c)
        }
        _ => c,
    }
}

/// `simplifyA c`.
fn simplify_a<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    let mut c = cleanup(m, c)?;
    loop {
        inc_steps(goal(m))?;
        if check_max_steps(goal(m))? {
            return Ok(c);
        }
        if let Some((c2, r)) = find_simp_a(m, c.c_lhs())? {
            c = simplify_side_with_a(c, &c2, &r, true);
            c = cleanup(m, c)?;
        } else if let Some((c2, r)) = find_simp_a(m, c.c_rhs())? {
            c = simplify_side_with_a(c, &c2, &r, false);
            c = cleanup(m, c)?;
        } else {
            if tracing(m, CLS_DEBUG_AC_SIMPLIFY.get()) {
                let d = c.denote(m)?;
                trace_m(m, CLS_DEBUG_AC_SIMPLIFY.get(), m!(d))?;
            }
            return Ok(c);
        }
    }
}

/// `simplifyWithA' c c'`.
fn simplify_with_a_prime<C: Cnstr>(c: C, c2: &EqCnstr) -> Option<C> {
    let r1 = subseq(c2.lhs(), c.c_lhs());
    let c = simplify_side_with_a(c, c2, &r1, true);
    let r2 = subseq(c2.lhs(), c.c_rhs());
    let c = simplify_side_with_a(c, c2, &r2, false);
    if matches!(r1.view(), SubseqResultView::False) && matches!(r2.view(), SubseqResultView::False)
    {
        None
    } else {
        Some(c)
    }
}

/// `simplifyWithAC' c c'`.
fn simplify_with_ac_prime<C: Cnstr>(c: C, c2: &EqCnstr) -> Option<C> {
    let r1 = subset(c2.lhs(), c.c_lhs());
    let c = simplify_side_with_ac(c, c2, &r1, true);
    let r2 = subset(c2.lhs(), c.c_rhs());
    let c = simplify_side_with_ac(c, c2, &r2, false);
    if matches!(r1.view(), SubsetResultView::False) && matches!(r2.view(), SubsetResultView::False)
    {
        None
    } else {
        Some(c)
    }
}

/// `simplifyAC c`.
fn simplify_ac<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    let mut c = cleanup(m, c)?;
    loop {
        inc_steps(goal(m))?;
        if tracing(m, CLS_DEBUG_AC_SIMP.get()) {
            let d = c.denote(m)?;
            trace_m(m, CLS_DEBUG_AC_SIMP.get(), m!(d))?;
        }
        if check_max_steps(goal(m))? {
            return Ok(c);
        }
        if let Some((c2, r)) = find_simp_ac(m, c.c_lhs())? {
            c = simplify_side_with_ac(c, &c2, &r, true);
            c = cleanup(m, c)?;
        } else if let Some((c2, r)) = find_simp_ac(m, c.c_rhs())? {
            c = simplify_side_with_ac(c, &c2, &r, false);
            c = cleanup(m, c)?;
        } else {
            if tracing(m, CLS_DEBUG_AC_SIMP.get()) {
                let d = c.denote(m)?;
                trace_m(m, CLS_DEBUG_AC_SIMP.get(), m!("done: ", d))?;
            }
            return Ok(c);
        }
    }
}

/// `simplifyWith c c'`.
fn simplify_with<C: Cnstr>(m: &mut ACM<'_>, c: C, c2: &EqCnstr) -> Res<Option<C>> {
    inc_steps(goal(m))?;
    if is_commutative(m)? {
        Ok(simplify_with_ac_prime(c, c2))
    } else {
        Ok(simplify_with_a_prime(c, c2))
    }
}

/// `simplify c`.
fn simplify<C: Cnstr>(m: &mut ACM<'_>, c: C) -> Res<C> {
    if is_commutative(m)? {
        simplify_ac(m, c)
    } else {
        simplify_a(m, c)
    }
}

/// `saveDiseq c` (private).
fn save_diseq(m: &mut ACM<'_>, c: DiseqCnstr) {
    modify_struct_with(m, move |s| {
        let d = PersistentArray::<DiseqCnstr>::cast_ref(s.diseqs())
            .clone()
            .push(c);
        s.with_diseqs(d.into_obj())
    });
}

/// `DiseqCnstr.assert c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.DiseqCnstr.assert",
    boxed
)]
pub fn diseq_cnstr_assert(m: &mut ACM<'_>, c: DiseqCnstr) -> Res<()> {
    let c = erase_dup(m, c)?;
    let c = simplify(m, c)?;
    if tracing(m, CLS_AC_ASSERT.get()) {
        let d = diseq_cnstr_denote_expr(m, &c)?;
        trace_m(m, CLS_AC_ASSERT.get(), m!(d))?;
    }
    if seq_eq(c.c_lhs(), c.c_rhs()) {
        crate::grind::ac::proof::diseq_cnstr_set_unsat(m, &c)?;
        return Ok(());
    }
    save_diseq(m, c);
    Ok(())
}

/// `mkEqCnstr lhs rhs h` (private): a constraint with the next id.
fn mk_eq_cnstr(m: &mut ACM<'_>, lhs: Seq, rhs: Seq, h: EqCnstrProof) -> Res<EqCnstr> {
    let id = get_struct(m)?.next_id().clone();
    modify_struct_with(m, |s| {
        let n = s.next_id().add(&Nat::small(1));
        s.with_next_id(n)
    });
    Ok(EqCnstr::mk(lhs, rhs, h, id))
}

/// `EqCnstr.orient c` (private): the larger side on the left.
fn orient(c: EqCnstr) -> EqCnstr {
    if seq_compare(c.c_rhs(), c.c_lhs()) == Ordering::Greater {
        let h = EqCnstrProof::swap(c.clone());
        let (l, r) = (c.c_lhs().clone(), c.c_rhs().clone());
        c.with_lhs(r).with_rhs(l).with_h(h)
    } else {
        c
    }
}

/// `EqCnstr.compare c₁ c₂`: by left-hand side length, then id.
fn eq_cnstr_compare(a: &Obj, b: &Obj) -> Ordering {
    let (a, b) = (EqCnstr::cast_ref(a), EqCnstr::cast_ref(b));
    length(a.lhs())
        .cmp(&length(b.lhs()))
        .then_with(|| a.id().cmp(b.id()))
}

fn queue_obj(s: &Struct) -> Obj {
    s.queue().obj().clone()
}

/// `EqCnstr.addToQueue c` (private).
fn add_to_queue(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    if tracing(m, CLS_DEBUG_AC_QUEUE.get()) {
        let d = eq_cnstr_denote_expr(m, &c)?;
        trace_m(m, CLS_DEBUG_AC_QUEUE.get(), m!(d))?;
    }
    modify_struct_with(m, move |s| {
        let q = queue_obj(&s);
        // `Std.TreeSet.insert`: an element comparing equal is kept.
        if slean_rt::containers::tree_map::raw::get_entry(&eq_cnstr_compare, &q, c.obj()).is_some()
        {
            return s;
        }
        let q = slean_rt::containers::tree_map::raw::insert(
            &eq_cnstr_compare,
            q,
            c.into_obj(),
            Obj::boxed(0),
        );
        s.with_queue(Value::from_obj(q))
    });
    Ok(())
}

/// `EqCnstr.superposeWithAC c₁` (private).
fn superpose_with_ac(m: &mut ACM<'_>, c1: &EqCnstr) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    let lhs1 = c1.lhs().clone();
    for c2 in basis(m)? {
        let lhs2 = c2.lhs().clone();
        if tracing(m, CLS_DEBUG_AC_SUPERPOSE.get()) {
            let sv = shares_var(&lhs1, &lhs2).to_string();
            let d1 = seq_denote_expr(m, &lhs1)?;
            let d2 = seq_denote_expr(m, &lhs2)?;
            trace_m(
                m,
                CLS_DEBUG_AC_SUPERPOSE.get(),
                m!("[", sv, "]: ", d1, ", ", d2),
            )?;
        }
        if shares_var(&lhs1, &lhs2) {
            let Some(t) = crate::grind::ac::seq::superpose_ac(&lhs1, &lhs2) else {
                return panic_m(
                    "PANIC at _private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.EqCnstr.superposeWithAC Lean.Meta.Tactic.Grind.AC.Eq:231:55: unreachable code has been reached",
                );
            };
            let (r1, c, r2) = (
                t.fst().clone(),
                t.snd().fst().clone(),
                t.snd().snd().clone(),
            );
            let lhs = lac::union(c1.rhs().clone(), r2.clone());
            let rhs = lac::union(c2.rhs().clone(), r1.clone());
            let h = EqCnstrProof::superpose_ac(r1, c, r2, c1.clone(), c2.clone());
            let c = mk_eq_cnstr(m, lhs, rhs, h)?;
            add_to_queue(m, c)?;
        }
    }
    Ok(())
}

/// `EqCnstr.superposeA c₁ c₂` (private).
fn superpose_a(m: &mut ACM<'_>, c1: &EqCnstr, c2: &EqCnstr) -> Res<()> {
    let (lhs1, lhs2) = (c1.lhs(), c2.lhs());
    if let Some(t) = crate::grind::ac::seq::superpose(lhs1, lhs2) {
        let (p, c, s) = (
            t.fst().clone(),
            t.snd().fst().clone(),
            t.snd().snd().clone(),
        );
        let lhs = append(c1.rhs(), &s);
        let rhs = append(&p, c2.rhs());
        let h = EqCnstrProof::superpose(p, c, s, c1.clone(), c2.clone());
        let c = mk_eq_cnstr(m, lhs, rhs, h)?;
        add_to_queue(m, c)?;
    }
    Ok(())
}

/// `EqCnstr.superposeWithA c₁` (private).
fn superpose_with_a(m: &mut ACM<'_>, c1: &EqCnstr) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    for c2 in basis(m)? {
        if shares_var(c1.lhs(), c2.lhs()) {
            superpose_a(m, c1, &c2)?;
            superpose_a(m, &c2, c1)?;
        }
    }
    Ok(())
}

/// `EqCnstr.addToQueue' c` (private).
fn add_to_queue_prime(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    if has_neutral(m)? && contains(c.c_rhs(), &Nat::small(0)) {
        let c = erase0(m, c)?;
        return add_to_queue(m, c);
    }
    add_to_queue(m, c)
}

/// `EqCnstr.superposeACIdempotent c` (private).
fn superpose_ac_idempotent(m: &mut ACM<'_>, c: &EqCnstr) -> Res<()> {
    let mut s = c.c_lhs().clone();
    loop {
        let (x, next) = match s.view() {
            SeqView::Var { x } => (x.clone(), None),
            SeqView::Cons { x, s } => (x.clone(), Some(s.clone())),
            _ => return Ok(()),
        };
        // `goVar x`
        if !contains(c.c_rhs(), &x) {
            let rhs = lac::insert(x.clone(), c.c_rhs().clone());
            let h = EqCnstrProof::superpose_ac_idempotent(x, c.clone());
            let c2 = mk_eq_cnstr(m, c.c_lhs().clone(), rhs, h)?;
            add_to_queue_prime(m, c2)?;
        }
        match next {
            Some(n) => s = n,
            None => return Ok(()),
        }
    }
}

/// `EqCnstr.superposeAIdempotent c` (private).
fn superpose_a_idempotent(m: &mut ACM<'_>, c: &EqCnstr) -> Res<()> {
    let x = first_var(c.c_lhs()).clone();
    if !crate::grind::ac::seq::entry_starts_with_var(c.c_rhs(), &x) {
        let rhs = append(&Seq::var(x.clone()), c.c_rhs());
        let h = EqCnstrProof::superpose_head_idempotent(x, c.clone());
        let c2 = mk_eq_cnstr(m, c.c_lhs().clone(), rhs, h)?;
        add_to_queue_prime(m, c2)?;
    }
    let x = last_var(c.c_lhs()).clone();
    if !crate::grind::ac::seq::entry_ends_with_var(c.c_rhs(), &x) {
        let rhs = append(c.c_rhs(), &Seq::var(x.clone()));
        let h = EqCnstrProof::superpose_tail_idempotent(x, c.clone());
        let c2 = mk_eq_cnstr(m, c.c_lhs().clone(), rhs, h)?;
        add_to_queue_prime(m, c2)?;
    }
    Ok(())
}

/// `EqCnstr.superposeWith c` (private).
fn superpose_with(m: &mut ACM<'_>, c: &EqCnstr) -> Res<()> {
    if matches!(c.c_lhs().view(), SeqView::Var { .. }) {
        return Ok(());
    }
    if is_commutative(m)? {
        superpose_with_ac(m, c)?;
        if is_idempotent(m)? {
            superpose_ac_idempotent(m, c)?;
        }
    } else {
        superpose_with_a(m, c)?;
        if is_idempotent(m)? {
            superpose_a_idempotent(m, c)?;
        }
    }
    Ok(())
}

/// `EqCnstr.simplifyBasis c` (private): the basis equations `c` simplifies requeued.
fn simplify_basis(m: &mut ACM<'_>, c: &EqCnstr) -> Res<()> {
    let mut acc: Vec<EqCnstr> = Vec::new();
    for c1 in basis(m)? {
        if let Some(c2) = simplify_with(m, c1.clone(), c)? {
            if tracing(m, CLS_DEBUG_AC_SIMP.get()) {
                let (d1, d, d2) = (
                    eq_cnstr_denote_expr(m, &c1)?,
                    eq_cnstr_denote_expr(m, c)?,
                    eq_cnstr_denote_expr(m, &c2)?,
                );
                trace_m(m, CLS_DEBUG_AC_SIMP.get(), m!(d1, " using ", d, " := ", d2))?;
            }
            add_to_queue(m, c2)?;
        } else {
            acc.push(c1);
        }
    }
    let b = List::from_vec(acc);
    modify_struct_with(m, move |s| s.with_basis(b));
    Ok(())
}

/// `addSorted c cs` (private): `c` before the first equation whose left-hand side is not
/// shorter.
fn add_sorted(c: EqCnstr, cs: &List<EqCnstr>) -> List<EqCnstr> {
    let v: Vec<EqCnstr> = cs.iter().cloned().collect();
    let n = length(c.c_lhs());
    let pos = v
        .iter()
        .position(|c2| n <= length(c2.lhs()))
        .unwrap_or(v.len());
    let mut out = v;
    out.insert(pos, c);
    List::from_vec(out)
}

/// `EqCnstr.addToBasisCore c` (private).
fn add_to_basis_core(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    if tracing(m, CLS_AC_BASIS.get()) {
        let (l, r) = (
            seq_denote_expr(m, c.c_lhs())?,
            seq_denote_expr(m, c.c_rhs())?,
        );
        trace_m(m, CLS_AC_BASIS.get(), m!(l, " ↝ ", r))?;
    }
    modify_struct_with(m, move |s| {
        let b = add_sorted(c, s.basis());
        s.with_basis(b).with_recheck(true)
    });
    Ok(())
}

/// `EqCnstr.addToBasisAfterSimp c` (private).
fn add_to_basis_after_simp(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    simplify_basis(m, &c)?;
    superpose_with(m, &c)?;
    add_to_basis_core(m, c)
}

/// `EqCnstr.addToBasis c` (private).
fn add_to_basis(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    let c = simplify(m, c)?;
    if seq_eq(c.c_lhs(), c.c_rhs()) {
        return Ok(());
    }
    let c = orient(c);
    add_to_basis_after_simp(m, c)
}

/// `EqCnstr.assert c` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.EqCnstr.assert",
    boxed
)]
pub fn eq_cnstr_assert(m: &mut ACM<'_>, c: EqCnstr) -> Res<()> {
    let c = simplify(m, c)?;
    if seq_eq(c.c_lhs(), c.c_rhs()) {
        return Ok(());
    }
    let c = orient(c);
    if tracing(m, CLS_AC_ASSERT.get()) {
        let d = eq_cnstr_denote_expr(m, &c)?;
        trace_m(m, CLS_AC_ASSERT.get(), m!(d))?;
    }
    if is_var(c.c_lhs()) {
        add_to_basis_after_simp(m, c)
    } else {
        add_to_queue(m, c)
    }
}

/// `processNewEq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    with_exprs(g, &a, &b, |m| {
        let ea = as_ac_expr(m, &a)?;
        let lhs = norm(m, &ea)?;
        let eb = as_ac_expr(m, &b)?;
        let rhs = norm(m, &eb)?;
        let h = EqCnstrProof::core(a.clone(), b.clone(), ea, eb);
        let c = mk_eq_cnstr(m, lhs, rhs, h)?;
        eq_cnstr_assert(m, c)
    })
}

/// `processNewDiseq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    with_exprs(g, &a, &b, |m| {
        let ea = as_ac_expr(m, &a)?;
        let lhs = norm(m, &ea)?;
        let eb = as_ac_expr(m, &b)?;
        let rhs = norm(m, &eb)?;
        let h = DiseqCnstrProof::core(a.clone(), b.clone(), ea, eb);
        diseq_cnstr_assert(m, DiseqCnstr::mk(lhs, rhs, h))
    })
}

/// `isQueueEmpty` (private).
fn is_queue_empty(m: &mut ACM<'_>) -> Res<bool> {
    Ok(slean_rt::containers::tree_map::raw::size(&queue_obj(&get_struct(m)?)) == 0)
}

/// `needCheck` (private).
fn need_check(m: &mut ACM<'_>) -> Res<bool> {
    if !is_queue_empty(m)? {
        return Ok(true);
    }
    Ok(get_struct(m)?.recheck())
}

/// `getNext?` (private): the queue's least constraint, removed.
fn get_next_q(m: &mut ACM<'_>) -> Res<Option<EqCnstr>> {
    // `(← getStruct).queue.min?`: the leftmost node (a fold for the first key was O(n) per step),
    // read in a block so that the erase below finds the queue exclusive
    let c = {
        let q = queue_obj(&get_struct(m)?);
        slean_rt::containers::tree_map::raw::min_key(&q).cloned()
    };
    let Some(c) = c else {
        return Ok(None);
    };
    let c = EqCnstr::from_obj(c);
    let c2 = c.clone();
    modify_struct_with(m, move |s| {
        let q =
            slean_rt::containers::tree_map::raw::erase(&eq_cnstr_compare, queue_obj(&s), c2.obj());
        s.with_queue(Value::from_obj(q))
    });
    inc_steps(goal(m))?;
    Ok(Some(c))
}

/// `checkDiseqs` (private).
fn check_diseqs(m: &mut ACM<'_>) -> Res<()> {
    let diseqs = PersistentArray::<DiseqCnstr>::cast_ref(get_struct(m)?.diseqs()).clone();
    modify_struct_with(m, |s| {
        s.with_diseqs(PersistentArray::<DiseqCnstr>::empty().into_obj())
    });
    let v: Vec<DiseqCnstr> = diseqs.foldl(Vec::new(), |mut v, c| {
        v.push(c.clone());
        v
    });
    for c in v {
        diseq_cnstr_assert(m, c)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(());
        }
    }
    Ok(())
}

/// `EqCnstr.simplifyRHS c`: the right-hand side normalized by the basis.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.EqCnstr.simplifyRHS", boxed)]
pub fn simplify_rhs(m: &mut ACM<'_>, c: EqCnstr) -> Res<EqCnstr> {
    let comm = is_commutative(m)?;
    let idempotent = is_idempotent(m)?;
    let neutral = has_neutral(m)?;
    let mut c = c;
    let mut progress = true;
    while progress {
        progress = false;
        inc_steps(goal(m))?;
        if check_max_steps(goal(m))? {
            return Ok(c);
        }
        if neutral && contains(c.c_rhs(), &Nat::small(0)) {
            let rhs = lac::erase0(c.c_rhs().clone());
            if !seq_eq(&rhs, c.c_rhs()) {
                let h = EqCnstrProof::erase0_rhs(c.clone());
                c = c.with_rhs(rhs).with_h(h);
                progress = true;
            }
        }
        if idempotent {
            let rhs = lac::erase_dup(c.c_rhs().clone());
            if !seq_eq(&rhs, c.c_rhs()) {
                let h = EqCnstrProof::erase_dup_rhs(c.clone());
                c = c.with_rhs(rhs).with_h(h);
                progress = true;
            }
        }
        if comm {
            if let Some((c2, r)) = find_simp_ac(m, c.c_rhs())? {
                c = simplify_side_with_ac(c, &c2, &r, false);
                progress = true;
            }
        } else if let Some((c2, r)) = find_simp_a(m, c.c_rhs())? {
            c = simplify_side_with_a(c, &c2, &r, false);
            progress = true;
        }
    }
    Ok(c)
}

/// `checkStruct` (private): the completion loop for the current operator.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.checkStruct", boxed, ret_repr = u8)]
pub fn check_struct(
    m: &mut ACM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::check_result::CheckResult> {
    use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
    if !need_check(m)? {
        return Ok(CheckResult::None);
    }
    if tracing(m, CLS_DEBUG_AC_CHECK.get()) {
        let op = get_struct(m)?.op().clone();
        trace_goal_m(m, CLS_DEBUG_AC_CHECK.get(), m!(op))?;
    }
    loop {
        crate::env::core_m_ops::check_system(
            crate::grind::handles::core(goal(m)),
            lean_obj::LString::new("ac"),
        )?;
        let Some(c) = get_next_q(m)? else { break };
        if tracing(m, CLS_DEBUG_AC_CHECK.get()) {
            let d = eq_cnstr_denote_expr(m, &c)?;
            trace_goal_m(m, CLS_DEBUG_AC_CHECK.get(), m!(d))?;
        }
        add_to_basis(m, c)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(CheckResult::Closed);
        }
        if check_max_steps(goal(m))? {
            return Ok(CheckResult::Progress);
        }
    }
    check_diseqs(m)?;
    modify_struct_with(m, |s| s.with_recheck(false));
    if propagate_eqs(m)? {
        return Ok(CheckResult::Propagated);
    }
    Ok(CheckResult::Progress)
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `norm`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.norm", boxed)]
pub fn entry_norm(m: &mut ACM<'_>, e: AcExpr) -> Res<Seq> {
    norm(m, &e)
}

#[allow(dead_code)]
fn _unused(_: LOption<Expr>) {}

fn check_result_of(n: u8) -> lean_types::lean::meta::tactic::grind::check_result::CheckResult {
    use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
    match n {
        0 => CheckResult::None,
        1 => CheckResult::Progress,
        2 => CheckResult::Propagated,
        _ => CheckResult::Closed,
    }
}

/// `check` (`AC/Eq.lean`): every operator's structure checked (under `profileitM "grind ac"`),
/// the invariants checked before and after (also when a check throws).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.check", boxed, ret_repr = u8)]
pub fn check(
    g: &mut GoalM<'_>,
) -> Res<lean_types::lean::meta::tactic::grind::check_result::CheckResult> {
    use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
    let r = crate::grind::handles::profileit_goal(g, "grind ac", |g| {
        if crate::grind::ac::util::check_max_steps(g)? {
            return Ok(lean_types::Boxed::new(CheckResult::None as u8));
        }
        let mut result = CheckResult::None;
        crate::grind::ac::inv::check_invariants(g)?;
        let body = (|| -> Res<CheckResult> {
            let n = {
                use lean_types::lean::meta::tactic::grind::ac::types::StateApi;
                crate::grind::ac::util::get_prime(g)?.structs().len()
            };
            for op_id in 0..n {
                let r = crate::grind::ac::util::run(g, Nat::small(op_id), check_struct)?;
                result = crate::grind::check_result::join(result, r);
                if crate::grind::goal_types::is_inconsistent(g)? {
                    return Ok(CheckResult::Closed);
                }
            }
            Ok(result)
        })();
        // `finally checkInvariants`.
        crate::grind::ac::inv::check_invariants(g)?;
        Ok(lean_types::Boxed::new(body? as u8))
    })?;
    Ok(check_result_of(r.get()))
}

/// `check'`: whether `check` did anything.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.check'", boxed)]
pub fn check_prime(g: &mut GoalM<'_>) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
    Ok(check(g)? != CheckResult::None)
}

/// `mkEqData e r`: `e`'s normal form `s` as the simplified constraint `s = s`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.mkEqData", boxed)]
pub fn mk_eq_data(
    m: &mut ACM<'_>,
    e: Expr,
    r: AcExpr,
) -> Res<lean_types::lean::meta::tactic::grind::ac::eq::EqData> {
    use lean_types::lean::meta::tactic::grind::ac::eq::{EqData, EqDataApi};
    let s = norm(m, &r)?;
    let c = mk_eq_cnstr(m, s.clone(), s.clone(), EqCnstrProof::refl(s))?;
    let c = simplify_rhs(m, c)?;
    Ok(EqData::mk(e, r, c))
}

/// `EqCnstr.compare`'s C entry signature (`AC/Types.lean`; `Ordering` as its constructor index).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.EqCnstr.compare", boxed, ret_repr = u8)]
pub fn entry_eq_cnstr_compare(c1: &EqCnstr, c2: &EqCnstr) -> u8 {
    match eq_cnstr_compare(c1.obj(), c2.obj()) {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// `withExprs`'s C entry signature (`k` a Lean `ACM Unit`).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.withExprs", boxed)]
pub fn entry_with_exprs(g: &mut GoalM<'_>, a: &Expr, b: &Expr, k: lean_obj::Obj) -> Res<()> {
    with_exprs(g, a, b, |m| {
        lean_obj::closure::Closure::cast_ref(&k)
            .call(m, vec![])
            .map(|_| ())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// A hash of a sequence agreeing with `BEq Seq` (structural), for `propagateEqs`'s map: Lean's
/// `Std.HashMap AC.Seq EqData` there is only looked up and extended, never iterated.
fn seq_hash(s: &Seq) -> u64 {
    use std::hash::{Hash, Hasher};
    fn hash_nat(x: &Nat, h: &mut impl Hasher) {
        match x.to_small() {
            Some(v) => v.hash(h),
            None => x.to_string().hash(h),
        }
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    let mut s = s.clone();
    loop {
        match s.view() {
            SeqView::Var { x } => {
                0u8.hash(&mut h);
                hash_nat(x, &mut h);
                return h.finish();
            }
            SeqView::Cons { x, s: rest } => {
                1u8.hash(&mut h);
                hash_nat(x, &mut h);
                s = rest.clone();
            }
        }
    }
}

type PropagateEqMap = std::collections::HashMap<
    u64,
    Vec<(Seq, lean_types::lean::meta::tactic::grind::ac::eq::EqData)>,
>;

/// `propagateEqs.process e r` (private): `e`'s normal form; a second term with the same normal
/// form gives the equality.
fn propagate_eqs_process(
    m: &mut ACM<'_>,
    map: &mut PropagateEqMap,
    propagated: &mut bool,
    e: Expr,
    r: AcExpr,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::ac::eq::EqDataApi;
    let d = mk_eq_data(m, e.clone(), r)?;
    let s = d.c().rhs().clone();
    if tracing(m, CLS_DEBUG_AC_EQ.get()) {
        let sd = seq_denote_expr(m, &s)?;
        trace_m(m, CLS_DEBUG_AC_EQ.get(), m!(e, ", s: ", sd))?;
    }
    let h = seq_hash(&s);
    let found = map
        .get(&h)
        .and_then(|v| {
            v.iter().find(|(k, _)| {
                ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<
                    crate::data::derive_rt::Rt,
                >(k, &s)
            })
        })
        .map(|(_, d2)| d2.clone());
    match found {
        Some(d2) => {
            if tracing(m, CLS_DEBUG_AC_EQ.get()) {
                let eqv = crate::grind::goal_types::is_eqv(goal(m), d.e(), d2.e())?;
                let eqv = if eqv { "true" } else { "false" };
                trace_m(
                    m,
                    CLS_DEBUG_AC_EQ.get(),
                    m!("found [", eqv, "]: ", d.e().clone(), ", ", d2.e().clone()),
                )?;
            }
            if !crate::grind::goal_types::is_eqv(goal(m), d.e(), d2.e())? {
                crate::grind::ac::proof::propagate_eq(
                    m,
                    d.e().clone(),
                    d2.e().clone(),
                    d.r(),
                    d2.r(),
                    d.c(),
                    d2.c(),
                )?;
                *propagated = true;
            }
        }
        None => map.entry(h).or_default().push((s, d)),
    }
    Ok(())
}

/// `propagateEqs` (private, `AC/Eq.lean`): equalities between the structure's terms whose normal
/// forms reach the same sequence; `true` when one was propagated. Stops at the step limit.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.propagateEqs",
    boxed
)]
pub fn propagate_eqs(m: &mut ACM<'_>) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(goal(m))? {
        return Ok(false);
    }
    let mut propagated = false;
    let mut map = PropagateEqMap::new();
    let vars = PersistentArray::<Expr>::cast_ref(get_struct(m)?.vars()).clone();
    for i in 0..PersistentArrayExt::size(&vars) {
        let Some(e) = vars.get(i).cloned() else { break };
        if check_max_steps(goal(m))? {
            return Ok(propagated);
        }
        let r = as_ac_expr(m, &e)?;
        propagate_eqs_process(m, &mut map, &mut propagated, e, r)?;
    }
    let entries = PersistentArray::<lean_types::Prod<Expr, AcExpr>>::cast_ref(
        get_struct(m)?.denote_entries(),
    )
    .clone();
    for i in 0..PersistentArrayExt::size(&entries) {
        let Some(p) = entries.get(i).cloned() else {
            break;
        };
        if check_max_steps(goal(m))? {
            return Ok(propagated);
        }
        use lean_types::ProdApi;
        propagate_eqs_process(
            m,
            &mut map,
            &mut propagated,
            p.fst().clone(),
            p.snd().clone(),
        )?;
    }
    Ok(propagated)
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_", module = "Lean.Meta.Tactic.Grind.AC.Eq")] pub c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_29();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_0 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_1 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_10 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_10" = {
        let x_1 = s("AC");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_11 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_12 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_12" = {
        let x_1 = s("Eq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_13 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_14 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_15 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_16 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_17 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_18 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_18" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_19 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_19" = {
        let x_1 = s("commandGen_cnstr_fns_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_2 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_20 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_20" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_19();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_18();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_21 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_21" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_22 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_22" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_21();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_23 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_23" = {
        let x_1 = s("gen_cnstr_fns ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_24 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_24" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_23();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_25 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_25" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_26 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_26" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_25();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_27 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_26();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_28 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_27();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_24();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_22();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_29 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_29" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_28();
        let x_2 = boxed(1022);
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_20();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_3 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_4 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_5 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_6 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_7 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_8 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_9 "_private.Lean.Meta.Tactic.Grind.AC.Eq.0.Lean.Meta.Grind.AC.commandGen_cnstr_fns_._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_eq_0_lean_meta_grind_ac_commandgen_cnstr_fns_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
