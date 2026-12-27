//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Eq.lean` (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the AC
//! solver's completion procedure. Equalities and disequalities are normalized, simplified by the basis, oriented, superposed (with the AC,
//! A and idempotent rules), queued by `EqCnstr.compare`, and moved to the basis; `check` runs it per operator and propagates the equalities
//! it finds. The constraints and the rules that make one of another are the engine's ([`slean_meta_arena::grind::ac`]); they stand in the
//! goal's state as [`super::store`] says.

use super::store::{Diseqn, Eqn, Given, denote_seq};
use super::util::{
    change, check_max_steps, get_struct, get_term_op_ids, inc_steps, modify_struct_with, read,
    run as acm_run,
};
use crate::grind::handles::{self, Res, panic_goal};
use crate::m;
use lean_obj::{Nat, Value};
use lean_types::List;
use lean_types::init::grind::ac::Expr as AcExpr;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi as _};
use lean_types::lean::meta::tactic::grind::ac::types::Struct;
use lean_types::lean::meta::tactic::grind::check_result::CheckResult;
use lean_types::monad::{ACM, GoalM};
use lean_types::prelude::*;
use slean_base::ac::Seq;
use slean_base::hash::table::FxHashMap;
use slean_base::number::Natural;
use slean_base::sync::Arc;
use slean_init::tactics::init::grind::ac::block_of;
use slean_meta_arena::grind::ac::beats;
use slean_meta_arena::grind::ac::cnstr::{
    self, Cnstr, DiseqCnstr, EqCnstr, EqWhy, Why, erase_dup, erase0, find, rewrite, rewrite_both,
};
use slean_meta_arena::grind::shared::shared;
use slean_rt::containers::{PersistentArrayExt as _, PersistentHashMapExt as _};
use std::cmp::Ordering;

names! {
    CLS_DEBUG_AC_SIMPLIFY = "grind.debug.ac.simplify";
    CLS_DEBUG_AC_SIMP = "grind.debug.ac.simp";
    CLS_AC_ASSERT = "grind.ac.assert";
    CLS_DEBUG_AC_QUEUE = "grind.debug.ac.queue";
    CLS_DEBUG_AC_SUPERPOSE = "grind.debug.ac.superpose";
    CLS_AC_BASIS = "grind.ac.basis";
    CLS_DEBUG_AC_CHECK = "grind.debug.ac.check";
    CLS_DEBUG_AC_EQ = "grind.debug.ac.eq";
    EQ = "Eq";
    NE = "Ne";
}

const MODULE: &str = "Lean.Meta.Tactic.Grind.AC.Eq";

fn goal<'b, 'a>(m: &'b mut ACM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

/// `trace[cls] msg`, the message made of the operator only where it's shown.
fn say(
    m: &mut ACM<'_>,
    cls: &Name,
    msg: impl FnOnce(&Struct) -> lean_types::lean::message::MessageData,
) -> Res<()> {
    if !handles::is_tracing_enabled(goal(m), cls) {
        return Ok(());
    }
    let msg = msg(&get_struct(m)?);
    handles::trace(goal(m), cls, |_| Ok(msg))
}

/// What a step takes in Lean, `n` heartbeats.
fn charge(n: usize) {
    slean_leanobj::abi::add_heartbeats(slean_meta_arena::beats::charged(n as u64));
}

/// What the operator is, which doesn't change while its constraints do.
#[derive(Clone, Copy)]
struct Op {
    commutative: bool,
    idempotent: bool,
    neutral: bool,
}

fn op(m: &mut ACM<'_>) -> Res<Op> {
    let st = get_struct(m)?;
    Ok(Op {
        commutative: st.comm_inst_q().get().is_some(),
        idempotent: st.idempotent_inst_q().get().is_some(),
        neutral: st.neutral_inst_q().get().is_some(),
    })
}

/// `withExprs a b k`: `k` for each operator both terms belong to.
fn with_exprs(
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
fn as_ac_expr(m: &mut ACM<'_>, e: &Expr) -> Res<AcExpr> {
    let st = get_struct(m)?;
    let key = ExprPtr::mk(e.clone());
    let denote = PersistentHashMap::<ExprPtr, AcExpr>::cast_ref(st.denote());
    if let Some(e2) = denote.find(&key) {
        return Ok(e2.clone());
    }
    let x = PersistentHashMap::<ExprPtr, Nat>::cast_ref(st.var_map()).find(&key);
    let none = || crate::data::panic::option_get_bang_none(Nat::small(0));
    Ok(AcExpr::var(x.cloned().unwrap_or_else(none)))
}

/// `norm e`: `e`'s sequence, without neutral elements and sorted as the operator allows.
fn norm(op: Op, e: &AcExpr) -> Seq {
    let all = block_of(e);
    let kept = if op.neutral { all.erase0() } else { all };
    charge(beats::norm(kept.length(), op.commutative));
    if op.commutative { kept.sort() } else { kept }
}

/// The two kinds of constraint, as they're shown.
trait Kind: Cnstr<Given> {
    /// `c.denoteExpr`
    fn denote(&self, st: &Struct) -> Expr;
}

fn denote_rel(st: &Struct, rel: &Name, sides: [&Seq; 2]) -> Expr {
    let [l, r] = sides.map(|s| denote_seq(st, s));
    let head = Expr::r#const(rel.clone(), List::from_vec(vec![st.u().clone()]));
    [st.r#type().clone(), l, r]
        .into_iter()
        .fold(head, Expr::app)
}

impl Kind for EqCnstr<Given> {
    fn denote(&self, st: &Struct) -> Expr {
        denote_rel(st, EQ.get(), self.sides())
    }
}

impl Kind for DiseqCnstr<Given> {
    fn denote(&self, st: &Struct) -> Expr {
        denote_rel(st, NE.get(), self.sides())
    }
}

/// `c.cleanup`
fn cleanup<C: Kind>(op: Op, c: Arc<C>) -> Arc<C> {
    let c = if op.idempotent { erase_dup(c) } else { c };
    if op.neutral { erase0(c) } else { c }
}

fn basis(m: &mut ACM<'_>) -> Res<Arc<Vec<Eqn>>> {
    read(m, |s| Arc::clone(s.basis()))
}

/// `s.findSimpAC?` and `s.findSimpA?`: the first equation of the basis whose left side is in `s`, and where.
fn find_in(op: Op, basis: &[Eqn], s: &Seq) -> Option<(Eqn, cnstr::At)> {
    let at = |by: &Eqn| Some((Arc::clone(by), find(by, s, op.commutative)?));
    basis.iter().find_map(at)
}

/// `c.simplify`: `simplifyAC` and `simplifyA`, which say what they do under different names.
fn simplify<C: Kind>(m: &mut ACM<'_>, op: Op, c: Arc<C>) -> Res<Arc<C>> {
    let mut c = cleanup(op, c);
    loop {
        inc_steps(goal(m))?;
        if op.commutative {
            say(m, CLS_DEBUG_AC_SIMP.get(), |st| m!(c.denote(st)))?;
        }
        if check_max_steps(goal(m))? {
            return Ok(c);
        }
        charge(beats::SIMPLIFY);
        let basis = basis(m)?;
        let [l, r] = c.sides();
        let found = find_in(op, &basis, l).map(|f| (f, true));
        let found = found.or_else(|| find_in(op, &basis, r).map(|f| (f, false)));
        let Some(((by, at), lhs)) = found else {
            match op.commutative {
                true => say(m, CLS_DEBUG_AC_SIMP.get(), |st| m!("done: ", c.denote(st)))?,
                false => say(m, CLS_DEBUG_AC_SIMPLIFY.get(), |st| m!(c.denote(st)))?,
            }
            return Ok(c);
        };
        c = rewrite(&c, &by, at, lhs);
        charge(beats::REWRITE + c.sides().iter().map(|s| s.length()).sum::<usize>());
        c = cleanup(op, c);
    }
}

/// `DiseqCnstr.assert c` (private).
fn assert_diseq(m: &mut ACM<'_>, op: Op, c: Diseqn) -> Res<()> {
    let c = if op.idempotent { erase_dup(c) } else { c };
    let c = simplify(m, op, c)?;
    say(m, CLS_AC_ASSERT.get(), |st| m!(c.denote(st)))?;
    if c.lhs == c.rhs {
        return super::proof::set_unsat(m, &c);
    }
    change(m, |s| s.add_diseq(c));
    Ok(())
}

/// `mkEqCnstr lhs rhs h` (private): a constraint with the next id.
fn mk_eq_cnstr(m: &mut ACM<'_>, lhs: Seq, rhs: Seq, why: EqWhy<Given>) -> Res<Eqn> {
    let id = Natural::from(get_struct(m)?.next_id());
    modify_struct_with(m, |s| {
        let n = s.next_id().add(&Nat::small(1));
        s.with_next_id(n)
    });
    charge(beats::EQ_CNSTR);
    Ok(shared(EqCnstr { lhs, rhs, why, id }))
}

/// `c.orient` (private): the larger side on the left.
fn orient(c: Eqn) -> Eqn {
    if c.rhs.compare(&c.lhs) != Ordering::Greater {
        return c;
    }
    let (lhs, rhs, id) = (c.rhs.clone(), c.lhs.clone(), c.id.clone());
    let why = EqWhy::Swap(c);
    shared(EqCnstr { lhs, rhs, why, id })
}

/// `c.addToQueue` (private).
fn add_to_queue(m: &mut ACM<'_>, c: Eqn) -> Res<()> {
    say(m, CLS_DEBUG_AC_QUEUE.get(), |st| m!(c.denote(st)))?;
    let n = change(m, |s| {
        s.enqueue(c);
        s.queue_len()
    });
    charge(beats::queued(n.unwrap_or(0)));
    Ok(())
}

/// An `assert!` of `EqCnstr.superposeWithAC` and `EqCnstr.superposeA`.
fn assert_(m: &mut ACM<'_>, of: &str, at: &str, text: &str, ok: bool) -> Res<()> {
    if ok {
        return Ok(());
    }
    let what = format!("assertion violation: {text}");
    panic_in(m, of, at, &what)
}

fn panic_in<T>(m: &mut ACM<'_>, of: &str, at: &str, what: &str) -> Res<T> {
    let function = format!("_private.{MODULE}.0.Lean.Meta.Grind.AC.EqCnstr.superpose{of}");
    panic_goal(
        goal(m),
        &format!("PANIC at {function} {MODULE}:{at}: {what}"),
    )
}

fn is_debug_enabled(m: &mut ACM<'_>) -> Res<bool> {
    crate::grind::types_misc::is_debug_enabled(goal(m).inner_mut())
}

/// `c₁.superposeWithAC` (private).
fn superpose_with_ac(m: &mut ACM<'_>, c1: &Eqn) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    for c2 in basis(m)?.iter() {
        let (l1, l2) = (&c1.lhs, &c2.lhs);
        let shares = l1.shares_var(l2);
        say(m, CLS_DEBUG_AC_SUPERPOSE.get(), |st| {
            let (d1, d2) = (denote_seq(st, l1), denote_seq(st, l2));
            m!("[", shares.to_string(), "]: ", d1, ", ", d2)
        })?;
        if !shares {
            continue;
        }
        assert_(m, "WithAC", "230:6", "lhs₁ != lhs₂\n      ", l1 != l2)?;
        let Some([r1, c, r2]) = l1.superpose_ac(l2) else {
            return panic_in(m, "WithAC", "231:55", "unreachable code has been reached");
        };
        if is_debug_enabled(m)? {
            let (a, b) = (*l1 == r1.union(&c), *l2 == r2.union(&c));
            assert_(m, "WithAC", "233:8", "lhs₁ == r₁.union c\n        ", a)?;
            assert_(m, "WithAC", "234:8", "lhs₂ == r₂.union c\n      ", b)?;
        }
        let (lhs, rhs) = (c1.rhs.union(&r2), c2.rhs.union(&r1));
        charge(beats::superposed(lhs.length() + rhs.length()));
        let why = EqWhy::SuperposeAc([r1, c, r2], Arc::clone(c1), Arc::clone(c2));
        let c = mk_eq_cnstr(m, lhs, rhs, why)?;
        add_to_queue(m, c)?;
    }
    Ok(())
}

/// `c₁.superposeA c₂` (private).
fn superpose_a(m: &mut ACM<'_>, c1: &Eqn, c2: &Eqn) -> Res<()> {
    let (l1, l2) = (&c1.lhs, &c2.lhs);
    assert_(m, "A", "241:2", "lhs₁ != lhs₂\n  ", l1 != l2)?;
    let Some([p, c, s]) = l1.superpose(l2) else {
        return Ok(());
    };
    if is_debug_enabled(m)? {
        let (a, b) = (*l1 == p.concat(&c), *l2 == c.concat(&s));
        assert_(m, "A", "244:6", "lhs₁ == p ++ c\n      ", a)?;
        assert_(m, "A", "245:6", "lhs₂ == c ++ s\n    ", b)?;
    }
    let (lhs, rhs) = (c1.rhs.concat(&s), p.concat(&c2.rhs));
    charge(beats::superposed(lhs.length() + rhs.length()));
    let why = EqWhy::Superpose([p, c, s], Arc::clone(c1), Arc::clone(c2));
    let c = mk_eq_cnstr(m, lhs, rhs, why)?;
    add_to_queue(m, c)
}

/// `c₁.superposeWithA` (private).
fn superpose_with_a(m: &mut ACM<'_>, c1: &Eqn) -> Res<()> {
    if check_max_steps(goal(m))? {
        return Ok(());
    }
    for c2 in basis(m)?.iter() {
        if c1.lhs.shares_var(&c2.lhs) {
            superpose_a(m, c1, c2)?;
            superpose_a(m, c2, c1)?;
        }
    }
    Ok(())
}

/// `c.addToQueue'` (private).
fn add_to_queue_prime(m: &mut ACM<'_>, op: Op, c: Eqn) -> Res<()> {
    let c = match op.neutral && c.rhs.has_neutral() {
        true => erase0(c),
        false => c,
    };
    add_to_queue(m, c)
}

/// `c.superposeACIdempotent` (private).
fn superpose_ac_idempotent(m: &mut ACM<'_>, op: Op, c: &Eqn) -> Res<()> {
    for x in c.lhs.numbers() {
        let x = Seq::var(&x);
        if !c.rhs.contains(&x) {
            let rhs = c.rhs.insert(&x);
            let why = EqWhy::SuperposeAcIdempotent(x, Arc::clone(c));
            let c = mk_eq_cnstr(m, c.lhs.clone(), rhs, why)?;
            add_to_queue_prime(m, op, c)?;
        }
    }
    Ok(())
}

/// `c.superposeAIdempotent` (private).
fn superpose_a_idempotent(m: &mut ACM<'_>, op: Op, c: &Eqn) -> Res<()> {
    let x = c.lhs.first();
    if c.rhs.first() != x {
        let rhs = x.concat(&c.rhs);
        let why = EqWhy::SuperposeHeadIdempotent(x, Arc::clone(c));
        let c = mk_eq_cnstr(m, c.lhs.clone(), rhs, why)?;
        add_to_queue_prime(m, op, c)?;
    }
    let x = c.lhs.last();
    if c.rhs.last() != x {
        let rhs = c.rhs.concat(&x);
        let why = EqWhy::SuperposeTailIdempotent(x, Arc::clone(c));
        let c = mk_eq_cnstr(m, c.lhs.clone(), rhs, why)?;
        add_to_queue_prime(m, op, c)?;
    }
    Ok(())
}

/// `c.superposeWith` (private).
fn superpose_with(m: &mut ACM<'_>, op: Op, c: &Eqn) -> Res<()> {
    if c.lhs.is_var() {
        return Ok(());
    }
    match op.commutative {
        true => superpose_with_ac(m, c)?,
        false => superpose_with_a(m, c)?,
    }
    match op.commutative {
        _ if !op.idempotent => Ok(()),
        true => superpose_ac_idempotent(m, op, c),
        false => superpose_a_idempotent(m, op, c),
    }
}

/// `c.simplifyBasis` (private): the equations of the basis that `c` simplifies go to the queue again.
fn simplify_basis(m: &mut ACM<'_>, op: Op, c: &Eqn) -> Res<()> {
    let mut kept = Vec::new();
    for c1 in basis(m)?.iter() {
        inc_steps(goal(m))?;
        charge(beats::SIMPLIFY_ONE);
        let Some(c2) = rewrite_both(c1, c, op.commutative) else {
            kept.push(Arc::clone(c1));
            continue;
        };
        say(m, CLS_DEBUG_AC_SIMP.get(), |st| {
            let (d1, d, d2) = (c1.denote(st), c.denote(st), c2.denote(st));
            m!(d1, " using ", d, " := ", d2)
        })?;
        add_to_queue(m, c2)?;
    }
    change(m, |s| s.set_basis(kept));
    Ok(())
}

/// `c.addToBasisAfterSimp` (private), with `addToBasisCore`.
fn add_to_basis_after_simp(m: &mut ACM<'_>, op: Op, c: Eqn) -> Res<()> {
    simplify_basis(m, op, &c)?;
    superpose_with(m, op, &c)?;
    say(m, CLS_AC_BASIS.get(), |st| {
        m!(denote_seq(st, &c.lhs), " ↝ ", denote_seq(st, &c.rhs))
    })?;
    change(m, |s| {
        // `addSorted`
        let is_place = |c2: &Eqn| c.lhs.length() <= c2.lhs.length();
        let at = s.basis().iter().position(is_place);
        let mut basis = s.basis().to_vec();
        let at = at.unwrap_or(basis.len());
        charge(beats::based(at));
        basis.insert(at, c);
        s.set_basis(basis);
    });
    modify_struct_with(m, |s| s.with_recheck(true));
    Ok(())
}

/// `c.addToBasis` (private).
fn add_to_basis(m: &mut ACM<'_>, op: Op, c: Eqn) -> Res<()> {
    let c = simplify(m, op, c)?;
    match c.lhs == c.rhs {
        true => Ok(()),
        false => add_to_basis_after_simp(m, op, orient(c)),
    }
}

/// `EqCnstr.assert c` (private).
fn assert_eq_(m: &mut ACM<'_>, op: Op, c: Eqn) -> Res<()> {
    let c = simplify(m, op, c)?;
    if c.lhs == c.rhs {
        return Ok(());
    }
    let c = orient(c);
    say(m, CLS_AC_ASSERT.get(), |st| m!(c.denote(st)))?;
    match c.lhs.is_var() {
        true => add_to_basis_after_simp(m, op, c),
        false => add_to_queue(m, c),
    }
}

/// The operator, and the two sides of a new fact about `a` and `b`.
fn given(m: &mut ACM<'_>, a: &Expr, b: &Expr) -> Res<(Op, [Seq; 2], Given)> {
    let op = op(m)?;
    let ea = as_ac_expr(m, a)?;
    let lhs = norm(op, &ea);
    let eb = as_ac_expr(m, b)?;
    let rhs = norm(op, &eb);
    let (a, b) = (a.clone(), b.clone());
    Ok((op, [lhs, rhs], Given { a, b, ea, eb }))
}

/// `processNewEq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.processNewEq", boxed)]
pub fn process_new_eq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    with_exprs(g, &a, &b, |m| {
        let (op, [lhs, rhs], given) = given(m, &a, &b)?;
        let c = mk_eq_cnstr(m, lhs, rhs, EqWhy::Common(Why::Given(given)))?;
        assert_eq_(m, op, c)
    })
}

/// `processNewDiseq a b`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.processNewDiseq", boxed)]
pub fn process_new_diseq(g: &mut GoalM<'_>, a: Expr, b: Expr) -> Res<()> {
    with_exprs(g, &a, &b, |m| {
        let (op, [lhs, rhs], given) = given(m, &a, &b)?;
        let why = Why::Given(given);
        assert_diseq(m, op, shared(DiseqCnstr { lhs, rhs, why }))
    })
}

/// `checkDiseqs` (private).
fn check_diseqs(m: &mut ACM<'_>, op: Op) -> Res<()> {
    let diseqs = change(m, |s| s.take_diseqs()).unwrap_or_default();
    for c in diseqs.iter() {
        assert_diseq(m, op, Arc::clone(c))?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(());
        }
    }
    Ok(())
}

/// `c.simplifyRHS`: the right side normalized by the basis.
fn simplify_rhs(m: &mut ACM<'_>, op: Op, mut c: Eqn) -> Res<Eqn> {
    let with = |c: &Eqn, rhs: Seq, why: fn(Eqn) -> EqWhy<Given>| {
        let (lhs, id, why) = (c.lhs.clone(), c.id.clone(), why(Arc::clone(c)));
        shared(EqCnstr { lhs, rhs, why, id })
    };
    let mut progress = true;
    while progress {
        progress = false;
        inc_steps(goal(m))?;
        if check_max_steps(goal(m))? {
            return Ok(c);
        }
        charge(beats::SIMPLIFY_RHS);
        if op.neutral && c.rhs.has_neutral() {
            let rhs = c.rhs.erase0();
            if rhs != c.rhs {
                c = with(&c, rhs, EqWhy::Erase0Rhs);
                progress = true;
            }
        }
        if op.idempotent {
            let rhs = c.rhs.erase_dup();
            if rhs != c.rhs {
                c = with(&c, rhs, EqWhy::EraseDupRhs);
                progress = true;
            }
        }
        if let Some((by, at)) = find_in(op, &basis(m)?, &c.rhs) {
            c = rewrite(&c, &by, at, false);
            progress = true;
        }
    }
    Ok(c)
}

/// `EqData`: a term, what the operator is applied to in it, and its normal form, the right side of a constraint.
struct EqData {
    e: Expr,
    r: AcExpr,
    c: Eqn,
}

/// `propagateEqs` (private): equalities between the operator's terms whose normal forms are the same sequence; whether one was propagated.
/// Stops at the step limit.
fn propagate_eqs(m: &mut ACM<'_>, op: Op) -> Res<bool> {
    if crate::grind::goal_types::is_inconsistent(goal(m))? {
        return Ok(false);
    }
    // (Lean's map there is looked up and extended alone, so its order is nobody's)
    let (mut propagated, mut map) = (false, FxHashMap::default());
    let mut process = |m: &mut ACM<'_>, e: Expr, r: AcExpr| -> Res<()> {
        // `mkEqData e r`
        let s = norm(op, &r);
        let c = mk_eq_cnstr(m, s.clone(), s.clone(), EqWhy::Refl(s))?;
        let c = simplify_rhs(m, op, c)?;
        let s = c.rhs.clone();
        say(m, CLS_DEBUG_AC_EQ.get(), |st| {
            m!(e.clone(), ", s: ", denote_seq(st, &s))
        })?;
        let d = EqData { e, r, c };
        let Some(d2) = map.get(&s) else {
            map.insert(s, d);
            return Ok(());
        };
        let d2: &EqData = d2;
        let is_eqv = crate::grind::goal_types::is_eqv(goal(m), &d.e, &d2.e)?;
        say(m, CLS_DEBUG_AC_EQ.get(), |_| {
            let (e, e2) = (d.e.clone(), d2.e.clone());
            m!("found [", is_eqv.to_string(), "]: ", e, ", ", e2)
        })?;
        if !is_eqv {
            super::proof::propagate_eq(m, [&d.e, &d2.e], [&d.r, &d2.r], [&d.c, &d2.c])?;
            propagated = true;
        }
        Ok(())
    };
    let mut entries: Vec<(Expr, Option<AcExpr>)> = Vec::new();
    let st = get_struct(m)?;
    let vars = PersistentArray::<Expr>::cast_ref(st.vars());
    entries.extend(vars.elems().into_iter().map(|e| (e, None)));
    let denoted = PersistentArray::<lean_types::Prod<Expr, AcExpr>>::cast_ref(st.denote_entries());
    let denoted = denoted.elems().into_iter();
    entries.extend(denoted.map(|p| (p.fst().clone(), Some(p.snd().clone()))));
    drop(st);
    for (e, r) in entries {
        if check_max_steps(goal(m))? {
            break;
        }
        let r = match r {
            Some(r) => r,
            None => as_ac_expr(m, &e)?,
        };
        process(m, e, r)?;
    }
    Ok(propagated)
}

/// `checkStruct` (private): the completion for the current operator.
fn check_struct(m: &mut ACM<'_>) -> Res<CheckResult> {
    // `needCheck`
    if read(m, |s| s.queue_len())? == 0 && !get_struct(m)?.recheck() {
        return Ok(CheckResult::None);
    }
    let trace_goal = |m: &mut ACM<'_>, c: Option<&Eqn>| -> Res<()> {
        let cls = CLS_DEBUG_AC_CHECK.get();
        if !handles::is_tracing_enabled(goal(m), cls) {
            return Ok(());
        }
        let st = get_struct(m)?;
        let e = c.map_or_else(|| st.op().clone(), |c| c.denote(&st));
        handles::trace_goal(goal(m), cls, |_| Ok(m!(e)))
    };
    let op = op(m)?;
    trace_goal(m, None)?;
    loop {
        let name = lean_obj::LString::new("ac");
        crate::env::core_m_ops::check_system(handles::core(goal(m)), name)?;
        // `getNext?`
        let Some(c) = change(m, |s| s.next()).flatten() else {
            break;
        };
        charge(beats::next(read(m, |s| s.queue_len())?));
        inc_steps(goal(m))?;
        trace_goal(m, Some(&c))?;
        add_to_basis(m, op, c)?;
        if crate::grind::goal_types::is_inconsistent(goal(m))? {
            return Ok(CheckResult::Closed);
        }
        if check_max_steps(goal(m))? {
            return Ok(CheckResult::Progress);
        }
    }
    check_diseqs(m, op)?;
    modify_struct_with(m, |s| s.with_recheck(false));
    Ok(match propagate_eqs(m, op)? {
        true => CheckResult::Propagated,
        false => CheckResult::Progress,
    })
}

/// `check` (`AC/Eq.lean`): every operator's struct checked (under `profileitM "grind ac"`),
/// the invariants checked before and after (also when a check throws).
#[lean_obj::lean_export("Lean.Meta.Grind.AC.check", boxed, ret_repr = u8)]
pub fn check(g: &mut GoalM<'_>) -> Res<CheckResult> {
    let r = handles::profileit_goal(g, "grind ac", |g| {
        if check_max_steps(g)? {
            return Ok(lean_types::Boxed::new(CheckResult::None as u8));
        }
        let mut result = CheckResult::None;
        super::inv::check_invariants(g)?;
        let body = (|| -> Res<CheckResult> {
            let n = {
                use lean_types::lean::meta::tactic::grind::ac::types::StateApi as _;
                super::util::get_prime(g)?.structs().len()
            };
            for op_id in 0..n {
                let r = acm_run(g, Nat::small(op_id), check_struct)?;
                result = crate::grind::check_result::join(result, r);
                if crate::grind::goal_types::is_inconsistent(g)? {
                    return Ok(CheckResult::Closed);
                }
            }
            Ok(result)
        })();
        // `finally checkInvariants`.
        super::inv::check_invariants(g)?;
        Ok(lean_types::Boxed::new(body? as u8))
    })?;
    Ok(match r.get() {
        0 => CheckResult::None,
        1 => CheckResult::Progress,
        2 => CheckResult::Propagated,
        _ => CheckResult::Closed,
    })
}

/// `check'`: whether `check` did anything.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.check'", boxed)]
pub fn check_prime(g: &mut GoalM<'_>) -> Res<bool> {
    Ok(check(g)? != CheckResult::None)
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
