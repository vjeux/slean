//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/EPR/PolarityVisitor.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): a visitor of the atoms of EPR propositions and `Bool`
//! expressions with their polarity, each `(atom, polarity)` pair visited once.
//!
//! The visitor is generic over the caller's monad (`@[specialize]` in Lean): here over any
//! handle `M`, the callback taking it.

use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_rt::containers::HashSetExt;

use crate::meta::expr_match::safe::SpineRef;

type Res<T> = Result<T, Exception>;

crate::name! {
    BOOL = "Bool",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_NOT = "Bool.not",
    BOOL_AND = "Bool.and",
    BOOL_OR = "Bool.or",
    BOOL_XOR = "Bool.xor",
    BEQ_BEQ = "BEq.beq",
    COND = "cond",
    ITE = "ite",
    DECIDE = "Decidable.decide",
    TRUE = "True",
    FALSE = "False",
    NOT = "Not",
    AND = "And",
    OR = "Or",
    IFF = "Iff",
    EQ = "Eq",
}

/// `VisitState`: the `(e, polarity)` pairs visited so far, one set per polarity.
struct VisitState {
    seen: [HashSet<Expr>; 2],
}

impl VisitState {
    fn new() -> Self {
        VisitState {
            seen: [HashSet::empty(), HashSet::empty()],
        }
    }

    /// `VisitM.withCheckCache e polarity`: whether `(e, polarity)` is new (and now visited).
    fn check(&mut self, e: &Expr, polarity: bool) -> bool {
        let set = &mut self.seen[polarity as usize];
        if set.contains(e) {
            return false;
        }
        let s = std::mem::replace(set, HashSet::empty());
        *set = s.insert(e.clone());
        true
    }
}

/// Whether `e` is the constant `n` applied to no argument (`match_expr (meta := false)`).
fn is_const(sp: &SpineRef<'_>, n: &Name) -> bool {
    sp.app_of(n, 0).is_some()
}

/// `visitBool'.visitBoth p q polarity flip f`: a `Bool` constant on one side fixes the other
/// side's polarity; otherwise both sides are visited with both polarities.
fn visit_bool_both<M, F>(
    st: &mut VisitState,
    m: &mut M,
    p: &Expr,
    q: &Expr,
    polarity: bool,
    flip: bool,
    f: &mut F,
) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    let sp = SpineRef::of(p);
    if is_const(&sp, BOOL_TRUE.get()) {
        return visit_bool_core(st, m, q, polarity ^ flip, f);
    }
    if is_const(&sp, BOOL_FALSE.get()) {
        return visit_bool_core(st, m, q, !polarity ^ flip, f);
    }
    let sq = SpineRef::of(q);
    if is_const(&sq, BOOL_TRUE.get()) {
        return visit_bool_core(st, m, p, polarity ^ flip, f);
    }
    if is_const(&sq, BOOL_FALSE.get()) {
        return visit_bool_core(st, m, p, !polarity ^ flip, f);
    }
    visit_bool_core(st, m, p, true, f)?;
    visit_bool_core(st, m, p, false, f)?;
    visit_bool_core(st, m, q, true, f)?;
    visit_bool_core(st, m, q, false, f)
}

/// `visitProp'.visitBoth p q polarity flip f`: `visitBool'.visitBoth` on propositions (`True`
/// and `False`).
fn visit_prop_both<M, F>(
    st: &mut VisitState,
    m: &mut M,
    p: &Expr,
    q: &Expr,
    polarity: bool,
    flip: bool,
    f: &mut F,
) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    let sp = SpineRef::of(p);
    if is_const(&sp, TRUE.get()) {
        return visit_prop_core(st, m, q, polarity ^ flip, f);
    }
    if is_const(&sp, FALSE.get()) {
        return visit_prop_core(st, m, q, !polarity ^ flip, f);
    }
    let sq = SpineRef::of(q);
    if is_const(&sq, TRUE.get()) {
        return visit_prop_core(st, m, p, polarity ^ flip, f);
    }
    if is_const(&sq, FALSE.get()) {
        return visit_prop_core(st, m, p, !polarity ^ flip, f);
    }
    visit_prop_core(st, m, p, true, f)?;
    visit_prop_core(st, m, p, false, f)?;
    visit_prop_core(st, m, q, true, f)?;
    visit_prop_core(st, m, q, false, f)
}

/// `visitBool' e polarity f`: the atoms of the `Bool` expression `e` under polarity `polarity`.
fn visit_bool_core<M, F>(
    st: &mut VisitState,
    m: &mut M,
    e: &Expr,
    polarity: bool,
    f: &mut F,
) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    if !st.check(e, polarity) {
        return Ok(());
    }
    let sp = SpineRef::of(e);
    if is_const(&sp, BOOL_TRUE.get()) || is_const(&sp, BOOL_FALSE.get()) {
        return Ok(());
    }
    if let Some(a) = sp.app_of(BOOL_NOT.get(), 1) {
        return visit_bool_core(st, m, a[0], !polarity, f);
    }
    if let Some(a) = sp
        .app_of(BOOL_AND.get(), 2)
        .or_else(|| sp.app_of(BOOL_OR.get(), 2))
    {
        visit_bool_core(st, m, a[0], polarity, f)?;
        return visit_bool_core(st, m, a[1], polarity, f);
    }
    if let Some(a) = sp.app_of(BOOL_XOR.get(), 2) {
        return visit_bool_both(st, m, a[0], a[1], polarity, true, f);
    }
    if let Some(a) = sp.app_of(BEQ_BEQ.get(), 4) {
        if crate::meta::expr_match::safe::is_const_of(a[0], BOOL.get()) {
            return visit_bool_both(st, m, a[2], a[3], polarity, false, f);
        }
        return f(m, e, polarity);
    }
    if let Some(a) = sp.app_of(COND.get(), 4) {
        visit_bool_core(st, m, a[1], true, f)?;
        visit_bool_core(st, m, a[1], false, f)?;
        visit_bool_core(st, m, a[2], polarity, f)?;
        return visit_bool_core(st, m, a[3], polarity, f);
    }
    if let Some(a) = sp.app_of(ITE.get(), 5) {
        visit_prop_core(st, m, a[1], true, f)?;
        visit_prop_core(st, m, a[1], false, f)?;
        visit_bool_core(st, m, a[3], polarity, f)?;
        return visit_bool_core(st, m, a[4], polarity, f);
    }
    if let Some(a) = sp.app_of(DECIDE.get(), 2) {
        return visit_prop_core(st, m, a[0], polarity, f);
    }
    f(m, e, polarity)
}

/// `visitProp' e polarity f`: the atoms of the proposition `e` under polarity `polarity`.
fn visit_prop_core<M, F>(
    st: &mut VisitState,
    m: &mut M,
    e: &Expr,
    polarity: bool,
    f: &mut F,
) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    if !st.check(e, polarity) {
        return Ok(());
    }
    if let ExprView::ForallE {
        binder_type, body, ..
    } = e.view()
    {
        if crate::meta::imports::expr_has_loose_bvar(body, 0) {
            // `assert!`: the panic, then `default` (`pure ()`).
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Meta.Tactic.BVDecide.EPR.PolarityVisitor.0.Lean.Meta.Tactic.BVDecide.EPR.PolarityVisitor.visitProp' Lean.Meta.Tactic.BVDecide.EPR.PolarityVisitor:114:6: assertion violation: !body.hasLooseBVar 0\n      ",
            );
            return Ok(());
        }
        let (dom, body) = (binder_type.clone(), body.clone());
        visit_prop_core(st, m, &dom, !polarity, f)?;
        return visit_prop_core(st, m, &body, polarity, f);
    }
    let sp = SpineRef::of(e);
    if let Some(a) = sp.app_of(NOT.get(), 1) {
        return visit_prop_core(st, m, a[0], !polarity, f);
    }
    if let Some(a) = sp.app_of(AND.get(), 2).or_else(|| sp.app_of(OR.get(), 2)) {
        visit_prop_core(st, m, a[0], polarity, f)?;
        return visit_prop_core(st, m, a[1], polarity, f);
    }
    if let Some(a) = sp.app_of(IFF.get(), 2) {
        return visit_prop_both(st, m, a[0], a[1], polarity, false, f);
    }
    if let Some(a) = sp.app_of(EQ.get(), 3) {
        if crate::data::vocab::expr::is_prop(a[0]) {
            return visit_prop_both(st, m, a[1], a[2], polarity, false, f);
        }
        if crate::meta::expr_match::safe::is_const_of(a[0], BOOL.get()) {
            return visit_bool_both(st, m, a[1], a[2], polarity, false, f);
        }
        return f(m, e, polarity);
    }
    if let Some(a) = sp.app_of(COND.get(), 4) {
        visit_bool_core(st, m, a[1], true, f)?;
        visit_bool_core(st, m, a[1], false, f)?;
        visit_prop_core(st, m, a[2], polarity, f)?;
        return visit_prop_core(st, m, a[3], polarity, f);
    }
    if let Some(a) = sp.app_of(ITE.get(), 5) {
        visit_prop_core(st, m, a[1], true, f)?;
        visit_prop_core(st, m, a[1], false, f)?;
        visit_prop_core(st, m, a[3], polarity, f)?;
        return visit_prop_core(st, m, a[4], polarity, f);
    }
    f(m, e, polarity)
}

/// `PolarityVisitor.visitProp e f`: `f` at every atom of the EPR proposition `e`, with its
/// polarity, each `(atom, polarity)` pair once.
pub fn visit_prop<M, F>(m: &mut M, e: &Expr, mut f: F) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    visit_prop_core(&mut VisitState::new(), m, e, true, &mut f)
}

/// `PolarityVisitor.visitBool e f`: `f` at every atom of the `Bool` expression `e` (in
/// `bv_normalize` normal form), with its polarity, each `(atom, polarity)` pair once.
pub fn visit_bool<M, F>(m: &mut M, e: &Expr, mut f: F) -> Res<()>
where
    F: FnMut(&mut M, &Expr, bool) -> Res<()>,
{
    visit_bool_core(&mut VisitState::new(), m, e, true, &mut f)
}
