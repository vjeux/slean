<<<<<<< branch
//! Port of Lean v4.37.0's `src/Lean/Meta/KAbstract.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `kabstract`, abstracting the instances of a pattern
//! (up to reducible-free `isDefEq`) by a bound variable.
||||||| base
//! Port of Lean v4.36.0's `src/Lean/Meta/KAbstract.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `kabstract`, abstracting the instances of a pattern
//! (up to reducible-free `isDefEq`) by a bound variable.
=======
//! Port of Lean v4.36.0's `src/Lean/Meta/KAbstract.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): `kabstract`, abstracting the instances of a pattern (up to `isDefEq`) by a bound
//! variable. The native engine answers it in one question (`slean_meta_arena::rewrite::kabstract`,
//! spec 027 FR21).
>>>>>>> main

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::imports::MetaResult;
use lean_types::init::meta_types::Occurrences;

<<<<<<< branch
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::OccurrencesView;
use lean_types::lean::head_index::HeadIndex;

use crate::core::rt::views::*;

/// `occs.contains i`.
fn occs_contains(occs: &Occurrences, i: usize) -> bool {
    match occs.view() {
        OccurrencesView::All => true,
        OccurrencesView::Pos { idxs } => idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        OccurrencesView::Neg { idxs } => !idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        _ => unreachable!("Occurrences has three constructors"),
    }
}

/// The head of an expression, borrowed (`Expr.toHeadIndex` without the `HeadIndex` object).
#[derive(Clone, Copy)]
enum Head<'e> {
    Const(&'e lean_types::init::prelude::Name),
    Fvar(&'e lean_types::lean::expr::FVarId),
    Mvar(&'e lean_types::lean::expr::MVarId),
    Proj(&'e lean_types::init::prelude::Name, &'e Nat),
    Lit(&'e lean_types::lean::expr::Literal),
    Sort,
    Lam,
    Forall,
}

/// `a == b` by the type's `BEq` instance, the same object first.
fn beq<K: lean_obj::HashEq>(a: &lean_obj::Lean<K>, b: &lean_obj::Lean<K>) -> bool {
    a.as_obj().ptr_eq(b.as_obj()) || K::lean_beq(a.as_obj(), b.as_obj())
}

/// `(e.toHeadIndex, e.headNumArgs)` read in place: the head reached through applications'
/// functions, `let` bodies and metadata, with the number of applications on the way. `None`
/// when the walk reaches a bound variable (a `let` body's), where `toHeadIndex` instantiates
/// `let` values (`toHeadIndexSlow`).
fn head_of(e: &Expr) -> Option<(Head<'_>, usize)> {
    let mut e = e;
    let mut n = 0usize;
    loop {
        let h = match e.view() {
            ExprView::App { r#fn, .. } => {
                n += 1;
                e = r#fn;
                continue;
            }
            ExprView::LetE { body, .. } => {
                e = body;
                continue;
            }
            ExprView::Mdata { expr, .. } => {
                e = expr;
                continue;
            }
            ExprView::Const { decl_name, .. } => Head::Const(decl_name),
            ExprView::Fvar { fvar_id } => Head::Fvar(fvar_id),
            ExprView::Mvar { mvar_id } => Head::Mvar(mvar_id),
            ExprView::Proj { type_name, idx, .. } => Head::Proj(type_name, idx),
            ExprView::Lit { a0 } => Head::Lit(a0),
            ExprView::Sort { .. } => Head::Sort,
            ExprView::Lam { .. } => Head::Lam,
            ExprView::ForallE { .. } => Head::Forall,
            ExprView::Bvar { .. } => return None,
        };
        return Some((h, n));
    }
}

/// The derived `BEq HeadIndex` on two heads.
fn head_eq(a: Head<'_>, b: Head<'_>) -> bool {
    match (a, b) {
        (Head::Const(x), Head::Const(y)) => beq(x, y),
        (Head::Fvar(x), Head::Fvar(y)) => beq(x, y),
        (Head::Mvar(x), Head::Mvar(y)) => beq(x, y),
        (Head::Proj(s1, i1), Head::Proj(s2, i2)) => beq(s1, s2) && i1 == i2,
        (Head::Lit(x), Head::Lit(y)) => beq(x, y),
        (Head::Sort, Head::Sort) | (Head::Lam, Head::Lam) | (Head::Forall, Head::Forall) => true,
        _ => false,
    }
}

struct Abstracter<'a> {
    p: &'a Expr,
    /// `p`'s head and argument count, read in place (`None` when `head_of` gives up on `p`).
    p_head: Option<(Head<'a>, usize)>,
    p_head_idx: HeadIndex,
    p_num_args: Nat,
    occs: &'a Occurrences,
    /// The state's `Nat`: the next occurrence's index (from 1).
    next: usize,
    /// The state's `Std.HashSet Expr`: the subterms whose traversal found no match since the
    /// metavariable context last changed, not visited again. It does not depend on the offset,
    /// which only abstracts a match, and a candidate has no loose bound variables.
    clean: slean_leanobj::fx::FxHashSet<crate::meta_match::util::ExprKey>,
}

impl Abstracter<'_> {
    fn visit_children(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        Ok(match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.visit(m, r#fn, offset)?;
                let a = self.visit(m, arg, offset)?;
                e.update_app(f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(m, expr, offset)?;
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(m, r#struct, offset)?;
                e.update_proj(b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(m, r#type, offset)?;
                let v = self.visit(m, value, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_let(t, v, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_forall(d, b)
            }
            _ => e.clone(),
        })
    }

    /// `visit e offset`: an application, annotation, projection or binder whose traversal
    /// found no match is recorded, and not visited again.
    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        let cacheable = matches!(
            e.view(),
            ExprView::App { .. }
                | ExprView::Mdata { .. }
                | ExprView::Proj { .. }
                | ExprView::LetE { .. }
                | ExprView::Lam { .. }
                | ExprView::ForallE { .. }
        );
        if cacheable
            && self
                .clean
                .contains(&crate::meta_match::util::ExprKey(e.clone()))
        {
            return Ok(e.clone());
        }
        let i = self.next;
        let r = self.visit_node(m, e, offset)?;
        if cacheable && self.next == i {
            self.clean
                .insert(crate::meta_match::util::ExprKey(e.clone()));
        }
        Ok(r)
    }

    /// Whether `e` (without loose bound variables) has `p`'s head and argument count:
    /// `e.toHeadIndex == pHeadIdx && e.headNumArgs == pNumArgs`, read in place. One heartbeat, as
    /// the `HeadIndex` object it no longer allocates charged.
    fn head_test(&self, e: &Expr) -> bool {
        slean_leanobj::abi::add_heartbeats(1);
        if let Some((ph, pn)) = self.p_head
            && let Some((h, n)) = head_of(e)
        {
            return n == pn && head_eq(h, ph);
        }
        let hi = crate::core::head_index::to_head_index(e.clone());
        ::lean_types::lean::head_index::lean_inst_beq_head_index_beq::<crate::data::derive_rt::Rt>(
            &hi,
            &self.p_head_idx,
        ) && crate::core::head_index::head_num_args(e) == self.p_num_args
    }

    fn visit_node(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        if e.loose_bvar_range() > 0 {
            return self.visit_children(m, e, offset);
        }
        if !self.head_test(e) {
            return self.visit_children(m, e, offset);
        }
        let mctx = m.mctx();
        if m.is_def_eq(e.clone(), self.p.clone())? {
            let i = self.next;
            self.next += 1;
            if occs_contains(self.occs, i) {
                // The metavariable context changed: no traversal is known match-free anymore.
                self.clean.clear();
                Ok(Expr::bvar(Nat::small(offset as usize)))
            } else {
                m.set_mctx(mctx);
                self.visit_children(m, e, offset)
            }
        } else {
            self.visit_children(m, e, offset)
        }
    }
}

/// `kabstract e p occs`.
||||||| base
// Used up to v4.36 only (the ports below are held on v4.37).
use crate::meta::basic::MetaOps;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::OccurrencesView;
use lean_types::lean::head_index::HeadIndex;

use crate::core::rt::views::*;

/// `occs.contains i`.
fn occs_contains(occs: &Occurrences, i: usize) -> bool {
    match occs.view() {
        OccurrencesView::All => true,
        OccurrencesView::Pos { idxs } => idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        OccurrencesView::Neg { idxs } => !idxs.iter().any(|n| n.to_u64() == Some(i as u64)),
        _ => unreachable!("Occurrences has three constructors"),
    }
}

/// The head of an expression, borrowed (`Expr.toHeadIndex` without the `HeadIndex` object).
#[derive(Clone, Copy)]
enum Head<'e> {
    Const(&'e lean_types::init::prelude::Name),
    Fvar(&'e lean_types::lean::expr::FVarId),
    Mvar(&'e lean_types::lean::expr::MVarId),
    Proj(&'e lean_types::init::prelude::Name, &'e Nat),
    Lit(&'e lean_types::lean::expr::Literal),
    Sort,
    Lam,
    Forall,
}

/// `a == b` by the type's `BEq` instance, the same object first.
fn beq<K: lean_obj::HashEq>(a: &lean_obj::Lean<K>, b: &lean_obj::Lean<K>) -> bool {
    a.as_obj().ptr_eq(b.as_obj()) || K::lean_beq(a.as_obj(), b.as_obj())
}

/// `(e.toHeadIndex, e.headNumArgs)` read in place: the head reached through applications'
/// functions, `let` bodies and metadata, with the number of applications on the way. `None`
/// when the walk reaches a bound variable (a `let` body's), where `toHeadIndex` instantiates
/// `let` values (`toHeadIndexSlow`).
fn head_of(e: &Expr) -> Option<(Head<'_>, usize)> {
    let mut e = e;
    let mut n = 0usize;
    loop {
        let h = match e.view() {
            ExprView::App { r#fn, .. } => {
                n += 1;
                e = r#fn;
                continue;
            }
            ExprView::LetE { body, .. } => {
                e = body;
                continue;
            }
            ExprView::Mdata { expr, .. } => {
                e = expr;
                continue;
            }
            ExprView::Const { decl_name, .. } => Head::Const(decl_name),
            ExprView::Fvar { fvar_id } => Head::Fvar(fvar_id),
            ExprView::Mvar { mvar_id } => Head::Mvar(mvar_id),
            ExprView::Proj { type_name, idx, .. } => Head::Proj(type_name, idx),
            ExprView::Lit { a0 } => Head::Lit(a0),
            ExprView::Sort { .. } => Head::Sort,
            ExprView::Lam { .. } => Head::Lam,
            ExprView::ForallE { .. } => Head::Forall,
            ExprView::Bvar { .. } => return None,
        };
        return Some((h, n));
    }
}

/// The derived `BEq HeadIndex` on two heads.
fn head_eq(a: Head<'_>, b: Head<'_>) -> bool {
    match (a, b) {
        (Head::Const(x), Head::Const(y)) => beq(x, y),
        (Head::Fvar(x), Head::Fvar(y)) => beq(x, y),
        (Head::Mvar(x), Head::Mvar(y)) => beq(x, y),
        (Head::Proj(s1, i1), Head::Proj(s2, i2)) => beq(s1, s2) && i1 == i2,
        (Head::Lit(x), Head::Lit(y)) => beq(x, y),
        (Head::Sort, Head::Sort) | (Head::Lam, Head::Lam) | (Head::Forall, Head::Forall) => true,
        _ => false,
    }
}

struct Abstracter<'a> {
    p: &'a Expr,
    /// `p`'s head and argument count, read in place (`None` when `head_of` gives up on `p`).
    p_head: Option<(Head<'a>, usize)>,
    p_head_idx: HeadIndex,
    p_num_args: Nat,
    occs: &'a Occurrences,
    /// The `StateRefT Nat`: the next occurrence's index (from 1).
    next: usize,
    /// How many subterms have passed the head test so far (each then runs `isDefEq`).
    candidates: u64,
    /// Shared subterms of `e` whose visit met no candidate, by address, with the heartbeats the
    /// visit counted. Such a visit runs no `isDefEq`, changes no state and returns the subterm
    /// itself (every `update*` gets its own children back), so visiting the subterm again (Lean
    /// re-walks every occurrence of a shared subterm) returns it at once and charges the same
    /// heartbeats. The subterms are `e`'s, alive for the whole call.
    clean: slean_leanobj::fx::FxHashMap<usize, u64>,
}

impl Abstracter<'_> {
    fn visit_children(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        Ok(match e.view() {
            ExprView::App { r#fn, arg } => {
                let f = self.visit(m, r#fn, offset)?;
                let a = self.visit(m, arg, offset)?;
                e.update_app(f, a)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.visit(m, expr, offset)?;
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.visit(m, r#struct, offset)?;
                e.update_proj(b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.visit(m, r#type, offset)?;
                let v = self.visit(m, value, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_let(t, v, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.visit(m, binder_type, offset)?;
                let b = self.visit(m, body, offset + 1)?;
                e.update_forall(d, b)
            }
            _ => e.clone(),
        })
    }

    /// `visit e offset`, skipping the shared subterms already visited without a candidate.
    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        if e.obj().is_likely_unshared() {
            return self.visit_node(m, e, offset);
        }
        if let Some(&cost) = self.clean.get(&e.obj().addr()) {
            slean_leanobj::abi::add_heartbeats(cost);
            return Ok(e.clone());
        }
        let (candidates, h0) = (self.candidates, slean_leanobj::abi::heartbeats());
        let r = self.visit_node(m, e, offset)?;
        if self.candidates == candidates {
            let cost = slean_leanobj::abi::heartbeats().saturating_sub(h0);
            self.clean.insert(e.obj().addr(), cost);
        }
        Ok(r)
    }

    /// Whether `e` (without loose bound variables) has `p`'s head and argument count:
    /// `e.toHeadIndex == pHeadIdx && e.headNumArgs == pNumArgs`, read in place. One heartbeat, as
    /// the `HeadIndex` object it no longer allocates charged.
    fn head_test(&self, e: &Expr) -> bool {
        slean_leanobj::abi::add_heartbeats(1);
        if let Some((ph, pn)) = self.p_head
            && let Some((h, n)) = head_of(e)
        {
            return n == pn && head_eq(h, ph);
        }
        let hi = crate::core::head_index::to_head_index(e.clone());
        ::lean_types::lean::head_index::lean_inst_beq_head_index_beq::<crate::data::derive_rt::Rt>(
            &hi,
            &self.p_head_idx,
        ) && crate::core::head_index::head_num_args(e) == self.p_num_args
    }

    fn visit_node(&mut self, m: &mut MetaM<'_>, e: &Expr, offset: u32) -> MetaResult<Expr> {
        if e.loose_bvar_range() > 0 {
            return self.visit_children(m, e, offset);
        }
        if !self.head_test(e) {
            return self.visit_children(m, e, offset);
        }
        self.candidates += 1;
        let mctx = m.mctx();
        if m.is_def_eq(e.clone(), self.p.clone())? {
            let i = self.next;
            self.next += 1;
            if occs_contains(self.occs, i) {
                Ok(Expr::bvar(Nat::small(offset as usize)))
            } else {
                m.set_mctx(mctx);
                self.visit_children(m, e, offset)
            }
        } else {
            self.visit_children(m, e, offset)
        }
    }
}

/// `kabstract e p occs`.
=======
/// `kabstract e p occs`. A question the native engine declines (none is known: spec 027 FR21,
/// DIFFERENCES.md) is an error naming why.
>>>>>>> main
pub fn kabstract(m: &mut MetaM<'_>, e: &Expr, p: &Expr, occs: &Occurrences) -> MetaResult<Expr> {
<<<<<<< branch
    {
        let e = m.instantiate_mvars(e.clone());
        if p.is_fvar() && matches!(occs.view(), OccurrencesView::All) {
            return Ok(slean_leanobj::abstract_::abstract_(
                &e,
                &LArray::from_vec(vec![p.clone()]),
            ));
        }
        let mut a = Abstracter {
            p,
            p_head: head_of(p),
            p_head_idx: crate::core::head_index::to_head_index(p.clone()),
            p_num_args: crate::core::head_index::head_num_args(p),
            occs,
            next: 1,
            clean: Default::default(),
        };
        a.visit(m, &e, 0)
||||||| base
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    {
        let e = m.instantiate_mvars(e.clone());
        if p.is_fvar() && matches!(occs.view(), OccurrencesView::All) {
            return Ok(slean_leanobj::abstract_::abstract_(
                &e,
                &LArray::from_vec(vec![p.clone()]),
            ));
        }
        let mut a = Abstracter {
            p,
            p_head: head_of(p),
            p_head_idx: crate::core::head_index::to_head_index(p.clone()),
            p_num_args: crate::core::head_index::head_num_args(p),
            occs,
            next: 1,
            candidates: 0,
            clean: slean_leanobj::fx::FxHashMap::default(),
        };
        a.visit(m, &e, 0)
=======
    // Held on v4.37 (its Lean source changed there): Rust callers reach the compiled original.
    match crate::meta::arena::kabstract(m, e, p, occs)? {
        Ok(r) => Ok(r),
        Err(why) => crate::meta::synth_instance::throw_error(
            m,
            crate::m!("the native kabstract declined: ", why),
        ),
>>>>>>> main
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.kabstract`.
    #[lean_obj::lean_export("Lean.Meta.kabstract", boxed)]
    pub fn kabstract(m: &mut MetaM<'_>, e: Expr, p: Expr, occs: Occurrences) -> MetaResult<Expr> {
        super::kabstract(m, &e, &p, &occs)
    }
}
