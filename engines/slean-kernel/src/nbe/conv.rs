//! Definitional equality of values. Follows Lean 4's `is_def_eq_core` (lean4
//! `src/kernel/type_checker.cpp`, v4.38.0) step by step (spec 014 FR83): quick checks, `whnf_core`,
//! proof irrelevance, lazy delta reduction by definitional height, then congruence, eta, structure
//! eta and unit-like types.

use slean_term::decl::*;
use slean_term::*;

use super::eval::Reads;
use super::value::*;
use super::{Stranger, Vk};
use crate::error::{R, reject};

enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

/// Lean's `compare` on reducibility hints: negative unfolds the left side.
fn compare_hints(h1: ReducibilityHints, h2: ReducibilityHints) -> i32 {
    use ReducibilityHints::*;
    match (h1, h2) {
        (Regular(a), Regular(b)) => {
            if a == b {
                0
            } else if a > b {
                -1
            } else {
                1
            }
        }
        (Opaque, Opaque) | (Abbrev, Abbrev) => 0,
        (Opaque, _) => 1,
        (_, Opaque) => -1,
        (Abbrev, _) => -1,
        (_, Abbrev) => 1,
    }
}

#[inline]
fn pair(a: V, b: V) -> (u32, u32) {
    if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) }
}

/// What [`Vk::delta_info`] says of the two sides of a lazy delta run (spec 014 FR73), each kept
/// while its side is the same value: a step unfolds one side (or both), and the other's head was
/// looked up again at every step, and the unfolded one's again by its unfolding.
#[derive(Clone, Copy)]
struct Sides<'a> {
    left: Side<'a>,
    right: Side<'a>,
}

/// A side of a lazy delta run and what [`Vk::delta_info`] says of it ([`Sides`]).
type Side<'a> = (V, Option<(&'a ConstantInfo, ReducibilityHints)>);

impl Sides<'_> {
    fn new() -> Self {
        Sides {
            left: (V::NONE, None),
            right: (V::NONE, None),
        }
    }
}

/// What is left of a side of a comparison of binders ([`Vk::def_eq_binding_open`]), under the variables
/// opened so far.
#[derive(Clone)]
enum Under {
    /// A closure's term, its environment and its universe substitution.
    Term(ExprId, EnvId, Sub),
    /// The type of a lambda ([`Tag::PiTyped`]) or an expansion ([`Tag::Expansion`]), and what its binders'
    /// variables stand for.
    Type(V, Box<super::bind::Bound>),
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// Definitional equality.
    #[inline(always)]
    pub(super) fn def_eq(&mut self, t: V, s: V) -> R<bool> {
        self.one_more()?;
        self.def_eq_inside(t, s, 0)
    }

    /// [`Vk::def_eq`], the comparison inside `more` other calls of Lean's ([`Vk::check_app_v`]).
    #[inline(always)]
    pub(super) fn def_eq_inside(&mut self, t: V, s: V, more: u32) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        let (kt, ks) = (self.key(t)?, self.key(s)?);
        if kt == ks {
            return Ok(true);
        }
        stat!(self.def_eqs);
        if self.equal_before(kt, ks) {
            return Ok(true);
        }
        self.inside(more, |k| k.def_eq_miss(t, s, (kt, ks)))
    }

    /// Whether the terms of the keys `kt` and `ks` were found equal: Lean's `succeeded_before`
    /// (`quick_is_def_eq`), which answers either way round and in every mode.
    #[inline(always)]
    fn equal_before(&self, kt: V, ks: V) -> bool {
        self.deq_memo.contains_key(&pair(kt, ks))
    }

    /// [`Vk::def_eq`] of two values of the keys `kt` and `ks`, neither identical nor found equal
    /// before: the comparison, out of line, so that the callers' code keeps only the identity and memo tests.
    #[inline(never)]
    fn def_eq_miss(&mut self, t: V, s: V, (kt, ks): (V, V)) -> R<bool> {
        stat!(self.def_eq_misses);
        self.guard()?;
        self.tick()?;
        let r = self.def_eq_core_in(t, s, true)?;
        // As Lean's `is_def_eq`, which calls `cache_success` in every mode, and remembers nothing of two
        // that differ: a part of them may be found equal later, the other way round (spec 014 FR83).
        if r {
            self.deq_memo.insert(pair(kt, ks), ());
        }
        Ok(r)
    }

    /// Lean's `quick_is_def_eq`: the same term (`t == s`), a pair found equal before, or the two
    /// sides' shapes.
    fn quick(&mut self, t: V, s: V) -> R<Option<bool>> {
        let (kt, ks) = (self.key(t)?, self.key(s)?);
        if kt == ks || self.equal_before(kt, ks) {
            return Ok(Some(true));
        }
        self.quick_shapes(t, s)
    }

    /// [`Vk::quick`] past its identity and memo tests: two closures, two sorts, two literals or two
    /// terms with metadata around them.
    fn quick_shapes(&mut self, t: V, s: V) -> R<Option<bool>> {
        // Applications go to lazy delta and to `def_eq_app`, two closures to `def_eq_binding`.
        let (nt, ns) = (self.node(t), self.node(s));
        let binder = |g: Tag| matches!(g, Tag::Pi | Tag::PiTyped);
        let lam = |g: Tag| matches!(g, Tag::Lam | Tag::Expansion);
        let lit = |g: Tag| matches!(g, Tag::Nat | Tag::NatBig | Tag::Str | Tag::Bytes);
        Ok(match (nt.tag, ns.tag) {
            (a, b) if lam(a) && lam(b) => Some(self.def_eq_binding(t, s)?),
            (a, b) if binder(a) && binder(b) => Some(self.def_eq_binding(t, s)?),
            (Tag::Sort, Tag::Sort) => Some(self.level_equiv(LevelId(nt.a), LevelId(ns.a))),
            (a, b) if lit(a) && lit(b) => Some(false),
            (Tag::MData, Tag::MData) => Some(self.def_eq(V::of_field(nt.c), V::of_field(ns.c))?),
            // Two metavariables: Lean's `quick_is_def_eq` has no answer.
            (Tag::FVar, Tag::FVar)
                if !self.strangers.is_empty()
                    && [t, s].map(|x| self.stranger(x)) == [Some(Stranger::MetaVar); 2] =>
            {
                return reject("'unreachable' code was reached");
            }
            _ => None,
        })
    }

    /// Both sides are lambdas, or both are `Pi`s: domains, then bodies under a shared
    /// free variable. While both bodies are binders of the same kind, the closures are walked
    /// as chains of terms (spec 014 DEC-6): a value is made only for the bodies the walk
    /// stops at.
    fn def_eq_binding(&mut self, t: V, s: V) -> R<bool> {
        // (Lean's loop ends with a call: for two domains that differ, or for the bodies.)
        self.one_more()?;
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = self.def_eq_binding_open(t, s, &mut opened);
        // Locals close in the reverse order of their opening (the scope is a stack), on an
        // error too: one left open made the binding around it close another, and stayed in
        // scope (a debug build's check that locals close in order failed on the Mathlib export).
        for x in opened.into_iter().rev() {
            self.close(x);
        }
        r
    }

    /// [`Vk::def_eq_binding`], with the locals it opens in `opened`: Lean's loop (type_checker.cpp,
    /// v4.38.0, lines 785 to 811), and at its end the two bodies as any two terms.
    fn def_eq_binding_open(
        &mut self,
        t: V,
        s: V,
        opened: &mut smallvec::SmallVec<[V; 8]>,
    ) -> R<bool> {
        let kind = if matches!(self.tag(t), Tag::Lam | Tag::Expansion) {
            ExprKind::Lam
        } else {
            ExprKind::Pi
        };
        let (mut t, mut s) = (self.under(t), self.under(s));
        loop {
            let (dt, ds) = (self.under_dom(&mut t)?, self.under_dom(&mut s)?);
            if dt != ds && !self.def_eq(dt, ds)? {
                return Ok(false);
            }
            let x = if self.under_reads(&t, opened)? || self.under_reads(&s, opened)? {
                let x = self.open_local(ds, V::NONE);
                self.name_after(x, &s);
                opened.push(x);
                x
            } else {
                self.w.unread
            };
            let more = self.under_next(&mut t, x, kind)?;
            if !(self.under_next(&mut s, x, kind)? && more) {
                break;
            }
        }
        let (t, s) = (self.under_value(t)?, self.under_value(s)?);
        // (two binders that the environment has there: Lean's loop goes on)
        let same = [t, s].map(|v| match self.tag(v) {
            Tag::Lam | Tag::Expansion => kind == ExprKind::Lam,
            Tag::Pi | Tag::PiTyped => kind == ExprKind::Pi,
            _ => false,
        });
        self.in_the_same_call(same == [true; 2], |k| k.def_eq(t, s))
    }

    /// The binder value `v` as a side of a comparison of binders.
    fn under(&self, v: V) -> Under {
        let n = self.node(v);
        if matches!(n.tag, Tag::PiTyped | Tag::Expansion) {
            Under::Type(v, Box::default())
        } else {
            Under::Term(ExprId(n.a), EnvId::of_field(n.b), Sub(n.c))
        }
    }

    /// The domain of a side's binder, under the variables opened so far.
    fn under_dom(&mut self, u: &mut Under) -> R<V> {
        match u {
            Under::Term(e, env, sub) => {
                let d = self.ex(*e).binder_type();
                self.eval(d, *env, *sub)
            }
            Under::Type(p, b) => {
                let d = V::of_field(self.node(*p).d);
                self.replace(d, b)
            }
        }
    }

    /// Whether what is under a side's binder names its variable, or one of the variables `opened` for the
    /// binders around it: what Lean's loop opens a local for.
    ///
    /// A term is only asked for its own variable and whether it names any other, which may be no
    /// binder's of these: the check is made again when an exception's local context depends on it
    /// ([`Vk::holes_off`]).
    fn under_reads(&mut self, u: &Under, opened: &[V]) -> R<bool> {
        let own = match u {
            Under::Term(e, ..) => {
                let b = self.ex(*e).binder_body();
                let n = self.ex(b);
                match self.reads_binder_quickly(b, &n) {
                    Reads::Maybe if self.holes_off => self.reads_binder(b, &n),
                    reads => reads != Reads::No,
                }
            }
            Under::Type(p, _) => !V::of_field(self.node(*p).b).is_none(),
        };
        // A variable of no binder is one too (`has_loose_bvars`), older than these.
        let mut names: smallvec::SmallVec<[V; 8]> = self.loose_vars().collect();
        names.extend_from_slice(opened);
        if own || names.is_empty() {
            return Ok(own);
        }
        if !self.holes_off {
            return Ok(false);
        }
        let x = self.w.unread;
        let mut under = u.clone();
        self.under_next(&mut under, x, ExprKind::Lam)?;
        let v = self.under_value(under)?;
        self.names_any(v, &names)
    }

    /// Gives the local `x` the name and the binder info of a side's binder.
    fn name_after(&mut self, x: V, u: &Under) {
        let binder = match u {
            Under::Term(e, ..) => *e,
            Under::Type(p, _) => ExprId(self.node(*p).a),
        };
        self.note_binder(x, binder);
    }

    /// Goes under a side's binder, whose variable is `x`: whether what is there is a binder of the
    /// kind `kind` too.
    fn under_next(&mut self, u: &mut Under, x: V, kind: ExprKind) -> R<bool> {
        match u {
            Under::Term(e, env, _) => {
                *env = self.push(*env, x)?;
                *e = self.ex(*e).binder_body();
                Ok(self.ex(*e).kind() == kind)
            }
            Under::Type(p, b) => {
                let n = self.node(*p);
                b.bind(V::of_field(n.b), x);
                *p = V::of_field(n.c);
                let (is, term) = match self.tag(*p) {
                    Tag::PiTyped => (ExprKind::Pi, false),
                    Tag::Pi => (ExprKind::Pi, true),
                    Tag::Expansion => (ExprKind::Lam, false),
                    Tag::Lam => (ExprKind::Lam, true),
                    _ => return Ok(false),
                };
                if is == kind && term {
                    let v = self.replace(*p, b)?;
                    *u = self.under(v);
                }
                Ok(is == kind)
            }
        }
    }

    /// What is left of a side, as a value.
    fn under_value(&mut self, u: Under) -> R<V> {
        match u {
            Under::Term(e, env, sub) => self.eval(e, env, sub),
            Under::Type(p, mut b) => self.replace(p, &mut b),
        }
    }

    fn def_eq_core(&mut self, t: V, s: V) -> R<bool> {
        self.def_eq_core_in(t, s, false)
    }

    /// [`Vk::def_eq_core`]; `missed`: the two values are not identical and the memo of
    /// definitional equality was asked of them ([`Vk::def_eq_miss`]), which is not asked again.
    fn def_eq_core_in(&mut self, t: V, s: V, missed: bool) -> R<bool> {
        self.nested(|k| k.def_eq_core_steps(t, s, missed))
    }

    #[inline(always)]
    fn def_eq_core_steps(&mut self, t: V, s: V, missed: bool) -> R<bool> {
        let q = if missed {
            self.quick_shapes(t, s)?
        } else {
            self.quick(t, s)?
        };
        if let Some(r) = q {
            return Ok(r);
        }
        // `Bool.true` without universe levels: a constant of that name with levels is another
        // value (spec 014 FR20).
        if (!self.open(t) || self.eager) && self.is_const0(s, self.names.bool_true) {
            if self.debug {
                self.debug_ctx.push("bool-true");
            }
            let w = self.whnf(t)?;
            if self.debug {
                self.debug_ctx.pop();
            }
            if self.is_const0(w, self.names.bool_true) {
                return Ok(true);
            }
        }
        if let Some(r) = self.def_eq_unreduced(t, s)? {
            return Ok(r);
        }
        // Without unfolding the structure of a projection (Lean's `cheap_proj`).
        let mut t_n = super::dbg_scope!(self, "whnf_core1", self.whnf_core_cheap(t))?;
        let mut s_n = self.whnf_core_cheap(s)?;
        if (t_n != t || s_n != s)
            && let Some(r) = self.quick(t_n, s_n)?
        {
            return Ok(r);
        }
        if let Some(r) = self.def_eq_reduced(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.lazy_delta(&mut t_n, &mut s_n)? {
            return Ok(r);
        }
        let (nt, ns) = (self.node(t_n), self.node(s_n));
        if nt.tag == Tag::Const
            && ns.tag == Tag::Const
            && nt.a == ns.a
            && self.levels_equiv(LevelsId(nt.b), LevelsId(ns.b))
        {
            return Ok(true);
        }
        if nt.tag == Tag::FVar && ns.tag == Tag::FVar && nt.a == ns.a {
            return Ok(true);
        }
        if nt.tag == Tag::Proj
            && ns.tag == Tag::Proj
            && nt.a == ns.a
            && nt.b == ns.b
            && self.lazy_delta_proj(V::of_field(nt.c), V::of_field(ns.c), NameId(nt.a), nt.b)?
        {
            return Ok(true);
        }
        let t_nn = super::dbg_scope!(self, "whnf_core2", self.whnf_core(t_n))?;
        let s_nn = self.whnf_core(s_n)?;
        if self.key(t_nn)? != self.key(t_n)? || self.key(s_nn)? != self.key(s_n)? {
            return self.def_eq_core(t_nn, s_nn);
        }
        if self.def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {
            return Ok(true);
        }
        if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {
            return Ok(true);
        }
        self.unit_like(t_n, s_n)
    }

    /// Whether a value is certainly not a proof, found where Lean's `is_def_eq_proof_irrel` finds it by
    /// inferring its type and that type's without reducing anything, so that skipping them leaves
    /// nothing out: a sort or a literal; an application of a constant whose type, past its arguments,
    /// is a sort as it is written (a type); or one whose type's head is a constant of a sort above
    /// `Prop` so written (data); or a local of such a type. (A Pi is not one: inferring its sort may
    /// reduce its domain's type, which a later comparison sees.)
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn statically_not_proof(&self, v: V) -> bool {
        match self.tag(v) {
            Tag::Sort | Tag::Nat | Tag::NatBig | Tag::Str | Tag::Bytes => true,
            Tag::Const | Tag::App => {
                let Some((c, _, k)) = self.const_head(v) else {
                    return false;
                };
                let Some(d) = self.decl(c) else {
                    return false;
                };
                let Some(ty) = self.strip_pis(d.cval().ty, k) else {
                    return false;
                };
                if self.ex(ty).kind() == ExprKind::Sort {
                    return true;
                }
                self.type_of_data(ty)
            }
            Tag::FVar => {
                let ty = self.lctx[self.node(v).a as usize].ty;
                if ty.is_none() {
                    return false;
                }
                match self.tag(ty) {
                    Tag::Sort => true,
                    Tag::Const | Tag::App => self.const_head(ty).is_some_and(|(c, _, k)| {
                        self.decl(c).is_some_and(|d| {
                            self.strip_pis(d.cval().ty, k)
                                .is_some_and(|s| self.positive_sort(s))
                        })
                    }),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Whether term `ty` is an application of a constant whose type, past its arguments,
    /// is a sort above `Prop` (so a value of type `ty` is data, not a proof).
    fn type_of_data(&self, ty: ExprId) -> bool {
        let mut h = ty;
        let mut k = 0u32;
        while let Shape::App(f, _) = self.ex(h).shape() {
            h = f;
            k += 1;
        }
        let Shape::Const(n, _) = self.ex(h).shape() else {
            return false;
        };
        self.decl(n).is_some_and(|d| {
            self.strip_pis(d.cval().ty, k)
                .is_some_and(|s| self.positive_sort(s))
        })
    }

    /// Term `ty` past `k` Pi binders, if it has them.
    fn strip_pis(&self, mut ty: ExprId, k: u32) -> Option<ExprId> {
        for _ in 0..k {
            let Shape::Pi(_, b) = self.ex(ty).shape() else {
                return None;
            };
            ty = b;
        }
        Some(ty)
    }

    /// Whether term `s` is a sort whose level is never zero.
    fn positive_sort(&self, s: ExprId) -> bool {
        let Shape::Sort(l) = self.ex(s).shape() else {
            return false;
        };
        self.positive_level(l)
    }

    fn positive_level(&self, l: LevelId) -> bool {
        match self.st.level_view(l) {
            LevelView::Succ(_) => true,
            LevelView::Max(a, b) => self.positive_level(a) || self.positive_level(b),
            LevelView::IMax(_, b) => self.positive_level(b),
            _ => false,
        }
    }

    pub(super) fn proof_irrel(&mut self, t: V, s: V) -> R<Option<bool>> {
        // A query's terms are checked by none before it is asked: Lean's kernel can refuse one here.
        // (Lean infers the type here, by a call inside another: where there is no room for them, it's asked.)
        let room = self.deep.saturating_add(2) <= self.deepest;
        if !self.query && room && self.statically_not_proof(t) {
            return Ok(None);
        }
        let tt = super::dbg_scope!(self, "proof-irrel", self.type_of(t))?;
        if !self.is_prop(tt)? {
            return Ok(None);
        }
        let st = self.type_of(s)?;
        Ok(Some(self.def_eq(tt, st)?))
    }

    fn is_nat_zero(&self, v: V) -> bool {
        v == self.w.nat_zero || self.nat_small(v) == Some(0)
    }

    fn nat_pred(&mut self, v: V) -> Option<V> {
        let n = self.node(v);
        match n.tag {
            Tag::Nat => {
                let x = u64::from(n.a) | (u64::from(n.b) << 32);
                (x > 0).then(|| self.mk_nat_small(x - 1))
            }
            Tag::NatBig => {
                let x = self.big(n.a) - Natural::ONE;
                Some(self.mk_nat(x))
            }
            Tag::App if n.c == 1 && V::of_field(n.a) == self.w.nat_succ => Some(self.arg(v, 0)),
            _ => None,
        }
    }

    /// Lean's `is_def_eq_offset`: two zeros, or two successors by their predecessors.
    fn def_eq_offset(&mut self, t: V, s: V) -> R<Option<bool>> {
        // `Nat.zero` and `Nat.succ` are literals' constructors only for the built-in `Nat` (spec
        // 014 FR20).
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(self.builtins().nat.then_some(true));
        }
        // spec 014 FR59: both sides' predecessors only when both have one (Lean's
        // `is_def_eq_offset` tests both first): a literal's is a value made for nothing otherwise.
        if !(self.is_nat_offset(t) && self.is_nat_offset(s)) || !self.builtins().nat {
            return Ok(None);
        }
        let (Some(a), Some(b)) = (self.nat_pred(t), self.nat_pred(s)) else {
            return Ok(None);
        };
        Ok(Some(self.def_eq_core(a, b)?))
    }

    /// Whether [`Vk::nat_pred`] of `v` is a value: a literal past zero, or `Nat.succ` applied.
    #[inline]
    fn is_nat_offset(&self, v: V) -> bool {
        let n = self.node(v);
        match n.tag {
            Tag::Nat => n.a != 0 || n.b != 0,
            Tag::NatBig => true,
            Tag::App => n.c == 1 && V::of_field(n.a) == self.w.nat_succ,
            _ => false,
        }
    }

    /// Lean's `try_unfold_proj_app`: a projection, bare or applied, reduced with its structure in
    /// `whnf`.
    fn unfold_proj_app(&mut self, v: V) -> R<Option<V>> {
        if self.tag(self.head(v).0) != Tag::Proj {
            return Ok(None);
        }
        let n = self.whnf_core(v)?;
        Ok((self.key(n)? != self.key(v)?).then_some(n))
    }

    /// `v`, whose head's declaration is `d` ([`Vk::delta_info`]), unfolded and in `whnf_core`'s cheap
    /// form.
    fn unfold_whnf_core(&mut self, v: V, d: &'a ConstantInfo) -> R<V> {
        match self.unfold_with(v, Some(d))? {
            Some(u) => super::dbg_scope!(self, "lazy-unfold", self.whnf_core_cheap(u)),
            None => reject("internal error: a delta head that does not unfold"),
        }
    }

    /// [`Vk::delta_info`] of `v`, the side `side` of a lazy delta run holds now ([`Sides`]).
    #[inline]
    fn side_delta(
        &self,
        side: &mut Side<'a>,
        v: V,
    ) -> Option<(&'a ConstantInfo, ReducibilityHints)> {
        if side.0 != v {
            *side = (v, self.delta_info(v));
        }
        side.1
    }

    /// Lean's `lazy_delta_reduction_step`: one side unfolds, or both.
    fn lazy_delta_step(&mut self, t_n: &mut V, s_n: &mut V, sides: &mut Sides<'a>) -> R<Status> {
        if self.debug {
            self.debug_pairs.push((*t_n, *s_n));
        }
        let r = self.lazy_delta_step_in(t_n, s_n, sides);
        if self.debug {
            self.debug_pairs.pop();
        }
        r
    }

    fn lazy_delta_step_in(&mut self, t_n: &mut V, s_n: &mut V, sides: &mut Sides<'a>) -> R<Status> {
        if crate::trace_delta() {
            let h = |c: &Self, v: V| {
                let (hd, k) = c.head(v);
                let n = c.node(hd);
                let name = if n.tag == Tag::Const {
                    c.name_str(NameId(n.a))
                } else {
                    format!("{:?}", n.tag)
                };
                format!("{name} {k}")
            };
            let hint = |c: &Self, v: V| c.delta_info(v).map(|(_, h)| format!("{h:?}"));
            slean_base::eprintln!(
                "delta {} =?= {} [{:?} {:?}] #{} #{}",
                h(self, *t_n),
                h(self, *s_n),
                hint(self, *t_n),
                hint(self, *s_n),
                t_n.0,
                s_n.0
            );
            if slean_base::debug("trace-pp") {
                slean_base::eprintln!("    {}\n    {}", self.pp(*t_n, 6), self.pp(*s_n, 6));
            }
        }
        let it = self.side_delta(&mut sides.left, *t_n);
        let is = self.side_delta(&mut sides.right, *s_n);
        match (it, is) {
            (None, None) => return Ok(Status::Unknown),
            // A projection on the side that does not unfold is reduced before the other unfolds.
            (Some((dt, _)), None) => {
                if let Some(s2) = self.unfold_proj_app(*s_n)? {
                    *s_n = s2;
                } else {
                    *t_n = self.unfold_whnf_core(*t_n, dt)?;
                }
            }
            (None, Some((ds, _))) => {
                if let Some(t2) = self.unfold_proj_app(*t_n)? {
                    *t_n = t2;
                } else {
                    *s_n = self.unfold_whnf_core(*s_n, ds)?;
                }
            }
            (Some((dt, ht)), Some((ds, hs))) => match compare_hints(ht, hs) {
                ..0 => *t_n = self.unfold_whnf_core(*t_n, dt)?,
                1.. => *s_n = self.unfold_whnf_core(*s_n, ds)?,
                0 => {
                    if matches!(ht, ReducibilityHints::Regular(_))
                        && self.equal_by_arguments(*t_n, *s_n)?
                    {
                        return Ok(Status::Equal);
                    }
                    *t_n = self.unfold_whnf_core(*t_n, dt)?;
                    *s_n = self.unfold_whnf_core(*s_n, ds)?;
                }
            },
        }
        Ok(match self.quick(*t_n, *s_n)? {
            Some(true) => Status::Equal,
            Some(false) => Status::Diff,
            None => Status::Continue,
        })
    }

    /// Whether `t` and `s` apply one definition to equal arguments, asked before both unfold: a pair
    /// whose arguments differ is remembered, as in Lean (`failed_before`, `cache_failure`).
    fn equal_by_arguments(&mut self, t: V, s: V) -> R<bool> {
        let (Some((ct, lt, kt)), Some((cs, ls, ks))) = (self.const_head(t), self.const_head(s))
        else {
            return Ok(false);
        };
        if kt == 0 || ks == 0 || ct != cs {
            return Ok(false);
        }
        let key = pair(self.key(t)?, self.key(s)?);
        if self.deq_fail.contains_key(&key) {
            return Ok(false);
        }
        if self.levels_equiv(lt, ls) && self.def_eq_args(t, s)? {
            return Ok(true);
        }
        self.deq_fail.insert(key, ());
        Ok(false)
    }

    /// Lean's `lazy_delta_reduction`; updates both sides even when it returns `None`.
    fn lazy_delta(&mut self, t_n: &mut V, s_n: &mut V) -> R<Option<bool>> {
        let mut sides = Sides::new();
        loop {
            if let Some(r) = self.def_eq_offset(*t_n, *s_n)? {
                return Ok(Some(r));
            }
            if self.eager || (!self.open(*t_n) && !self.open(*s_n)) {
                if let Some(tv) = self.reduce_nat(*t_n)? {
                    return Ok(Some(self.def_eq_core(tv, *s_n)?));
                }
                if let Some(sv) = self.reduce_nat(*s_n)? {
                    return Ok(Some(self.def_eq_core(*t_n, sv)?));
                }
            }
            if let Some(tv) = self.reduce_native(*t_n)? {
                return Ok(Some(self.def_eq_core(tv, *s_n)?));
            }
            if let Some(sv) = self.reduce_native(*s_n)? {
                return Ok(Some(self.def_eq_core(*t_n, sv)?));
            }
            match self.lazy_delta_step(t_n, s_n, &mut sides)? {
                Status::Continue => {}
                Status::Unknown => return Ok(None),
                Status::Equal => return Ok(Some(true)),
                Status::Diff => return Ok(Some(false)),
            }
        }
    }

    /// `lazy_delta_proj_reduction`: `t.i =?= s.i` by unfolding the structures lazily.
    fn lazy_delta_proj(&mut self, mut t_n: V, mut s_n: V, sname: NameId, idx: u32) -> R<bool> {
        let mut sides = Sides::new();
        loop {
            match self.lazy_delta_step(&mut t_n, &mut s_n, &mut sides)? {
                Status::Continue => {}
                Status::Equal => return Ok(true),
                Status::Unknown | Status::Diff => {
                    if let Some(t) = self.reduce_proj_core(sname, idx, t_n)?
                        && let Some(s) = self.reduce_proj_core(sname, idx, s_n)?
                    {
                        return self.def_eq_core(t, s);
                    }
                    return self.def_eq_core(t_n, s_n);
                }
            }
        }
    }

    /// Lean's `is_def_eq_args`: the arguments of two applications pairwise, last to first, then whether
    /// there are as many on each side.
    fn def_eq_args(&mut self, t: V, s: V) -> R<bool> {
        let (ta, sa) = (self.args(t), self.args(s));
        for (&a, &b) in ta.iter().rev().zip(sa.iter().rev()) {
            if !self.def_eq(a, b)? {
                if crate::trace_delta() {
                    slean_base::eprintln!(
                        "args: one differs: {} =?= {}",
                        self.pp(a, 3),
                        self.pp(b, 3)
                    );
                }
                return Ok(false);
            }
        }
        Ok(ta.len() == sa.len())
    }

    /// Lean's `is_def_eq_app`: equal heads and as many arguments, pairwise equal, first to last.
    fn def_eq_app(&mut self, t: V, s: V) -> R<bool> {
        let (nt, ns) = (self.node(t), self.node(s));
        if nt.tag != Tag::App || ns.tag != Tag::App {
            return Ok(false);
        }
        // The heads before the numbers of arguments: what comparing them finds stays.
        if !self.def_eq(V::of_field(nt.a), V::of_field(ns.a))? || nt.c != ns.c {
            return Ok(false);
        }
        let (ta, sa) = (self.args(t), self.args(s));
        for (&a, &b) in ta.iter().zip(&sa) {
            if !self.def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lean's `try_eta_expansion_core`: `t` a lambda, `s` not, compared with `fun x => s x`, whose binder
    /// has the domain of `s`'s type. That is a term like any other: found equal to `t`, it is equal to it
    /// where it is written out too (spec 014 FR85). Otherwise `t` is compared with what a recursor `s` applied to
    /// too few arguments is ([`Vk::expanded_recursor`]).
    fn eta(&mut self, t: V, s: V) -> R<bool> {
        let lam = |g: Tag| matches!(g, Tag::Lam | Tag::Expansion);
        if !lam(self.tag(t)) || lam(self.tag(s)) {
            return match self.expanded_recursor(s)? {
                Some(s) => self.def_eq(t, s),
                None => Ok(false),
            };
        }
        let st = self.type_of(s)?;
        let s_type = self.whnf(st)?;
        if !matches!(self.tag(s_type), Tag::Pi | Tag::PiTyped) {
            return Ok(false);
        }
        let binder = self.node(s_type);
        let d = V::of_field(binder.d);
        // The expansion's own variable, in no context.
        let x = self.open_local(d, V::NONE);
        self.close(x);
        let body = self.mk_apps(s, &[x]);
        let open = self.open(s) || self.open(d);
        let expanded = self.intern(Node::new(Tag::Expansion, open, binder.a, x.0, body.0, d.0));
        self.def_eq(t, expanded)
    }

    /// Lean's `eta_expand_iota_reduce_recursor`: a K-like recursor, or one of a type with eta, that lacks its major
    /// premise may reduce whatever that is. What `s`, such a one, is on variables for the arguments that it lacks.
    fn expanded_recursor(&mut self, s: V) -> R<Option<V>> {
        let Some((c, _, k)) = self.const_head(s) else {
            return Ok(None);
        };
        let ConstantInfo::Rec(r) = self.get(c)? else {
            return Ok(None);
        };
        if k as usize > r.major_idx() {
            return Ok(None);
        }
        let Some(induct) = self.major_induct(r) else {
            return Ok(None);
        };
        if !r.k && self.eta_ctor(induct)?.is_none() {
            return Ok(None);
        }
        let mut chain = smallvec::SmallVec::new();
        let found = self.expanded_recursor_open(s, r, k, &mut chain);
        for &(_, x, _) in chain.iter().rev() {
            self.close(x);
        }
        found
    }

    /// [`Vk::expanded_recursor`], with the binders of the variables it opens in `chain`.
    fn expanded_recursor_open(
        &mut self,
        s: V,
        r: &RecursorVal,
        k: u32,
        chain: &mut smallvec::SmallVec<[(ExprId, V, V); 8]>,
    ) -> R<Option<V>> {
        let ty = self.type_of(s)?;
        let mut ty = self.whnf(ty)?;
        for _ in k as usize..=r.major_idx() {
            if !matches!(self.tag(ty), Tag::Pi | Tag::PiTyped) {
                return Ok(None);
            }
            let (binder, d) = (ExprId(self.node(ty).a), self.dom(ty)?);
            let x = self.open_local(d, V::NONE);
            self.note_binder(x, binder);
            chain.push((binder, x, d));
            ty = self.inst(ty, x)?;
            ty = self.whnf(ty)?;
        }
        let xs: smallvec::SmallVec<[V; 8]> = chain.iter().map(|b| b.1).collect();
        let v = self.mk_apps(s, &xs);
        let Some((_, ls, n)) = self.const_head(v) else {
            return Ok(None);
        };
        let Some(reduct) = self.reduce_ind_rec(r, ls, n, v)? else {
            return Ok(None);
        };
        self.bind_lam(chain, reduct).map(Some)
    }

    /// Structure eta: `s` a constructor application of a type with eta.
    fn eta_struct(&mut self, t: V, s: V) -> R<bool> {
        let Some((c, _, k)) = self.const_head(s) else {
            return Ok(false);
        };
        let ConstantInfo::Ctor(cv) = self.get(c)? else {
            return Ok(false);
        };
        if self.eta_ctor(cv.induct)?.is_none() {
            return Ok(false);
        }
        if k as usize != cv.arity() {
            return self.eta_struct_other_arity(t, s, cv);
        }
        let (np, induct) = (cv.num_params as usize, cv.induct);
        let tt = self.type_of(t)?;
        let ts = self.type_of(s)?;
        if !self.def_eq(tt, ts)? {
            return Ok(false);
        }
        let args = self.args(s);
        for (i, &a) in args.iter().enumerate().skip(np) {
            let p = self.mk_proj(induct, (i - np) as u32, t);
            if !self.def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `is_def_eq_unit_like`: whether `t` and `s` are of one type whose values are all equal.
    fn unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.type_of(t)?;
        let t_type = self.whnf(tt)?;
        if !self.is_unit_like(t_type)? {
            return Ok(false);
        }
        let ts = self.type_of(s)?;
        self.def_eq_core(t_type, ts)
    }

    /// `is_unit_like`: whether the values of the type `t` are all equal, by its form: a type with eta each of whose
    /// fields is a proof or of such a type, or functions into one.
    fn is_unit_like(&mut self, t: V) -> R<bool> {
        let k = self.key(t)?;
        if let Some(&r) = self.unit_like.get(&k) {
            return Ok(r);
        }
        self.guard()?;
        self.tick()?;
        let mut opened: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = self.is_unit_like_open(t, &mut opened);
        for x in opened.into_iter().rev() {
            self.close(x);
        }
        let r = r?;
        // (asked again before it's answered, it keeps the first answer, as in Lean)
        self.unit_like.entry(k).or_insert(r);
        Ok(r)
    }

    /// `is_unit_like_core`, with the variables it opens in `opened`.
    fn is_unit_like_open(&mut self, t: V, opened: &mut smallvec::SmallVec<[V; 8]>) -> R<bool> {
        let is_pi = |k: &Self, t: V| matches!(k.tag(t), Tag::Pi | Tag::PiTyped);
        let mut i = self.whnf(t)?;
        while is_pi(self, i) {
            let under = self.under_a_variable(i, opened)?;
            i = self.whnf(under)?;
        }
        let Some((name, levels, _)) = self.const_head(i) else {
            return Ok(false);
        };
        let Some(ctor) = self.eta_ctor(name)? else {
            return Ok(false);
        };
        let mut ty = self.const_type(ctor.cval.name, levels)?;
        for a in self.args(i) {
            if !is_pi(self, ty) {
                return Ok(false);
            }
            ty = self.inst(ty, a)?;
        }
        while is_pi(self, ty) {
            let field = self.dom(ty)?;
            if !self.is_prop(field)? && !self.is_unit_like(field)? {
                return Ok(false);
            }
            let under = self.under_a_variable(ty, opened)?;
            ty = self.whnf(under)?;
        }
        Ok(true)
    }

    /// The function type `t` under a new variable, which is added to `opened`.
    fn under_a_variable(&mut self, t: V, opened: &mut smallvec::SmallVec<[V; 8]>) -> R<V> {
        let d = self.dom(t)?;
        let x = self.open_local(d, V::NONE);
        self.note_binder(x, ExprId(self.node(t).a));
        opened.push(x);
        self.inst(t, x)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{EnvId, Sub, Vk};
    use slean_term::{BinderInfo, LevelId, LevelsId, NameId, TermsMut};

    /// spec 014 FR73: a lazy delta run's side keeps what `delta_info` said of it while it is the
    /// same value (its head is not looked up again: here, its definition hidden meanwhile, it is
    /// still found), and a new value's is looked up.
    #[test]
    fn a_lazy_delta_side_is_looked_up_once_while_it_stays() {
        use slean_term::decl::{
            ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ExportDecl,
            ReducibilityHints,
        };
        let store = slean_term::Store::new();
        let (decls, cf, cg) = {
            let mut b = store.builder();
            let (f, g) = (
                b.mk_name_str(NameId::ANONYMOUS, "f"),
                b.mk_name_str(NameId::ANONYMOUS, "g"),
            );
            let one = b.mk_succ(LevelId::ZERO);
            let (prop, ty) = (b.mk_sort(LevelId::ZERO), b.mk_sort(one));
            // `def f : Type := Prop`, `def g : Type := Prop`.
            let def = |name| {
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: ConstantVal {
                        name,
                        level_params: vec![],
                        ty,
                    },
                    value: prop,
                    hints: ReducibilityHints::Regular(1),
                    safety: DefinitionSafety::Safe,
                    all: vec![name],
                }))
            };
            let decls = vec![def(f), def(g)];
            (
                decls,
                b.mk_const(f, LevelsId::EMPTY),
                b.mk_const(g, LevelsId::EMPTY),
            )
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let fv = w.eval(cf, EnvId::EMPTY, Sub::ID).expect("a value");
        let gv = w.eval(cg, EnvId::EMPTY, Sub::ID).expect("a value");
        let mut side = (super::super::value::V::NONE, None);
        assert!(w.side_delta(&mut side, fv).is_some(), "`f` unfolds");
        // The check of a declaration before `f`'s: `f` is not found any more.
        w.limit = 0;
        assert!(w.delta_info(fv).is_none());
        assert!(
            w.side_delta(&mut side, fv).is_some(),
            "the side's head is not looked up again"
        );
        assert!(w.side_delta(&mut side, gv).is_none(), "a new value's is");
    }

    /// spec 014 FR85: a function's expansion is the lambda Lean's kernel makes in every walk, not
    /// only in the comparison that made it: it can be checked, inferred, read for its variables,
    /// substituted under and read back.
    #[test]
    fn an_expansion_is_a_lambda_in_every_walk() {
        use super::super::bind::Bound;
        use super::super::terms::ReadBack;
        use super::super::value::{Node, Tag, V};
        use slean_term::decl::{AxiomVal, ConstantInfo, ConstantVal, ExportDecl};
        let store = slean_term::Store::new();
        let (decls, pi, f, c, expected) = {
            let mut b = store.builder();
            let [f, c, x] = ["f", "c", "x"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
            let prop = b.mk_sort(LevelId::ZERO);
            let pi = b.mk_pi(x, prop, prop, BinderInfo::Default);
            let ty = b.mk_pi(NameId::ANONYMOUS, prop, pi, BinderInfo::Default);
            let decls = vec![ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                cval: ConstantVal {
                    name: f,
                    level_params: vec![],
                    ty,
                },
                is_unsafe: false,
            }))];
            let (fc, cc) = (
                b.mk_const(f, LevelsId::EMPTY),
                b.mk_const(c, LevelsId::EMPTY),
            );
            let fc = b.mk_app(fc, cc);
            let x0 = b.mk_bvar(0);
            let body = b.mk_app(fc, x0);
            let expected = b.mk_lam(x, prop, body, BinderInfo::Default);
            (decls, pi, f, cc, expected)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let prop = w.w.sort0;
        let a = w.open_local(prop, V::NONE);
        let f = w.mk_const(f, LevelsId::EMPTY);
        let s = w.mk_app(f, a);
        let x = w.open_local(prop, V::NONE);
        w.close(x);
        let body = w.mk_app(s, x);
        let expanded = w.intern(Node::new(
            Tag::Expansion,
            true,
            pi.raw(),
            x.0,
            body.0,
            prop.0,
        ));
        let pi = w.eval(pi, EnvId::EMPTY, Sub::ID).expect("a value");
        for t in [
            w.type_of(expanded).expect("an inferred type"),
            w.check_v(expanded).expect("a checked type"),
        ] {
            assert!(w.def_eq(t, pi).expect("no error"), "the lambda's type");
        }
        assert!(w.names_any(expanded, &[a]).expect("no error"));
        assert!(!w.names_any(expanded, &[x]).expect("no error"));
        let mut b = Bound::default();
        b.bind(a, prop);
        let substituted = w.replace(expanded, &mut b).expect("a value");
        assert_eq!(w.tag(substituted), Tag::Expansion);
        assert!(!w.names_any(substituted, &[a]).expect("no error"));
        let mut locals = slean_base::hash::table::FxHashMap::default();
        locals.insert(w.node(a).a, c);
        let term = w
            .term_of(expanded, &mut ReadBack::new(locals))
            .expect("a term");
        assert_eq!(term, expected);
        w.close(a);
    }

    /// spec 014 FR59: a value has a predecessor for the offset comparison only when it is a
    /// literal past zero or `Nat.succ` applied to one argument, and comparing one that has with
    /// one that has not makes no value (a literal's predecessor was made for nothing).
    #[test]
    fn only_offsets_have_predecessors_and_a_comparison_with_another_makes_no_value() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let (zero, five) = (w.mk_nat_small(0), w.mk_nat_small(5));
        let succ = w.mk_app(w.w.nat_succ, five);
        let sort = w.w.sort0;
        assert!(w.is_nat_offset(five));
        assert!(w.is_nat_offset(succ));
        assert!(!w.is_nat_offset(zero));
        assert!(!w.is_nat_offset(sort));
        let made = w.vals.len();
        assert_eq!(w.def_eq_offset(five, sort).expect("no failure"), None);
        assert_eq!(w.def_eq_offset(sort, succ).expect("no failure"), None);
        assert_eq!(w.vals.len(), made, "no value made");
    }

    /// spec 014 FR87: `f (fun y => x)` with `x := c` and `f (fun y => c)` are one term to Lean's kernel,
    /// which instantiates it, and two values here, whose closures hold two terms and two environments.
    /// They are equal, and what is found about a pair of either answers for the other. No constant is
    /// declared: a comparison that unfolded or inferred would fail.
    #[test]
    fn one_term_reached_through_two_environments_is_the_same() {
        use super::super::value::{Node, Tag};
        let store = slean_term::Store::new();
        let (f, c, d, over_x, over_c) = {
            let mut b = store.builder();
            let [f, c, d] = ["f", "c", "d"].map(|s| b.mk_name_str(NameId::ANONYMOUS, s));
            let prop = b.mk_sort(LevelId::ZERO);
            let (x, cst) = (b.mk_bvar(1), b.mk_const(c, LevelsId::EMPTY));
            let over_x = b.mk_lam(NameId::ANONYMOUS, prop, x, BinderInfo::Default);
            let over_c = b.mk_lam(NameId::ANONYMOUS, prop, cst, BinderInfo::Default);
            (f, c, d, over_x, over_c)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let [f, c, d] = [f, c, d].map(|n| w.mk_const(n, LevelsId::EMPTY));
        let applied = |w: &mut Vk<'_>, lam: slean_term::ExprId, env: EnvId| {
            let closure = w.intern(Node::new(Tag::Lam, false, lam.raw(), env.0, 0, 0));
            w.mk_app(f, closure)
        };
        let [x_is_c, x_is_d] = [c, d].map(|v| w.push(EnvId::EMPTY, v).expect("room"));
        let instantiated = applied(&mut w, over_x, x_is_c);
        let written = applied(&mut w, over_c, EnvId::EMPTY);
        let other = applied(&mut w, over_x, x_is_d);
        assert_ne!(instantiated, written, "two values");
        assert!(w.def_eq(instantiated, written).expect("no error"));
        let key = |w: &mut Vk<'_>, v| w.key(v).expect("a key");
        assert_ne!(key(&mut w, other), key(&mut w, written));
        // As if they had been found equal: remembered whichever value asks.
        let found = super::pair(key(&mut w, other), key(&mut w, written));
        w.deq_memo.insert(found, ());
        assert!(w.def_eq(other, instantiated).expect("no error"));
    }

    /// spec 014 FR32: a comparison of binders that fails part way (here, out of its probe's
    /// steps) closes the locals it opened: the scope is as it was.
    #[test]
    fn a_failed_comparison_of_binders_closes_its_locals() {
        let store = slean_term::Store::new();
        let (t, s) = {
            let mut b = store.builder();
            let s0 = b.mk_sort(LevelId::ZERO);
            let one = b.mk_succ(LevelId::ZERO);
            let s1 = b.mk_sort(one);
            let x = b.mk_bvar(1);
            let inner_t = b.mk_pi(NameId::ANONYMOUS, s0, x, BinderInfo::Default);
            let inner_s = b.mk_pi(NameId::ANONYMOUS, s1, x, BinderInfo::Default);
            (
                b.mk_pi(NameId::ANONYMOUS, s0, inner_t, BinderInfo::Default),
                b.mk_pi(NameId::ANONYMOUS, s0, inner_s, BinderInfo::Default),
            )
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let tv = w.eval(t, EnvId::EMPTY, Sub(0)).expect("a value");
        let sv = w.eval(s, EnvId::EMPTY, Sub(0)).expect("a value");
        // The inner domains differ: comparing them takes a step, and there is none.
        w.budget = 0;
        assert!(w.def_eq_binding(tv, sv).is_err());
        assert!(
            w.lctx.opened().is_empty(),
            "the outer binder's local is closed"
        );
    }

    /// spec 014 FR83: a closed `Nat.pow` or `Nat.shiftLeft` whose count Lean's kernel refuses is refused
    /// where Lean's lazy delta reduction evaluates it, at the top of each step, before the two sides'
    /// arguments are compared: a comparison settled by them would accept what Lean rejects.
    #[test]
    fn a_natural_number_operation_is_refused_where_lean_evaluates_it() {
        use slean_term::decl::{
            AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
            ExportDecl, InductiveFlags, InductiveVal, ReducibilityHints,
        };
        use slean_term::{ExprId, LevelsId};
        let store = slean_term::Store::new();
        let (decls, cases) = {
            let mut b = store.builder();
            let n = |b: &mut slean_term::Builder<'_>, p: NameId, s: &str| b.mk_name_str(p, s);
            let nat = n(&mut b, NameId::ANONYMOUS, "Nat");
            let (zero, succ, add, pow, shl) = (
                n(&mut b, nat, "zero"),
                n(&mut b, nat, "succ"),
                n(&mut b, nat, "add"),
                n(&mut b, nat, "pow"),
                n(&mut b, nat, "shiftLeft"),
            );
            let (big, small, x) = (
                n(&mut b, NameId::ANONYMOUS, "big"),
                n(&mut b, NameId::ANONYMOUS, "small"),
                n(&mut b, NameId::ANONYMOUS, "x"),
            );
            let (nat_mod, mod_big, mod_small) = (
                n(&mut b, nat, "mod"),
                n(&mut b, NameId::ANONYMOUS, "modBig"),
                n(&mut b, NameId::ANONYMOUS, "modSmall"),
            );
            let (pow_a, id_r, id_r2, ignore_y) = (
                n(&mut b, NameId::ANONYMOUS, "powA"),
                n(&mut b, NameId::ANONYMOUS, "idR"),
                n(&mut b, NameId::ANONYMOUS, "idR2"),
                n(&mut b, NameId::ANONYMOUS, "ignoreY"),
            );
            let one = b.mk_succ(LevelId::ZERO);
            let ty = b.mk_sort(one);
            let e_nat = b.mk_const(nat, LevelsId::EMPTY);
            let d = BinderInfo::Default;
            let nat_nat = b.mk_pi(x, e_nat, e_nat, d);
            let nat2 = b.mk_pi(x, e_nat, nat_nat, d);
            // `fun x y => x`: the kernel computes the operations on literals, not by their values.
            let first = {
                let v1 = b.mk_bvar(1);
                let l = b.mk_lam(x, e_nat, v1, d);
                b.mk_lam(x, e_nat, l, d)
            };
            let (c_add, c_pow, c_shl) = (
                b.mk_const(add, LevelsId::EMPTY),
                b.mk_const(pow, LevelsId::EMPTY),
                b.mk_const(shl, LevelsId::EMPTY),
            );
            let lit = |b: &mut slean_term::Builder<'_>, v: u64| b.mk_nat_small(v);
            let (l1, l2, l9, l10) = (
                lit(&mut b, 1),
                lit(&mut b, 2),
                lit(&mut b, 9),
                lit(&mut b, 10),
            );
            let (huge, huge_pred) = (lit(&mut b, 1 << 32), lit(&mut b, (1 << 32) - 1));
            let one_plus_one = b.mk_apps(c_add, &[l1, l1]);
            let huge_by_add = b.mk_apps(c_add, &[huge_pred, l1]);
            let nine_plus_one = b.mk_apps(c_add, &[l9, l1]);
            let pow_huge = b.mk_apps(c_pow, &[l2, huge]);
            let pow_ten = b.mk_apps(c_pow, &[l2, l10]);
            // `1 % 2 ^ 4294967296`: `Nat.mod` is not refused itself, but its argument is.
            let c_mod = b.mk_const(nat_mod, LevelsId::EMPTY);
            let mod_huge = b.mk_apps(c_mod, &[l1, pow_huge]);
            let mod_ten = b.mk_apps(c_mod, &[l1, pow_ten]);
            // `fun x y => Nat.pow x y` and `fun x => x`.
            let pow_body = {
                let (v1, v0) = (b.mk_bvar(1), b.mk_bvar(0));
                let p = b.mk_apps(c_pow, &[v1, v0]);
                let l = b.mk_lam(x, e_nat, p, d);
                b.mk_lam(x, e_nat, l, d)
            };
            let id_body = {
                let v0 = b.mk_bvar(0);
                b.mk_lam(x, e_nat, v0, d)
            };
            let cval = |name, ty| ConstantVal {
                name,
                level_params: vec![],
                ty,
            };
            let def = |name, ty, value, h| {
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: cval(name, ty),
                    value,
                    hints: ReducibilityHints::Regular(h),
                    safety: DefinitionSafety::Safe,
                    all: vec![name],
                }))
            };
            let ctor = |name, ty, cidx, num_fields| ConstructorVal {
                cval: cval(name, ty),
                induct: nat,
                cidx,
                num_params: 0,
                num_fields,
                is_unsafe: false,
            };
            let decls = vec![
                ExportDecl::Inductive {
                    types: vec![InductiveVal {
                        cval: cval(nat, ty),
                        num_params: 0,
                        num_indices: 0,
                        all: vec![nat],
                        ctors: vec![zero, succ],
                        num_nested: 0,
                        is_rec: true,
                        is_unsafe: false,
                        flags: InductiveFlags::DATA,
                    }],
                    ctors: vec![ctor(zero, e_nat, 0, 0), ctor(succ, nat_nat, 1, 1)],
                    recs: vec![],
                },
                def(add, nat2, first, 1),
                def(pow, nat2, first, 1),
                // An axiom applied: the applications are compared as an argument.
                ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                    cval: cval(shl, nat2),
                    is_unsafe: false,
                })),
                def(big, e_nat, pow_huge, 2),
                def(small, e_nat, pow_ten, 2),
                // An abbreviation, as `HPow.hPow` is: Lean's kernel unfolds it without comparing
                // its arguments.
                ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                    cval: cval(pow_a, nat2),
                    value: pow_body,
                    hints: ReducibilityHints::Abbrev,
                    safety: DefinitionSafety::Safe,
                    all: vec![pow_a],
                })),
                def(id_r, nat_nat, id_body, 1),
                def(id_r2, nat_nat, id_body, 1),
                def(ignore_y, nat2, first, 1),
                def(nat_mod, nat2, first, 1),
                def(mod_big, e_nat, mod_huge, 2),
                def(mod_small, e_nat, mod_ten, 2),
                def(b.mk_name_str(NameId::ANONYMOUS, "kHuge"), e_nat, huge, 1),
            ];
            let k_huge_name = b.mk_name_str(NameId::ANONYMOUS, "kHuge");
            let e_k_huge = b.mk_const(k_huge_name, LevelsId::EMPTY);
            let (e_mod_big, e_mod_small) = (
                b.mk_const(mod_big, LevelsId::EMPTY),
                b.mk_const(mod_small, LevelsId::EMPTY),
            );
            let (c_pow_a, c_id_r, c_id_r2, c_ignore_y) = (
                b.mk_const(pow_a, LevelsId::EMPTY),
                b.mk_const(id_r, LevelsId::EMPTY),
                b.mk_const(id_r2, LevelsId::EMPTY),
                b.mk_const(ignore_y, LevelsId::EMPTY),
            );
            let pow_a_huge = b.mk_apps(c_pow_a, &[l2, huge]);
            let pow_a_ten = b.mk_apps(c_pow_a, &[l2, l10]);
            let pow_a_sum_huge = b.mk_apps(c_pow_a, &[one_plus_one, huge]);
            let pow_a_sum_ten = b.mk_apps(c_pow_a, &[one_plus_one, l10]);
            let pow_a_k_huge = b.mk_apps(c_pow_a, &[l2, e_k_huge]);
            let pow_a_sum_k_huge = b.mk_apps(c_pow_a, &[one_plus_one, e_k_huge]);
            let mut deep_pow_huge = pow_huge;
            for _ in 0..5 {
                deep_pow_huge = b.mk_app(c_id_r, deep_pow_huge);
            }
            let e_big = b.mk_const(big, LevelsId::EMPTY);
            let e_small = b.mk_const(small, LevelsId::EMPTY);
            // (left, right, whether Lean's kernel refuses to evaluate a side)
            let cases: Vec<(ExprId, ExprId, bool)> = vec![
                // The early argument probe: `Nat.pow (1 + 1) 4294967296 =?= Nat.pow 2 4294967296`.
                (b.mk_apps(c_pow, &[one_plus_one, huge]), pow_huge, true),
                (b.mk_apps(c_pow, &[one_plus_one, l10]), pow_ten, false),
                // FR34's probe: `Nat.shiftLeft 1 (4294967295 + 1) =?= Nat.shiftLeft 1 4294967296`.
                (
                    b.mk_apps(c_shl, &[l1, huge_by_add]),
                    b.mk_apps(c_shl, &[l1, huge]),
                    true,
                ),
                (
                    b.mk_apps(c_shl, &[l1, nine_plus_one]),
                    b.mk_apps(c_shl, &[l1, l10]),
                    false,
                ),
                // FR34's wait: `big` unfolds to the very `Nat.pow 2 4294967296`.
                (pow_huge, e_big, true),
                (e_big, pow_huge, true),
                (pow_ten, e_small, false),
                // FR34's wait on an operation whose argument Lean's kernel refuses to evaluate.
                (mod_huge, e_mod_big, true),
                (mod_ten, e_mod_small, false),
                // The early argument probe on an abbreviation: `powA (1 + 1) 4294967296 =?= powA 2
                // 4294967296`, where Lean's kernel unfolds both sides to `Nat.pow`.
                (pow_a_sum_huge, pow_a_huge, true),
                (pow_a_sum_ten, pow_a_ten, false),
                // Lazy delta's probe of an abbreviation's arguments, once `idR` and `idR2` unfolded.
                (
                    b.mk_app(c_id_r, pow_a_sum_huge),
                    b.mk_app(c_id_r2, pow_a_huge),
                    true,
                ),
                (
                    b.mk_app(c_id_r, pow_a_sum_ten),
                    b.mk_app(c_id_r2, pow_a_ten),
                    false,
                ),
                // The same term on both sides: Lean's kernel does not evaluate it either.
                (pow_huge, pow_huge, false),
                (pow_a_huge, pow_a_huge, false),
                // Unused argument holding a refused `Nat.pow` (directly or behind >3 wrappers,
                // L1) must still be compared so verdict matches stock Lean deterministically.
                (
                    b.mk_apps(c_ignore_y, &[l1, pow_huge]),
                    b.mk_apps(c_ignore_y, &[l1, l1]),
                    true,
                ),
                (
                    b.mk_apps(c_ignore_y, &[l1, deep_pow_huge]),
                    b.mk_apps(c_ignore_y, &[l1, l1]),
                    true,
                ),
                // Abbreviation (`powA`) whose huge exponent hides behind a definition (`kHuge`):
                // unfolding the abbreviation reaches `Nat.pow` and refuses as stock Lean does.
                (pow_a_sum_k_huge, pow_a_k_huge, true),
                (
                    b.mk_apps(c_ignore_y, &[l1, l9]),
                    b.mk_apps(c_ignore_y, &[l1, l10]),
                    false,
                ),
            ];
            (decls, cases)
        };
        let store = store.freeze();
        let env = crate::build_env(&store, &decls).expect("the environment");
        for (i, (l, r, refused)) in cases.into_iter().enumerate() {
            let mut w: Vk<'_> = Vk::new(&store, &env);
            // The operations are `fun x y => x`: native here by fiat (spec 014 FR63's check
            // would find them forged).
            w.trust_builtins();
            let lv = w.eval(l, EnvId::EMPTY, Sub::ID).expect("a value");
            let rv = w.eval(r, EnvId::EMPTY, Sub::ID).expect("a value");
            match w.def_eq(lv, rv) {
                Ok(eq) => assert!(!refused && eq, "case {i}: {eq}, not refused"),
                Err(e) => assert!(
                    refused
                        && e.to_string()
                            .contains("does not fit in a 32-bit unsigned integer"),
                    "case {i}: {e}"
                ),
            }
        }
    }
}
