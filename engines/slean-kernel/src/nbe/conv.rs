//! Definitional equality of values. Follows Lean 4's `is_def_eq_core` (lean4
//! `src/kernel/type_checker.cpp`, v4.36.0): quick checks, an argument probe for a common head,
//! `whnf_core`, proof irrelevance, lazy delta reduction by definitional height, then congruence,
//! eta, structure eta, string literal expansion and unit-like types.

use slean_term::decl::*;
use slean_term::*;

use super::Vk;
use super::value::*;
use crate::error::{R, reject};

enum Status {
    Continue,
    Unknown,
    Equal,
    Diff,
}

/// The order two applications' `n` arguments are compared in (spec 014 FR35): last to first
/// when `last_first` (Lean's `is_def_eq_args`; a list cell's tail), else first to last.
fn arg_order(n: usize, last_first: bool) -> impl Iterator<Item = usize> {
    (0..n).map(move |j| if last_first { n - 1 - j } else { j })
}

/// The greatest height of a regular definition whose common application's arguments lazy delta
/// compares on a budget (spec 014 FR38): a shallow wrapper (`Equiv.trans`, height 2) costs little
/// to unfold; a deeper definition's arguments are compared in full, as Lean does.
const SHALLOW_HEIGHT: u32 = 4;

/// spec 014 FR38: whether lazy delta compares the arguments of a common application of a regular
/// definition of hints `h` on a budget (shallow ones) rather than in full.
fn args_on_budget(h: ReducibilityHints) -> bool {
    matches!(h, ReducibilityHints::Regular(k) if k <= SHALLOW_HEIGHT)
}

/// The unfoldings of one side in a row after which the other side takes a step (spec 014 FR36).
const FAIR_STREAK: i32 = 16;

/// spec 014 FR36: the side a lazy delta step unfolds (`compare_hints`'s sign: negative the left
/// side), given the run of one-sided steps so far (`streak`: positive for the left side, negative
/// for the right one; updated). After [`FAIR_STREAK`] unfoldings of one side in a row the other
/// side takes a step, so that it can meet a form the first one went through: a CFSG certificate's
/// `bid n =?= List.foldr bcomp (bid n) []` unfolded the left side (`Abbrev`, `Regular(13)`, …
/// against `Regular(1)`) 158,000 times through a 63 KB ByteArray loop, past 175 GiB, where one
/// step of the right side lands on the left side's first form (gruszka-verify, Dec 16).
fn fair(c: i32, streak: &mut i32) -> i32 {
    if (c < 0 && *streak >= FAIR_STREAK) || (c > 0 && *streak <= -FAIR_STREAK) {
        *streak = 0;
        -c
    } else {
        *streak = match c {
            0 => 0,
            c if c < 0 => (*streak).max(0) + 1,
            _ => (*streak).min(0) - 1,
        };
        c
    }
}

/// Which side of a lazy delta step waits for the other to unfold (spec 014 FR34).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Wait {
    Neither,
    /// The left side, a built-in `Nat` operation: the right side unfolds.
    Left,
    /// The right side, a built-in `Nat` operation: the left side unfolds.
    Right,
}

/// spec 014 FR34: a side that applies a built-in `Nat` operation is not evaluated, nor unfolded,
/// while the other side applies no such operation and can still unfold: unfolding the other side
/// may land on the same operation, whose arguments then compare without being evaluated
/// (gruszka-verify's CFSG `totalC`: `List.foldr … [x, y] =?= Nat.add …` evaluated a
/// 604,800-element enumeration for 23 minutes and 140 GiB before; it takes 12 ms so).
fn nat_wait(t_op: bool, s_op: bool, t_unfolds: bool, s_unfolds: bool) -> Wait {
    if t_op && !s_op && s_unfolds {
        Wait::Left
    } else if s_op && !t_op && t_unfolds {
        Wait::Right
    } else {
        Wait::Neither
    }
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

/// Steps for comparing the arguments of two applications of the same abbreviation or
/// opaque constant before unfolding them.
const ABBREV_PROBE: u64 = 1024;

/// The definitions [`Vk::case_major`] looks through to the recursor a value cases with (a
/// definition whose value applies a matcher, whose value applies `casesOn`, whose value applies
/// the recursor), at most.
const CASE_DEPTH: u32 = 3;

/// Steps for comparing the arguments of two applications of the same regular definition
/// before reducing either side ([`Vk::def_eq_core`]).
const EARLY_PROBE: u64 = 16384;

/// The most steps an early probe at the top that ran out is given again, doubling from
/// [`EARLY_PROBE`] (spec 014 FR67).
const EARLY_PROBE_MAX: u64 = 1 << 20;

/// Forms lazy delta keeps from the side it unfolds, to meet the other side on a shared
/// head (nano-lean's `met_past`).
const PAST: usize = 4;

/// Steps for comparing the arguments of a form lazy delta unfolded through with the other
/// side, when it lands on the same head.
const PAST_PROBE: u64 = 1 << 10;

/// spec 014 FR70: the steps that tell a sum's addend a literal, or `HAdd.hAdd Nat Nat Nat i` the
/// built-in `Nat.add` (an instance unfolds in a few).
const OFFSET_PROBE: u64 = 1 << 8;

/// The forms one lazy delta run unfolded through, each side's apart (spec 014 FR33): one list
/// for both let the side that unfolds most fill it, and the other side's first form, the one the
/// first side lands on, was not remembered (a CFSG certificate's `Function.update … =?=
/// runProgram …`: the right side took the four slots, the left side's form was dropped, and
/// both sides were computed for over 9 minutes and 135 GiB; gruszka-verify, Dec 16).
#[derive(Default)]
struct Past {
    /// The left side's forms, met by the right side.
    left: smallvec::SmallVec<[V; PAST]>,
    /// The right side's forms, met by the left side.
    right: smallvec::SmallVec<[V; PAST]>,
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

impl Past {
    fn new() -> Past {
        Past::default()
    }

    fn is_empty(&self) -> bool {
        self.left.is_empty() && self.right.is_empty()
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.left.len() + self.right.len()
    }
}

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// Definitional equality.
    #[inline(always)]
    pub(super) fn def_eq(&mut self, t: V, s: V) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        let key = pair(t, s);
        stat!(self.def_eqs);
        if let Some(r) = self.remembered(key) {
            return Ok(r);
        }
        self.def_eq_miss(t, s, key)
    }

    /// What an earlier comparison of the pair `key` found (spec 014 FR83). One that succeeded
    /// answers in every mode, as Lean's `succeeded_before` (`quick_is_def_eq`). One that failed,
    /// which Lean does not remember, answers outside `eagerReduce` alone, whose evaluation of open
    /// terms could make it succeed.
    #[inline(always)]
    fn remembered(&self, key: (u32, u32)) -> Option<bool> {
        let r = *self.deq_memo.get(&key)?;
        (r || !self.eager).then_some(r)
    }

    /// [`Vk::def_eq`] of two values neither identical nor remembered as equal: the comparison,
    /// out of line, so that the callers' code keeps only the identity and memo tests.
    #[inline(never)]
    fn def_eq_miss(&mut self, t: V, s: V, key: (u32, u32)) -> R<bool> {
        stat!(self.def_eq_misses);
        self.guard()?;
        self.tick()?;
        let r = self.def_eq_core_in(t, s, true)?;
        // As Lean's `is_def_eq`, which calls `cache_success` in every mode (spec 014 FR83).
        if r || !self.eager {
            self.deq_memo.insert(key, r);
            self.log(super::region::Undo::DeqMemo(key));
        }
        Ok(r)
    }

    /// Lean's `quick_is_def_eq`: the same term (`t == s`), a pair found equal before, or the two
    /// sides' shapes.
    fn quick(&mut self, t: V, s: V) -> R<Option<bool>> {
        if t == s || self.remembered(pair(t, s)) == Some(true) || self.same_term(t, s)? {
            return Ok(Some(true));
        }
        self.quick_shapes(t, s)
    }

    /// Lean's `t == s`, the first question of `quick_is_def_eq`, on two values that are not one: an
    /// application of the same head, or a projection of the same field, whose parts are the same
    /// terms (spec 014 FR83). Two values can be one term when it was reached through two
    /// environments: a closure keeps its term and its environment apart, where Lean's kernel holds
    /// the instantiated term. Nothing is unfolded, reduced or inferred here. (Closures at the top
    /// are [`Vk::def_eq_binding`]'s, which compares the same parts.)
    fn same_term(&mut self, t: V, s: V) -> R<bool> {
        let (nt, ns) = (self.node(t), self.node(s));
        match (nt.tag, ns.tag) {
            (Tag::App, Tag::App) if nt.a == ns.a && nt.c == ns.c => {}
            (Tag::Proj, Tag::Proj) if nt.a == ns.a && nt.b == ns.b => {}
            _ => return Ok(false),
        }
        self.same_parts(t, s)
    }

    /// [`Vk::same_term`] of any two values.
    fn same_parts(&mut self, t: V, s: V) -> R<bool> {
        if t == s {
            return Ok(true);
        }
        let (nt, ns) = (self.node(t), self.node(s));
        // Values without parts are one value when they are one term. The type of a lambda is no
        // term of Lean's: its codomain is not made.
        if nt.tag != ns.tag
            || !matches!(nt.tag, Tag::App | Tag::Proj | Tag::Lam | Tag::Pi | Tag::Let)
        {
            return Ok(false);
        }
        // Each pair is walked once, found the same or not: a term's parts are shared, and walking
        // a pair again at each of its uses takes a time exponential in the term's depth.
        let key = pair(t, s);
        if let Some(&r) = self.same_terms.get(&key) {
            return Ok(r);
        }
        self.guard()?;
        let r = match nt.tag {
            Tag::App => {
                nt.c == ns.c && self.same_parts(V::of_field(nt.a), V::of_field(ns.a))? && {
                    let (ta, sa) = (self.args(t), self.args(s));
                    let mut same = true;
                    for (&a, &b) in ta.iter().zip(&sa) {
                        if !self.same_parts(a, b)? {
                            same = false;
                            break;
                        }
                    }
                    same
                }
            }
            Tag::Proj => {
                nt.a == ns.a
                    && nt.b == ns.b
                    && self.same_parts(V::of_field(nt.c), V::of_field(ns.c))?
            }
            Tag::Let => self.same_let(nt, ns)?,
            // A lambda or a Pi: the domains, then the bodies under one variable.
            _ => {
                let (dt, ds) = (self.dom(t)?, self.dom(s)?);
                self.same_parts(dt, ds)?
                    && if self.uses_arg(t) || self.uses_arg(s) {
                        self.with_local(ds, V::NONE, |k, x| {
                            let (a, b) = (k.inst(t, x)?, k.inst(s, x)?);
                            k.same_parts(a, b)
                        })?
                    } else {
                        let x = self.w.dummy;
                        let (a, b) = (self.inst(t, x)?, self.inst(s, x)?);
                        self.same_parts(a, b)?
                    }
            }
        };
        self.same_terms.insert(key, r);
        self.log(super::region::Undo::SameTerms(key));
        Ok(r)
    }

    /// [`Vk::same_parts`] of two `let` values: their types, their values and their bodies under one
    /// variable, both dependent or neither.
    fn same_let(&mut self, nt: Node, ns: Node) -> R<bool> {
        let (te, tenv, tsub) = (ExprId(nt.a), EnvId::of_field(nt.b), Sub(nt.c));
        let (se, senv, ssub) = (ExprId(ns.a), EnvId::of_field(ns.b), Sub(ns.c));
        let (Shape::Let(tt, tv), Shape::Let(st, sv)) = (self.ex(te).shape(), self.ex(se).shape())
        else {
            unreachable!("a let value holds a let term")
        };
        if self.st.let_nondep(te) != self.st.let_nondep(se) {
            return Ok(false);
        }
        let (a, b) = (self.eval(tt, tenv, tsub)?, self.eval(st, senv, ssub)?);
        if !self.same_parts(a, b)? {
            return Ok(false);
        }
        let (x, y) = (self.eval(tv, tenv, tsub)?, self.eval(sv, senv, ssub)?);
        if !self.same_parts(x, y)? {
            return Ok(false);
        }
        let (tb, sb) = (self.st.let_body(te), self.st.let_body(se));
        self.with_local(b, y, |k, v| {
            let (tenv, senv) = (k.push(tenv, v), k.push(senv, v));
            let (c, d) = (k.eval(tb, tenv, tsub)?, k.eval(sb, senv, ssub)?);
            k.same_parts(c, d)
        })
    }

    /// [`Vk::quick`] past its identity and memo tests: two closures, two sorts or two literals.
    fn quick_shapes(&mut self, t: V, s: V) -> R<Option<bool>> {
        // No structural comparison of the two values (Lean's `==` with its equivalence
        // manager): applications go to lazy delta, which compares the arguments of a
        // common definition and meets the forms it unfolded through ([`Vk::met_past`]),
        // and to `def_eq_app`, whose argument comparisons are remembered; two closures go
        // to `def_eq_binding`.
        let (nt, ns) = (self.node(t), self.node(s));
        let binder = |g: Tag| matches!(g, Tag::Pi | Tag::PiTyped);
        let lit = |g: Tag| matches!(g, Tag::Nat | Tag::NatBig | Tag::Str);
        Ok(match (nt.tag, ns.tag) {
            (Tag::Lam, Tag::Lam) => Some(self.def_eq_binding(t, s)?),
            (a, b) if binder(a) && binder(b) => Some(self.def_eq_binding(t, s)?),
            (Tag::Sort, Tag::Sort) => Some(self.level_equiv(LevelId(nt.a), LevelId(ns.a))),
            (a, b) if lit(a) && lit(b) => Some(false),
            _ => None,
        })
    }

    /// Both sides are lambdas, or both are `Pi`s: domains, then bodies under a shared
    /// free variable. While both bodies are binders of the same kind, the closures are walked
    /// as chains of terms (spec 014 DEC-6): a value is made only for the bodies the walk
    /// stops at.
    fn def_eq_binding(&mut self, t: V, s: V) -> R<bool> {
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

    /// [`Vk::def_eq_binding`], with the locals it opens in `opened`.
    fn def_eq_binding_open(
        &mut self,
        mut t: V,
        mut s: V,
        opened: &mut smallvec::SmallVec<[V; 8]>,
    ) -> R<bool> {
        let lam = self.tag(t) == Tag::Lam;
        let kind = if lam { ExprKind::Lam } else { ExprKind::Pi };
        let r = 'cmp: loop {
            let (nt, ns) = (self.node(t), self.node(s));
            if nt.tag == Tag::PiTyped || ns.tag == Tag::PiTyped {
                // The type of a lambda: its codomain is inferred, one binder at a time.
                let dt = self.dom(t)?;
                let ds = self.dom(s)?;
                if dt != ds && !self.def_eq(dt, ds)? {
                    break Ok(false);
                }
                let x = if self.uses_arg(t) || self.uses_arg(s) {
                    let x = self.open_local(ds, V::NONE);
                    opened.push(x);
                    x
                } else {
                    self.w.dummy
                };
                t = self.inst(t, x)?;
                s = self.inst(s, x)?;
            } else {
                let (mut tt, mut te, tsub) = (ExprId(nt.a), EnvId::of_field(nt.b), Sub(nt.c));
                let (mut st, mut se, ssub) = (ExprId(ns.a), EnvId::of_field(ns.b), Sub(ns.c));
                let (mut dt, mut ds) = if lam {
                    let dt = self.eval(self.ex(tt).binder_type(), te, tsub)?;
                    let ds = self.eval(self.ex(st).binder_type(), se, ssub)?;
                    (dt, ds)
                } else {
                    (V::of_field(nt.d), V::of_field(ns.d))
                };
                loop {
                    if dt != ds && !self.def_eq(dt, ds)? {
                        break 'cmp Ok(false);
                    }
                    let (tb, sb) = (self.ex(tt).binder_body(), self.ex(st).binder_body());
                    let (tbn, sbn) = (self.ex(tb), self.ex(sb));
                    let x = if tbn.loose_bvar_range() > 0 || sbn.loose_bvar_range() > 0 {
                        let x = self.open_local(ds, V::NONE);
                        opened.push(x);
                        x
                    } else {
                        self.w.dummy
                    };
                    te = self.push(te, x);
                    se = self.push(se, x);
                    if tbn.kind() == kind && sbn.kind() == kind {
                        (tt, st) = (tb, sb);
                        dt = self.eval(tbn.binder_type(), te, tsub)?;
                        ds = self.eval(sbn.binder_type(), se, ssub)?;
                        continue;
                    }
                    t = self.eval_node(tb, &tbn, te, tsub)?;
                    s = self.eval_node(sb, &sbn, se, ssub)?;
                    break;
                }
            }
            let same = if lam {
                self.tag(t) == Tag::Lam && self.tag(s) == Tag::Lam
            } else {
                matches!(self.tag(t), Tag::Pi | Tag::PiTyped)
                    && matches!(self.tag(s), Tag::Pi | Tag::PiTyped)
            };
            if !same {
                break self.def_eq(t, s);
            }
        };
        r
    }

    fn def_eq_core(&mut self, t: V, s: V) -> R<bool> {
        self.def_eq_core_in(t, s, false)
    }

    /// [`Vk::def_eq_core`]; `missed`: the two values are not identical and the memo of
    /// definitional equality was asked of them ([`Vk::def_eq_miss`]), which is not asked again.
    fn def_eq_core_in(&mut self, t: V, s: V, missed: bool) -> R<bool> {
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
        // What lazy delta's first step asks of the two sides' heads, when found here (FR73).
        let mut sides = Sides::new();
        // Two applications of the same definition: their arguments first, within a budget
        // (nano-lean's early argument probe), before reducing either side.
        if let (Some((a, la, ka)), Some((b, lb, kb))) = (self.const_head(t), self.const_head(s))
            && a == b
            && ka == kb
            && ka > 0
            && let Some(info) = self.delta_info(t)
            && self.levels_equiv(la, lb)
        {
            // The same constant at levels of the same number: the same answer for both.
            sides = Sides {
                left: (t, Some(info)),
                right: (s, Some(info)),
            };
            let h = info.1;
            let key = pair(t, s);
            // Arguments first for a regular definition alone (`d_t->get_hints().is_regular()` in
            // Lean's `lazy_delta_reduction_step`), outside `eagerReduce`, under which Lean runs
            // `reduce_nat` on open terms before it compares arguments
            // (`tests/elab/kernel_is_prop_issue.lean`).
            if !self.eager
                && matches!(h, ReducibilityHints::Regular(_))
                && !self.deq_fail.contains_key(&key)
                && !self.cases_alike(t, s)?
            {
                match self.probe_early(EARLY_PROBE, true, t, s)? {
                    Some(true) => {
                        if !self.open(t) && !self.open(s) {
                            self.refuse_as_lean(t)?;
                            self.refuse_as_lean(s)?;
                        }
                        return Ok(true);
                    }
                    Some(false) => {
                        self.deq_fail.insert(key, ());
                        self.log(super::region::Undo::DeqFail(key));
                    }
                    // Out of budget, no difference found: lazy delta still compares them in full
                    // for a deep head (spec 014 FR38).
                    None => {}
                }
            }
        }
        let mut t_n = super::dbg_scope!(self, "whnf_core1", self.whnf_core(t))?;
        let mut s_n = self.whnf_core(s)?;
        if (t_n != t || s_n != s)
            && let Some(r) = self.quick(t_n, s_n)?
        {
            return Ok(r);
        }
        if let Some(r) = self.proof_irrel(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.lazy_delta(&mut t_n, &mut s_n, sides)? {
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
        // spec 014 FR38: a side left a projection or a recursor application unreduced by lazy
        // delta's cheap reduction (FR37) is compared argument by argument before `whnf_core2`
        // reduces it in full: `dG.1 (coe (dG * dG) x) =?= dG.1 (coe dG (coe dG x))` holds by its
        // arguments, where reducing `dG.1` computed a 68,177-element array (a CFSG certificate).
        let stuck = self.reduces_at_head(t_n) || self.reduces_at_head(s_n);
        if stuck && self.def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        let t_nn = super::dbg_scope!(self, "whnf_core2", self.whnf_core(t_n))?;
        let s_nn = self.whnf_core(s_n)?;
        if t_nn != t_n || s_nn != s_n {
            return self.def_eq_core(t_nn, s_nn);
        }
        if !stuck && self.def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.eta(t_n, s_n)? || self.eta(s_n, t_n)? {
            return Ok(true);
        }
        if self.eta_struct(t_n, s_n)? || self.eta_struct(s_n, t_n)? {
            return Ok(true);
        }
        if let Some(r) = self.string_lit_expansion(t_n, s_n)? {
            return Ok(r);
        }
        if let Some(r) = self.string_lit_expansion(s_n, t_n)? {
            return Ok(r);
        }
        self.unit_like(t_n, s_n)
    }

    /// Whether a value is certainly not a proof, so that proof irrelevance needs no type
    /// inference (nano-lean's `statically_not_proof`): a sort, a Pi type or a literal; an
    /// application of a constant whose type, past its arguments, is a sort (a type); or
    /// one whose type's head is a constant of a sort above `Prop` (data); or a local of
    /// such a type.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn statically_not_proof(&self, v: V) -> bool {
        match self.tag(v) {
            Tag::Sort | Tag::Pi | Tag::PiTyped | Tag::Nat | Tag::NatBig | Tag::Str => true,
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

    fn proof_irrel(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.statically_not_proof(t) {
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
                let x = self.big(n.a) - 1u32;
                Some(self.mk_nat_owned(x))
            }
            Tag::App if n.c == 1 && V::of_field(n.a) == self.w.nat_succ => Some(self.arg(v, 0)),
            _ => None,
        }
    }

    fn def_eq_offset(&mut self, t: V, s: V) -> R<Option<bool>> {
        // `Nat.zero` and `Nat.succ` are literals' constructors only for the built-in `Nat` (spec
        // 014 FR20).
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(self.builtins().nat.then_some(true));
        }
        // spec 014 FR59: both sides' predecessors only when both have one (Lean's
        // `is_def_eq_offset` tests both first): a literal's is a value made for nothing otherwise.
        if !(self.is_nat_offset(t) && self.is_nat_offset(s)) || !self.builtins().nat {
            return self.def_eq_sum_offset(t, s);
        }
        let (Some(a), Some(b)) = (self.nat_pred(t), self.nat_pred(s)) else {
            return Ok(None);
        };
        Ok(Some(self.def_eq_core(a, b)?))
    }

    /// spec 014 FR70: `t` and `s` compared as `b₁ + k₁` and `b₂ + k₂` (literal `k`s past zero)
    /// when one of them is a sum of a literal (`Nat.add a k`, `HAdd.hAdd Nat Nat Nat i a k` whose
    /// instance unfolds to the built-in `Nat.add`, nested, with `Nat.succ` and literals): the
    /// smaller offset taken off both, as Lean's `is_def_eq_offset` takes one `Nat.succ` off both
    /// (`Nat.succ` is a constructor: `b₁ + k₁ ≡ b₂ + k₂` exactly when what is left is). Lazy delta
    /// unfolded `x + 57344 =?= x + 57343 + 1` through `Nat.add`'s structural recursion, one level of
    /// the literal at a time, when the two forms never met (Batteries' `Char.any._proof_1`: 32 to
    /// 48 s, as a worker's session had made the types).
    fn def_eq_sum_offset(&mut self, t: V, s: V) -> R<Option<bool>> {
        if !self.builtins().nat
            || !(self.may_be_sum(t) || self.may_be_sum(s))
            || !(self.may_be_offset(t) && self.may_be_offset(s))
        {
            return Ok(None);
        }
        let Some((bt, kt)) = self.nat_offset(t)? else {
            return Ok(None);
        };
        let Some((bs, ks)) = self.nat_offset(s)? else {
            return Ok(None);
        };
        let m = kt.min(ks);
        let (a, b) = (self.offset_value(bt, kt - m), self.offset_value(bs, ks - m));
        Ok(Some(self.def_eq_core(a, b)?))
    }

    /// Whether `v` may be a sum [`Vk::nat_offset`] reads: `Nat.add` or `HAdd.hAdd` applied to
    /// all their arguments (told by the head's name alone: the reading checks what it unfolds to).
    #[inline]
    fn may_be_sum(&self, v: V) -> bool {
        matches!(self.const_head(v), Some((c, _, 2)) if c == self.names.nat_add)
            || matches!(self.const_head(v), Some((c, _, 6)) if c == self.names.hadd_hadd)
    }

    /// Whether `v` may be an offset of [`Vk::nat_offset`]'s: a literal past zero, `Nat.succ`
    /// applied, or [`Vk::may_be_sum`].
    #[inline]
    fn may_be_offset(&self, v: V) -> bool {
        self.is_nat_offset(v) || self.may_be_sum(v)
    }

    /// spec 014 FR70: `v` as `b + k` with `k` past zero (`b` `None`: zero): a literal, `Nat.succ`
    /// of an offset or of anything, a sum of an offset or anything and a literal.
    fn nat_offset(&mut self, v: V) -> R<Option<(Option<V>, u64)>> {
        let (mut b, mut k) = (v, 0u64);
        loop {
            if self.is_nat_zero(b) {
                return Ok((k > 0).then_some((None, k)));
            }
            if let Some(x) = self.nat_small(b) {
                return Ok(k.checked_add(x).map(|s| (None, s)));
            }
            match self.offset_step(b)? {
                Some((a, j)) => match k.checked_add(j) {
                    Some(s) => (b, k) = (a, s),
                    None => return Ok(None),
                },
                None => return Ok((k > 0).then_some((Some(b), k))),
            }
        }
    }

    /// One step of [`Vk::nat_offset`]: `v` as `a + j` (`j` past zero), when it is `Nat.succ a`,
    /// `Nat.add a c` or a `HAdd.hAdd Nat Nat Nat i a c` that is `Nat.add a c` once its head
    /// unfolds, with `c` a literal in weak head normal form.
    fn offset_step(&mut self, v: V) -> R<Option<(V, u64)>> {
        let n = self.node(v);
        if n.tag != Tag::App {
            return Ok(None);
        }
        if n.c == 1 && V::of_field(n.a) == self.w.nat_succ {
            return Ok(Some((self.arg(v, 0), 1)));
        }
        let (a, c) = match self.const_head(v) {
            Some((f, ls, 2))
                if f == self.names.nat_add
                    && self.st.levels(ls).is_empty()
                    && self.builtins().nat_op(0) =>
            {
                (self.arg(v, 0), self.arg(v, 1))
            }
            Some((f, _, 6)) if f == self.names.hadd_hadd && self.adds_nat(v)? => {
                (self.arg(v, 4), self.arg(v, 5))
            }
            _ => return Ok(None),
        };
        let j = match self.nat_small(c) {
            Some(j) => Some(j),
            None => match self.probe(OFFSET_PROBE, |k| k.whnf(c))? {
                Some(w) => self.nat_small(w),
                None => None,
            },
        };
        Ok(j.filter(|&j| j > 0).map(|j| (a, j)))
    }

    /// Whether `v`, `HAdd.hAdd Nat Nat Nat i a c`, is `Nat.add a c` once its head unfolds (the
    /// instance `instHAdd Nat instAddNat`, or any that unfolds so): told by the kernel's own
    /// reductions, never by names, so that a forged prelude's instance is an ordinary definition
    /// (FR63), and only for the built-in `Nat.add`.
    fn adds_nat(&mut self, v: V) -> R<bool> {
        let nat = self.w.nat;
        if !self.builtins().nat_op(0) || (0..3).any(|i| self.arg(v, i) != nat) {
            return Ok(false);
        }
        let (a, c, add) = (self.arg(v, 4), self.arg(v, 5), self.names.nat_add);
        let r = self.probe(OFFSET_PROBE, |k| {
            let mut w = v;
            for _ in 0..8 {
                let u = k.whnf_core(w)?;
                if let Some((h, ls, 2)) = k.const_head(u)
                    && h == add
                    && k.st.levels(ls).is_empty()
                {
                    return Ok(k.arg(u, 0) == a && k.arg(u, 1) == c);
                }
                match k.unfold(u)? {
                    Some(x) => w = x,
                    None => return Ok(false),
                }
            }
            Ok(false)
        })?;
        Ok(r == Some(true))
    }

    /// The value `b + j` of an offset ([`Vk::nat_offset`]): `b` when `j` is zero, a literal
    /// when `b` is zero, `Nat.add b j` otherwise.
    fn offset_value(&mut self, b: Option<V>, j: u64) -> V {
        match b {
            None => self.mk_nat_small(j),
            Some(b) if j == 0 => b,
            Some(b) => {
                let add = self.mk_const(self.names.nat_add, LevelsId::EMPTY);
                let lit = self.mk_nat_small(j);
                self.mk_apps(add, &[b, lit])
            }
        }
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

    /// Lean's `try_unfold_proj_app`: an applied projection reduced with its structure in `whnf`,
    /// when that takes under [`super::whnf::PROJ_PROBE`] steps (spec 014 FR37). A bare
    /// projection, which `whnf_core_cheap` left, and an applied one whose structure computes at
    /// length wait for the other side to unfold instead (`List.brecOn.go … cbT ….1 0 =?=
    /// Function.comp …`, where one step of the right side lands on the left side's earlier form,
    /// evaluated `cbT` for over 7 minutes and 98 GiB, a CFSG certificate, gruszka-verify). Once
    /// neither side unfolds, `whnf_core2` reduces them.
    fn unfold_proj_app(&mut self, v: V) -> R<Option<V>> {
        let (h, k) = self.head(v);
        if k > 0
            && self.tag(h) == Tag::Proj
            && let Some(n) = self.probe(super::whnf::PROJ_PROBE, |c| c.whnf_core(v))?
        {
            return Ok((n != v).then_some(n));
        }
        Ok(None)
    }

    /// `v` unfolded and in `whnf_core`'s cheap form; `known`: the declaration of its head, when the
    /// caller found it ([`Vk::delta_info`]).
    fn unfold_whnf_core(&mut self, v: V, known: Option<&'a ConstantInfo>) -> R<V> {
        match self.unfold_with(v, known)? {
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

    fn lazy_delta_step(
        &mut self,
        t_n: &mut V,
        s_n: &mut V,
        past: &mut Past,
        wait: Wait,
        streak: &mut i32,
        sides: &mut Sides<'a>,
    ) -> R<Status> {
        if self.debug {
            self.debug_pairs.push((*t_n, *s_n));
        }
        let r = self.lazy_delta_step_in(t_n, s_n, past, wait, streak, sides);
        if self.debug {
            self.debug_pairs.pop();
        }
        r
    }

    /// Remembers `v`, a side about to be unfolded, for [`Vk::met_past`]: an application of a
    /// regular definition (the ones whose arguments Lean compares) or of an abbreviation (an
    /// instance such as `BEq.beq`'s: a CFSG certificate's comparison unfolded one side to the very
    /// `BEq.beq` application the other began at, and not remembering it computed a recursion
    /// for over 41 minutes and 124 GiB; gruszka-verify, Dec 15).
    fn remember(&self, past: &mut Past, right: bool, v: V, h: ReducibilityHints) {
        let side = if right {
            &mut past.right
        } else {
            &mut past.left
        };
        if side.len() < PAST
            && matches!(h, ReducibilityHints::Regular(_) | ReducibilityHints::Abbrev)
            && self.const_head(v).is_some_and(|(_, _, k)| k > 0)
        {
            side.push(v);
        }
    }

    /// A side that lands on the head of a form the other side unfolded through meets that
    /// earlier form, which reduces to the other side, so equal arguments there settle the
    /// comparison (compared within a budget, and remembered when they differ).
    #[cold]
    #[inline(never)]
    fn met_past(&mut self, t: V, s: V, past: &Past) -> R<bool> {
        let left = past.left.iter().map(|&p| (s, p));
        let right = past.right.iter().map(|&p| (t, p));
        for (cur, p) in left.chain(right) {
            // The very form the other side unfolded through: equal by transitivity.
            if cur == p {
                return Ok(true);
            }
            if let (Some((a, la, ka)), Some((b, lb, kb))) =
                (self.const_head(cur), self.const_head(p))
                && a == b
                && ka == kb
                && self.levels_equiv(la, lb)
            {
                let key = pair(cur, p);
                if self.deq_fail.contains_key(&key) {
                    continue;
                }
                if self.probe(PAST_PROBE, |k| k.def_eq_args(cur, p))? == Some(true) {
                    return Ok(true);
                }
                self.deq_fail.insert(key, ());
                self.log(super::region::Undo::DeqFail(key));
            }
        }
        Ok(false)
    }

    fn lazy_delta_step_in(
        &mut self,
        t_n: &mut V,
        s_n: &mut V,
        past: &mut Past,
        wait: Wait,
        streak: &mut i32,
        sides: &mut Sides<'a>,
    ) -> R<Status> {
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
            eprintln!(
                "delta {} =?= {} [{:?} {:?}] #{} #{}",
                h(self, *t_n),
                h(self, *s_n),
                hint(self, *t_n),
                hint(self, *s_n),
                t_n.0,
                s_n.0
            );
            if slean_base::debug("trace-pp") {
                eprintln!("    {}\n    {}", self.pp(*t_n, 6), self.pp(*s_n, 6));
            }
        }
        let it = self.side_delta(&mut sides.left, *t_n);
        let is = self.side_delta(&mut sides.right, *s_n);
        let (ht, hs) = (it.map(|(_, h)| h), is.map(|(_, h)| h));
        // The declarations of the two heads, for their unfolding.
        let (dt, ds) = (it.map(|(d, _)| d), is.map(|(d, _)| d));
        if !past.is_empty() && self.met_past(*t_n, *s_n, past)? {
            return Ok(Status::Equal);
        }
        match (ht, hs) {
            (None, None) => return Ok(Status::Unknown),
            (Some(_), None) => {
                if let Some(s2) = self.unfold_proj_app(*s_n)? {
                    *s_n = s2;
                } else {
                    *t_n = self.unfold_whnf_core(*t_n, dt)?;
                }
            }
            (None, Some(_)) => {
                if let Some(t2) = self.unfold_proj_app(*t_n)? {
                    *t_n = t2;
                } else {
                    *s_n = self.unfold_whnf_core(*s_n, ds)?;
                }
            }
            (Some(_), Some(hs)) if wait == Wait::Left => {
                // spec 014 FR34: the left side's `Nat` operation waits for the right side.
                self.remember(past, true, *s_n, hs);
                *s_n = self.unfold_whnf_core(*s_n, ds)?;
            }
            (Some(ht), Some(_)) if wait == Wait::Right => {
                self.remember(past, false, *t_n, ht);
                *t_n = self.unfold_whnf_core(*t_n, dt)?;
            }
            (Some(ht), Some(hs)) => {
                let c = fair(compare_hints(ht, hs), streak);
                if c < 0 {
                    self.remember(past, false, *t_n, ht);
                    *t_n = self.unfold_whnf_core(*t_n, dt)?;
                } else if c > 0 {
                    self.remember(past, true, *s_n, hs);
                    *s_n = self.unfold_whnf_core(*s_n, ds)?;
                } else {
                    // Lean compares the arguments of a common head first only for regular
                    // definitions.
                    if let (Some((ct, lt, kt)), Some((cs, ls, ks))) =
                        (self.const_head(*t_n), self.const_head(*s_n))
                        && kt > 0
                        && ks > 0
                        && ct == cs
                    {
                        let regular = matches!(ht, ReducibilityHints::Regular(_));
                        let key = pair(*t_n, *s_n);
                        if regular
                            && !self.deq_fail.contains_key(&key)
                            && !self.cases_alike(*t_n, *s_n)?
                        {
                            // On a budget when the head is shallow (`EARLY_PROBE`; spec 014 FR38):
                            // a failing comparison of the arguments may cost what unfolding both
                            // sides does not (`Equiv.trans (dG * dG) dG =?= Equiv.trans dG (dG *
                            // dG)` computed `dG`, a 68,177-element array, to tell `dG` from `dG *
                            // dG`, for over 5 minutes and 120 GiB, a CFSG certificate). A deep head
                            // compares them in full, as Lean: unfolding it may cost more
                            // (`List.utf8Encode` (height 13) of two 10,000-character lists, equal
                            // in more steps than the budget, took over 21 minutes unfolded).
                            let (t0, s0) = (*t_n, *s_n);
                            if self.levels_equiv(lt, ls)
                                && if args_on_budget(ht) {
                                    self.probe(EARLY_PROBE, |k| k.def_eq_args(t0, s0))?
                                        == Some(true)
                                } else {
                                    self.def_eq_args(t0, s0)?
                                }
                            {
                                return Ok(Status::Equal);
                            }
                            self.deq_fail.insert(key, ());
                            self.log(super::region::Undo::DeqFail(key));
                        }
                    }
                    // Both sides unfold, both remembered (spec 014 FR35): one may land on the
                    // other's earlier form (`uPtArrs[0]!` on `permArrs[0]!`).
                    self.remember(past, false, *t_n, ht);
                    self.remember(past, true, *s_n, hs);
                    *t_n = self.unfold_whnf_core(*t_n, dt)?;
                    *s_n = self.unfold_whnf_core(*s_n, ds)?;
                }
            }
        }
        Ok(match self.quick(*t_n, *s_n)? {
            Some(true) => Status::Equal,
            Some(false) => Status::Diff,
            None => Status::Continue,
        })
    }

    /// spec 014 FR47: whether `t` and `s`, applications of one definition whose value cases on an
    /// argument ([`Vk::case_major`]), take the same branch: that argument is the same constructor
    /// application or literal on both sides, or reduces (within [`ABBREV_PROBE`] steps) to an
    /// application of the same constructor on both. Unfolding both sides then lands on the same
    /// branch, which reads only some of the other arguments, while comparing every argument
    /// first may compare what neither side reads (`false && x =?= false && y` compared `x` with
    /// `y`, two 600-element array computations, before taking the branch `false` of both: the
    /// Lean Kernel Arena's `perf/short-circuit-and`).
    fn cases_alike(&mut self, t: V, s: V) -> R<bool> {
        let Some((c, _, k)) = self.const_head(t) else {
            return Ok(false);
        };
        let Some(j) = self.case_major(c)? else {
            return Ok(false);
        };
        if j >= k || self.head(s).1 != k {
            return Ok(false);
        }
        let (a, b) = (self.arg(t, j), self.arg(s, j));
        if a == b {
            return Ok(self.ctor_of(a).is_some());
        }
        let (Some(a), Some(b)) = (
            self.probe(ABBREV_PROBE, |k| k.whnf(a))?,
            self.probe(ABBREV_PROBE, |k| k.whnf(b))?,
        ) else {
            return Ok(false);
        };
        Ok(match (self.ctor_of(a), self.ctor_of(b)) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        })
    }

    /// The constructor `v` applies: a constructor application's, `Nat.zero` or `Nat.succ` for a
    /// `Nat` literal (of the built-in `Nat`, spec 014 FR20), `String.mk`'s name's stand-in
    /// `NameId::ANONYMOUS` for a string literal.
    fn ctor_of(&mut self, v: V) -> Option<NameId> {
        match self.node(v).tag {
            Tag::Nat | Tag::NatBig if self.builtins().nat => Some(if self.is_nat_zero(v) {
                self.names.nat_zero
            } else {
                self.names.nat_succ
            }),
            Tag::Str => Some(NameId::ANONYMOUS),
            _ => {
                let (c, _, _) = self.const_head(v)?;
                matches!(self.decl(c), Some(ConstantInfo::Ctor(_))).then_some(c)
            }
        }
    }

    /// spec 014 FR47: the argument definition `c`'s value cases on: the value is `fun x₁ … xₙ =>
    /// r a₁ … aₘ` for a recursor `r` whose major premise is one of the `xᵢ`, or for a definition
    /// `r` that cases on its argument `aⱼ`, one of the `xᵢ` (a matcher), at most [`CASE_DEPTH`]
    /// definitions deep; once a session.
    fn case_major(&mut self, c: NameId) -> R<Option<u32>> {
        if let Some(&m) = self.case_majors.get(&c) {
            return Ok(m);
        }
        let m = self.case_major_in(c, CASE_DEPTH)?;
        self.case_majors.insert(c, m);
        Ok(m)
    }

    fn case_major_in(&mut self, c: NameId, depth: u32) -> R<Option<u32>> {
        self.ensure_const(c)?;
        let Some(ConstantInfo::Defn(d)) = self.decl(c) else {
            return Ok(None);
        };
        let mut e = if L::LOADS {
            self.def_value(c, d.value)?
        } else {
            d.value
        };
        let mut arity = 0u32;
        while let Shape::Lam(_, b) = self.ex(e).shape() {
            arity += 1;
            e = b;
        }
        let mut args: smallvec::SmallVec<[ExprId; 8]> = smallvec::SmallVec::new();
        while let Shape::App(f, a) = self.ex(e).shape() {
            args.push(a);
            e = f;
        }
        args.reverse();
        let Shape::Const(h, _) = self.ex(e).shape() else {
            return Ok(None);
        };
        self.ensure_const(h)?;
        let at = match self.decl(h) {
            Some(ConstantInfo::Rec(r)) => {
                Some((r.num_params + r.num_motives + r.num_minors + r.num_indices) as usize)
            }
            Some(ConstantInfo::Defn(_)) if depth > 0 => {
                self.case_major_in(h, depth - 1)?.map(|j| j as usize)
            }
            _ => None,
        };
        Ok(
            match at.and_then(|j| args.get(j)).map(|&a| self.ex(a).shape()) {
                Some(Shape::BVar(i)) if i < arity => Some(arity - 1 - i),
                _ => None,
            },
        )
    }

    /// spec 014 FR42: Lean's kernel evaluates a closed built-in `Nat` operation at the top of each
    /// lazy delta step (`reduce_nat`), its arguments first, where the limits on its numerals, or on
    /// those an argument computes (`Nat.mod (…) (2 ^ 4294967296)`), can refuse the declaration. Where this kernel settles a comparison without evaluating such a side (the
    /// early argument probe, FR34's argument probe and its wait), it evaluates the side all the
    /// same, on a small budget, for those refusals only: the value is dropped, and a side whose
    /// arguments are not literals within the budget is left as it is.
    fn refuse_as_lean(&mut self, v: V) -> R<()> {
        if self.is_nat_op_app(v) {
            self.replay_on_own_budget(|k| k.reduce_nat(v))?;
        }
        Ok(())
    }

    /// spec 014 FR42: `f`, a replay for Lean's refusals, on [`ABBREV_PROBE`] steps of its own: never
    /// on the budget of a probe it runs in, which it would spend (a comparison settled inside an
    /// argument probe replayed the evaluation of `[2, slowC, 1].sum`'s other side, spent the probe's
    /// budget, and the probe's failure had `slowC`, 2^21 steps, evaluated: the Lean Kernel Arena's
    /// unfold-before-literal, 1.2 s).
    fn replay_on_own_budget<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let outer = std::mem::replace(&mut self.budget, u64::MAX);
        let r = self.probe(ABBREV_PROBE, f);
        self.budget = outer;
        r
    }

    /// `lazy_delta_reduction`; updates both sides even when it returns `None`.
    /// Lazy delta on `t_n` and `s_n`; `sides`: what the caller found of their heads ([`Sides`]).
    fn lazy_delta(&mut self, t_n: &mut V, s_n: &mut V, mut sides: Sides<'a>) -> R<Option<bool>> {
        let mut past = Past::new();
        let mut streak = 0i32;
        // The side FR34 last left unevaluated, once FR42 evaluated it.
        let mut checked = V::NONE;
        loop {
            if let Some(r) = self.def_eq_offset(*t_n, *s_n)? {
                return Ok(Some(r));
            }
            let mut wait = Wait::Neither;
            let closed = !self.open(*t_n) && !self.open(*s_n);
            if closed || self.eager {
                let (t_op, s_op) = (self.is_nat_op_app(*t_n), self.is_nat_op_app(*s_n));
                if !self.eager && (t_op || s_op) {
                    wait = nat_wait(
                        t_op,
                        s_op,
                        self.side_delta(&mut sides.left, *t_n).is_some(),
                        self.side_delta(&mut sides.right, *s_n).is_some(),
                    );
                }
                // spec 014 FR34: outside `eagerReduce`, the same closed `Nat` operation on both
                // sides settles on equal arguments before either side is evaluated. Under
                // `eagerReduce`, stock Lean calls `reduce_nat` directly first.
                if !self.eager
                    && t_op
                    && s_op
                    && let (Some((ct, _, _)), Some((cs, _, _))) =
                        (self.const_head(*t_n), self.const_head(*s_n))
                    && ct == cs
                {
                    let key = pair(*t_n, *s_n);
                    if !self.deq_fail.contains_key(&key) {
                        let (t0, s0) = (*t_n, *s_n);
                        if self.probe(ABBREV_PROBE, |k| k.def_eq_args(t0, s0))? == Some(true) {
                            if closed {
                                self.refuse_as_lean(t0)?;
                                self.refuse_as_lean(s0)?;
                            }
                            return Ok(Some(true));
                        }
                        self.deq_fail.insert(key, ());
                        self.log(super::region::Undo::DeqFail(key));
                    }
                }
                let waiting = match wait {
                    Wait::Left => *t_n,
                    Wait::Right => *s_n,
                    Wait::Neither => V::NONE,
                };
                if closed && waiting != V::NONE && waiting != checked {
                    self.refuse_as_lean(waiting)?;
                    checked = waiting;
                }
                if self.debug {
                    self.debug_ctx.push("lazy-nat");
                }
                let rt = if wait == Wait::Left {
                    Ok(None)
                } else {
                    self.reduce_nat(*t_n)
                };
                if self.debug {
                    self.debug_ctx.pop();
                }
                if let Some(tv) = rt? {
                    return Ok(Some(self.def_eq_core(tv, *s_n)?));
                } else if wait != Wait::Right
                    && let Some(sv) = self.reduce_nat(*s_n)?
                {
                    return Ok(Some(self.def_eq_core(*t_n, sv)?));
                }
            }
            match self.lazy_delta_step(t_n, s_n, &mut past, wait, &mut streak, &mut sides)? {
                Status::Continue => {}
                Status::Unknown => return Ok(None),
                Status::Equal => return Ok(Some(true)),
                Status::Diff => return Ok(Some(false)),
            }
        }
    }

    /// `lazy_delta_proj_reduction`: `t.i =?= s.i` by unfolding the structures lazily.
    fn lazy_delta_proj(&mut self, mut t_n: V, mut s_n: V, sname: NameId, idx: u32) -> R<bool> {
        let mut past = Past::new();
        let mut streak = 0i32;
        let mut sides = Sides::new();
        loop {
            match self.lazy_delta_step(
                &mut t_n,
                &mut s_n,
                &mut past,
                Wait::Neither,
                &mut streak,
                &mut sides,
            )? {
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

    /// The arguments of two applications with the same number of arguments, pairwise, last to
    /// first as Lean's `is_def_eq_args` (spec 014 FR35): the last arguments (an index, a list's
    /// tail) tell two applications apart cheaply where the first ones (a whole array) may cost a
    /// computation.
    /// The early argument probe of two applications of a common head ([`Vk::def_eq_core`]): their
    /// arguments compared within `budget` steps, as [`Vk::probe`] (`None` when the steps run out).
    /// For a regular definition (spec 014 FR67), a probe inside another takes what the enclosing
    /// one has left, so that the comparisons inside a probe are cut only where it is; and a probe at
    /// the top that runs out is made again with twice the steps, up to [`EARLY_PROBE_MAX`]. A chain
    /// of n nested applications of one definition whose arguments agree (`Nat.add (… (Nat.add 0
    /// x₁) …) xₙ` on both sides) is then compared in O(n) steps: with a budget of its own at each
    /// link, the links past it fell back to unfolding, and each of the n comparisons that unfolding
    /// made probed the chain again, n·EARLY_PROBE steps (the arena's `perf/unit-like-eta-fail`, 18 s
    /// for 20,000 links, AITP 0.07 s).
    fn probe_early(&mut self, budget: u64, regular: bool, t: V, s: V) -> R<Option<bool>> {
        if !regular {
            return self.probe(budget, |k| k.def_eq_args(t, s));
        }
        let mut b = if self.budget == u64::MAX {
            budget
        } else {
            self.budget
        };
        loop {
            let r = self.probe(b, |k| k.def_eq_args(t, s))?;
            if r.is_none() && self.budget == u64::MAX && b < EARLY_PROBE_MAX {
                b *= 2;
                continue;
            }
            return Ok(r);
        }
    }

    #[allow(clippy::indexing_slicing)] // `i` runs below both spines' lengths, checked equal
    fn def_eq_args(&mut self, t: V, s: V) -> R<bool> {
        let ta = self.args(t);
        let sa = self.args(s);
        if ta.len() != sa.len() {
            return Ok(false);
        }
        let mask = match self.const_head(t) {
            Some((c, _, k)) => self.relevant_args(c, k),
            None => u64::MAX,
        };
        for i in arg_order(ta.len(), true) {
            if i < 64 && mask >> i & 1 == 0 {
                continue;
            }
            let (a, b) = (ta[i], sa[i]);
            if !self.def_eq(a, b)? {
                if crate::trace_delta() {
                    eprintln!(
                        "args: arg {i} differs: {} =?= {}",
                        self.pp(a, 3),
                        self.pp(b, 3)
                    );
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The arguments (of the first 64) that two applications of constant `c` to `k`
    /// arguments must agree on to be equal, as a mask (nano-lean's `relevant`). An
    /// argument the definition's body does not mention is not one: both sides unfold to
    /// the same term whatever it is. Nor is a proof whose proposition mentions only
    /// arguments that are compared: equal propositions have equal proofs. Comparing only
    /// these arguments decides equality when they agree and decides nothing when they
    /// do not.
    pub(super) fn relevant_args(&mut self, c: NameId, k: u32) -> u64 {
        let stable = self.stable_const(c);
        let cached = match stable {
            Some(sc) => self.arg_masks.get(&(sc, k)).copied(),
            None => self.arg_masks_local.get(&(c.0, k)).copied(),
        };
        if let Some(m) = cached {
            return m;
        }
        let k64 = k.min(64);
        let all = if k64 == 64 {
            u64::MAX
        } else {
            (1u64 << k64) - 1
        };
        let mut mask = all;
        let Some(d) = self.decl(c) else {
            return mask;
        };
        // Only skip proof-irrelevant arguments whose `Prop` domain mentions exclusively compared
        // arguments (matching stock Lean's `is_def_eq_proof_irrel`). Never skip unused non-proof
        // arguments: stock Lean's `is_def_eq_args` still compares them and enforces `Nat`
        // evaluation limits at arbitrary nesting depth, independent of lazy value loading
        // (spec 014 FR42).
        let mut ty = d.cval().ty;
        let mut doms: smallvec::SmallVec<[ExprId; 16]> = smallvec::SmallVec::new();
        for i in 0..k64 {
            let Shape::Pi(dom, b) = self.ex(ty).shape() else {
                break;
            };
            if mask >> i & 1 == 1 && self.is_prop_type(dom, &mut doms) {
                // The proposition's variables: arguments `i - 1 - j`, all compared.
                let s = self.support(dom);
                let compared = s != u64::MAX && {
                    let mut ok = true;
                    let mut m = s;
                    while m != 0 {
                        let j = m.trailing_zeros();
                        m &= m - 1;
                        if j >= i || mask >> (i - 1 - j) & 1 == 0 {
                            ok = false;
                            break;
                        }
                    }
                    ok
                };
                if compared {
                    mask &= !(1 << i);
                }
            }
            doms.push(dom);
            ty = b;
        }
        match stable {
            Some(sc) => {
                self.arg_masks.insert((sc, k), mask);
            }
            None => {
                self.arg_masks_local.insert((c.0, k), mask);
            }
        }
        mask
    }

    /// Whether term `e` (under binders whose types are `doms`, innermost last) is a
    /// proposition, judging by its head's declared type (nano-lean's `prop_type`).
    #[allow(clippy::indexing_slicing)] // a position found in the list it indexes
    fn is_prop_type(&self, e: ExprId, doms: &mut smallvec::SmallVec<[ExprId; 16]>) -> bool {
        if let Shape::Pi(d, b) = self.ex(e).shape() {
            doms.push(d);
            let r = self.is_prop_type(b, doms);
            doms.pop();
            return r;
        }
        let mut h = e;
        let mut nargs = 0u32;
        while let Shape::App(f, _) = self.ex(h).shape() {
            h = f;
            nargs += 1;
        }
        let ty = match self.ex(h).shape() {
            Shape::Const(n, _) => match self.decl(n) {
                Some(d) => d.cval().ty,
                None => return false,
            },
            Shape::BVar(idx) => match doms.len().checked_sub(idx as usize + 1) {
                Some(i) => doms[i],
                None => return false,
            },
            _ => return false,
        };
        self.strip_pis(ty, nargs).is_some_and(|s| {
            matches!(self.ex(s).shape(), Shape::Sort(l) if matches!(self.st.level_view(l), LevelView::Zero))
        })
    }

    /// Whether `v` is an application of a projection or of a recursor or quotient constant: what
    /// `whnf_core` reduces past its head, and `whnf_core_cheap` may leave (spec 014 FR38).
    fn reduces_at_head(&self, v: V) -> bool {
        let (h, k) = self.head(v);
        match self.tag(h) {
            Tag::Proj => k > 0,
            Tag::Const => {
                k > 0
                    && matches!(
                        self.decl(NameId(self.node(h).a)),
                        Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                    )
            }
            _ => false,
        }
    }

    /// `is_def_eq_app`: same head and pairwise equal arguments.
    #[allow(clippy::indexing_slicing)] // `i` runs below both spines' lengths, checked equal
    fn def_eq_app(&mut self, t: V, s: V) -> R<bool> {
        let (nt, ns) = (self.node(t), self.node(s));
        if nt.tag != Tag::App || ns.tag != Tag::App || nt.c != ns.c {
            return Ok(false);
        }
        let (ht, hs) = (V::of_field(nt.a), V::of_field(ns.a));
        if !self.def_eq(ht, hs)? {
            return Ok(false);
        }
        let ta = self.args(t);
        let sa = self.args(s);
        let head = self.const_head(t);
        let mask = match head {
            Some((c, _, k)) => self.relevant_args(c, k),
            None => u64::MAX,
        };
        // A recursive type's constructor application (a list cell) compares its arguments last to
        // first (spec 014 FR35): its last ones (the tail) tell it apart cheaply where its first
        // ones may cost a computation. Other applications, structures' included, first to last as
        // Lean's `is_def_eq_app` (all last to first costs Mathlib 4%, every constructor 1.5%).
        let ctor = head.is_some_and(|(c, _, _)| match self.decl(c) {
            Some(ConstantInfo::Ctor(cv)) => {
                matches!(self.decl(cv.induct), Some(ConstantInfo::Induct(iv)) if iv.is_rec)
            }
            _ => false,
        });
        for i in arg_order(ta.len().min(sa.len()), ctor) {
            if i < 64 && mask >> i & 1 == 0 {
                continue;
            }
            if !self.def_eq(ta[i], sa[i])? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lambda eta: `t` a lambda, `s` not.
    fn eta(&mut self, t: V, s: V) -> R<bool> {
        if self.tag(t) != Tag::Lam || self.tag(s) == Tag::Lam {
            return Ok(false);
        }
        let st = self.type_of(s)?;
        let s_type = self.whnf(st)?;
        if !matches!(self.tag(s_type), Tag::Pi | Tag::PiTyped) {
            return Ok(false);
        }
        let d = V::of_field(self.node(s_type).d);
        let dt = self.dom(t)?;
        if dt != d && !self.def_eq(dt, d)? {
            return Ok(false);
        }
        self.with_local(d, V::NONE, |k, x| {
            let a = k.inst(t, x)?;
            let b = k.apply(s, &[x])?;
            k.def_eq(a, b)
        })
    }

    /// Structure eta: `s` a constructor application of a non-recursive structure.
    fn eta_struct(&mut self, t: V, s: V) -> R<bool> {
        let Some((c, _, k)) = self.const_head(s) else {
            return Ok(false);
        };
        let Some(ConstantInfo::Ctor(cv)) = self.decl(c) else {
            return Ok(false);
        };
        if k != cv.num_params + cv.num_fields || self.structure_ctor(cv.induct).is_none() {
            return Ok(false);
        }
        let (np, induct) = (cv.num_params as usize, cv.induct);
        let tt = self.type_of(t)?;
        let ts = self.type_of(s)?;
        if !self.def_eq(tt, ts)? {
            return Ok(false);
        }
        let args = self.args(s);
        for (i, &a) in args.iter().enumerate().skip(np) {
            let p = self.proj(induct, (i - np) as u32, t);
            if !self.def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn string_lit_expansion(&mut self, t: V, s: V) -> R<Option<bool>> {
        if self.tag(t) == Tag::Str
            && let Some((c, ls, 1)) = self.const_head(s)
            && c == self.names.string_of_list
            && self.st.levels(ls).is_empty()
        {
            let e = self.str_to_ctor(t)?;
            let w = self.whnf(e)?;
            return Ok(Some(self.def_eq_core(w, s)?));
        }
        Ok(None)
    }

    /// `is_def_eq_unit_like`: values of a structure without fields are equal.
    fn unit_like(&mut self, t: V, s: V) -> R<bool> {
        let tt = self.type_of(t)?;
        let t_type = self.whnf(tt)?;
        let Some((i, _, _)) = self.const_head(t_type) else {
            return Ok(false);
        };
        match self.structure_ctor(i) {
            Some(cv) if cv.num_fields == 0 => {}
            _ => return Ok(false),
        }
        let ts = self.type_of(s)?;
        self.def_eq_core(t_type, ts)
    }
}

#[cfg(test)]
mod tests {
    use super::super::value::V;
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

    /// spec 014 FR70: in Lean's prelude (the arena's `nat-native` export), `x + 57344` and
    /// `x + 57343 + 1` (`HAdd.hAdd` with `instHAdd Nat instAddNat`, numerals `OfNat.ofNat`) compare
    /// as offsets, equal, and `x + 57343 + 2` unequal; an `HAdd.hAdd` whose instance unfolds to
    /// another operation than `Nat.add` (`instMulNat`'s) is no sum (positive control: the same
    /// terms with `instAddNat`).
    #[test]
    fn a_sum_of_a_literal_compares_as_an_offset() {
        let z = include_bytes!("../../tests/data/bad-prelude/nat-native.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut w: Vk<'_> = Vk::new(&ex.store, &env);
        assert!(w.builtins().nat_op(0), "Lean's `Nat.add` is native");
        let nat = w.w.nat;
        let zero1 = w.st.intern_levels(&[LevelId::ZERO]);
        let zero3 = w.st.intern_levels(&[LevelId::ZERO; 3]);
        let cst = |w: &mut Vk<'_>, s: &str, ls: LevelsId| {
            let n = w.st.mk_name_from_dotted(s);
            w.mk_const(n, ls)
        };
        let (hadd, inst_hadd, add_nat, mul_nat) = (
            cst(&mut w, "HAdd.hAdd", zero3),
            cst(&mut w, "instHAdd", zero1),
            cst(&mut w, "instAddNat", LevelsId::EMPTY),
            cst(&mut w, "instMulNat", LevelsId::EMPTY),
        );
        let (of_nat, inst_of_nat) = (
            cst(&mut w, "OfNat.ofNat", zero1),
            cst(&mut w, "instOfNatNat", LevelsId::EMPTY),
        );
        let lit = |w: &mut Vk<'_>, n: u64| {
            let raw = w.mk_nat_small(n);
            let inst = w.mk_app(inst_of_nat, raw);
            w.mk_apps(of_nat, &[nat, raw, inst])
        };
        let x = w.open_local(nat, V::NONE);
        let plus = w.mk_apps(inst_hadd, &[nat, add_nat]);
        let times = w.mk_apps(inst_hadd, &[nat, mul_nat]);
        let add = |w: &mut Vk<'_>, i: V, a: V, b: V| w.mk_apps(hadd, &[nat, nat, nat, i, a, b]);
        let (k0, k1, k1m, k2) = (
            lit(&mut w, 57344),
            lit(&mut w, 1),
            lit(&mut w, 57343),
            lit(&mut w, 2),
        );
        let t = add(&mut w, plus, x, k0);
        let inner = add(&mut w, plus, x, k1m);
        let s = add(&mut w, plus, inner, k1);
        let s2 = add(&mut w, plus, inner, k2);
        assert_eq!(w.def_eq_sum_offset(t, s).expect("no failure"), Some(true));
        assert_eq!(w.def_eq_sum_offset(t, s2).expect("no failure"), Some(false));
        // The same sums with `instMulNat`: no offsets.
        let tm = add(&mut w, times, x, k0);
        let inner_m = add(&mut w, times, x, k1m);
        let sm = add(&mut w, times, inner_m, k1);
        assert_eq!(w.def_eq_sum_offset(tm, sm).expect("no failure"), None);
    }

    /// spec 014 FR33: a side that reaches the very form the other side unfolded through settles
    /// the comparison, and an abbreviation's application is remembered as a regular
    /// definition's is.
    #[test]
    fn a_side_meeting_the_other_s_past_form_is_equal() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let x = w.mk_nat_small(7);
        let p = w.mk_app(w.w.nat_succ, x);
        let mut past = super::Past::new();
        w.remember(
            &mut past,
            true,
            p,
            slean_term::decl::ReducibilityHints::Abbrev,
        );
        assert_eq!(past.len(), 1, "an abbreviation's application is remembered");
        let other = w.mk_nat_small(9);
        assert!(w.met_past(p, other, &past).expect("no error"));
    }

    /// spec 014 FR37: a bare projection left in `whnf_core` is not forced while the other side
    /// unfolds (`try_unfold_proj_app` forces only applied projections), and `whnf_core_cheap`
    /// leaves a projection of a structure it cannot reduce as it is.
    #[test]
    fn a_cheap_projection_waits_for_a_structure_that_computes_at_length() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let ty = w.mk_sort(LevelId::ZERO);
        let x = w.open_local(ty, super::super::value::V::NONE);
        let p = w.intern(super::super::value::Node::new(
            super::super::value::Tag::Proj,
            true,
            0,
            0,
            x.0,
            0,
        ));
        assert_eq!(w.unfold_proj_app(p).expect("no error"), None, "not forced");
        assert_eq!(w.whnf_core_cheap(p).expect("no error"), p);
        w.close(x);
    }

    /// spec 014 FR38: the arguments of a shallow regular head are compared on a budget, a deep
    /// one's in full.
    #[test]
    fn only_a_shallow_head_s_arguments_are_compared_on_a_budget() {
        use slean_term::decl::ReducibilityHints::{Abbrev, Opaque, Regular};
        assert!(super::args_on_budget(Regular(2)), "Equiv.trans");
        assert!(super::args_on_budget(Regular(super::SHALLOW_HEIGHT)));
        assert!(!super::args_on_budget(Regular(13)), "List.utf8Encode");
        assert!(!super::args_on_budget(Abbrev));
        assert!(!super::args_on_budget(Opaque));
    }

    /// spec 014 FR36: after sixteen unfoldings of one side in a row the other side takes a step,
    /// either way; a step of both sides ends the run.
    #[test]
    fn a_side_unfolded_sixteen_times_in_a_row_lets_the_other_step() {
        let mut s = 0;
        for _ in 0..16 {
            assert_eq!(super::fair(-1, &mut s), -1);
        }
        assert_eq!(super::fair(-1, &mut s), 1, "the right side steps");
        assert_eq!(s, 0);
        assert_eq!(super::fair(-1, &mut s), -1);
        let mut s = 0;
        for _ in 0..16 {
            assert_eq!(super::fair(1, &mut s), 1);
        }
        assert_eq!(super::fair(1, &mut s), -1, "the left side steps");
        let mut s = 5;
        assert_eq!(super::fair(0, &mut s), 0);
        assert_eq!(s, 0, "a step of both sides ends the run");
    }

    /// spec 014 FR35: same-head arguments compare last to first (Lean's `is_def_eq_args`), and a
    /// recursive type's constructor cell its tail first; others first to last.
    #[test]
    fn arguments_compare_last_to_first_where_the_tail_tells_them_apart() {
        assert_eq!(super::arg_order(3, true).collect::<Vec<_>>(), [2, 1, 0]);
        assert_eq!(super::arg_order(3, false).collect::<Vec<_>>(), [0, 1, 2]);
        assert_eq!(super::arg_order(0, true).count(), 0);
    }

    /// spec 014 FR34: a side applying a built-in `Nat` operation waits while the other side applies
    /// none and can still unfold; with the same operation on both sides, or nothing left to
    /// unfold on the other side, neither waits.
    #[test]
    fn a_nat_operation_waits_for_the_other_side_to_unfold() {
        use super::{Wait, nat_wait};
        assert_eq!(nat_wait(true, false, true, true), Wait::Left);
        assert_eq!(nat_wait(false, true, true, true), Wait::Right);
        assert_eq!(
            nat_wait(true, true, true, true),
            Wait::Neither,
            "both are operations"
        );
        assert_eq!(
            nat_wait(true, false, true, false),
            Wait::Neither,
            "the other side cannot unfold: evaluate"
        );
        assert_eq!(nat_wait(false, false, true, true), Wait::Neither);
    }

    /// spec 014 FR33: each side's forms are remembered apart: a side that filled its own room
    /// leaves the other side's, whose first form is still met.
    #[test]
    fn a_side_s_forms_do_not_take_the_other_side_s_room() {
        let store = slean_term::Store::new().freeze();
        let env = crate::build_env(&store, &[]).expect("an empty environment");
        let mut w: Vk<'_> = Vk::new(&store, &env);
        let mut past = super::Past::new();
        let hint = slean_term::decl::ReducibilityHints::Regular(1);
        for i in 0..super::PAST as u64 + 2 {
            let x = w.mk_nat_small(10 + i);
            let r = w.mk_app(w.w.nat_succ, x);
            w.remember(&mut past, true, r, hint);
        }
        assert_eq!(past.len(), super::PAST, "the right side's room is full");
        let x = w.mk_nat_small(1);
        let l = w.mk_app(w.w.nat_succ, x);
        w.remember(&mut past, false, l, hint);
        assert_eq!(past.len(), super::PAST + 1, "the left side's form is kept");
        let other = w.mk_nat_small(9);
        assert!(w.met_past(other, l, &past).expect("no error"));
    }

    /// spec 014 FR83: `f (fun y => x)` with `x := c` and `f (fun y => c)` are one term to Lean's
    /// kernel, which instantiates it, and two values here, whose closures hold two terms and two
    /// environments. They are found the same; with another constant for `x` they are not; both are
    /// remembered. No constant is declared: a comparison that unfolded or inferred would fail.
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
        let (x_is_c, x_is_d) = (w.push(EnvId::EMPTY, c), w.push(EnvId::EMPTY, d));
        let instantiated = applied(&mut w, over_x, x_is_c);
        let written = applied(&mut w, over_c, EnvId::EMPTY);
        let other = applied(&mut w, over_x, x_is_d);
        assert_ne!(instantiated, written, "two values");
        assert!(w.same_term(instantiated, written).expect("no error"));
        assert!(!w.same_term(other, written).expect("no error"));
        let remembered = |w: &Vk<'_>, a, b| w.same_terms.get(&super::pair(a, b)).copied();
        assert_eq!(remembered(&w, instantiated, written), Some(true));
        assert_eq!(remembered(&w, other, written), Some(false));
        assert!(w.scope.is_empty(), "the binder's variable is closed");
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
        assert!(w.scope.is_empty(), "the outer binder's local is closed");
    }

    /// spec 014 FR42: a comparison settled by its arguments (the early argument probe, FR34's
    /// argument probe, lazy delta's probe of an abbreviation's arguments) or by the other side's
    /// unfolding (FR34's wait) still refuses a `Nat.pow` or `Nat.shiftLeft` whose count Lean's
    /// kernel refuses to evaluate, also one an abbreviation unfolds to (Lean v4.37's
    /// tests/elab/bitvec_huge_width), and accepts the same shapes with a small count.
    #[test]
    fn a_comparison_by_arguments_refuses_what_lean_s_evaluation_refuses() {
        use slean_term::decl::{
            AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
            ExportDecl, InductiveVal, ReducibilityHints,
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
                        is_reflexive: false,
                    }],
                    ctors: vec![ctor(zero, e_nat, 0, 0), ctor(succ, nat_nat, 1, 1)],
                    recs: vec![],
                },
                def(add, nat2, first, 1),
                def(pow, nat2, first, 1),
                // An axiom: no early argument probe, so FR34's probe compares the applications.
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
                    refused && e.msg.contains("does not fit in a 32-bit unsigned integer"),
                    "case {i}: {}",
                    e.msg
                ),
            }
        }
    }
}
