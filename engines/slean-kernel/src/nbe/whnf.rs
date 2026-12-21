//! Weak head normal forms of values: projections, iota (recursors, K-like recursors,
//! structure eta of the major premise), quotients, delta and `Nat` literal arithmetic.
//!
//! Follows Lean 4's `type_checker.cpp` and `inductive.h` (lean4 `src/kernel`, v4.36.0).

#![deny(clippy::indexing_slicing)] // spec 014 FR82: an index read from the input is checked

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use slean_term::decl::*;
use slean_term::*;

use super::value::*;
use super::{RECURSOR_SCAN, Vk};
use crate::error::R;

use crate::limits::{nat_bytes, nat_max_size};

/// The steps a projection's structure may take to `whnf` under `cheap_proj` before it is left in
/// `whnf_core` (spec 014 FR37).
pub(super) const PROJ_PROBE: u64 = 1 << 12;

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// `whnf_core`: projections, iota, quotients and `let` variables, no delta. The
    /// structure of a projection is brought to `whnf` (see [`Vk::whnf_core_cheap`] for Lean's
    /// `cheap_proj`).
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn whnf_core(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        match n.tag {
            Tag::App | Tag::Proj | Tag::Let => {}
            Tag::FVar => {
                if self.lctx[n.a as usize].val.is_none() {
                    return Ok(v);
                }
            }
            _ => return Ok(v),
        }
        let m = self.memo(v).whnf_core;
        if !m.is_none() {
            return Ok(m);
        }
        self.whnf_core_fill(v)
    }

    /// [`Vk::whnf_core`] of a value whose memo has none: out of line, so that the callers' code
    /// keeps only the tag and memo tests.
    #[inline(never)]
    fn whnf_core_fill(&mut self, v: V) -> R<V> {
        self.guard()?;
        let r = self.whnf_core_miss(v, false)?;
        self.memo_mut(v).whnf_core = r;
        Ok(r)
    }

    /// `whnf_core` with Lean's `cheap_proj`, as definitional equality reduces a side it unfolds
    /// (spec 014 FR37): the structure of a projection is brought to `whnf` only when that takes
    /// under [`PROJ_PROBE`] steps, else to `whnf_core`, so that a projection of a structure that
    /// computes at length waits while the other side unfolds. `Prod.fst (orbLabels 4060
    /// ruR0Arrs) =?= ruQLab`, where `ruQLab` unfolds to the left side, ran a 4,060-node graph
    /// search for over 9 minutes and 135 GiB (a CFSG certificate, gruszka-verify, Dec 16).
    /// (Lean's `cheap_proj` always stops at `whnf_core`: here that cost Mathlib 3% more
    /// instructions, its instances' projections left stuck.) A result is memoized as the full
    /// one when no structure was left in `whnf_core`. A recursor's major premise is brought to
    /// `whnf` under the same bound (as with Lean's `cheap_rec`, which stops at `whnf_core`).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn whnf_core_cheap(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        match n.tag {
            Tag::App | Tag::Proj | Tag::Let => {}
            Tag::FVar => {
                if self.lctx[n.a as usize].val.is_none() {
                    return Ok(v);
                }
            }
            _ => return Ok(v),
        }
        let m = self.memo(v).whnf_core;
        if !m.is_none() {
            return Ok(m);
        }
        self.guard()?;
        let outer = std::mem::replace(&mut self.cheap_left, false);
        let r = self.whnf_core_miss(v, true);
        let left = self.cheap_left;
        self.cheap_left = outer || left;
        let r = r?;
        if !left {
            self.memo_mut(v).whnf_core = r;
        }
        Ok(r)
    }

    /// `whnf_core` (`cheap`: of [`Vk::whnf_core_cheap`]) of `v`, not memoized.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn whnf_core_miss(&mut self, v: V, cheap: bool) -> R<V> {
        self.tick()?;
        let (h, _) = self.head(v);
        let hn = self.node(h);
        match hn.tag {
            // spec 014 DEC-21: a lazy value's redexes, reduced here only: beta for a closure at
            // the head, zeta for a `let`.
            Tag::Lam => {
                let args = self.args(v);
                let r = self.apply(h, &args)?;
                self.whnf_core_again(r, cheap)
            }
            Tag::Let => {
                let b = self.zeta(h)?;
                let args = self.args(v);
                let r = self.apply(b, &args)?;
                self.whnf_core_again(r, cheap)
            }
            Tag::FVar => {
                let val = self.lctx[hn.a as usize].val;
                if val.is_none() {
                    return Ok(v);
                }
                let args = self.args(v);
                let r = self.apply(val, &args)?;
                self.whnf_core_again(r, cheap)
            }
            Tag::Proj => {
                let s = V::of_field(hn.c);
                let x = if cheap {
                    // The structure in `whnf` when that takes few steps (an instance's, mostly),
                    // else only in `whnf_core` (FR37).
                    match self.probe(PROJ_PROBE, |k| k.whnf(s))? {
                        Some(x) => x,
                        None => {
                            self.cheap_left = true;
                            self.whnf_core_cheap(s)?
                        }
                    }
                } else {
                    self.whnf(s)?
                };
                let Some(f) = self.reduce_proj_core(NameId(hn.a), hn.b, x)? else {
                    return Ok(v);
                };
                let args = self.args(v);
                let r = self.apply(f, &args)?;
                self.whnf_core_again(r, cheap)
            }
            Tag::Const => {
                // Only a recursor or the quotient package's eliminators reduce at the head
                // ([`Vk::reduce_recursor`]): any other constant's application is in `whnf_core`,
                // with no probe set up for a major premise.
                if !matches!(
                    self.decl(NameId(hn.a)),
                    Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                ) {
                    return Ok(v);
                }
                // A recursor's major premise likewise (spec 014 FR37): to `whnf` when that takes
                // under [`PROJ_PROBE`] steps, else the application waits (`Bool.and
                // (enumOK 1100 …) … =?= cjOK`, where `cjOK` unfolds to the left side, ran a
                // 1,100-point search for over 8 minutes and 135 GiB, a CFSG certificate,
                // gruszka-verify, Dec 16).
                let r = if cheap {
                    match self.probe(PROJ_PROBE, |k| k.reduce_recursor(v))? {
                        Some(r) => r,
                        None => {
                            self.cheap_left = true;
                            None
                        }
                    }
                } else {
                    self.reduce_recursor(v)?
                };
                match r {
                    Some(r) => {
                        if self.diag_unfolds.is_some() {
                            self.count_unfold(v);
                        }
                        self.whnf_core_again(r, cheap)
                    }
                    None => Ok(v),
                }
            }
            _ => Ok(v),
        }
    }

    fn whnf_core_again(&mut self, v: V, cheap: bool) -> R<V> {
        if cheap {
            self.whnf_core_cheap(v)
        } else {
            self.whnf_core(v)
        }
    }

    /// The field of a structure value in weak head normal form (Lean's
    /// `reduce_proj_core`).
    pub(super) fn reduce_proj_core(&mut self, s: NameId, i: u32, mut x: V) -> R<Option<V>> {
        if self.tag(x) == Tag::Str {
            let c = self.str_to_ctor(x)?;
            x = self.whnf(c)?;
        }
        Ok(self.proj_field(s, i, x))
    }

    /// Weak head normal form.
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(super) fn whnf(&mut self, v: V) -> R<V> {
        let n = self.node(v);
        match n.tag {
            Tag::Const | Tag::App | Tag::Proj | Tag::Let => {}
            Tag::FVar => {
                if self.lctx[n.a as usize].val.is_none() {
                    return Ok(v);
                }
            }
            _ => return Ok(v),
        }
        let m = self.memo(v).whnf;
        stat!(self.whnfs);
        if !m.is_none() {
            return Ok(m);
        }
        stat!(self.whnf_misses);
        self.guard()?;
        // What a rollback forgot, asked for again: how much computing it again costs (spec 014 FR30).
        // (Only where regions open: below, nothing is rolled back to forget.)
        if self.vals.len() >= self.region_from && self.whnf_forgotten(&n) {
            return self.whnf_again(v, n);
        }
        self.whnf_regions(v, n)
    }

    /// [`Vk::whnf_regions`] of a value a rollback forgot, measuring the steps it takes again.
    #[cold]
    #[inline(never)]
    fn whnf_again(&mut self, v: V, n: Node) -> R<V> {
        let s0 = self.step_count();
        let r = self.whnf_regions(v, n);
        self.recomputed(s0);
        r
    }

    /// A miss of [`Vk::whnf`], in a region once the session holds [`Vk::region_from`] values and
    /// `v` is closed: its values go when it ends (spec 014 FR30).
    #[inline(always)]
    fn whnf_regions(&mut self, v: V, n: Node) -> R<V> {
        match self.region_open(v) {
            None => self.whnf_miss(v, n),
            Some(m) => {
                let r = self.whnf_miss(v, n);
                let r = self.region_close(m, r)?;
                self.memo_mut(v).whnf = r;
                Ok(r)
            }
        }
    }

    /// A miss of [`Vk::whnf`]: `n` is the node of `v`.
    fn whnf_miss(&mut self, v: V, n: Node) -> R<V> {
        // A constant applied to nothing whose normal form takes many steps: its value may be kept
        // for later checks (spec 014 FR23).
        let closed_start = (self.closed.enabled && n.tag == Tag::Const).then(|| self.step_count());
        if self.debug {
            self.debug_stack.push(v);
        }
        let mut t = v;
        // The values the loop passes through: they all have the same normal form.
        let mut chain: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let r = loop {
            let t1 = match self.whnf_core(t) {
                Ok(x) => x,
                Err(e) => {
                    if self.debug {
                        self.debug_stack.pop();
                    }
                    return Err(e);
                }
            };
            if let Some(r) = self.reduce_nat(t1)? {
                break r;
            }
            // An exploration for a derived rule leaves a natural number operation on its
            // variables alone: unfolding it would put a unary computation in the rule,
            // where its arguments, once literals, reduce natively. (The value mentions the
            // exploration's variables, so its memos serve only the exploration.)
            if self.derived.exploring
                && self.open(t1)
                && let Some((c, _, 2)) = self.const_head(t1)
                && self.nat_op(c).is_some()
            {
                break t1;
            }
            if let Some(next) = self.cases_unfold(t1)? {
                let m = self.memo(next).whnf;
                if !m.is_none() {
                    break m;
                }
                t = next;
                chain.push(next);
                continue;
            }
            if let Some(next) = self.fire_rule(t1)? {
                let m = self.memo(next).whnf;
                if !m.is_none() {
                    break m;
                }
                t = next;
                chain.push(next);
                continue;
            }
            match self.unfold(t1)? {
                Some(next) => {
                    let m = self.memo(next).whnf;
                    if !m.is_none() {
                        break m;
                    }
                    t = next;
                    chain.push(next);
                }
                None => break t1,
            }
        };
        if self.debug {
            self.debug_stack.pop();
        }
        if let Some(start) = closed_start {
            self.note_closed(v, r, start);
        }
        self.memo_mut(v).whnf = r;
        for &x in &chain {
            self.memo_mut(x).whnf = r;
        }
        Ok(r)
    }

    /// The definition or theorem at the head of `v`, if it can be unfolded, with its hints.
    pub(super) fn delta_info(&self, v: V) -> Option<(&'a ConstantInfo, ReducibilityHints)> {
        let (c, ls, _) = self.const_head(v)?;
        let d = self.decl(c)?;
        let (hints, params) = match d {
            ConstantInfo::Defn(x) => (x.hints, x.cval.level_params.len()),
            ConstantInfo::Thm(x) => (ReducibilityHints::Opaque, x.cval.level_params.len()),
            _ => return None,
        };
        let levels = if ls == LevelsId::EMPTY {
            0
        } else {
            self.st.levels(ls).len()
        };
        (levels == params).then_some((d, hints))
    }

    /// Delta: the value with its head definition unfolded (`unfold_definition`).
    pub(super) fn unfold(&mut self, v: V) -> R<Option<V>> {
        self.unfold_with(v, None)
    }

    /// [`Vk::unfold`] of `v`; `known`: the declaration of its head, when the caller found it
    /// ([`Vk::delta_info`] of `v`), which its unfolding then does not look up again.
    pub(super) fn unfold_with(&mut self, v: V, known: Option<&'a ConstantInfo>) -> R<Option<V>> {
        let m = self.memo(v).unfold;
        if m == NO_UNFOLD {
            return Ok(None);
        }
        if !m.is_none() {
            if self.diag_unfolds.is_some() {
                self.count_unfold(v);
            }
            return Ok(Some(m));
        }
        let r = self.unfold_miss(v, known)?;
        stat!(self.unfolds);
        self.memo_mut(v).unfold = r.unwrap_or(NO_UNFOLD);
        Ok(r)
    }

    /// Under `diagnostics`, one more unfolding of `v`'s head constant.
    #[cold]
    fn count_unfold(&mut self, v: V) {
        if let Some((c, _, _)) = self.const_head(v)
            && let Some(counts) = &mut self.diag_unfolds
        {
            *counts.entry(c).or_insert(0) += 1;
        }
    }

    fn unfold_miss(&mut self, v: V, known: Option<&'a ConstantInfo>) -> R<Option<V>> {
        self.tick()?;
        let Some((c, ls, _)) = self.const_head(v) else {
            return Ok(None);
        };
        let d = match known {
            Some(d) => d,
            None => match self.delta_info(v) {
                Some((d, _)) => d,
                None => return Ok(None),
            },
        };
        if self.diag_unfolds.is_some() {
            self.count_unfold(v);
        }
        if self.debug {
            self.debug_unfolds += 1;
            *self.debug_unfold_counts.entry(c).or_insert(0) += 1;
            if self.debug_unfolds.is_multiple_of(100_000) {
                eprintln!(
                    "unfold #{} {} ({} values): {}",
                    self.debug_unfolds,
                    self.name_str(c),
                    self.vals.len(),
                    self.pp(v, 4)
                );
                for &w in self.debug_stack.iter().take(4) {
                    eprintln!("  in whnf of {}", self.pp(w, 6));
                }
                eprintln!("  context: {:?}", self.debug_ctx);
                for &(a, b) in self.debug_pairs.iter().take(3) {
                    eprintln!(
                        "  lazy delta: {}\n     =?= {}",
                        self.pp(a, 5),
                        self.pp(b, 5)
                    );
                }
                if slean_base::debug("panic") {
                    panic!("debug stop");
                }
            }
        }
        let value = match d {
            ConstantInfo::Thm(t) => self.theorem_value(t.cval.name, t.value)?,
            _ => {
                let v = d.value().expect("definitions and theorems have values");
                // Only a loader leaves a definition's value out.
                if L::LOADS { self.def_value(c, v)? } else { v }
            }
        };
        let f = match self.delta.get(&(c, ls)) {
            Some(&f) => f,
            None => {
                // A value an earlier check kept for this constant (spec 014 FR23).
                let kept = if self.closed.enabled {
                    self.closed_value(c, ls)?
                } else {
                    None
                };
                let f = match kept {
                    Some(f) => f,
                    None => {
                        let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
                        self.eval(value, EnvId::EMPTY, sub)?
                    }
                };
                self.delta.insert((c, ls), f);
                self.log(super::region::Undo::Delta(c, ls));
                f
            }
        };
        let args = self.args(v);
        Ok(Some(self.apply(f, &args)?))
    }

    // -------------------------------------------------------------------------------------
    // Recursors and quotients
    // -------------------------------------------------------------------------------------

    /// spec 014 FR45: `v`, a wide application of a definition of the shape of a `casesOn`
    /// ([`super::CasesShape`]) whose major premise reduces to a constructor whose rule selects its
    /// minor premise ([`Vk::cases_minor`]), reduced to that minor premise applied to the
    /// constructor's fields and the arguments past the definition's lambdas: the value unfolding
    /// the definition and the rule's iota reduction make, without binding the arguments to the
    /// definition's lambdas or making the recursor's application. `None`: `v` unfolds as before.
    #[allow(clippy::indexing_slicing)] // `nargs >= arity`, and the major premise's arguments number its constructor's parameters and fields (`cases_minor`), checked above
    fn cases_unfold(&mut self, v: V) -> R<Option<V>> {
        let Some((c, _, nargs)) = self.const_head(v) else {
            return Ok(None);
        };
        if nargs <= RECURSOR_SCAN {
            return Ok(None);
        }
        let Some((arity, rec, major_at)) = self.cases_shape(c)? else {
            return Ok(None);
        };
        if nargs < arity {
            return Ok(None);
        }
        let major = self.whnf(self.arg(v, major_at))?;
        let Some((minor_at, params)) = self.cases_minor(c, rec, major) else {
            return Ok(None);
        };
        let mut rest: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        rest.extend_from_slice(&self.spine_of(major)[params as usize..]);
        rest.extend_from_slice(&self.spine_of(v)[arity as usize..]);
        let minor = self.arg(v, minor_at);
        Ok(Some(self.apply(minor, &rest)?))
    }

    fn reduce_recursor(&mut self, v: V) -> R<Option<V>> {
        let Some((c, ls, nargs)) = self.const_head(v) else {
            return Ok(None);
        };
        let Some(d) = self.decl(c) else {
            return Ok(None);
        };
        match d {
            ConstantInfo::Rec(r) => self.reduce_ind_rec(r, ls, nargs, v),
            ConstantInfo::Quot(q) => self.reduce_quot(q.kind, v),
            _ => Ok(None),
        }
    }

    #[allow(clippy::indexing_slicing)] // `args.len() > mk_pos > arg_pos`, checked above
    fn reduce_quot(&mut self, kind: QuotKind, v: V) -> R<Option<V>> {
        let (mk_pos, arg_pos) = match kind {
            QuotKind::Lift => (5, 3),
            QuotKind::Ind => (4, 3),
            _ => return Ok(None),
        };
        let args = self.args(v);
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(args[mk_pos])?;
        match self.const_head(mk) {
            // The quotient package's constructor, not another constant of its name (spec 014
            // FR20).
            Some((c, _, 3))
                if c == self.names.quot_mk
                    && matches!(self.decl(c), Some(ConstantInfo::Quot(q)) if q.kind == QuotKind::Ctor) =>
                {}
            _ => return Ok(None),
        }
        let a = self.arg(mk, 2);
        let mut rest = vec![a];
        rest.extend_from_slice(&args[mk_pos + 1..]);
        Ok(Some(self.apply(args[arg_pos], &rest)?))
    }

    /// The inductive type of a recursor's major premise, read from its type: once a session for
    /// a recursor of many binders before it (one per minor premise: the `casesOn` of a type of
    /// 350 constructors walked 352 binders at each step of a recursion on it).
    pub(super) fn major_induct(&mut self, r: &RecursorVal) -> Option<NameId> {
        let n = r.num_params + r.num_motives + r.num_minors + r.num_indices;
        if n <= RECURSOR_SCAN {
            return self.major_induct_of_type(r, n);
        }
        if let Some(&m) = self.rec_majors.get(&r.cval.name) {
            return m;
        }
        let m = self.major_induct_of_type(r, n);
        self.rec_majors.insert(r.cval.name, m);
        m
    }

    /// [`Vk::major_induct`], from the recursor's type past its `n` binders before the major.
    fn major_induct_of_type(&self, r: &RecursorVal, n: u32) -> Option<NameId> {
        let mut t = r.cval.ty;
        for _ in 0..n {
            match self.ex(t).shape() {
                Shape::Pi(_, b) => t = b,
                _ => return None,
            }
        }
        let Shape::Pi(d, _) = self.ex(t).shape() else {
            return None;
        };
        match self.ex(self.st.app_head(d)).shape() {
            Shape::Const(c, _) => Some(c),
            _ => None,
        }
    }

    #[allow(clippy::indexing_slicing)] // the major premise below the spine's length, a rule found among the recursor's, and its fields below the constructor's arguments, checked above
    fn reduce_ind_rec(&mut self, r: &RecursorVal, ls: LevelsId, nargs: u32, v: V) -> R<Option<V>> {
        let major_idx = (r.num_params + r.num_motives + r.num_minors + r.num_indices) as usize;
        if major_idx >= nargs as usize {
            return Ok(None);
        }
        let args = self.args(v);
        let mut major = args[major_idx];
        if r.k {
            major = self.ctor_when_k(r, major)?;
        }
        // A query's terms are Lean's (spec 014 FR29): Lean v4.36.0's order (`inductive_reduce_rec`,
        // src/kernel/inductive.h), the major premise reduced first, then structure eta for one
        // that is not a literal. A check takes structure eta first, as Lean after lean4 PR #15351
        // (the same result; a major without a weak head normal form reduces): its verdicts are
        // Lean's (tests/elab/kernel_is_prop_issue's `Issue.controlSeed`, which Lean rejects, is
        // accepted in the other order).
        if !self.query
            && self.tag(major) != Tag::Str
            && let Some(induct) = self.major_induct(r)
        {
            major = self.ctor_when_structure(r, induct, major)?;
        }
        if self.debug {
            self.debug_ctx.push("iota-major");
        }
        let mw = self.whnf(major);
        if self.debug {
            self.debug_ctx.pop();
        }
        major = mw?;
        if self.query
            && !matches!(self.tag(major), Tag::Nat | Tag::NatBig | Tag::Str)
            && let Some(induct) = self.major_induct(r)
        {
            major = self.ctor_when_structure(r, induct, major)?;
        }
        // A `Nat` literal's constructor and field are read off the literal, without making the
        // value `Nat.succ n` (`nat_to_ctor`): one value less a step of a recursion on a literal.
        let mut lit: Option<Option<V>> = None;
        match self.tag(major) {
            // A literal stands for a constructor application only of the built-ins (spec 014
            // FR20).
            Tag::Nat | Tag::NatBig => {
                if !self.builtins().nat {
                    return Ok(None);
                }
                lit = Some(self.nat_lit_pred(major))
            }
            Tag::Str => {
                let c = self.str_to_ctor(major)?;
                major = self.whnf(c)?;
            }
            _ => {}
        }
        let (ctor, k) = match lit {
            Some(None) => (self.names.nat_zero, 0),
            Some(Some(_)) => (self.names.nat_succ, 1),
            None => {
                let Some((ctor, _, k)) = self.const_head(major) else {
                    return Ok(None);
                };
                (ctor, k)
            }
        };
        let Some(ri) = self.rule_index(r, ctor) else {
            return Ok(None);
        };
        let rule = &r.rules[ri];
        if rule.nfields > k || self.st.levels(ls).len() != r.cval.level_params.len() {
            return Ok(None);
        }
        let rhs = match self.rules.get(&(r.cval.name, ri as u32, ls)) {
            Some(&f) => f,
            None => {
                let sub = self.mk_sub(r.cval.name, &r.cval.level_params, ls)?;
                let f = self.eval(rule.rhs, EnvId::EMPTY, sub)?;
                self.rules.insert((r.cval.name, ri as u32, ls), f);
                self.log(super::region::Undo::Rule(r.cval.name, ri as u32, ls));
                f
            }
        };
        let nprefix = (r.num_params + r.num_motives + r.num_minors) as usize;
        let mut all: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        all.extend_from_slice(&args[..nprefix]);
        match lit {
            Some(Some(p)) if rule.nfields == 1 => all.push(p),
            Some(_) => {}
            None => {
                let margs = self.args(major);
                all.extend_from_slice(&margs[margs.len() - rule.nfields as usize..]);
            }
        }
        all.extend_from_slice(&args[major_idx + 1..]);
        Ok(Some(self.apply(rhs, &all)?))
    }

    /// The position of `ctor`'s rule among `r`'s: once a session for a recursor of many rules
    /// (a step of a recursion on a type of 350 constructors compared 175 of them on average).
    pub(super) fn rule_index(&mut self, r: &RecursorVal, ctor: NameId) -> Option<usize> {
        if r.rules.len() <= RECURSOR_SCAN as usize {
            return r.rules.iter().position(|x| x.ctor == ctor);
        }
        if let Some(&i) = self.rec_rules.get(&(r.cval.name, ctor)) {
            return i.map(|i| i as usize);
        }
        let i = r.rules.iter().position(|x| x.ctor == ctor);
        self.rec_rules
            .insert((r.cval.name, ctor), i.map(|i| i as u32));
        i
    }

    /// `to_cnstr_when_K`: for a K-like recursor, the major premise becomes the nullary
    /// constructor when its type agrees.
    #[allow(clippy::indexing_slicing)] // `targs.len() >= num_params`, checked above
    fn ctor_when_k(&mut self, r: &RecursorVal, e: V) -> R<V> {
        let t = self.type_of(e)?;
        let app_type = self.whnf(t)?;
        let Some((i, ls, _)) = self.const_head(app_type) else {
            return Ok(e);
        };
        if Some(i) != self.major_induct(r) {
            return Ok(e);
        }
        let ctor = match self.decl(i) {
            Some(ConstantInfo::Induct(iv)) => match iv.ctors.first() {
                Some(&c) => c,
                None => return Ok(e),
            },
            _ => return Ok(e),
        };
        let targs = self.args(app_type);
        if targs.len() < r.num_params as usize {
            return Ok(e);
        }
        let c = self.mk_const(ctor, ls);
        let new_ctor = self.mk_apps(c, &targs[..r.num_params as usize]);
        let new_type = self.type_of(new_ctor)?;
        if !self.def_eq(app_type, new_type)? {
            return Ok(e);
        }
        Ok(new_ctor)
    }

    /// Lean's `is_non_rec_structure`... as `is_structure_like` with no recursion.
    #[allow(clippy::indexing_slicing)] // one constructor, checked above
    pub(super) fn structure_ctor(&self, i: NameId) -> Option<&ConstructorVal> {
        match self.decl(i) {
            Some(ConstantInfo::Induct(v))
                if v.ctors.len() == 1 && v.num_indices == 0 && !v.is_rec =>
            {
                match self.decl(v.ctors[0]) {
                    Some(ConstantInfo::Ctor(c)) => Some(c),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Exact structural check for whether `r` is `induct`'s own large-eliminating recursor
    /// (Lean's `inductive.cpp:init_elim_level`, spec 014 DEC-13, FR20):
    /// - `r` must be `induct`'s sole recursor (`r.all == [induct]`, `r.num_motives >= 1`);
    /// - walking `r.num_params` parameter binders in `r.cval.ty`, every motive's codomain must be
    ///   `Sort(Param(u))` where `u` is a universe parameter of `r` NOT belonging to `induct`'s own
    ///   `level_params` (eliminating into a fresh polymorphic universe, never `Prop` = `Sort 0`,
    ///   and never fooled by outer-inductive or unused `level_params` counts).
    #[allow(clippy::indexing_slicing)] // `all.len() == 1`, checked first
    fn recursor_large_elim(&mut self, r: &RecursorVal, induct: NameId) -> bool {
        if r.all.len() != 1 || r.all[0] != induct || r.num_motives == 0 {
            return false;
        }
        if r.num_params <= RECURSOR_SCAN {
            return self.recursor_large_elim_of_type(r, induct);
        }
        if let Some(&large) = self.rec_large_elim.get(&r.cval.name) {
            return large;
        }
        let large = self.recursor_large_elim_of_type(r, induct);
        self.rec_large_elim.insert(r.cval.name, large);
        large
    }

    fn recursor_large_elim_of_type(&self, r: &RecursorVal, induct: NameId) -> bool {
        let Some(ConstantInfo::Induct(v)) = self.decl(induct) else {
            return false;
        };
        let strip_mdata = |mut expr: ExprId| {
            while let Shape::MData(_, inner) = self.ex(expr).shape() {
                expr = inner;
            }
            expr
        };
        let mut t = strip_mdata(r.cval.ty);
        for _ in 0..r.num_params {
            match self.ex(t).shape() {
                Shape::Pi(_, b) => t = strip_mdata(b),
                _ => return false,
            }
        }
        for _ in 0..r.num_motives {
            let Shape::Pi(mut motive_ty, rest) = self.ex(t).shape() else {
                return false;
            };
            motive_ty = strip_mdata(motive_ty);
            while let Shape::Pi(_, b) = self.ex(motive_ty).shape() {
                motive_ty = strip_mdata(b);
            }
            let Shape::Sort(elim_lvl) = self.ex(motive_ty).shape() else {
                return false;
            };
            let LevelView::Param(u) = self.st.level_view(elim_lvl) else {
                return false;
            };
            if !r.cval.level_params.contains(&u) || v.cval.level_params.contains(&u) {
                return false;
            }
            t = strip_mdata(rest);
        }
        true
    }

    /// `to_cnstr_when_structure`: eta-expands a major premise of a structure type. A
    /// proposition is expanded too when the recursor eliminates into every universe (its
    /// fields are then proofs; spec 014 DEC-13): the proof need not have a weak head normal
    /// form (arena corner-cases/eta-struct-major-and-no-whnf), and by proof irrelevance it
    /// is its expansion.
    #[allow(clippy::indexing_slicing)] // sliced to at most the spine's length
    fn ctor_when_structure(&mut self, r: &RecursorVal, induct: NameId, e: V) -> R<V> {
        let Some(cv) = self.structure_ctor(induct) else {
            return Ok(e);
        };
        let (ctor, np, nf) = (cv.cval.name, cv.num_params, cv.num_fields);
        let large = self.recursor_large_elim(r, induct);
        if let Some((c, _, _)) = self.const_head(e)
            && matches!(self.decl(c), Some(ConstantInfo::Ctor(_)))
        {
            return Ok(e);
        }
        let t = self.type_of(e)?;
        let e_type = self.whnf(t)?;
        let Some((i, ls, _)) = self.const_head(e_type) else {
            return Ok(e);
        };
        if i != induct {
            return Ok(e);
        }
        if !large && self.is_prop(e_type)? {
            return Ok(e);
        }
        let targs = self.args(e_type);
        let c = self.mk_const(ctor, ls);
        let mut r = self.mk_apps(c, &targs[..(np as usize).min(targs.len())]);
        for k in 0..nf {
            let p = self.proj(induct, k, e);
            r = self.mk_app(r, p);
        }
        Ok(r)
    }

    // -------------------------------------------------------------------------------------
    // Literals
    // -------------------------------------------------------------------------------------

    /// The value of a `Nat` literal.
    pub(super) fn nat_value(&self, v: V) -> Option<BigUint> {
        let n = self.node(v);
        match n.tag {
            Tag::Nat => Some(BigUint::from(u64::from(n.a) | (u64::from(n.b) << 32))),
            Tag::NatBig => Some(self.big(n.a).clone()),
            _ => None,
        }
    }

    /// The small value of a `Nat` literal below 2^64.
    #[inline]
    pub(super) fn nat_small(&self, v: V) -> Option<u64> {
        let n = self.node(v);
        (n.tag == Tag::Nat).then(|| u64::from(n.a) | (u64::from(n.b) << 32))
    }

    /// `nat_lit_to_constructor`
    /// The field of the constructor application a literal stands for: its predecessor, or
    /// `None` for zero ([`Vk::nat_to_ctor`]).
    fn nat_lit_pred(&mut self, v: V) -> Option<V> {
        if let Some(x) = self.nat_small(v) {
            return (x != 0).then(|| self.mk_nat_small(x - 1));
        }
        // A big literal is at least 2^64: its predecessor is made once, from the literal itself.
        let p = self.nat_ref(v).as_ref() - 1u32;
        Some(self.mk_nat_owned(p))
    }

    pub(super) fn nat_to_ctor(&mut self, v: V) -> R<V> {
        if !self.builtins().nat {
            return crate::error::decline(
                "a literal stands for `Nat.zero` or `Nat.succ` only for the built-in `Nat`",
            );
        }
        if let Some(x) = self.nat_small(v) {
            if x == 0 {
                return Ok(self.w.nat_zero);
            }
            let p = self.mk_nat_small(x - 1);
            return Ok(self.mk_app(self.w.nat_succ, p));
        }
        let p = self.nat_ref(v).as_ref() - 1u32;
        let p = self.mk_nat_owned(p);
        Ok(self.mk_app(self.w.nat_succ, p))
    }

    /// `string_lit_to_constructor`
    pub(super) fn str_to_ctor(&mut self, v: V) -> R<V> {
        if !self.builtins().string_expand {
            return crate::error::decline(crate::builtins::STRING_EXPANSION);
        }
        let s = StrId(self.node(v).a);
        let chars: Vec<u32> = self.st.str(s).chars().map(|c| c as u32).collect();
        let n = self.names.clone();
        let zero_list = self.st.intern_levels(&[LevelId::ZERO]);
        let char_ty = self.mk_const(n.char_, LevelsId::EMPTY);
        let nil = self.mk_const(n.list_nil, zero_list);
        let cons = self.mk_const(n.list_cons, zero_list);
        let of_nat = self.mk_const(n.char_of_nat, LevelsId::EMPTY);
        let mut r = self.mk_app(nil, char_ty);
        let cons_char = self.mk_app(cons, char_ty);
        for &c in chars.iter().rev() {
            let lit = self.mk_nat_small(u64::from(c));
            let ch = self.mk_app(of_nat, lit);
            let x = self.mk_app(cons_char, ch);
            r = self.mk_app(x, r);
        }
        let of_list = self.mk_const(n.string_of_list, LevelsId::EMPTY);
        Ok(self.mk_app(of_list, r))
    }

    fn is_nat_lit_ext(&self, v: V) -> bool {
        v == self.w.nat_zero || matches!(self.tag(v), Tag::Nat | Tag::NatBig)
    }

    fn nat_lit_ext_value(&self, v: V) -> BigUint {
        if v == self.w.nat_zero {
            BigUint::zero()
        } else {
            self.nat_value(v).expect("a literal")
        }
    }

    /// `check_nat_size`: a numeral of `bytes` bytes past `LEAN_NAT_MAX_SIZE` is refused.
    pub(super) fn check_nat_size(&self, bytes: usize) -> R<()> {
        if bytes > nat_max_size() {
            return crate::error::reject_other(crate::limits::NAT_TOO_BIG);
        }
        Ok(())
    }

    fn count_arg(&self, v: &BigUint, op: &str) -> R<u32> {
        match v.to_u32() {
            Some(k) => Ok(k),
            None => crate::error::reject_other(format!(
                "the kernel refused to evaluate `{op}` because its second argument does not fit in a 32-bit unsigned integer"
            )),
        }
    }

    /// Which `Nat` operation the kernel computes on literals a constant is (`reduce_nat`).
    pub(super) fn nat_op(&self, c: NameId) -> Option<u8> {
        let n = &self.names;
        let ops = [
            n.nat_add,
            n.nat_sub,
            n.nat_mul,
            n.nat_pow,
            n.nat_gcd,
            n.nat_mod,
            n.nat_div,
            n.nat_beq,
            n.nat_ble,
            n.nat_land,
            n.nat_lor,
            n.nat_xor,
            n.nat_shift_left,
            n.nat_shift_right,
        ];
        ops.iter().position(|&x| x == c).map(|i| i as u8)
    }

    /// `reduce_nat`: `Nat.succ` and the binary operations on literals.
    /// Whether `v` applies a built-in `Nat` operation (spec 014 FR20) to its arguments: what
    /// [`Vk::reduce_nat`] evaluates, told without evaluating them.
    pub(super) fn is_nat_op_app(&mut self, v: V) -> bool {
        let n = self.node(v);
        if n.tag != Tag::App {
            return false;
        }
        let f = V::of_field(n.a);
        if n.c == 1 {
            return f == self.w.nat_succ && self.builtins().nat;
        }
        if n.c != 2 {
            return false;
        }
        let on = self.node(f);
        if on.tag != Tag::Const || on.b != LevelsId::EMPTY.0 {
            return false;
        }
        match self.nat_op(NameId(on.a)) {
            Some(which) => self.builtins().nat_op(usize::from(which)),
            None => false,
        }
    }

    pub(super) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        let n = self.node(v);
        if n.tag != Tag::App {
            return Ok(None);
        }
        let f = V::of_field(n.a);
        if n.c == 1 {
            // Only the built-in `Nat.succ` (spec 014 FR20).
            if f != self.w.nat_succ || !self.builtins().nat {
                return Ok(None);
            }
            let a = self.whnf(self.arg(v, 0))?;
            if !self.is_nat_lit_ext(a) {
                return Ok(None);
            }
            if let Some(x) = self.nat_small(a)
                && x < u64::MAX
            {
                self.check_nat_size(crate::limits::WORD_NAT_BYTES)?;
                return Ok(Some(self.mk_nat_small(x + 1)));
            }
            let x = self.nat_ref(a).as_ref() + 1u32;
            self.check_nat_size(nat_bytes(&x))?;
            return Ok(Some(self.mk_nat_owned(x)));
        }
        if n.c != 2 {
            return Ok(None);
        }
        let on = self.node(f);
        if on.tag != Tag::Const || on.b != LevelsId::EMPTY.0 {
            return Ok(None);
        }
        let Some(which) = self.nat_op(NameId(on.a)) else {
            return Ok(None);
        };
        // Only the built-in operation (spec 014 FR20).
        if !self.builtins().nat_op(usize::from(which)) {
            return Ok(None);
        }
        let a1 = self.whnf(self.arg(v, 0))?;
        if !self.is_nat_lit_ext(a1) {
            return Ok(None);
        }
        let a2 = self.whnf(self.arg(v, 1))?;
        if !self.is_nat_lit_ext(a2) {
            return Ok(None);
        }
        // Small operands: machine arithmetic when the result fits.
        let small = |x: V| {
            if x == self.w.nat_zero {
                Some(0)
            } else {
                self.nat_small(x)
            }
        };
        if let (Some(x), Some(y)) = (small(a1), small(a2)) {
            let r = match which {
                0 => x.checked_add(y),
                1 => Some(x.saturating_sub(y)),
                2 => x.checked_mul(y),
                3 => u32::try_from(y).ok().and_then(|k| x.checked_pow(k)),
                4 => Some(gcd(x, y)),
                5 => Some(if y == 0 { x } else { x % y }),
                6 => Some(x.checked_div(y).unwrap_or(0)),
                7 => {
                    return Ok(Some(if x == y {
                        self.w.bool_true
                    } else {
                        self.w.bool_false
                    }));
                }
                8 => {
                    return Ok(Some(if x <= y {
                        self.w.bool_true
                    } else {
                        self.w.bool_false
                    }));
                }
                9 => Some(x & y),
                10 => Some(x | y),
                11 => Some(x ^ y),
                12 => {
                    if x == 0 {
                        Some(0)
                    } else if y < 64 && (x << y) >> y == x {
                        Some(x << y)
                    } else {
                        None
                    }
                }
                13 => Some(if y >= 64 { 0 } else { x >> y }),
                _ => None,
            };
            if let Some(r) = r {
                // `add`, `sub` and `mul` check their result's size, a small one included.
                if which <= 2 {
                    self.check_nat_size(crate::limits::WORD_NAT_BYTES)?;
                }
                return Ok(Some(self.mk_nat_small(r)));
            }
        }
        stat!(self.nat_big_ops[which as usize]);
        if let Some(r) = self.reduce_nat_mixed(which, a1, a2)? {
            return Ok(Some(r));
        }
        let v1 = self.nat_ref(a1);
        let v2 = self.nat_ref(a2);
        let (v1, v2): (&BigUint, &BigUint) = (&v1, &v2);
        let r = match which {
            0 => {
                let r = v1 + v2;
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            1 => {
                let r = if v1 >= v2 { v1 - v2 } else { BigUint::zero() };
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            2 => {
                let r = nat_mul(v1, v2);
                self.check_nat_size(nat_bytes(&r))?;
                r
            }
            3 => {
                let k = self.count_arg(v2, "Nat.pow")?;
                if *v1 > BigUint::one() && k != 0 && nat_bytes(v1) > nat_max_size() / k as usize {
                    return crate::error::reject_other(crate::limits::POW_TOO_BIG);
                }
                v1.pow(k)
            }
            4 => num_integer::Integer::gcd(v1, v2),
            5 => {
                if v2.is_zero() {
                    v1.clone()
                } else {
                    v1 % v2
                }
            }
            6 => {
                if v2.is_zero() {
                    BigUint::zero()
                } else {
                    v1 / v2
                }
            }
            7 => {
                return Ok(Some(if v1 == v2 {
                    self.w.bool_true
                } else {
                    self.w.bool_false
                }));
            }
            8 => {
                return Ok(Some(if v1 <= v2 {
                    self.w.bool_true
                } else {
                    self.w.bool_false
                }));
            }
            9 => v1 & v2,
            10 => v1 | v2,
            11 => v1 ^ v2,
            12 => {
                if !v1.is_zero() {
                    let k = self.count_arg(v2, "Nat.shiftLeft")?;
                    self.check_nat_size(nat_bytes(v1) + k as usize / 8 + 1)?;
                    v1 << k as usize
                } else {
                    BigUint::zero()
                }
            }
            13 => match v2.to_u64() {
                Some(k) if k < v1.bits() => v1 >> k as usize,
                _ => BigUint::zero(),
            },
            _ => unreachable!(),
        };
        Ok(Some(self.mk_nat_owned(r)))
    }

    /// A `Nat` literal's value, borrowed when it is a big number.
    fn nat_ref(&self, v: V) -> std::borrow::Cow<'_, BigUint> {
        let n = self.node(v);
        match n.tag {
            Tag::NatBig => std::borrow::Cow::Borrowed(self.big(n.a)),
            _ => std::borrow::Cow::Owned(self.nat_lit_ext_value(v)),
        }
    }

    /// The operations with one big and one small operand (or two big ones) whose result
    /// is computed without building big numbers: `&&&` with a small operand, `>>>` to a
    /// small result, `%` by a small divisor, and the comparisons. (A big literal is at
    /// least 2^64: smaller values are always small literals.)
    fn reduce_nat_mixed(&mut self, which: u8, a1: V, a2: V) -> R<Option<V>> {
        let small = |k: &Self, x: V| {
            if x == k.w.nat_zero {
                Some(0)
            } else {
                k.nat_small(x)
            }
        };
        let (s1, s2) = (small(self, a1), small(self, a2));
        let bool_v = |k: &Self, b: bool| if b { k.w.bool_true } else { k.w.bool_false };
        Ok(match (which, s1, s2) {
            // Comparisons: a big number is above every small one.
            (7, Some(_), None) | (7, None, Some(_)) => Some(self.w.bool_false),
            (8, Some(_), None) => Some(self.w.bool_true),
            (8, None, Some(_)) => Some(self.w.bool_false),
            (7, None, None) => Some(bool_v(self, self.nat_ref(a1) == self.nat_ref(a2))),
            (8, None, None) => Some(bool_v(self, self.nat_ref(a1) <= self.nat_ref(a2))),
            // `&&&` with a small operand reads the big one's low digit.
            (9, Some(x), None) => {
                let lo = self.nat_ref(a2).iter_u64_digits().next().unwrap_or(0);
                Some(self.mk_nat_small(x & lo))
            }
            (9, None, Some(y)) => {
                let lo = self.nat_ref(a1).iter_u64_digits().next().unwrap_or(0);
                Some(self.mk_nat_small(lo & y))
            }
            // `>>>` by a small amount to a small result.
            (13, None, Some(k)) => {
                let b = self.nat_ref(a1);
                let bits = b.bits();
                if k >= bits {
                    Some(self.mk_nat_small(0))
                } else if bits - k <= 64 {
                    let (q, r) = ((k / 64) as usize, (k % 64) as u32);
                    let mut it = b.iter_u64_digits().skip(q);
                    let lo = it.next().unwrap_or(0);
                    let hi = it.next().unwrap_or(0);
                    let x = if r == 0 {
                        lo
                    } else {
                        (lo >> r) | (hi << (64 - r))
                    };
                    Some(self.mk_nat_small(x))
                } else {
                    let r = &*b >> k as usize;
                    Some(self.mk_nat_owned(r))
                }
            }
            // `%` by a small divisor.
            (5, None, Some(m)) if m != 0 => {
                let b = self.nat_ref(a1);
                let digits: smallvec::SmallVec<[u64; 8]> = b.iter_u64_digits().collect();
                let mut rem: u128 = 0;
                for &d in digits.iter().rev() {
                    rem = ((rem << 64) | u128::from(d)) % u128::from(m);
                }
                Some(self.mk_nat_small(rem as u64))
            }
            _ => None,
        })
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// spec 014 FR49: `Nat.mul` of literals, the product of `a` and `b`. When one operand is short
/// (at most [`SPARSE_SHORT`] 64-bit digits) and the other mostly zero digits, the product is
/// summed over the long operand's nonzero digits alone, each times the short operand: num-bigint
/// multiplies the short operand into every digit of the long one, zeros included (the Lean
/// Kernel Arena's `perf/gf3-matrix-product` multiplies 9,519-digit numbers with about 200
/// nonzero digits by 13-digit ones, 2 s of its 3 s).
#[allow(clippy::indexing_slicing)] // limb positions below the product's length
fn nat_mul(a: &BigUint, b: &BigUint) -> BigUint {
    let (long, short) = if a.bits() >= b.bits() { (a, b) } else { (b, a) };
    let (ll, sl) = (long.iter_u64_digits().len(), short.iter_u64_digits().len());
    if sl == 0 || sl > SPARSE_SHORT || ll < 4 * sl {
        return a * b;
    }
    // Worth it when at most one digit in eight is not zero: the products over those digits take
    // 32-bit digits, num-bigint's over every digit 64-bit ones.
    let nonzero = long.iter_u64_digits().filter(|&d| d != 0).count();
    if 8 * nonzero >= ll {
        return a * b;
    }
    let short: Vec<u32> = short.to_u32_digits();
    let mut out = vec![0u32; 2 * ll + short.len() + 1];
    let add_at = |out: &mut [u32], i: usize, d: u32| {
        let d = u64::from(d);
        let mut carry = 0u64;
        for (j, &s) in short.iter().enumerate() {
            let t = u64::from(out[i + j]) + d * u64::from(s) + carry;
            out[i + j] = t as u32;
            carry = t >> 32;
        }
        let mut k = i + short.len();
        while carry != 0 {
            let t = u64::from(out[k]) + carry;
            out[k] = t as u32;
            carry = t >> 32;
            k += 1;
        }
    };
    for (k, d) in long.iter_u64_digits().enumerate() {
        if d == 0 {
            continue;
        }
        let (lo, hi) = (d as u32, (d >> 32) as u32);
        if lo != 0 {
            add_at(&mut out, 2 * k, lo);
        }
        if hi != 0 {
            add_at(&mut out, 2 * k + 1, hi);
        }
    }
    BigUint::new(out)
}

/// The most 64-bit digits of the short operand of a sparse product ([`nat_mul`]).
const SPARSE_SHORT: usize = 32;

#[cfg(test)]
mod nat_mul_tests {
    use super::*;

    /// spec 014 FR49: the product of a mostly-zero long number and a short one is num-bigint's,
    /// either way round, carries through runs of all-ones digits included; operands that are
    /// not that shape take num-bigint's multiplication itself.
    #[test]
    fn a_sparse_product_is_the_product() {
        let digits = |n: usize, f: &dyn Fn(usize) -> u32| BigUint::new((0..n).map(f).collect());
        let sparse = digits(4000, &|i| if i % 37 == 0 { 0xffff_ffff } else { 0 });
        let sparse_low = digits(4000, &|i| {
            if i % 53 == 1 {
                (i as u32).wrapping_mul(2654435761)
            } else {
                0
            }
        });
        let dense = digits(4000, &|i| (i as u32).wrapping_mul(2654435761) | 1);
        let short = digits(26, &|_| 0xffff_ffff);
        let short_mixed = digits(7, &|i| (i as u32).wrapping_mul(40503) + 3);
        let one_digit = BigUint::from(0xdead_beef_u32);
        for a in [&sparse, &sparse_low, &dense] {
            for b in [&short, &short_mixed, &one_digit] {
                assert_eq!(nat_mul(a, b), a * b);
                assert_eq!(nat_mul(b, a), b * a);
            }
            assert_eq!(nat_mul(a, &BigUint::zero()), BigUint::zero());
            assert_eq!(nat_mul(a, a), a * a);
        }
    }
}
