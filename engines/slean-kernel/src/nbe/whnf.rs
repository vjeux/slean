//! Weak head normal forms of values: projections, iota (recursors, K-like recursors,
//! structure eta of the major premise), quotients, delta and `Nat` literal arithmetic.
//!
//! Follows Lean 4's `type_checker.cpp` and `inductive.h` (lean4 `src/kernel`, v4.36.0).

use slean_base::number::Natural;
use slean_term::decl::*;
use slean_term::*;
use std::borrow::Cow;

use super::value::*;
use super::{RECURSOR_SCAN, Vk};
use crate::error::{Detail, Kind, Limit, R, at_limit, decline, reject};

use crate::limits::{nat_bytes, nat_max_size};

impl<'a, const OVERLAY: bool, const FLAT: bool, L: crate::loader::EnvLoader>
    Vk<'a, OVERLAY, FLAT, L>
{
    /// Lean's `whnf_core`: beta, zeta, projections, iota, quotients and `let` variables, no delta. The
    /// structure of a projection is brought to `whnf`.
    #[inline(always)]
    pub(super) fn whnf_core(&mut self, v: V) -> R<V> {
        self.whnf_core_in(v, false)
    }

    /// Lean's `whnf_core` with `cheap_proj` (spec 014 FR37), as definitional equality reduces a side:
    /// the structure of a projection is reduced by `whnf_core` alone, never unfolded, so that
    /// `a.i =?= b.i` compares `a` with `b` before it unfolds either. (A recursor's major premise is
    /// brought to `whnf`: Lean's `cheap_rec` is never set.)
    #[inline(always)]
    pub(super) fn whnf_core_cheap(&mut self, v: V) -> R<V> {
        self.whnf_core_in(v, true)
    }

    /// [`Vk::whnf_core`], or (`cheap`) [`Vk::whnf_core_cheap`].
    #[inline(always)]
    fn whnf_core_in(&mut self, v: V, cheap: bool) -> R<V> {
        self.one_more()?;
        // (metadata around a term is a step to go inside of)
        if self.tag(v) != Tag::MData {
            if !self.may_reduce_at_head(v) {
                return Ok(v);
            }
            if self.may_be_kept(v) {
                let k = self.key(v)?;
                let m = self.memo(k).whnf_core;
                if !m.is_none() {
                    return Ok(m);
                }
            }
        }
        let before = self.deep;
        let r = self.whnf_core_steps(v, cheap);
        self.deep = before;
        r
    }

    /// Whether `v`'s head may reduce without delta: an application, a projection, a `let`, or a
    /// `let`'s variable.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn may_reduce_at_head(&self, v: V) -> bool {
        let n = self.node(v);
        match n.tag {
            Tag::App | Tag::Proj | Tag::Let | Tag::LetTyped => true,
            Tag::FVar => !self.lctx[n.a as usize].val.is_none(),
            _ => false,
        }
    }

    /// Whether Lean's `whnf_core` may keep the form of `v`, which may reduce at its head: not that of an
    /// application of a constant (a recursor or a quotient's eliminator, whose reduct it returns at once, or
    /// one that stays), nor of a `let`'s variable (type_checker.cpp, v4.36.0, lines 499 and 520 to 532).
    #[inline(always)]
    fn may_be_kept(&self, v: V) -> bool {
        let n = self.node(v);
        match n.tag {
            Tag::App => self.tag(V::of_field(n.a)) != Tag::Const,
            tag => tag != Tag::FVar,
        }
    }

    /// `whnf_core` (`cheap`: of [`Vk::whnf_core_cheap`]) of `v`, step after step.
    ///
    /// Lean's one cache, `m_whnf_core`, answers both, and holds what a full reduction made of a term whose
    /// head was a lambda, a `let` or a projection, or became something else, and nothing more (spec 014
    /// FR85): kept for another term, or not kept for one of these, a form would answer where Lean's kernel
    /// reduces again, or the other way round, and what it finds then may be something else.
    ///
    /// Each step is a call of `whnf_core` in Lean, inside the one before ([`Vk::nested`]): the caller has the count put back.
    #[inline(never)]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn whnf_core_steps(&mut self, mut v: V, cheap: bool) -> R<V> {
        self.guard()?;
        // The terms on the way whose form Lean keeps, by their keys: the form is the last one's.
        let mut on_the_way: smallvec::SmallVec<[V; 8]> = smallvec::SmallVec::new();
        let form = loop {
            self.one_more()?;
            self.deep += 1;
            if self.tag(v) == Tag::MData {
                v = V::of_field(self.node(v).c);
                continue;
            }
            if !self.may_reduce_at_head(v) {
                break v;
            }
            // The key whose form this reduction may keep, if Lean keeps one for `v` at all.
            let k = if self.may_be_kept(v) {
                let k = self.key(v)?;
                let m = self.memo(k).whnf_core;
                if !m.is_none() {
                    break m;
                }
                Some(k)
            } else {
                None
            };
            self.tick()?;
            let (h, n) = self.head(v);
            let hn = self.node(h);
            if n > 0 {
                // (Lean asks for the head's form, whatever the head is)
                self.one_more()?;
            }
            v = match hn.tag {
                Tag::Lam => {
                    let args = self.args(v);
                    on_the_way.extend(k);
                    self.beta(h, &args)?
                }
                // An application's head is reduced by itself, as in Lean, whose cache keeps its full
                // form for every application of it.
                Tag::Let | Tag::LetTyped | Tag::FVar | Tag::Proj | Tag::MData if n > 0 => {
                    let f = self.whnf_core_in(h, cheap)?;
                    if self.key(f)? == self.key(h)? {
                        break v;
                    }
                    let args = self.args(v);
                    on_the_way.extend(k);
                    if self.tag(f) == Tag::Lam {
                        self.beta(f, &args)?
                    } else {
                        self.mk_apps(f, &args)
                    }
                }
                Tag::Let | Tag::LetTyped => {
                    on_the_way.extend(k);
                    self.zeta(h)?
                }
                // Lean's `reduce_proj`: one that stays is kept too.
                Tag::Proj => {
                    let s = V::of_field(hn.c);
                    let x = if cheap {
                        self.whnf_core_cheap(s)?
                    } else {
                        self.whnf(s)?
                    };
                    on_the_way.extend(k);
                    match self.reduce_proj_core(NameId(hn.a), hn.b, x)? {
                        Some(f) => f,
                        None => break v,
                    }
                }
                Tag::FVar => self.lctx[hn.a as usize].val,
                // Only a recursor or the quotient package's eliminators reduce at the head
                // ([`Vk::reduce_recursor`]): any other constant's application is in `whnf_core`.
                Tag::Const
                    if matches!(
                        self.decl(NameId(hn.a)),
                        Some(ConstantInfo::Rec(_) | ConstantInfo::Quot(_))
                    ) =>
                {
                    let Some(r) = self.reduce_recursor(v)? else {
                        break v;
                    };
                    if self.diag_unfolds.is_some() {
                        self.count_unfold(v);
                    }
                    r
                }
                _ => break v,
            };
        };
        if !cheap {
            for k in on_the_way {
                self.memo_mut(k).whnf_core = form;
            }
        }
        Ok(form)
    }

    /// The lambda `f` applied to `args`: as many of its binders filled as there are arguments, and its body on
    /// the rest of them. As in Lean, one step fills the binders of a lambda that is written right under another's, and it is where the body
    /// is a variable of the environment that stands for one. (A lambda that this step puts in a variable's place is for the next.)
    #[allow(clippy::indexing_slicing)] // `i` counts the arguments taken
    fn beta(&mut self, mut f: V, mut args: &[V]) -> R<V> {
        loop {
            let n = self.node(f);
            let (sub, env) = (Sub(n.c), EnvId::of_field(n.b));
            let mut body = ExprId(n.a);
            let mut i = 0;
            while i < args.len()
                && let Shape::Lam(_, b) = self.ex(body).shape()
            {
                i += 1;
                body = b;
            }
            let env = self.push_all(env, &args[..i])?;
            // Beta reduction is where a runaway evaluation spends itself.
            self.count_step()?;
            let written = matches!(self.ex(body).shape(), Shape::BVar(x) if x as usize >= i);
            f = self.eval(body, env, sub)?;
            args = &args[i..];
            if args.is_empty() || !written || self.tag(f) != Tag::Lam {
                return Ok(self.mk_apps(f, args));
            }
        }
    }

    /// The field of a structure value in weak head normal form (Lean's
    /// `reduce_proj_core`).
    pub(super) fn reduce_proj_core(&mut self, s: NameId, i: u32, mut x: V) -> R<Option<V>> {
        if self.tag(x) == Tag::Str {
            let c = self.str_to_ctor(x)?;
            x = self.whnf(c)?;
        }
        if let Some((c, _, _)) = self.const_head(x) {
            self.get(c)?;
        }
        Ok(self.proj_field(s, i, x))
    }

    /// Lean's `env().get`: the constant `c`, or its `unknownConstant`. A checked term holds none; a
    /// question's may ([`super::terms::Query`]).
    #[inline]
    pub(super) fn get(&mut self, c: NameId) -> R<&'a ConstantInfo> {
        match self.decl(c) {
            Some(d) => Ok(d),
            None => self.get_late(c),
        }
    }

    #[cold]
    fn get_late(&mut self, c: NameId) -> R<&'a ConstantInfo> {
        // Where only the loader can have it, `decl` has just noted it as missed, and the loader is asked now. (A
        // literal's type is a constant that no term names, and so nothing has loaded it.)
        if L::LOADS && self.decl_any(c).is_none() && !self.loaded_consts.contains_key(&c) {
            self.missed.borrow_mut().pop();
        }
        self.ensure_const(c)?;
        if let Some(d) = self.decl(c) {
            return Ok(d);
        }
        self.reject_as(Kind::UnknownConstant, |_, _| Ok(Detail::UnknownConstant(c)))
    }

    /// Weak head normal form.
    pub(super) fn whnf(&mut self, v: V) -> R<V> {
        match self.whnf_known(v)? {
            Ok(form) => Ok(form),
            Err(v) => {
                self.guard()?;
                let shown = self.debug_stack.len();
                let form = self.whnf_miss(v);
                if self.debug {
                    self.debug_stack.truncate(shown);
                }
                form
            }
        }
    }

    /// The weak head normal form of `v`, where that takes no work; else `v`, without what stands around it.
    #[inline(always)]
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn whnf_known(&mut self, v: V) -> R<Result<V, V>> {
        let v = self.bare(v);
        let n = self.node(v);
        match n.tag {
            Tag::Const | Tag::App | Tag::Proj | Tag::Let | Tag::LetTyped => {}
            Tag::FVar => {
                if self.lctx[n.a as usize].val.is_none() {
                    return Ok(Ok(v));
                }
            }
            _ => return Ok(Ok(v)),
        }
        let k = self.key(v)?;
        let m = self.memo(k).whnf;
        stat!(self.whnfs);
        if !m.is_none() {
            return Ok(Ok(m));
        }
        stat!(self.whnf_misses);
        Ok(Err(v))
    }

    /// A miss of [`Vk::whnf`].
    ///
    /// `Nat.succ a` is a number where `a` is one, so `a`'s form comes first (Lean's `reduce_nat`), and `a` may be `Nat.succ`
    /// of something again: `d + 3600000` with a variable `d` is so 3,600,000 times over. Asked for by a call each, those
    /// forms took more stack than a thread has (spec 014 FR101). So each of them waits here for the one below it.
    fn whnf_miss(&mut self, v: V) -> R<V> {
        // Each value whose form waits, and the `Nat.succ` that it is if that's no number.
        let mut waiting: smallvec::SmallVec<[(V, V); 2]> = smallvec::SmallVec::new();
        let mut at = v;
        let mut form = loop {
            if self.debug {
                self.debug_stack.push(at);
            }
            let below = match self.whnf_to_succ(at)? {
                Ok(form) => {
                    self.keep_whnf(at, form)?;
                    break form;
                }
                Err(succ) => {
                    // (A form that's kept takes no step, and may be the successor of itself: only this ends such a check.)
                    self.tick()?;
                    if waiting.len() >= self.limits.successors {
                        return at_limit(Limit::RecDepth);
                    }
                    waiting.push((at, succ));
                    self.arg(succ, 0)
                }
            };
            match self.whnf_known(below)? {
                Ok(form) => break form,
                Err(below) => at = below,
            }
        };
        while let Some((v, succ)) = waiting.pop() {
            form = self.succ_of(form)?.unwrap_or(succ);
            self.keep_whnf(v, form)?;
        }
        Ok(form)
    }

    /// Kept for `v` alone, as Lean's `m_whnf`, not for the terms on the way.
    #[inline]
    fn keep_whnf(&mut self, v: V, form: V) -> R<()> {
        let k = self.key(v)?;
        self.memo_mut(k).whnf = form;
        Ok(())
    }

    /// The weak head normal form of `v`, or (`Err`) the built-in `Nat.succ` of something that `v` is, which may be a number.
    #[inline(always)]
    fn whnf_to_succ(&mut self, v: V) -> R<Result<V, V>> {
        let mut t = v;
        loop {
            if t != v {
                self.count_step()?;
            }
            let t1 = self.whnf_core(t)?;
            if let Some(r) = self.reduce_native(t1)? {
                return Ok(Ok(r));
            }
            if self.is_succ(t1) {
                return Ok(Err(t1));
            }
            if let Some(r) = self.reduce_nat_op(t1)? {
                return Ok(Ok(r));
            }
            match self.unfold(t1)? {
                Some(next) => t = next,
                None => return Ok(Ok(t1)),
            }
        }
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
                slean_base::eprintln!(
                    "unfold #{} {} ({} values): {}",
                    self.debug_unfolds,
                    self.name_str(c),
                    self.vals.len(),
                    self.pp(v, 4)
                );
                for &w in self.debug_stack.iter().take(4) {
                    slean_base::eprintln!("  in whnf of {}", self.pp(w, 6));
                }
                slean_base::eprintln!("  context: {:?}", self.debug_ctx);
                for &(a, b) in self.debug_pairs.iter().take(3) {
                    slean_base::eprintln!(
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
                let sub = self.mk_sub(c, &d.cval().level_params, ls)?;
                let f = self.eval(value, EnvId::EMPTY, sub)?;
                self.delta.insert((c, ls), f);
                f
            }
        };
        let args = self.args(v);
        // `(fun … => …) args`: a term of its own, whose reduced form is kept (`mk_rev_app`).
        Ok(Some(self.mk_apps(f, &args)))
    }

    /// Whether the terms this check finds are shown: by a query's answer, or an exception.
    pub(super) fn shown(&self) -> bool {
        self.query || self.holes_off
    }

    // -------------------------------------------------------------------------------------
    // Recursors and quotients
    // -------------------------------------------------------------------------------------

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
        Ok(Some(self.mk_apps(args[arg_pos], &rest)))
    }

    /// The inductive type of a recursor's major premise, read from its type: once a session for
    /// a recursor of many binders before it (one per minor premise: the `casesOn` of a type of
    /// 350 constructors walked 352 binders at each step of a recursion on it).
    pub(super) fn major_induct(&mut self, r: &RecursorVal) -> Option<NameId> {
        let n = r.major_idx();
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
    fn major_induct_of_type(&self, r: &RecursorVal, n: usize) -> Option<NameId> {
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
        let major_idx = r.major_idx();
        if major_idx >= nargs as usize {
            return Ok(None);
        }
        let args = self.args(v);
        let mut major = args[major_idx];
        if r.k {
            major = self.ctor_when_k(r, major)?;
        }
        // Lean's order (`inductive_reduce_rec`, src/kernel/inductive.h) for both checks and queries: the
        // major premise reduced, then structure eta for one that is no literal (spec 014 FR29).
        if self.debug {
            self.debug_ctx.push("iota-major");
        }
        let mw = self.major_for_its_rule(major);
        if self.debug {
            self.debug_ctx.pop();
        }
        major = mw?;
        if !matches!(self.tag(major), Tag::Nat | Tag::NatBig | Tag::Str)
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
                f
            }
        };
        let mut all: smallvec::SmallVec<[V; 16]> = smallvec::SmallVec::new();
        all.extend_from_slice(&args[..r.first_index_idx()]);
        match lit {
            Some(Some(p)) if rule.nfields == 1 => all.push(p),
            Some(_) => {}
            None => {
                let margs = self.args(major);
                all.extend_from_slice(&margs[margs.len() - rule.nfields as usize..]);
            }
        }
        all.extend_from_slice(&args[major_idx + 1..]);
        Ok(Some(self.mk_apps(rhs, &all)))
    }

    /// The position of `ctor`'s rule among `r`'s: once a session for a recursor of many rules
    /// (a step of a recursion on a type of 350 constructors compared 175 of them on average).
    pub(super) fn rule_index(&mut self, r: &RecursorVal, ctor: NameId) -> Option<usize> {
        if r.rules.len() <= RECURSOR_SCAN {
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

    /// `to_cnstr_when_structure` (src/kernel/inductive.h): eta-expands a major premise of a structure type,
    /// where the Lean version does ([`Vk::expands_major`]).
    #[allow(clippy::indexing_slicing)] // sliced to at most the spine's length
    fn ctor_when_structure(&mut self, r: &RecursorVal, induct: NameId, e: V) -> R<V> {
        let Some(cv) = self.structure_ctor(induct) else {
            return Ok(e);
        };
        let (ctor, np, nf) = (cv.cval.name, cv.num_params, cv.num_fields);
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
        if !self.expands_major(r, e_type)? {
            return Ok(e);
        }
        let targs = self.args(e_type);
        let c = self.mk_const(ctor, ls);
        let mut mk = self.mk_apps(c, &targs[..(np as usize).min(targs.len())]);
        for k in 0..nf {
            let p = self.mk_proj(induct, k, e);
            mk = self.mk_app(mk, p);
        }
        Ok(mk)
    }

    // -------------------------------------------------------------------------------------
    // Literals
    // -------------------------------------------------------------------------------------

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
        let p = self.nat_ref(v).as_ref() - Natural::ONE;
        Some(self.mk_nat(p))
    }
    /// `string_lit_to_constructor`
    pub(super) fn str_to_ctor(&mut self, v: V) -> R<V> {
        if !self.builtins().string_expand {
            return decline(crate::builtins::STRING_EXPANSION);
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

    /// `check_nat_size`: a numeral of `bytes` bytes past `LEAN_NAT_MAX_SIZE` is refused.
    pub(super) fn check_nat_size(&self, bytes: usize) -> R<()> {
        if bytes > nat_max_size() {
            return reject(crate::limits::NAT_TOO_BIG);
        }
        Ok(())
    }

    fn count_arg(&self, v: &Natural, op: &str) -> R<u32> {
        match v.to_u32() {
            Some(k) => Ok(k),
            None => reject(format!(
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
    pub(super) fn reduce_nat(&mut self, v: V) -> R<Option<V>> {
        if self.is_succ(v) {
            let a = self.whnf(self.arg(v, 0))?;
            return self.succ_of(a);
        }
        self.reduce_nat_op(v)
    }

    /// [`Vk::reduce_nat`] of a binary operation on literals.
    fn reduce_nat_op(&mut self, v: V) -> R<Option<V>> {
        let n = self.node(v);
        if n.tag != Tag::App || n.c != 2 {
            return Ok(None);
        }
        let f = V::of_field(n.a);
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
        let (x, y) = (self.nat_ref(a1), self.nat_ref(a2));
        let (x, y): (&Natural, &Natural) = (&x, &y);
        let truth = |x: bool| {
            if x {
                self.w.bool_true
            } else {
                self.w.bool_false
            }
        };
        let sized = |r: Natural| self.check_nat_size(nat_bytes(&r)).map(|()| r);
        let r = match which {
            0 => sized(x + y)?,
            1 => sized(x - y)?,
            2 => sized(x * y)?,
            3 => {
                let k = self.count_arg(y, "Nat.pow")? as usize;
                if *x > Natural::ONE && k != 0 && nat_bytes(x) > nat_max_size() / k {
                    return reject(crate::limits::POW_TOO_BIG);
                }
                x.pow(k)
            }
            4 => x.gcd(y),
            5 => x % y,
            6 => x / y,
            7 => return Ok(Some(truth(x == y))),
            8 => return Ok(Some(truth(x <= y))),
            9 => x & y,
            10 => x | y,
            11 => x ^ y,
            12 if x.is_zero() => Natural::ZERO,
            12 => {
                let k = self.count_arg(y, "Nat.shiftLeft")? as usize;
                self.check_nat_size(nat_bytes(x) + k / 8 + 1)?;
                x << k
            }
            13 => y.to_usize().map_or(Natural::ZERO, |k| x >> k),
            _ => unreachable!(),
        };
        Ok(Some(self.mk_nat(r)))
    }

    /// Whether `v` is the built-in `Nat.succ` of something (spec 014 FR20).
    #[inline]
    fn is_succ(&mut self, v: V) -> bool {
        let n = self.node(v);
        let is = n.tag == Tag::App && n.c == 1 && V::of_field(n.a) == self.w.nat_succ;
        is && self.builtins().nat
    }

    /// One more than `v`, in weak head normal form, if that's a number.
    fn succ_of(&mut self, v: V) -> R<Option<V>> {
        if !self.is_nat_lit_ext(v) {
            return Ok(None);
        }
        let x = self.nat_ref(v).as_ref() + Natural::ONE;
        self.check_nat_size(nat_bytes(&x))?;
        Ok(Some(self.mk_nat(x)))
    }

    /// The value of a `Nat` literal or of `Nat.zero` ([`Vk::is_nat_lit_ext`]), borrowed when it is a big
    /// number.
    fn nat_ref(&self, v: V) -> Cow<'_, Natural> {
        match self.nat_small(v) {
            Some(n) => Cow::Owned(n.into()),
            None if v == self.w.nat_zero => Cow::Owned(Natural::ZERO),
            None => Cow::Borrowed(self.big(self.node(v).a)),
        }
    }
}
