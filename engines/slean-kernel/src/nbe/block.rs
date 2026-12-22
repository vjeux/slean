//! Inductive blocks and the quotient package on the evaluation-based kernel (spec 014 FR9, FR15):
//! the type checker Lean's `add_inductive_fn` and `quot.cpp` take ([`super::inductive`],
//! [`super::quot`]), over a worker's overlay.
//!
//! The block's free variables are Lean's: terms `FVarId(i)` of a local context of the block's own.
//! A term the checker is asked about is evaluated with them as locals of the evaluation-based
//! kernel (opened in order, each with its type's value), and an answer that is a term is read back
//! with them as their terms ([`Vk::term_of`]). A term already in weak head normal form (a binder, a
//! sort, a free variable) is its own `whnf`, and a free variable's type is the one its declaration
//! gives, so that the terms a block generates from them are Lean's.

use std::rc::Rc;

use rustc_hash::FxHashMap;
use slean_term::decl::{ConstantInfo, DefinitionSafety, ExportDecl};
use slean_term::*;

use super::terms::ReadBack;
use super::value::{EnvId, Sub, V};
use super::{R, Vk};
use crate::error::{Detail, Failure, KernelError, LocalDecl, Rejection, reject};
use crate::expr::abstract_fvars;

/// The checker of one inductive block (or of the quotient package) on `vk`, whose overlay holds
/// the block's terms; the constants it declares are held by `loading` (spec 014 FR9).
pub(crate) struct BlockTc<'w, 'a, const FLAT: bool, L: crate::loader::EnvLoader> {
    vk: &'w mut Vk<'a, true, FLAT, L>,
    loading: &'a crate::loader::Loading<L>,
    /// Lean's local context: the declaration of `FVarId(i)` at `i`.
    lctx: Vec<LocalDecl>,
    /// The term of each free variable.
    fvars: Vec<ExprId>,
    /// [`BlockTc::mk_binding`]'s position of each free variable it abstracts, by id
    /// (`u32::MAX`: not one of them), kept from call to call.
    binding_at: Vec<u32>,
    /// The evaluation-based kernel's locals for the first free variables, opened in session
    /// `opened_in`, and the environment holding them (the last innermost).
    locals: Vec<V>,
    env: EnvId,
    opened_in: u64,
    /// The free variables in the local context of the exceptions (spec 014 FR31).
    ambient: Vec<u32>,
    /// [`BlockTc::read_back_locals`] of the first `rb_len` locals, kept from query to query while
    /// the locals stay (`rb_gen`, [`BlockTc::locals_gen`]): each query built it again, a map insert
    /// per local of the block.
    rb_locals: FxHashMap<u32, ExprId>,
    rb_len: usize,
    rb_gen: u64,
    /// Moves whenever the locals are dropped or opened again from the first.
    locals_gen: u64,
    /// The block's constants declared so far, in order.
    declared: Vec<Rc<ConstantInfo>>,
    /// What the worker's own constants held under the names declared, given back when the block's
    /// checks end (a check of decoded declarations holds the export's, [`Vk::set_own`]).
    shadowed: Vec<(NameId, Option<(&'a ConstantInfo, u32)>)>,
    safety: DefinitionSafety,
    /// The questions asked now go to one `type_checker` of Lean's ([`BlockTc::with_one_checker`]).
    one_checker: bool,
}

impl<'w, 'a, const FLAT: bool, L: crate::loader::EnvLoader> BlockTc<'w, 'a, FLAT, L> {
    /// The checker of a block that sees the constants of orders below `limit` (and those a loader
    /// brings).
    pub(crate) fn new(
        vk: &'w mut Vk<'a, true, FLAT, L>,
        loading: &'a crate::loader::Loading<L>,
        limit: u32,
    ) -> Self {
        vk.limit = limit;
        vk.block_types = u32::MAX;
        vk.block_defs.clear();
        vk.exceptions = true;
        if L::LOADS {
            vk.missed.set(false);
            vk.missed_names.borrow_mut().clear();
        }
        let opened_in = vk.epoch;
        BlockTc {
            vk,
            loading,
            lctx: Vec::new(),
            fvars: Vec::new(),
            binding_at: Vec::new(),
            locals: Vec::new(),
            env: EnvId::EMPTY,
            opened_in,
            ambient: Vec::new(),
            rb_locals: FxHashMap::default(),
            rb_len: 0,
            rb_gen: 0,
            locals_gen: 1,
            declared: Vec::new(),
            shadowed: Vec::new(),
            safety: DefinitionSafety::Safe,
            one_checker: false,
        }
    }

    /// `f`, whose questions Lean asks one `type_checker` (spec 014 FR85): what one found answers the
    /// next. Every other question starts from nothing ([`Vk::forget_answers`]).
    pub(crate) fn with_one_checker<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.vk.forget_answers();
        self.one_checker = true;
        let r = f(self);
        self.one_checker = false;
        r
    }

    /// Ends the block's checks: its locals closed, the constants it declared forgotten, `r` a
    /// decline when it rejects after a lookup the loader did not answer (spec 014 FR15).
    pub(crate) fn finish<T>(mut self, r: R<T>) -> R<T> {
        self.close_locals();
        self.declared.clear();
        self.restore_own();
        self.vk.block_defs.clear();
        self.vk.exceptions = false;
        match r {
            Err(mut e) if L::LOADS && e.failure != Failure::Decline && self.vk.missed.get() => {
                e.failure = Failure::Decline;
                Err(e)
            }
            r => r,
        }
    }

    /// Gives back the worker's own constants the declared ones shadowed.
    fn restore_own(&mut self) {
        for (n, old) in std::mem::take(&mut self.shadowed).into_iter().rev() {
            match old {
                Some(c) => self.vk.own_consts.insert(n, c),
                None => self.vk.own_consts.remove(&n),
            };
        }
    }

    fn close_locals(&mut self) {
        if self.opened_in == self.vk.epoch {
            for &x in self.locals.iter().rev() {
                self.vk.close(x);
            }
        }
        self.locals.clear();
        self.env = EnvId::EMPTY;
        self.opened_in = self.vk.epoch;
        self.locals_gen += 1;
    }

    /// Opens the evaluation-based kernel's locals for the free variables declared since the last
    /// time (all of them after a new session).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn open_locals(&mut self) -> R<()> {
        if self.opened_in != self.vk.epoch {
            self.locals.clear();
            self.env = EnvId::EMPTY;
            self.opened_in = self.vk.epoch;
            self.locals_gen += 1;
        }
        while self.locals.len() < self.lctx.len() {
            let i = self.locals.len();
            let d = self.lctx[i];
            let ty = self.abstract_own(d.ty, i);
            let ty = self.vk.eval(ty, self.env, Sub::ID)?;
            let x = self.vk.open_local(ty, V::NONE);
            self.locals.push(x);
            self.env = self.vk.push(self.env, x)?;
        }
        Ok(())
    }

    /// `e` with the block's first `k` free variables abstracted (`abstract_fvars` of
    /// `fvars[..k]`): the variable `FVarId(i)` is the `i`-th, found by its id (spec 014 FR75).
    fn abstract_own(&mut self, e: ExprId, k: usize) -> ExprId {
        crate::expr::abstract_fvars_with(&mut self.vk.st, e, k as u32, |st, m| {
            match st.expr_view(m) {
                ExprView::FVar(FVarId(i)) if (i as usize) < k => Some(i),
                _ => None,
            }
        })
    }

    /// The value of the term `e`, over the block's free variables (open).
    fn value(&mut self, e: ExprId) -> R<V> {
        let e = self.abstract_own(e, self.fvars.len());
        self.vk.eval(e, self.env, Sub::ID)
    }

    /// The block's locals, by the evaluation-based kernel's local index, as their free variables:
    /// the kept map ([`BlockTc::rb_locals`]) brought up to the locals open, lent until
    /// [`BlockTc::give_back_locals`].
    #[allow(clippy::indexing_slicing)] // the block's locals and their variables, made together
    fn read_back_locals(&mut self) -> FxHashMap<u32, ExprId> {
        if self.rb_gen != self.locals_gen || self.rb_len > self.locals.len() {
            self.rb_locals.clear();
            self.rb_len = 0;
            self.rb_gen = self.locals_gen;
        }
        while self.rb_len < self.locals.len() {
            let i = self.rb_len;
            self.rb_locals
                .insert(self.vk.node(self.locals[i]).a, self.fvars[i]);
            self.rb_len += 1;
        }
        std::mem::take(&mut self.rb_locals)
    }

    /// Takes back the map [`BlockTc::read_back_locals`] lent: kept for the next query when it holds
    /// exactly its locals again (a read-back adds its own binders' locals and removes them).
    fn give_back_locals(&mut self, m: FxHashMap<u32, ExprId>) {
        if m.len() == self.rb_len {
            self.rb_locals = m;
        } else {
            self.rb_len = 0;
            self.rb_locals = FxHashMap::default();
        }
    }

    /// The term the value `v` stands for, the block's locals read back as their free variables.
    fn term(&mut self, v: V) -> R<ExprId> {
        // Inside a query the locals' map is the query's: borrowed for this read-back of its own.
        let lent = self
            .vk
            .query_rb
            .as_mut()
            .map(|q| std::mem::take(&mut q.locals));
        let locals = match lent {
            Some(m) => m,
            None => self.read_back_locals(),
        };
        let mut rb = ReadBack::new(locals);
        let r = self.vk.term_of(v, &mut rb);
        match self.vk.query_rb.as_mut() {
            Some(q) => q.locals = rb.locals,
            None => self.give_back_locals(rb.locals),
        }
        r
    }

    /// `f`, on the block's locals (opened first), its rejections with Lean's exceptions, their
    /// terms read back over the block's free variables, in the block's local context (spec 014
    /// FR31).
    fn run<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if !self.one_checker {
            self.vk.forget_answers();
        }
        let r = self.open_locals().and_then(|()| {
            let locals = self.read_back_locals();
            self.vk.query_rb = Some(ReadBack::new(locals));
            let r = f(self);
            if let Some(rb) = self.vk.query_rb.take() {
                self.give_back_locals(rb.locals);
            }
            r
        });
        self.located(r)
    }

    /// The free variable `e`'s index, if it is one of the block's.
    fn fvar_index(&self, e: ExprId) -> Option<usize> {
        match self.vk.st.expr_view(e) {
            ExprView::FVar(FVarId(i)) if (i as usize) < self.lctx.len() => Some(i as usize),
            _ => None,
        }
    }

    /// `r`, its exception in the block's local context, with the constants it declared
    /// (spec 014 FR31).
    fn located<T>(&self, r: R<T>) -> R<T> {
        r.map_err(|mut e| {
            if let Some(rej) = e.detail.as_mut() {
                let mut lctx = self.ambient_lctx();
                lctx.append(&mut rej.lctx);
                rej.lctx = lctx;
                rej.declared = self.declared_infos();
            }
            e
        })
    }

    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    fn ambient_lctx(&self) -> Vec<(u32, LocalDecl)> {
        self.ambient
            .iter()
            .map(|&i| (i, self.lctx[i as usize]))
            .collect()
    }

    fn declared_infos(&self) -> Vec<ConstantInfo> {
        self.declared.iter().map(|c| (**c).clone()).collect()
    }

    /// The checks after it see the safety mode and universe parameters of the block.
    fn begin(&mut self, lparams: &[NameId]) {
        self.vk.begin(lparams);
        self.vk.safety = self.safety;
    }
}

/// The type checker Lean's `add_inductive_fn`, `elim_nested_inductive_fn` and `quot.cpp` take (spec
/// 014 FR9): over the terms of the block checker's overlay, with a local context of its own and the
/// block's constants visible as they are declared.
impl<'a, const FLAT: bool, L: crate::loader::EnvLoader> BlockTc<'_, 'a, FLAT, L> {
    pub(crate) fn st(&mut self) -> &mut Local<'a> {
        &mut self.vk.st
    }

    pub(crate) fn st_names(&mut self) -> (&mut Local<'a>, &crate::names::Names) {
        (&mut self.vk.st, &self.vk.names)
    }

    pub(crate) fn names(&self) -> &crate::names::Names {
        &self.vk.names
    }

    /// Syntactic weak-head normalizer matching Lean 4's `type_checker::whnf` (`src/kernel/type_checker.cpp`,
    /// v4.36.0; spec 014 FR15): preserves `MData` in every argument, field, and subterm across all
    /// head reductions (beta, zeta, delta at arbitrary depth, `Proj`, `Quot.lift`/`Quot.ind`,
    /// `Rec` with K-reduction and Lean v4.36 `whnf(major)`-before-structure-eta, and built-in
    /// `Nat`/`String` literal reductions) without ever falling back to `Vk::eval` (which strips
    /// `MData`). Bounded by the worker's step/heartbeat and stack limits (`count_step`/`guard`).
    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened; `n <= args.len()`, counted by the walk
    pub(crate) fn whnf(&mut self, mut cur: ExprId) -> R<ExprId> {
        loop {
            self.vk.count_step()?;
            self.vk.guard()?;
            let mut head = cur;
            let mut args: smallvec::SmallVec<[ExprId; 8]> = smallvec::SmallVec::new();
            while let ExprView::App(f, a) = self.vk.st.expr_view(head) {
                args.push(a);
                head = f;
            }
            args.reverse();
            match self.vk.st.expr_view(head) {
                ExprView::App(..) => unreachable!("app spine already peeled"),
                ExprView::Pi(..)
                | ExprView::Sort(_)
                | ExprView::NatSmall(_)
                | ExprView::NatBig(_)
                | ExprView::Str(_)
                | ExprView::BVar(_)
                | ExprView::MVar(_) => return Ok(cur),
                ExprView::FVar(_) => {
                    if let Some(i) = self.fvar_index(head)
                        && let Some(val) = self.lctx[i].value
                    {
                        cur = self.vk.st.mk_apps(val, &args);
                        continue;
                    }
                    return Ok(cur);
                }
                ExprView::MData(_, inner) => {
                    cur = self.vk.st.mk_apps(inner, &args);
                }
                ExprView::Lam(_, _, mut body, _) => {
                    if args.is_empty() {
                        return Ok(cur);
                    }
                    let mut n = 1usize;
                    while n < args.len() {
                        if let ExprView::Lam(_, _, next_body, _) = self.vk.st.expr_view(body) {
                            body = next_body;
                            n += 1;
                        } else {
                            break;
                        }
                    }
                    let inst = crate::expr::instantiate_rev(&mut self.vk.st, body, &args[..n]);
                    cur = self.vk.st.mk_apps(inst, &args[n..]);
                }
                ExprView::Let(_, _, val, body, _) => {
                    let b = crate::expr::instantiate1(&mut self.vk.st, body, val);
                    cur = self.vk.st.mk_apps(b, &args);
                }
                ExprView::Proj(s, idx, inner) => {
                    if let Some(field) = self.reduce_proj_syntactic(s, idx, inner)? {
                        cur = self.vk.st.mk_apps(field, &args);
                        continue;
                    }
                    return Ok(cur);
                }
                ExprView::Const(c, ls) => {
                    self.vk.ensure_const(c)?;
                    let Some(info) = self.vk.decl(c).cloned() else {
                        return Ok(cur);
                    };
                    match info {
                        ConstantInfo::Defn(d) => {
                            if ls == LevelsId::EMPTY
                                && args.len() >= 2
                                && let Some(which) = self.vk.nat_op(c)
                                && self.vk.builtins().nat_op(usize::from(which))
                                && let Some(lit) =
                                    self.try_reduce_nat_binop(head, args[0], args[1])?
                            {
                                cur = self.vk.st.mk_apps(lit, &args[2..]);
                                continue;
                            }
                            let safe_ok = d.safety == DefinitionSafety::Safe
                                || self.safety == DefinitionSafety::Unsafe;
                            if !safe_ok {
                                return Ok(cur);
                            }
                            let lvls: smallvec::SmallVec<[LevelId; 4]> =
                                self.vk.st.levels(ls).iter().copied().collect();
                            if lvls.len() != d.cval.level_params.len() {
                                return Ok(cur);
                            }
                            let val = if L::LOADS {
                                self.vk.def_value(c, d.value)?
                            } else {
                                d.value
                            };
                            if val == ExprId::NONE {
                                return Ok(cur);
                            }
                            let body = crate::expr::instantiate_lparams(
                                &mut self.vk.st,
                                val,
                                &d.cval.level_params,
                                &lvls,
                                false,
                            );
                            cur = self.vk.st.mk_apps(body, &args);
                        }
                        ConstantInfo::Quot(q) => {
                            let (mk_pos, fn_pos) = match q.kind {
                                slean_term::decl::QuotKind::Lift => (5usize, 3usize),
                                slean_term::decl::QuotKind::Ind => (4usize, 3usize),
                                _ => return Ok(cur),
                            };
                            if args.len() <= mk_pos {
                                return Ok(cur);
                            }
                            let mw = self.whnf(args[mk_pos])?;
                            let (mh, margs) = self.split_app_spine(mw);
                            if let ExprView::Const(mc, _) = self.vk.st.expr_view(mh)
                                && mc == self.vk.names.quot_mk
                                && margs.len() == 3
                                && {
                                    self.vk.ensure_const(mc)?;
                                    matches!(
                                        self.vk.decl(mc),
                                        Some(ConstantInfo::Quot(cq))
                                            if cq.kind == slean_term::decl::QuotKind::Ctor
                                    )
                                }
                            {
                                let applied = self.vk.st.mk_app(args[fn_pos], margs[2]);
                                cur = self.vk.st.mk_apps(applied, &args[mk_pos + 1..]);
                                continue;
                            }
                            return Ok(cur);
                        }
                        ConstantInfo::Rec(r) => {
                            if let Some(next) = self.reduce_rec_syntactic(&r, ls, &args)? {
                                cur = next;
                                continue;
                            }
                            return Ok(cur);
                        }
                        ConstantInfo::Induct(_)
                        | ConstantInfo::Ctor(_)
                        | ConstantInfo::Axiom(_)
                        | ConstantInfo::Opaque(_)
                        | ConstantInfo::Thm(_) => return Ok(cur),
                    }
                }
            }
        }
    }

    fn split_app_spine(&self, mut e: ExprId) -> (ExprId, smallvec::SmallVec<[ExprId; 8]>) {
        let mut args: smallvec::SmallVec<[ExprId; 8]> = smallvec::SmallVec::new();
        while let ExprView::App(f, a) = self.vk.st.expr_view(e) {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }

    /// Syntactic `Proj(s, idx, inner)` reduction preserving `MData` in the projected field.
    #[allow(clippy::indexing_slicing)] // `pos < wargs.len()`, checked above
    fn reduce_proj_syntactic(&mut self, s: NameId, idx: u32, inner: ExprId) -> R<Option<ExprId>> {
        let mut w = self.whnf(inner)?;
        if matches!(self.vk.st.expr_view(w), ExprView::Str(_))
            && s == self.vk.names.string
            && self.vk.builtins().string
        {
            w = self.str_lit_to_ctor_expr(w)?;
            w = self.whnf(w)?;
        }
        let (wh, wargs) = self.split_app_spine(w);
        if let ExprView::Const(ctor, _) = self.vk.st.expr_view(wh) {
            self.vk.ensure_const(ctor)?;
            if let Some(ConstantInfo::Ctor(cv)) = self.vk.decl(ctor)
                && cv.induct == s
            {
                // In `usize`: an export's projection index can be near `u32::MAX` (spec 014 FR20),
                // and `num_params + idx` wrapped in `u32` would name a field that is not `idx`.
                let pos = cv.num_params as usize + idx as usize;
                if pos < wargs.len() {
                    return Ok(Some(wargs[pos]));
                }
            }
        }
        Ok(None)
    }

    /// Evaluates a built-in binary `Nat` operation on `a0`, `a1` when both reduce to `Nat` literals
    /// (returning a bare `Nat`/`Bool` literal without touching any trailing `args` or their `MData`).
    fn try_reduce_nat_binop(
        &mut self,
        op_const: ExprId,
        a0: ExprId,
        a1: ExprId,
    ) -> R<Option<ExprId>> {
        let op_app = self.vk.st.mk_apps(op_const, &[a0, a1]);
        self.run(|s| {
            let v = s.value(op_app)?;
            match s.vk.reduce_nat(v)? {
                Some(r) => s.term(r).map(Some),
                None => Ok(None),
            }
        })
    }

    fn str_lit_to_ctor_expr(&mut self, e: ExprId) -> R<ExprId> {
        self.run(|s| {
            let v = s.value(e)?;
            let c = s.vk.str_to_ctor(v)?;
            s.term(c)
        })
    }

    fn is_prop_expr(&mut self, e: ExprId) -> R<bool> {
        self.run(|s| {
            let v = s.value(e)?;
            s.vk.is_prop(v)
        })
    }

    /// Syntactic recursor reduction matching Lean v4.36.0 `inductive_reduce_rec` (K-reduction, then
    /// `whnf(major)`, then structure-eta for non-`Prop` structures, then literal-to-ctor),
    /// preserving `MData` in every parameter, motive, minor, constructor field, and trailing arg.
    #[allow(clippy::indexing_slicing)] // the major premise's position below the spine's length and the rule's fields below the constructor's arguments, checked above
    fn reduce_rec_syntactic(
        &mut self,
        r: &slean_term::decl::RecursorVal,
        ls: LevelsId,
        args: &[ExprId],
    ) -> R<Option<ExprId>> {
        let major_idx = r.major_idx();
        if major_idx >= args.len() {
            return Ok(None);
        }
        let lvls: smallvec::SmallVec<[LevelId; 4]> =
            self.vk.st.levels(ls).iter().copied().collect();
        if lvls.len() != r.cval.level_params.len() {
            return Ok(None);
        }
        let mut major = args[major_idx];
        if r.k {
            major = self.ctor_when_k_syntactic(r, major)?;
        }
        major = self.whnf(major)?;
        if !matches!(
            self.vk.st.expr_view(major),
            ExprView::NatSmall(_) | ExprView::NatBig(_) | ExprView::Str(_)
        ) && let Some(induct) = self.vk.major_induct(r)
        {
            major = self.ctor_when_structure_syntactic(induct, major)?;
        }
        let mut nat_pred: Option<Option<ExprId>> = None;
        match self.vk.st.expr_view(major) {
            ExprView::NatSmall(k) => {
                if !self.vk.builtins().nat {
                    return Ok(None);
                }
                nat_pred = Some(if k == 0 {
                    None
                } else {
                    Some(self.vk.st.mk_nat_small(k - 1))
                });
            }
            ExprView::NatBig(id) => {
                if !self.vk.builtins().nat {
                    return Ok(None);
                }
                let big = self.vk.st.nat(id).clone();
                if big == num_bigint::BigUint::ZERO {
                    nat_pred = Some(None);
                } else {
                    let pred = big - 1u8;
                    nat_pred = Some(Some(self.vk.st.mk_nat_lit(&pred)));
                }
            }
            ExprView::Str(_) => {
                if !self.vk.builtins().string {
                    return Ok(None);
                }
                let c = self.str_lit_to_ctor_expr(major)?;
                major = self.whnf(c)?;
            }
            _ => {}
        }
        let (ctor, fields): (NameId, smallvec::SmallVec<[ExprId; 8]>) = match nat_pred {
            Some(None) => (self.vk.names.nat_zero, smallvec::SmallVec::new()),
            Some(Some(p)) => (self.vk.names.nat_succ, smallvec::smallvec![p]),
            None => {
                let (mh, margs) = self.split_app_spine(major);
                let ExprView::Const(c, _) = self.vk.st.expr_view(mh) else {
                    return Ok(None);
                };
                (c, margs)
            }
        };
        let Some(rule) = r.rules.iter().find(|ru| ru.ctor == ctor) else {
            return Ok(None);
        };
        if (rule.nfields as usize) > fields.len() {
            return Ok(None);
        }
        let rhs = crate::expr::instantiate_lparams(
            &mut self.vk.st,
            rule.rhs,
            &r.cval.level_params,
            &lvls,
            false,
        );
        let mut all: smallvec::SmallVec<[ExprId; 16]> = smallvec::SmallVec::new();
        all.extend_from_slice(&args[..r.first_index_idx()]);
        all.extend_from_slice(&fields[fields.len() - rule.nfields as usize..]);
        all.extend_from_slice(&args[major_idx + 1..]);
        Ok(Some(self.vk.st.mk_apps(rhs, &all)))
    }

    #[allow(clippy::indexing_slicing)] // `targs.len() >= num_params`, checked above
    fn ctor_when_k_syntactic(&mut self, r: &slean_term::decl::RecursorVal, e: ExprId) -> R<ExprId> {
        let ty = self.infer(e)?;
        let app_type = self.whnf(ty)?;
        let (ah, targs) = self.split_app_spine(app_type);
        let ExprView::Const(i, ils) = self.vk.st.expr_view(ah) else {
            return Ok(e);
        };
        if Some(i) != self.vk.major_induct(r) {
            return Ok(e);
        }
        self.vk.ensure_const(i)?;
        let ctor = match self.vk.decl(i) {
            Some(ConstantInfo::Induct(iv)) => match iv.ctors.first() {
                Some(&c) => c,
                None => return Ok(e),
            },
            _ => return Ok(e),
        };
        if targs.len() < r.num_params as usize {
            return Ok(e);
        }
        let c = self.vk.st.mk_const(ctor, ils);
        let new_ctor = self.vk.st.mk_apps(c, &targs[..r.num_params as usize]);
        let new_type = self.infer(new_ctor)?;
        if !self.is_def_eq(app_type, new_type)? {
            return Ok(e);
        }
        Ok(new_ctor)
    }

    #[allow(clippy::indexing_slicing)] // sliced to at most the spine's length
    fn ctor_when_structure_syntactic(&mut self, induct: NameId, e: ExprId) -> R<ExprId> {
        self.vk.ensure_const(induct)?;
        let Some((ctor, np, nf)) = self
            .vk
            .structure_ctor(induct)
            .map(|cv| (cv.cval.name, cv.num_params, cv.num_fields))
        else {
            return Ok(e);
        };
        let (eh, _) = self.split_app_spine(e);
        if let ExprView::Const(c, _) = self.vk.st.expr_view(eh) {
            self.vk.ensure_const(c)?;
            if matches!(self.vk.decl(c), Some(ConstantInfo::Ctor(_))) {
                return Ok(e);
            }
        }
        let t = self.infer(e)?;
        let e_type = self.whnf(t)?;
        let (th, targs) = self.split_app_spine(e_type);
        let ExprView::Const(i, ls) = self.vk.st.expr_view(th) else {
            return Ok(e);
        };
        if i != induct || self.is_prop_expr(e_type)? {
            return Ok(e);
        }
        let c = self.vk.st.mk_const(ctor, ls);
        let mut out = self
            .vk
            .st
            .mk_apps(c, &targs[..(np as usize).min(targs.len())]);
        for k in 0..nf {
            let p = self.vk.st.mk_proj(induct, k, e);
            out = self.vk.st.mk_app(out, p);
        }
        Ok(out)
    }

    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(crate) fn infer(&mut self, e: ExprId) -> R<ExprId> {
        if let Some(i) = self.fvar_index(e) {
            return Ok(self.lctx[i].ty);
        }
        self.run(|s| {
            let ab = s.abstract_own(e, s.fvars.len());
            s.vk.safety = s.safety;
            let v = s.vk.eval(ab, s.env, Sub::ID)?;
            let t = s.vk.type_of(v)?;
            s.term(t)
        })
    }

    /// Lean's `check e lparams` where its type is not read: `e` is checked, and its type is not read
    /// back as a term (every caller of the inductive module drops it; reading it back was half of
    /// these checks on Mathlib's first types).
    pub(crate) fn check(&mut self, e: ExprId, lparams: &[NameId]) -> R<()> {
        self.run(|s| {
            let ab = s.abstract_own(e, s.fvars.len());
            s.begin(lparams);
            // spec 014 DEC-21: the term's value is checked.
            let v = s.vk.eval(ab, s.env, Sub::ID)?;
            s.vk.check_v(v).map(|_| ())
        })
    }

    /// Whether the recursor rule `lhs` (the recursor applied to a constructor application) keeps
    /// its type when it reduces: what Lean's `check_recursors` asks of `infer lhs`, `whnf lhs`, the
    /// `infer` of the reduct and `is_def_eq` of the two types, on values, the types and the reduct
    /// never read back as terms only to be evaluated again (three read-backs and two evaluations a
    /// constructor).
    pub(crate) fn rule_preserves_type(&mut self, lhs: ExprId) -> R<bool> {
        self.run(|s| {
            let ab = s.abstract_own(lhs, s.fvars.len());
            s.vk.safety = s.safety;
            let v = s.vk.eval(ab, s.env, Sub::ID)?;
            let expected = s.vk.type_of(v)?;
            let reduct = s.vk.whnf(v)?;
            let actual = s.vk.type_of(reduct)?;
            if actual == expected {
                return Ok(true);
            }
            s.vk.def_eq(actual, expected)
        })
    }

    pub(crate) fn is_def_eq(&mut self, a: ExprId, b: ExprId) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        self.run(|s| {
            let va = s.value(a)?;
            let vb = s.value(b)?;
            s.vk.def_eq(va, vb)
        })
    }

    pub(crate) fn ensure_sort_for(&mut self, e: ExprId, s: ExprId) -> R<ExprId> {
        if matches!(self.vk.st.expr_view(e), ExprView::Sort(_)) {
            return Ok(e);
        }
        let w = self.whnf(e)?;
        if matches!(self.vk.st.expr_view(w), ExprView::Sort(_)) {
            return Ok(w);
        }
        Err(self.rejection("type expected".into(), Detail::TypeExpected(s)))
    }

    pub(crate) fn mk_local_decl(&mut self, name: NameId, ty: ExprId, bi: BinderInfo) -> ExprId {
        // Below the numbers of the evaluation-based kernel's own variables, in the terms it reads back.
        let most = self.vk.most().min(super::terms::LOCAL_FVAR_BASE);
        let i = super::number_below(self.lctx.len(), most);
        self.lctx.push(LocalDecl {
            name,
            ty,
            value: None,
            bi,
        });
        let fv = self.vk.st.mk_fvar(FVarId(i));
        self.fvars.push(fv);
        fv
    }

    #[allow(clippy::indexing_slicing)] // a local's index is one this checker opened
    pub(crate) fn local_decl(&self, fvar: ExprId) -> Option<LocalDecl> {
        self.fvar_index(fvar).map(|i| self.lctx[i])
    }

    pub(crate) fn set_ambient(&mut self, fvars: &[ExprId]) {
        self.ambient = fvars
            .iter()
            .filter_map(|&f| self.fvar_index(f).map(|i| i as u32))
            .collect();
    }

    pub(crate) fn push_ambient(&mut self, fvar: ExprId) {
        if let Some(i) = self.fvar_index(fvar) {
            self.ambient.push(i as u32);
        }
    }

    pub(crate) fn find_const(&mut self, n: NameId) -> R<Option<Rc<ConstantInfo>>> {
        if let Some(c) = self.declared.iter().find(|c| c.name() == n) {
            return Ok(Some(c.clone()));
        }
        self.vk.ensure_const(n)?;
        Ok(self.vk.decl(n).map(|c| Rc::new(c.clone())))
    }

    pub(crate) fn declared_anywhere(&mut self, n: NameId) -> R<bool> {
        Ok(self.find_const(n)?.is_some())
    }

    pub(crate) fn declare(&mut self, info: ConstantInfo) {
        let n = info.name();
        let held = self.loading.hold(info.clone());
        let old = self.vk.own_consts.insert(n, (held, 0));
        self.shadowed.push((n, old));
        self.vk.block_defs.push(n);
        self.declared.push(Rc::new(info));
    }

    pub(crate) fn take_declared(&mut self) -> FxHashMap<NameId, Rc<ConstantInfo>> {
        let mut out = FxHashMap::default();
        for c in std::mem::take(&mut self.declared) {
            out.insert(c.name(), c);
        }
        self.restore_own();
        self.vk.block_defs.clear();
        out
    }

    pub(crate) fn set_safety(&mut self, s: DefinitionSafety) -> DefinitionSafety {
        std::mem::replace(&mut self.safety, s)
    }

    pub(crate) fn forget(&mut self) {
        self.close_locals();
        self.vk.forget_values();
        self.opened_in = self.vk.epoch;
    }

    pub(crate) fn rejection(&self, msg: String, detail: Detail) -> Box<KernelError> {
        Box::new(KernelError {
            failure: Failure::Reject,
            msg,
            detail: Some(Box::new(Rejection {
                detail,
                lctx: self.ambient_lctx(),
                in_value: false,
                declared: self.declared_infos(),
            })),
        })
    }
    /// `ensure_type`: the sort of the type of `e`.
    pub(crate) fn ensure_type(&mut self, e: ExprId) -> R<ExprId> {
        let t = self.infer(e)?;
        self.ensure_sort_for(t, e)
    }

    /// The constant named `n`, or Lean's `unknownConstant`.
    pub(crate) fn get_const(&mut self, n: NameId) -> R<Rc<ConstantInfo>> {
        match self.find_const(n)? {
            Some(c) => Ok(c),
            None => {
                let msg = format!("unknown constant '{}'", self.st().name_to_string(n));
                Err(self.rejection(msg, crate::error::Detail::UnknownConstant(n)))
            }
        }
    }

    /// `local_ctx::mk_binding`: abstracts `fvars` out of `b`, as `Pi`s (or `fun`s) and `let`s
    /// for `let` variables.
    #[allow(clippy::indexing_slicing)] // positions found in the lists they index
    pub(crate) fn mk_binding(&mut self, fvars: &[ExprId], b: ExprId, lambda: bool) -> ExprId {
        // spec 014 FR75: each of `fvars` is found by its id, where `abstract_fvars` scanned
        // them for every occurrence (a recursor's type abstracts over all its premises' variables).
        let mut at = std::mem::take(&mut self.binding_at);
        at.clear();
        at.resize(self.lctx.len(), u32::MAX);
        let mut by_id = true;
        for (j, &f) in fvars.iter().enumerate() {
            match self.fvar_index(f) {
                Some(i) if at[i] == u32::MAX => at[i] = j as u32,
                // Not this checker's, or there twice: scanned, the last one taken.
                _ => by_id = false,
            }
        }
        let abstract_first = |st: &mut slean_term::Local<'a>, e: ExprId, k: usize| {
            if !by_id {
                return abstract_fvars(st, e, &fvars[..k]);
            }
            crate::expr::abstract_fvars_with(st, e, k as u32, |st, m| match st.expr_view(m) {
                ExprView::FVar(FVarId(i)) => {
                    at.get(i as usize).copied().filter(|&p| (p as usize) < k)
                }
                _ => None,
            })
        };
        let mut r = abstract_first(self.st(), b, fvars.len());
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let decl = self
                .local_decl(fvars[i])
                .expect("a free variable of this checker");
            let ty = abstract_first(self.st(), decl.ty, i);
            r = match decl.value {
                Some(v) => {
                    let v = abstract_first(self.st(), v, i);
                    self.st().mk_let(decl.name, ty, v, r, false)
                }
                None if lambda => self.st().mk_lam(decl.name, ty, r, decl.bi),
                None => self.st().mk_pi(decl.name, ty, r, decl.bi),
            };
        }
        self.binding_at = at;
        r
    }

    /// `mk_pi` over the free variables `fvars`.
    pub(crate) fn mk_pi(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(fvars, e, false)
    }

    /// `mk_lambda` over the free variables `fvars`.
    pub(crate) fn mk_lambda(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(fvars, e, true)
    }

    /// Checks the declaration `d` whose constants Lean's kernel generates: an inductive block, or a
    /// constant of the quotient package.
    pub(crate) fn check_generated(&mut self, d: &ExportDecl) -> R<()> {
        match d {
            ExportDecl::Inductive { types, ctors, recs } => {
                super::inductive::check_inductive_block(self, types, ctors, recs)
            }
            ExportDecl::Constant(ConstantInfo::Quot(q)) => super::quot::check_quot(self, q),
            ExportDecl::Constant(_) => {
                reject("a constant whose kernel check generates no constants")
            }
        }
    }
}
