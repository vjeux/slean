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

use slean_base::hash::table::FxHashMap;
use slean_term::decl::{ConstantInfo, DefinitionSafety, ExportDecl};
use slean_term::*;

use super::terms::ReadBack;
use super::value::{EnvId, Sub, V};
use super::{R, Vk};
use crate::error::{Detail, LocalDecl, Rejection, reject, reject_as};
use crate::expr::abstract_fvars;

/// The variables that many bindings begin with, and each one's type with those before it abstracted ([`BlockTc::outer`]).
#[derive(Default)]
pub(crate) struct Outer {
    fvars: Vec<ExprId>,
    types: Vec<ExprId>,
}

/// The variables that a binding abstracts, and where each is among them.
struct Places {
    fvars: Vec<ExprId>,
    /// By the variable's id (`u32::MAX`: not one of them), if `by_id`.
    at: Vec<u32>,
    by_id: bool,
}

impl Places {
    /// `e` with the first `k` of them abstracted.
    #[allow(clippy::indexing_slicing)] // `k` is a position in the list, or its length
    fn abstract_first(&self, st: &mut slean_term::Local<'_>, e: ExprId, k: usize) -> ExprId {
        if !self.by_id {
            return abstract_fvars(st, e, &self.fvars[..k]);
        }
        crate::expr::abstract_fvars_with(st, e, k as u32, |st, m| match st.expr_view(m) {
            ExprView::FVar(FVarId(i)) => {
                let at = self.at.get(i as usize).copied();
                at.filter(|&p| (p as usize) < k)
            }
            _ => None,
        })
    }
}

/// The checker of one inductive block (or of the quotient package) on `vk`, whose overlay holds
/// the block's terms; the constants it declares are held by `loading` (spec 014 FR9).
pub(crate) struct BlockTc<'w, 'a, const FLAT: bool, L: crate::loader::EnvLoader> {
    vk: &'w mut Vk<'a, true, FLAT, L>,
    loading: &'a crate::loader::Loading<L>,
    /// Lean's local context: the declaration of `FVarId(i)` at `i`.
    lctx: Vec<LocalDecl>,
    /// The term of each free variable.
    fvars: Vec<ExprId>,
    /// The table of [`Places`], kept from call to call.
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
            vk.missed.borrow_mut().clear();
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
            Err(e) if L::LOADS && self.vk.has_missed() => Err(Box::new(e.undecided())),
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
            let ty = if self.vk.ex(d.ty).loose_bvar_range() > 0 {
                // A field of a constructor not checked yet: no question names it.
                V::NONE
            } else {
                let ty = self.abstract_own(d.ty, i);
                self.vk.eval(ty, self.env, Sub::ID)?
            };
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
            if let Some(rej) = e.held_mut() {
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

    /// Lean's `whnf` of the term `e` (spec 014 FR9): the evaluation-based kernel's, read back.
    pub(crate) fn whnf(&mut self, e: ExprId) -> R<ExprId> {
        if matches!(
            self.vk.st.expr_view(e),
            ExprView::Pi(..) | ExprView::Sort(_)
        ) {
            return Ok(e);
        }
        self.run(|s| {
            let v = s.value(e)?;
            let w = s.vk.whnf(v)?;
            s.term(w)
        })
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
        if self.vk.ex(e).loose_bvar_range() > 0 {
            return reject(super::terms::LOOSE_BVARS);
        }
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
        self.reject_as(Detail::TypeExpected(s))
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

    /// Whether this check is to open every local Lean's opens, for the local context of an exception
    /// ([`Vk::with_whole_context`]).
    pub(crate) fn whole_context(&self) -> bool {
        self.vk.holes_off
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

    /// Lean's exception with `detail`, in the block's local context, with the constants it declared.
    pub(crate) fn reject_as<T>(&self, detail: Detail) -> R<T> {
        reject_as(Rejection {
            detail,
            lctx: self.ambient_lctx(),
            in_value: false,
            declared: self.declared_infos(),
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
            None => self.reject_as(Detail::UnknownConstant(n)),
        }
    }

    /// Where each of `fvars` is among them, to be found by its id, where `abstract_fvars` scanned them for every occurrence (spec 014 FR75: a recursor's type
    /// abstracts over all its premises' variables).
    #[allow(clippy::indexing_slicing)] // positions found in the lists they index
    fn places(&mut self, fvars: Vec<ExprId>) -> Places {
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
        Places { fvars, at, by_id }
    }

    /// The declaration of one of a binding's variables.
    fn bound(&self, fvar: ExprId) -> LocalDecl {
        self.local_decl(fvar)
            .expect("a free variable of this checker")
    }

    /// `fvars` for the bindings that begin with them. All recursors of a block and all of their rules bind its parameters, motives and minor premises first: with
    /// `n` constructors, abstracting each premise's type anew for each rule went through `n²` types (spec 014 FR50).
    pub(crate) fn outer(&mut self, fvars: Vec<ExprId>) -> Outer {
        let places = self.places(fvars);
        let mut types = Vec::with_capacity(places.fvars.len());
        for (i, &x) in places.fvars.iter().enumerate() {
            let ty = self.bound(x).ty;
            types.push(places.abstract_first(self.st(), ty, i));
        }
        self.binding_at = places.at;
        let fvars = places.fvars;
        Outer { fvars, types }
    }

    /// `local_ctx::mk_binding`: abstracts the variables of `outer` and then `fvars` out of `b`, as `Pi`s (or `fun`s) and `let`s
    /// for `let` variables.
    pub(crate) fn mk_binding(
        &mut self,
        outer: &Outer,
        fvars: &[ExprId],
        b: ExprId,
        lambda: bool,
    ) -> ExprId {
        let places = self.places([&outer.fvars, fvars].concat());
        let mut r = places.abstract_first(self.st(), b, places.fvars.len());
        for (i, &x) in places.fvars.iter().enumerate().rev() {
            let decl = self.bound(x);
            let known = outer.types.get(i).copied();
            let ty = known.unwrap_or_else(|| places.abstract_first(self.st(), decl.ty, i));
            r = match decl.value {
                Some(v) => {
                    let v = places.abstract_first(self.st(), v, i);
                    self.st().mk_let(decl.name, ty, v, r, false)
                }
                None if lambda => self.st().mk_lam(decl.name, ty, r, decl.bi),
                None => self.st().mk_pi(decl.name, ty, r, decl.bi),
            };
        }
        self.binding_at = places.at;
        r
    }

    /// `mk_pi` over the free variables `fvars`.
    pub(crate) fn mk_pi(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(&Outer::default(), fvars, e, false)
    }

    /// `mk_lambda` over the free variables `fvars`.
    pub(crate) fn mk_lambda(&mut self, fvars: &[ExprId], e: ExprId) -> ExprId {
        self.mk_binding(&Outer::default(), fvars, e, true)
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
