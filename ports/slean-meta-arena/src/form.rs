//! What an algorithm over [`Form`]'s terms asks `Meta` about them (spec 027 FR66), and the engine's side of
//! both: its terms are ids in the checker's store, and the engine answers. The other side is Lean's own
//! objects (`slean_leanobj::form`), about which the ports ask Lean's `Meta`.

use crate::ctx::ReduceCtx;
use crate::defeq::eqv;
use crate::inst_testers::LibInst;
use crate::offset::NatHead;
use crate::{ArenaCtx, Checker, Lctx, Stop, Throw, Transparency};
use slean_base::names::NameLit;
use slean_term::decl::ConstantInfo;
use slean_term::form::instantiate::Instantiate;
use slean_term::form::{Form, View};
use slean_term::{
    BinderInfo, ExprId, ExprView, FOREIGN_FVAR, FVarId, LevelId, Local, MDataId, NameId, Natural,
    Terms as _,
};
use smallvec::SmallVec;
use std::ops::Range;

/// A form in which a metavariable and a `let` variable can stand for a term, here and now.
pub trait Values: Form {
    /// What ends a question without an answer: Lean's exception, or the engine's sign for one.
    type Error;

    /// What was assigned to the metavariable `m` (`getExprMVarAssignment? m`).
    fn mvar_value(&mut self, m: Self::Expr) -> Option<Self::Expr>;
    /// The value of the variable `x`, if it's a `let` variable that unfolds here: under `zetaDelta`, an
    /// implementation detail, or one in `zetaDeltaSet`. `trackZetaDelta` notes it. One without a declaration
    /// is an error.
    fn let_value(&mut self, x: Self::Expr) -> Result<Option<Self::Expr>, Self::Error>;
    /// `panic! "loose bvar in expression"`, which goes on with `MetaM`'s default: an exception.
    fn loose_bvar<T>(&mut self) -> Result<T, Self::Error>;
}

/// What two terms say by themselves about whether they are definitionally equal ([`quick_def_eq`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quick<L> {
    /// They are, or they aren't.
    Known(bool),
    /// They're two sorts: as much as their levels are.
    Levels(L, L),
    /// Nothing.
    Undef,
}

/// The cases of `isDefEqQuick t s` (`src/Lean/Meta/ExprDefEq.lean`) that look at nothing but `t` and `s`: two
/// literals, two sorts, and the same term twice.
#[inline]
pub fn quick_def_eq<F: MetaForm>(f: &mut F, t: F::Expr, s: F::Expr) -> Quick<F::Level> {
    match (f.view(t), f.view(s)) {
        (View::Sort(u), View::Sort(v)) => Quick::Levels(u, v),
        (View::Nat(_) | View::Str(_), View::Nat(_) | View::Str(_)) => Quick::Known(f.eqv(t, s)),
        _ if f.eqv(t, s) => Quick::Known(true),
        _ => Quick::Undef,
    }
}

/// How far a term gets by itself ([`easy_cases`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Easy<E> {
    /// This is its weak head normal form.
    Done(E),
    /// It's this: a `let`, a constant, an application or a projection, which may reduce.
    Hard(E),
}

/// `whnfEasyCases e` (`src/Lean/Meta/WHNF.lean`), which every reduction starts with; what's left is the
/// caller's.
#[inline]
pub fn easy_cases<F: Values>(f: &mut F, mut e: F::Expr) -> Result<Easy<F::Expr>, F::Error> {
    loop {
        let value = match f.view(e) {
            View::Pi(..) | View::Lam(..) | View::Sort(_) | View::Nat(_) | View::Str(_) => None,
            View::Let(..) | View::Const(..) | View::App(..) | View::Proj(..) => {
                return Ok(Easy::Hard(e));
            }
            View::MData(_, x) => Some(x),
            View::FVar(_) => f.let_value(e)?,
            View::MVar(_) => f.mvar_value(e),
            View::BVar(_) => return f.loose_bvar(),
        };
        match value {
            Some(v) => e = v,
            None => return Ok(Easy::Done(e)),
        }
    }
}

/// A form about whose terms `Meta` can be asked, in the context the algorithm was started in.
///
/// It has the questions that the algorithms written over it ask; one that asks another adds it here, on
/// both sides.
pub trait MetaForm: Values + Instantiate {
    /// The local instances of a context.
    type Instances;

    /// `a == b` (`Expr.eqv`): the same but for binders' names and infos.
    fn eqv(&mut self, a: Self::Expr, b: Self::Expr) -> bool;
    /// `e.abstract xs`, of variables.
    fn abstract_vars(&mut self, e: Self::Expr, xs: &[Self::Expr]) -> Self::Expr;
    /// `e.hasLooseBVar i`
    fn has_loose_bvar(&self, e: Self::Expr, i: u32) -> bool;
    /// `e.lowerLooseBVars s d`
    fn lower_loose_bvars(&mut self, e: Self::Expr, s: u32, d: u32) -> Self::Expr;
    /// `e.headBeta`
    fn head_beta(&mut self, e: Self::Expr) -> Self::Expr;
    /// `whnf e`
    fn whnf(&mut self, e: Self::Expr) -> Result<Self::Expr, Self::Error>;
    /// `whnfCore e`
    fn whnf_core(&mut self, e: Self::Expr) -> Result<Self::Expr, Self::Error>;
    /// `inferType e`
    fn infer_type(&mut self, e: Self::Expr) -> Result<Self::Expr, Self::Error>;
    /// `isDefEq a b`
    fn is_def_eq(&mut self, a: Self::Expr, b: Self::Expr) -> Result<bool, Self::Error>;
    /// `instantiateMVars e`
    fn instantiate_mvars(&mut self, e: Self::Expr) -> Self::Expr;
    /// `instantiateMVarsIfMVarApp e`
    fn instantiate_if_mvar_app(&mut self, e: Self::Expr) -> Self::Expr;
    /// `e.cleanupAnnotations`
    fn cleanup_annotations(&mut self, e: Self::Expr) -> Self::Expr;
    /// `e.consumeTypeAnnotations`
    fn consume_type_annotations(&mut self, e: Self::Expr) -> Self::Expr;
    /// `withTransparency t f`
    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T;
    /// Charges `heartbeats` for what Lean allocates where the engine doesn't (spec 001 FR5); nothing on
    /// objects, which are allocated.
    fn charge(&mut self, heartbeats: u64);
    /// One of `Meta`'s functions is called ([`crate::ctx::ReduceCtx::called`]); nothing on objects.
    fn called(&mut self, _n: crate::beats::Call) {}
    /// `checkSystem place`, after `heartbeats` that Lean spends where the engine doesn't (spec 001 FR5).
    fn check_system(&mut self, heartbeats: u64, place: &'static str) -> Result<(), Self::Error>;

    /// Whether the thread's stack has room for the recursion to go on: Lean's exception where it hasn't. (On objects the
    /// thread's guard page says so, as in Lean.)
    fn check_stack(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    /// The instance `inst` as a term.
    fn lib_inst(&mut self, inst: &'static LibInst) -> Self::Expr;
    /// `matchesInstance i inst`
    fn matches_instance(&mut self, i: Self::Expr, inst: Self::Expr) -> Result<bool, Self::Error>;
    /// `checkExponent n`
    fn check_exponent(&mut self, n: &Natural) -> Result<bool, Self::Error>;
    /// `Nat.pow b n`, as Lean's runtime computes it.
    fn nat_pow(&self, b: &Natural, n: &Natural) -> Natural;
    /// `Nat.shiftLeft n s`, as Lean's runtime computes it.
    fn nat_shift_left(&self, n: &Natural, s: &Natural) -> Natural;
    /// `evalNat e`, where the form has it from before, with how many terms and instances that looked at; never on objects.
    fn nat_value(&self, _e: Self::Expr) -> Option<(Natural, u64)> {
        None
    }
    /// Keeps `evalNat e`, if the form does.
    fn keep_nat_value(&mut self, _e: Self::Expr, _v: &Natural, _looked_at: u64) {}
    /// The function of `Nat`'s that `c` is, where the offsets know it.
    fn nat_head(&mut self, c: Self::Name) -> Option<&'static NatHead>;

    /// `getFunInfoNArgs f n`, or `getFunInfo f`.
    fn params(&mut self, f: Self::Expr, n: Option<usize>) -> Result<Vec<Param>, Self::Error>;
    /// Whether the declaration of `x` comes before that of `y` (`LocalDecl.index`); a variable without
    /// one is Lean's panic (`(← x.findDecl?).get!`).
    fn declared_before(&mut self, x: Self::FVar, y: Self::FVar) -> bool;
    /// Assigns `Sort u`, with a new universe metavariable `u`, to the metavariable `m`, unless that is read only or
    /// synthetic opaque (`isReadOnlyOrSyntheticOpaque`).
    fn assign_new_sort(&mut self, m: Self::Expr) -> Result<Option<Self::Level>, Self::Error>;
    /// The type that `e`, a constant or a variable, is declared with (`inferConstType`, `inferFVarType`, `inferMVarType`).
    fn declared_type(&mut self, e: Self::Expr) -> Result<Self::Expr, Self::Error>;
    /// `instantiateLevelMVars u`
    fn instantiate_level(&mut self, u: Self::Level) -> Self::Level;
    /// How many universe parameters the constant `c` has (`getConstVal c`).
    fn num_level_params(&mut self, c: Self::Name) -> Result<usize, Self::Error>;
    /// `forallTelescope e k`, `lambdaLetTelescope e k`: `k` at what all of `e`'s leading binders bind and at the body,
    /// the variables declared.
    fn telescope<T>(
        &mut self,
        how: Telescope,
        e: Self::Expr,
        k: impl FnOnce(&mut Self, &[Bound<Self::Expr>], Self::Expr) -> Result<T, Self::Error>,
    ) -> Result<T, Self::Error>;
    /// `mkForallFVars (generalizeNondepLet := false) xs e`, under the telescope that opened `xs`.
    fn mk_forall(
        &mut self,
        xs: &[Bound<Self::Expr>],
        e: Self::Expr,
    ) -> Result<Self::Expr, Self::Error>;
    /// `Meta`'s exception `what`, thrown here.
    fn throw(&mut self, what: Throw<Self::Expr, Self::Name>) -> Self::Error;
    /// `(collectFVars {} e).fvarIds`: the free variables of `e`, each once, in the order that Lean meets them.
    fn free_vars(&mut self, e: Self::Expr) -> Vec<Self::FVar>;
    /// `getLocalInstances`
    fn local_instances(&mut self) -> Self::Instances;
    /// `withLCtx lctx insts f`, from the local context as it is: what `f` declares goes with it. `None`: `f` has no
    /// local instances.
    fn with_instances<T>(
        &mut self,
        insts: Option<&Self::Instances>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T;
    /// `mkFreshFVarId`, declared last in the local context: `lctx.mkLocalDecl`, or `lctx.mkLetDecl` with a value and
    /// whether it is a `have`. It's no local instance.
    fn declare(
        &mut self,
        n: Self::Name,
        ty: Self::Expr,
        value: Option<(Self::Expr, bool)>,
        info: BinderInfo,
    ) -> Self::FVar;
    /// `x.isLetVar`: a `let`'s, not a `have`'s.
    fn is_let_var(&mut self, x: Self::FVar) -> Result<bool, Self::Error>;
    /// Which of `xs`, variables of the local context of the metavariable `m`, are `let`s there.
    fn lets_among(&mut self, m: Self::Expr, xs: &[Self::Expr]) -> Result<Vec<bool>, Self::Error>;
    /// `getDelayedMVarAssignment? m`: its variables and the pending metavariable.
    fn delayed_assignment(&mut self, m: Self::Expr) -> Option<(Vec<Self::Expr>, Self::Expr)>;
    /// `(← getZetaDeltaFVarIds).contains x`
    fn zeta_delta(&mut self, x: Self::FVar) -> bool;
    /// `addZetaDeltaFVarId x`
    fn add_zeta_delta(&mut self, x: Self::FVar);
    /// What `matchConstStructure` gives for the constant `c`: `None` where it isn't an inductive type with one
    /// constructor.
    fn structure(&mut self, c: Self::Name) -> Result<Option<Structure<Self::Name>>, Self::Error>;
    /// `mkLevelIMax' a b`
    fn mk_level_imax(&mut self, a: Self::Level, b: Self::Level) -> Self::Level;
    /// `u.normalize`
    fn normalize_level(&mut self, u: Self::Level) -> Self::Level;

    /// `withTraceNode` with `what`, around `f`. (The engine's own steps aren't traced: DIFFERENCES.md, "Native simp's
    /// nested traces".)
    fn trace_node<T>(
        &mut self,
        _what: Traced<'_, Self::Expr>,
        f: impl FnOnce(&mut Self) -> Result<T, Self::Error>,
    ) -> Result<T, Self::Error> {
        f(self)
    }
    /// `trace[…]` of `what`
    fn trace(&mut self, _what: Traced<'_, Self::Expr>) -> Result<(), Self::Error> {
        Ok(())
    }

    /// `unfoldDefinition? e`
    fn unfold_definition(&mut self, e: Self::Expr) -> Result<Option<Self::Expr>, Self::Error>;
    /// `isClass env c`
    fn is_class(&mut self, c: Self::Name) -> bool;
    /// `isReducible c`
    fn is_reducible(&mut self, c: Self::Name) -> bool;
    /// `isRec c`
    fn is_rec(&mut self, c: Self::Name) -> bool;
    /// Which arguments are the discriminants, where `c` with `n` arguments is a matcher's application
    /// (`isMatcherAppCore?`).
    fn matcher_discrs(&mut self, c: Self::Name, n: usize) -> Option<Range<usize>>;
    /// `annotation?`'s test of a term's metadata: `kind := true` and nothing else.
    fn is_annotation(&mut self, d: Self::MData, kind: NameLit) -> bool;
    /// `isReadOnlyOrSyntheticOpaque` of the metavariable `m`, a term.
    fn is_read_only_or_synthetic_opaque(&mut self, m: Self::Expr) -> Result<bool, Self::Error>;
    /// `(← getConfig).isDefEqStuckEx`
    fn is_def_eq_stuck_ex(&self) -> bool;
    /// `throwIsDefEqStuck`
    fn throw_stuck(&mut self) -> Self::Error;
    /// `f` at `{ transparency := .reducible, iota := false, proj := .no }` (`ACLt.config`).
    fn with_simple_reduction<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T;
}

/// What an algorithm reads of a `ParamInfo`.
#[derive(Clone, Copy, Debug)]
pub struct Param {
    /// `binderInfo`
    pub info: BinderInfo,
    /// `isInstance`
    pub is_instance: bool,
    /// `isProp`
    pub is_prop: bool,
}

/// Which binders a telescope opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Telescope {
    /// `forallTelescope`: `∀`s.
    Pi,
    /// `lambdaLetTelescope`: `fun`s, `let`s and `have`s.
    LambdaLet,
}

/// What a telescope says of a binder it opened: its variable, its type and, of a `let` or a `have`, the value and whether it
/// is a `have`, both with the variables before it.
#[derive(Clone, Copy, Debug)]
pub struct Bound<E> {
    /// The variable.
    pub var: E,
    /// Its type.
    pub ty: E,
    /// The value of a `let` or a `have`, and whether it's a `have`.
    pub value: Option<(E, bool)>,
}

/// `match_expr e with | f@c a₁ … aₙ => …`, as Lean compiles it: `f`, the constant `c`, and the arguments, where `e` is
/// `c` applied to exactly `n`. Annotations are left out, around `e` and around each function part (`appFnCleanup`).
/// `meta`: in `MetaM`, where an `e` that is a metavariable's application is instantiated first.
pub fn match_expr<F: MetaForm>(
    f: &mut F,
    e: F::Expr,
    c: NameLit,
    n: usize,
    meta: bool,
) -> Option<(F::Expr, SmallVec<[F::Expr; 8]>)> {
    let e = match meta {
        true => f.instantiate_if_mvar_app(e),
        false => e,
    };
    let mut e = f.cleanup_annotations(e);
    let mut args = SmallVec::new();
    for _ in 0..n {
        let (g, a) = f.app(e)?;
        args.push(a);
        e = f.cleanup_annotations(g);
    }
    let c = f.known(c);
    if !matches!(f.view(e), View::Const(k, _) if k == c) {
        return None;
    }
    args.reverse();
    Some((e, args))
}

/// An inductive type with one constructor.
pub struct Structure<N> {
    /// How many parameters it has.
    pub params: usize,
    /// How many indices.
    pub indices: usize,
    /// Its constructor.
    pub ctor: N,
}

/// What a trace shows of an algorithm's step, `E` its terms.
pub enum Traced<'a, E> {
    /// `letToHave` visits `e`, and type-checks it (`check`).
    LetToHaveVisit {
        /// Whether it's type-checked.
        check: bool,
        /// The term.
        e: E,
    },
    /// `letToHave` puts a telescope together again.
    LetToHaveFinalize {
        /// Its variables.
        vars: &'a [E],
        /// The body.
        body: E,
        /// The body's type, if it has been worked out.
        ty: Option<E>,
    },
}

slean_term::forward_form! {
    impl['a, C: ReduceCtx] for Checker<'a, C> => st: Local<'a>;

    fn known(&mut self, name: NameLit) -> NameId {
        C::static_name(self, name)
    }
}

impl<C: ReduceCtx> Values for Checker<'_, C> {
    type Error = Box<Stop>;

    #[inline(always)]
    fn mvar_value(&mut self, m: ExprId) -> Option<ExprId> {
        if !C::MVARS {
            return None;
        }
        self.ctx.mvar_value(&mut self.st, m)
    }

    fn let_value(&mut self, x: ExprId) -> Result<Option<ExprId>, Self::Error> {
        C::declared_fvar(self, x)?;
        let View::FVar(id) = self.view(x) else {
            return Ok(None);
        };
        if !self.is_let_fvar(x) || !self.ctx.zeta_delta_fvar(id) {
            return Ok(None);
        }
        if let Some(t) = self.zeta_track.as_mut() {
            t.insert(id);
        }
        Ok(self.local_decl(x).and_then(|d| d.value))
    }

    fn loose_bvar<T>(&mut self) -> Result<T, Self::Error> {
        C::loose_bvar(self)
    }
}

impl<C: ArenaCtx> Instantiate for Checker<'_, C> {
    type Structural = ExprId;

    fn structural(&mut self, e: ExprId) -> ExprId {
        crate::structural_key_of(self, e)
    }

    /// (An algorithm for both forms of a term does what Lean's does, so these terms are Lean's, too.)
    fn instantiate_rev(&mut self, e: ExprId, xs: &[ExprId]) -> ExprId {
        let (r, made) = slean_kernel::expr::instantiate_rev_counted(&mut self.st, e, xs);
        self.ctx.made(made.into());
        r
    }

    fn allocated(&mut self, terms: u64, beside: u64) {
        self.ctx.made(terms);
        self.ctx.called(beside);
    }

    fn lift_loose_bvars(&mut self, e: ExprId, d: u32) -> ExprId {
        slean_kernel::lift_loose_bvars(&mut self.st, e, 0, d)
    }

    fn beta(&mut self, f: ExprId, args: &[ExprId]) -> ExprId {
        crate::beta_rev(self, f, args, false)
    }

    fn lower_index(&mut self, i: u32, n: u32) -> u32 {
        i - n
    }
}

impl<C: ArenaCtx> MetaForm for Checker<'_, C> {
    /// (The context that they are of.)
    type Instances = Lctx;

    fn eqv(&mut self, a: ExprId, b: ExprId) -> bool {
        eqv(self, a, b)
    }

    fn abstract_vars(&mut self, e: ExprId, xs: &[ExprId]) -> ExprId {
        self.abstract_fvars(e, xs)
    }

    fn has_loose_bvar(&self, e: ExprId, i: u32) -> bool {
        Checker::has_loose_bvar(self, e, i)
    }

    fn lower_loose_bvars(&mut self, e: ExprId, s: u32, d: u32) -> ExprId {
        Checker::lower_loose_bvars(self, e, s, d)
    }

    fn head_beta(&mut self, e: ExprId) -> ExprId {
        crate::assign::head_beta(self, e)
    }

    fn whnf(&mut self, e: ExprId) -> Result<ExprId, Self::Error> {
        Checker::whnf(self, e)
    }

    fn whnf_core(&mut self, e: ExprId) -> Result<ExprId, Self::Error> {
        Checker::whnf_core(self, e)
    }

    fn infer_type(&mut self, e: ExprId) -> Result<ExprId, Self::Error> {
        crate::infer::infer_type(self, e)
    }

    fn is_def_eq(&mut self, a: ExprId, b: ExprId) -> Result<bool, Self::Error> {
        crate::defeq::is_def_eq(self, a, b)
    }

    fn instantiate_mvars(&mut self, e: ExprId) -> ExprId {
        crate::inst(self, e)
    }

    fn instantiate_if_mvar_app(&mut self, e: ExprId) -> ExprId {
        crate::inst_if_mvar_app(self, e)
    }

    fn cleanup_annotations(&mut self, e: ExprId) -> ExprId {
        Checker::cleanup_annotations(self, e)
    }

    fn consume_type_annotations(&mut self, e: ExprId) -> ExprId {
        Checker::consume_type_annotations(self, e)
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let mut cfg = self.ctx.config();
        if cfg.transparency == t {
            return f(self);
        }
        cfg.transparency = t;
        C::with_config(self, cfg, f)
    }

    fn called(&mut self, n: crate::beats::Call) {
        self.ctx.called(n);
    }

    fn charge(&mut self, heartbeats: u64) {
        self.ctx.charge_heartbeats(heartbeats);
    }

    fn check_system(&mut self, heartbeats: u64, place: &'static str) -> Result<(), Self::Error> {
        C::check_system_at(self, heartbeats, place)
    }

    fn check_stack(&mut self) -> Result<(), Self::Error> {
        Checker::check_stack(self)
    }

    fn lib_inst(&mut self, inst: &'static LibInst) -> ExprId {
        inst.term(self)
    }

    fn matches_instance(&mut self, i: ExprId, inst: ExprId) -> Result<bool, Self::Error> {
        crate::offset::matches_instance(self, i, inst)
    }

    fn check_exponent(&mut self, n: &Natural) -> Result<bool, Self::Error> {
        Ok(C::check_exponent(self, n, true))
    }

    fn nat_pow(&self, b: &Natural, n: &Natural) -> Natural {
        C::nat_pow(b, n)
    }

    fn nat_shift_left(&self, n: &Natural, s: &Natural) -> Natural {
        C::nat_shift_left(n, s)
    }

    fn nat_value(&self, e: ExprId) -> Option<(Natural, u64)> {
        self.ctx.mctx().nat_values.get(e).cloned()
    }

    fn keep_nat_value(&mut self, e: ExprId, v: &Natural, looked_at: u64) {
        if !self.st.expr(e).has_expr_mvar() {
            let mctx = self.ctx.mctx_mut();
            mctx.nat_values.keep(e, v, looked_at);
        }
    }

    fn nat_head(&mut self, c: NameId) -> Option<&'static NatHead> {
        crate::offset::nat_head(self, c)
    }

    fn params(&mut self, f: ExprId, n: Option<usize>) -> Result<Vec<Param>, Self::Error> {
        let info = crate::funinfo::full_fun_info(self, f, n.unwrap_or(usize::MAX))?;
        let params = info.params.iter().map(|p| Param {
            info: p.info.bi,
            is_instance: p.info.is_instance,
            is_prop: p.info.is_prop,
        });
        Ok(params.collect())
    }

    /// The binders the engine opened come after the question's variables, in the order it opened them.
    fn declared_before(&mut self, x: FVarId, y: FVarId) -> bool {
        let mut index = |x: FVarId| match x.0 & FOREIGN_FVAR {
            0 => (true, x.0.into()),
            _ => (false, C::decl_index(self, x)),
        };
        index(x) < index(y)
    }

    fn free_vars(&mut self, e: ExprId) -> Vec<FVarId> {
        let id = |x: ExprId| match self.view(x) {
            View::FVar(x) => x,
            _ => unreachable!("a variable"),
        };
        slean_kernel::walk::fvars(&self.st, e)
            .into_iter()
            .map(id)
            .collect()
    }

    fn local_instances(&mut self) -> Lctx {
        self.current_lctx()
    }

    fn with_instances<T>(&mut self, insts: Option<&Lctx>, f: impl FnOnce(&mut Self) -> T) -> T {
        let lctx = self.current_lctx();
        let lctx = match insts {
            None => lctx.without_insts(),
            Some(of) => lctx.with_insts_of(of),
        };
        C::with_lctx(self, &lctx, f)
    }

    /// (A `have`'s variable has no value here.)
    fn declare(
        &mut self,
        n: NameId,
        ty: ExprId,
        value: Option<(ExprId, bool)>,
        info: BinderInfo,
    ) -> FVarId {
        let value = value.and_then(|(v, have)| (!have).then_some(v));
        let x = crate::fresh_local(self, n, ty, info, value);
        crate::synth::enter_binders(self, &[x]);
        match self.view(x) {
            View::FVar(x) => x,
            _ => unreachable!("a variable"),
        }
    }

    fn is_let_var(&mut self, x: FVarId) -> Result<bool, Self::Error> {
        let x = self.mk(View::FVar(x));
        Ok(crate::infer::fvar_decl(self, x)?.value.is_some())
    }

    fn lets_among(&mut self, m: ExprId, xs: &[ExprId]) -> Result<Vec<bool>, Self::Error> {
        crate::ensure_mvar(self, m);
        let Some(lctx) = self.ctx.mctx().decl(m).map(|d| d.lctx.clone()) else {
            return Err(self.throw(Throw::UndeclaredMVar(m)));
        };
        let decls = xs.iter().map(|&x| C::local_decl_in(self, &lctx, x));
        Ok(decls
            .map(|d| d.is_some_and(|d| d.value.is_some()))
            .collect())
    }

    fn delayed_assignment(&mut self, m: ExprId) -> Option<(Vec<ExprId>, ExprId)> {
        crate::ensure_mvar(self, m);
        let d = self.ctx.mctx().delayed(m)?;
        Some((d.fvars.to_vec(), d.pending))
    }

    fn zeta_delta(&mut self, x: FVarId) -> bool {
        self.zeta_track.as_ref().is_some_and(|z| z.contains(x))
    }

    fn add_zeta_delta(&mut self, x: FVarId) {
        if let Some(z) = &mut self.zeta_track {
            z.insert(x);
        }
    }

    fn assign_new_sort(&mut self, m: ExprId) -> Result<Option<LevelId>, Self::Error> {
        if !crate::is_assignable(self, m)? {
            return Ok(None);
        }
        let u = self.ctx.mctx_mut().mk_fresh_level_mvar_in(&mut self.st);
        let sort = self.mk(View::Sort(u));
        self.ctx.mctx_mut().assign(m, sort);
        Ok(Some(u))
    }

    fn declared_type(&mut self, e: ExprId) -> Result<ExprId, Self::Error> {
        match self.st.expr_view(e) {
            // (without Meta's cache, which Lean doesn't ask here)
            ExprView::Const(c, us) => crate::infer::infer_const_type(self, e, c, us),
            _ => crate::infer::infer(self, e),
        }
    }

    fn instantiate_level(&mut self, u: LevelId) -> LevelId {
        crate::inst_level(self, u)
    }

    fn num_level_params(&mut self, c: NameId) -> Result<usize, Self::Error> {
        let Some(info) = self.find_or_load_const(c) else {
            return crate::error::throw(self, Throw::UnknownConstant(c));
        };
        Ok(crate::infer::const_val(self, c, &info).0.len())
    }

    fn telescope<T>(
        &mut self,
        how: Telescope,
        e: ExprId,
        k: impl FnOnce(&mut Self, &[Bound<ExprId>], ExprId) -> Result<T, Self::Error>,
    ) -> Result<T, Self::Error> {
        let (mut xs, mut binders) = (Vec::new(), Vec::new());
        let mut body = e;
        loop {
            let (n, ty, value, bi, b) = match (how, self.st.expr_view(body)) {
                (Telescope::Pi, ExprView::Pi(n, d, b, bi))
                | (Telescope::LambdaLet, ExprView::Lam(n, d, b, bi)) => (n, d, None, bi, b),
                (Telescope::LambdaLet, ExprView::Let(n, t, v, b, nondep)) => {
                    (n, t, Some((v, nondep)), BinderInfo::Default, b)
                }
                _ => break,
            };
            // A binder's type is instantiated with the variables so far, and the body once, at the end, as in Lean: the body at
            // each binder would be the rest of the term for each one.
            let ty = Checker::instantiate_rev(self, ty, &xs);
            let value = value.map(|(v, nondep)| (Checker::instantiate_rev(self, v, &xs), nondep));
            // Each takes a name of the generator's: `Meta` keeps no answer of what opens a telescope here. (A
            // `have`'s variable has no value to it.)
            let of_let = value.filter(|(_, nondep)| !nondep).map(|(v, _)| v);
            let var = crate::fresh_local(self, n, ty, bi, of_let);
            xs.push(var);
            binders.push(Bound { var, ty, value });
            body = b;
        }
        let body = Checker::instantiate_rev(self, body, &xs);
        crate::synth::scoped(self, |chk| {
            crate::synth::open_binders(chk, &xs)?;
            k(chk, &binders, body)
        })
    }

    fn mk_forall(&mut self, xs: &[Bound<ExprId>], e: ExprId) -> Result<ExprId, Self::Error> {
        use crate::mk_binding::{Binding, Var, mk_binding};
        // (A `have`'s declaration shows no value.)
        let var = |x: &Bound<ExprId>| {
            Ok(Var {
                value: x.value,
                ..Var::of(self, x.var)?
            })
        };
        let vars = xs.iter().map(var).collect::<crate::R<Vec<_>>>()?;
        let xs: Vec<ExprId> = xs.iter().map(|x| x.var).collect();
        let how = Binding {
            lambda: false,
            used_let_only: true,
            eta_reduce: false,
            generalize_nondep_let: false,
        };
        mk_binding(self, &xs, &vars, e, how)
    }

    fn throw(&mut self, what: Throw<ExprId, NameId>) -> Self::Error {
        match crate::error::throw::<C, std::convert::Infallible>(self, what) {
            Err(e) => e,
        }
    }

    fn structure(&mut self, c: NameId) -> Result<Option<Structure<NameId>>, Self::Error> {
        let Some(ConstantInfo::Induct(ind)) = self.find_or_load_const(c).as_deref().cloned() else {
            return Ok(None);
        };
        let [ctor] = ind.ctors[..] else {
            return Ok(None);
        };
        match self.find_or_load_const(ctor).as_deref() {
            Some(ConstantInfo::Ctor(_)) => Ok(Some(Structure {
                params: ind.num_params as usize,
                indices: ind.num_indices as usize,
                ctor,
            })),
            Some(_) => Ok(None),
            None => Err(self.throw(Throw::UnknownConstant(ctor))),
        }
    }

    fn mk_level_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        use slean_kernel::level::LevelOps as _;
        self.st.mk_level_imax_prime(a, b)
    }

    fn normalize_level(&mut self, u: LevelId) -> LevelId {
        crate::level::normalize(self, u)
    }

    fn unfold_definition(&mut self, e: ExprId) -> Result<Option<ExprId>, Self::Error> {
        crate::defeq::unfold_definition(self, e)
    }

    fn is_class(&mut self, c: NameId) -> bool {
        C::is_class(self, c)
    }

    fn is_reducible(&mut self, c: NameId) -> bool {
        C::is_reducible(self, c)
    }

    fn is_rec(&mut self, c: NameId) -> bool {
        let info = self.find_or_load_const(c);
        matches!(
            info.as_deref(),
            Some(slean_term::decl::ConstantInfo::Rec(_))
        )
    }

    fn matcher_discrs(&mut self, c: NameId, n: usize) -> Option<Range<usize>> {
        let arity = C::matcher_arity(self, c)?;
        let (first, k) = C::matcher_discrs(self, c)?;
        (arity <= n).then(|| first.min(n)..(first + k.min(n)).min(n))
    }

    fn is_annotation(&mut self, d: MDataId, kind: NameLit) -> bool {
        C::is_annotation(self, d, kind)
    }

    fn is_read_only_or_synthetic_opaque(&mut self, m: ExprId) -> Result<bool, Self::Error> {
        Ok(!crate::is_assignable(self, m)?)
    }

    fn is_def_eq_stuck_ex(&self) -> bool {
        self.ctx.config().is_def_eq_stuck_ex
    }

    fn throw_stuck(&mut self) -> Self::Error {
        match crate::throw_stuck::<std::convert::Infallible>() {
            Err(e) => e,
        }
    }

    fn with_simple_reduction<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let mut cfg = self.ctx.config().with_meta_defaults();
        cfg.transparency = Transparency::Reducible;
        cfg.iota = false;
        cfg.proj = crate::ProjMode::No;
        C::with_config(self, cfg, f)
    }
}
