//! What an algorithm over [`Form`]'s terms asks `Meta` about them (spec 027 FR66), and the engine's side of
//! both: its terms are ids in the checker's store, and the engine answers. The other side is Lean's own
//! objects (`slean_leanobj::form`), about which the ports ask Lean's `Meta`.

use crate::defeq::eqv;
use crate::{ArenaCtx, Checker, Transparency};
use slean_kernel::KernelError;
use slean_term::form::Form;
use slean_term::{ExprId, FOREIGN_FVAR, FVarId, Local, NameId};

/// A form about whose terms `Meta` can be asked, in the context the algorithm was started in.
///
/// It has the questions that the algorithms written over it ask; one that asks another adds it here, on
/// both sides.
pub trait MetaForm: Form {
    /// What ends a question without an answer: Lean's exception, or the engine's sign for one.
    type Error;

    /// `a == b` (`Expr.eqv`): the same but for binders' names and infos.
    fn eqv(&mut self, a: Self::Expr, b: Self::Expr) -> bool;
    /// `e.instantiateRev xs`
    fn instantiate_rev(&mut self, e: Self::Expr, xs: &[Self::Expr]) -> Self::Expr;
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
    /// `withTransparency t f`
    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T;
    /// Charges `heartbeats` for what Lean allocates where the engine doesn't (spec 001 FR5); nothing on
    /// objects, which are allocated.
    fn charge(&mut self, heartbeats: u64);
    /// `checkSystem place`, after `heartbeats` that Lean spends where the engine doesn't (spec 001 FR5).
    fn check_system(&mut self, heartbeats: u64, place: &'static str) -> Result<(), Self::Error>;

    /// Which of `f`'s parameters are instances (`ParamInfo.isInstance` in `getFunInfoNArgs f n`).
    fn instance_params(&mut self, f: Self::Expr, n: usize) -> Result<Vec<bool>, Self::Error>;
    /// Whether the declaration of `x` comes before that of `y` (`LocalDecl.index`); a variable without
    /// one is Lean's panic (`(← x.findDecl?).get!`).
    fn declared_before(&mut self, x: Self::FVar, y: Self::FVar) -> bool;
    /// `DiscrTree.reduce e`, with `simple_only` at `{ transparency := .reducible, iota := false, proj := .no }`.
    fn discr_reduce(&mut self, e: Self::Expr, simple_only: bool)
    -> Result<Self::Expr, Self::Error>;
}

slean_term::forward_form! {
    impl['a, C: ArenaCtx] for Checker<'a, C> => st: Local<'a>;

    fn known(&mut self, dotted: &'static str) -> NameId {
        C::static_name(self, dotted)
    }
}

impl<C: ArenaCtx> MetaForm for Checker<'_, C> {
    type Error = Box<KernelError>;

    fn eqv(&mut self, a: ExprId, b: ExprId) -> bool {
        eqv(self, a, b)
    }

    fn instantiate_rev(&mut self, e: ExprId, xs: &[ExprId]) -> ExprId {
        Checker::instantiate_rev(self, e, xs)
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

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let mut cfg = self.ctx.config();
        cfg.transparency = t;
        C::with_config(self, cfg, f)
    }

    fn charge(&mut self, heartbeats: u64) {
        self.ctx.charge_heartbeats(heartbeats);
    }

    fn check_system(&mut self, heartbeats: u64, place: &'static str) -> Result<(), Self::Error> {
        C::check_system_at(self, heartbeats, place)
    }

    fn instance_params(&mut self, f: ExprId, n: usize) -> Result<Vec<bool>, Self::Error> {
        let info = crate::funinfo::full_fun_info(self, f, n)?;
        Ok(info.params.iter().map(|p| p.info.is_instance).collect())
    }

    /// The binders the engine opened come after the question's variables, in the order it opened them.
    fn declared_before(&mut self, x: FVarId, y: FVarId) -> bool {
        let mut index = |x: FVarId| match x.0 & FOREIGN_FVAR {
            0 => (true, u64::from(x.0)),
            _ => (false, C::decl_index(self, x)),
        };
        index(x) < index(y)
    }

    fn discr_reduce(&mut self, e: ExprId, simple_only: bool) -> Result<ExprId, Self::Error> {
        let mut cfg = self.ctx.config();
        if simple_only {
            cfg = cfg.with_meta_defaults();
            cfg.transparency = Transparency::Reducible;
            cfg.iota = false;
            cfg.proj = crate::ProjMode::No;
        }
        C::with_config(self, cfg, |chk| crate::discr::reduce_dt(chk, e, false))
    }
}
