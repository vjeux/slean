//! Lean's own terms, about which Lean's `Meta` is asked (spec 027 FR66): the object side of an algorithm
//! written once for both of slean's forms of a term, over [`MetaForm`].

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::derived_ctx;
use crate::meta::imports::MetaResult;
use lean_types::lean::meta::basic::{Context, ContextApi as _};
use slean_base::names::NameLit;
use slean_leanobj::form::{Kept, Objects, Term};
use slean_meta_arena::Transparency;
use slean_meta_arena::form::MetaForm;

/// Lean's terms, as a `MetaM` sees them.
pub struct MetaObjects<'a, 'm, 'c> {
    terms: Objects<'a>,
    m: &'m mut MetaM<'c>,
    /// The context that `m` is asked in, where it isn't `m`'s own.
    ctx: Option<Context>,
}

slean_term::forward_form! {
    impl['a, 'm, 'c] for MetaObjects<'a, 'm, 'c> => terms: Objects<'a>;

    fn known(&mut self, name: NameLit) -> &'a Name {
        self.terms.known(name)
    }
}

impl<'a, 'm, 'c> MetaObjects<'a, 'm, 'c> {
    /// Terms that last as long as `kept`, in `m`'s context.
    pub fn new(kept: &'a mut Kept, m: &'m mut MetaM<'c>) -> Self {
        let terms = Objects::new(kept);
        MetaObjects {
            terms,
            m,
            ctx: None,
        }
    }

    /// `f` in the algorithm's context.
    fn ask<T>(&mut self, f: impl FnOnce(&mut MetaM<'_>) -> T) -> T {
        match &self.ctx {
            None => f(self.m),
            Some(ctx) => self.m.with_meta_ctx(ctx, f),
        }
    }

    /// A question whose answer is a term.
    fn term(&mut self, f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<Expr>) -> MetaResult<Term<'a>> {
        let e = self.ask(f)?;
        Ok(self.terms.term(e))
    }
}

impl<'a> MetaForm for MetaObjects<'a, '_, '_> {
    type Error = Exception;

    fn eqv(&mut self, a: Term<'a>, b: Term<'a>) -> bool {
        slean_leanobj::expr_eq::expr_eqv(a.0, b.0)
    }

    fn instantiate_rev(&mut self, e: Term<'a>, xs: &[Term<'a>]) -> Term<'a> {
        let r = slean_leanobj::instantiate::instantiate_core(e.0, xs, true);
        self.terms.term(r)
    }

    fn abstract_vars(&mut self, e: Term<'a>, xs: &[Term<'a>]) -> Term<'a> {
        let xs: Vec<Expr> = xs.iter().map(|x| x.0.clone()).collect();
        let r = slean_leanobj::abstract_::abstract_core(e.0, xs.len(), &xs);
        self.terms.term(r)
    }

    fn has_loose_bvar(&self, e: Term<'a>, i: u32) -> bool {
        slean_leanobj::loose_bvars::has_loose_bvar(e.0, i)
    }

    fn lower_loose_bvars(&mut self, e: Term<'a>, s: u32, d: u32) -> Term<'a> {
        let r = slean_leanobj::loose_bvars::lower_loose_bvars(e.0, s, d);
        self.terms.term(r)
    }

    fn head_beta(&mut self, e: Term<'a>) -> Term<'a> {
        self.terms
            .term(crate::data::vocab::expr2::head_beta(e.0.clone()))
    }

    fn whnf(&mut self, e: Term<'a>) -> MetaResult<Term<'a>> {
        self.term(|m| m.whnf(e.0.clone()))
    }

    fn whnf_core(&mut self, e: Term<'a>) -> MetaResult<Term<'a>> {
        self.term(|m| crate::meta::whnf::whnf_core(m, e.0.clone()))
    }

    fn infer_type(&mut self, e: Term<'a>) -> MetaResult<Term<'a>> {
        self.term(|m| m.infer_type(e.0.clone()))
    }

    fn is_def_eq(&mut self, a: Term<'a>, b: Term<'a>) -> MetaResult<bool> {
        self.ask(|m| m.is_def_eq(a.0.clone(), b.0.clone()))
    }

    fn instantiate_mvars(&mut self, e: Term<'a>) -> Term<'a> {
        let r = self.ask(|m| m.instantiate_mvars(e.0.clone()));
        self.terms.term(r)
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let mode = crate::meta::arena::of_arena_transparency(t);
        let ctx = self.ask(|m| m.with_transparency(mode, |m| m.ctx().clone()));
        let before = self.ctx.replace(ctx);
        let r = f(self);
        self.ctx = before;
        r
    }

    fn charge(&mut self, _heartbeats: u64) {}

    fn check_system(&mut self, heartbeats: u64, place: &'static str) -> MetaResult<()> {
        lean_obj::charge(heartbeats);
        self.ask(|m| m.check_system(place))
    }

    fn instance_params(&mut self, f: Term<'a>, n: usize) -> MetaResult<Vec<bool>> {
        use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
        let n = Nat::from_u64(n as u64);
        let info =
            self.ask(|m| crate::meta::fun_info::exports::get_fun_info_n_args(m, f.0.clone(), n))?;
        let params = info.param_info().iter();
        Ok(params.map(|p| p.is_instance()).collect())
    }

    fn declared_before(&mut self, x: &'a Name, y: &'a Name) -> bool {
        let mut index = |x: &Name| {
            let id = FVarId::mk(x.clone());
            let d = self.ask(|m| crate::meta::meta_basic::fvar_id_find_decl_q(m, &id));
            let d = d.unwrap_or_else(|| {
                crate::data::panic::option_get_bang_none(
                    lean_types::lean::local_context::lean_inst_inhabited_local_decl_default::<
                        crate::data::derive_rt::Rt,
                    >(),
                )
            });
            match d.view() {
                LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                    index.clone()
                }
            }
        };
        index(x) < index(y)
    }

    fn discr_reduce(&mut self, e: Term<'a>, simple_only: bool) -> MetaResult<Term<'a>> {
        let reduce = |m: &mut MetaM<'_>| crate::meta::discr_tree::main::reduce(m, e.0.clone());
        self.term(|m| {
            if !simple_only {
                return reduce(m);
            }
            let derive = |ctx: &Context| {
                let cfg = crate::lean_globals::lean::meta::ac_lt::CONFIG.get();
                crate::core::rt::core_m::copy_of(ctx).with_keyed_config(cfg.clone())
            };
            derived_ctx::with_derived_ctx(m, derived_ctx::Site::AcLtConfig, derive, reduce)
        })
    }
}
