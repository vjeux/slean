//! Lean's own terms, about which Lean's `Meta` is asked (spec 027 FR66): the object side of an algorithm
//! written once for both of slean's forms of a term, over [`MetaForm`].

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _, TransparencyMode};
use crate::meta::derived_ctx;
use crate::meta::imports::MetaResult;
use crate::meta::transform::ExprStructEq;
use lean_types::lean::meta::basic::Context;
use slean_base::names::NameLit;
use slean_leanobj::form::{Kept, Objects, Once, Term, once};
use slean_meta_arena::form::{Bound, MetaForm, Param, Telescope, Values};
use slean_meta_arena::inst_testers::LibInst;
use slean_meta_arena::offset::{NAT_HEADS, NatHead};
use slean_meta_arena::{Throw, Transparency};
use slean_term::Natural;
use slean_term::form::{Form as _, View};
use std::ops::Range;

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

impl<'a> Values for MetaObjects<'a, '_, '_> {
    type Error = Exception;

    fn mvar_value(&mut self, m: Term<'a>) -> Option<Term<'a>> {
        let ExprView::Mvar { mvar_id } = m.0.view() else {
            return None;
        };
        let v = self.ask(|m| m.get_expr_mvar_assignment(mvar_id))?;
        Some(self.terms.term(v))
    }

    fn let_value(&mut self, x: Term<'a>) -> MetaResult<Option<Term<'a>>> {
        let ExprView::Fvar { fvar_id } = x.0.view() else {
            return Ok(None);
        };
        let v = self.ask(|m| {
            let decl = crate::meta::imports::get_local_decl(m, fvar_id)?;
            let LocalDeclView::Ldecl {
                value,
                nondep: false,
                ..
            } = decl.view()
            else {
                return Ok(None);
            };
            let ctx = m.context();
            let unfolds = crate::data::vocab::local_context::is_implementation_detail(&decl)
                || m.config_ref().zeta_delta()
                || crate::meta::imports::fvar_id_set_contains(ctx.zeta_delta_set(), fvar_id);
            if !unfolds {
                return Ok(None);
            }
            let value = value.clone();
            if ctx.track_zeta_delta() {
                crate::meta::basic_misc::exports::add_zeta_delta_fvar_id(m, fvar_id.clone())?;
            }
            Ok(Some(value))
        })?;
        Ok(v.map(|v| self.terms.term(v)))
    }

    fn loose_bvar<T>(&mut self) -> MetaResult<T> {
        crate::meta::whnf::loose_bvar()
    }
}

impl<'a> MetaForm for MetaObjects<'a, '_, '_> {
    type Structural = ExprStructEq;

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

    fn instantiate_if_mvar_app(&mut self, e: Term<'a>) -> Term<'a> {
        match self.view(self.spine(e).0) {
            View::MVar(_) => self.instantiate_mvars(e),
            _ => e,
        }
    }

    fn cleanup_annotations(&mut self, e: Term<'a>) -> Term<'a> {
        Term(crate::data::vocab::expr2::cleanup_annotations_ref(e.0))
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

    /// (A closed term in Lean's compiled code, `Nat.mkInstAdd` for one: made once.)
    fn lib_inst(&mut self, inst: &'static LibInst) -> Term<'a> {
        static INSTS: Once<&LibInst, Expr> = Once::new();
        Term(once(&INSTS, inst, |inst| {
            inst.term(&mut Objects::new(&mut Kept::default())).0.clone()
        }))
    }

    fn matches_instance(&mut self, i: Term<'a>, inst: Term<'a>) -> MetaResult<bool> {
        self.ask(|m| {
            m.with_new_mctx_depth(false, |m| {
                m.with_transparency(TransparencyMode::Instances, |m| {
                    m.is_def_eq(i.0.clone(), inst.0.clone())
                })
            })
        })
    }

    fn check_exponent(&mut self, n: &Natural) -> MetaResult<bool> {
        use crate::env::safe_exponentiation::check_exponent;
        self.ask(|m| check_exponent(m.inner_mut(), n.into(), true))
    }

    fn nat_pow(&self, b: &Natural, n: &Natural) -> Natural {
        (&slean_rt::nat::pow(&b.into(), &n.into())).into()
    }

    fn nat_head(&mut self, c: &'a Name) -> Option<&'static NatHead> {
        let lean_types::init::prelude::NameView::Str { str: last, .. } = c.view() else {
            return None;
        };
        let mut like = NAT_HEADS
            .iter()
            .filter(|h| h.name.text().ends_with(last.as_str()));
        like.find(|h| self.terms.known(h.name) == c)
    }

    fn params(&mut self, f: Term<'a>, n: usize) -> MetaResult<Vec<Param>> {
        use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
        let info = self.ask(|m| crate::meta::fun_info::get_fun_info_n_args(m, f.0, n))?;
        let params = info.param_info().iter().map(|p| Param {
            info: slean_leanobj::form::binder_info(p.binder_info()),
            is_instance: p.is_instance(),
        });
        Ok(params.collect())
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

    fn structural(&self, e: Term<'a>) -> ExprStructEq {
        ExprStructEq(e.0.clone())
    }

    fn get_level(&mut self, e: Term<'a>) -> MetaResult<&'a Level> {
        let l = self.ask(|m| crate::meta::infer_type::get_level(m, e.0))?;
        Ok(self.terms.level(l))
    }

    fn is_prop(&mut self, e: Term<'a>) -> MetaResult<bool> {
        self.ask(|m| crate::meta::infer_type::is_prop(m, e.0))
    }

    fn num_level_params(&mut self, c: &'a Name) -> MetaResult<usize> {
        use lean_types::lean::declaration::ConstantValApi as _;
        let info = self.ask(|m| crate::meta::imports::get_const_val_ref(m, &c))?;
        Ok(info.level_params().len())
    }

    fn telescope<T>(
        &mut self,
        how: Telescope,
        e: Term<'a>,
        k: impl FnOnce(&mut Self, &[Bound<Term<'a>>], Term<'a>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        // (Its context is all that a telescope changes, so what is under it can be asked once it is closed.)
        let opened = |m: &mut MetaM<'_>, xs: &[Expr], body: Expr| {
            let decls = xs.iter().map(|x| m.get_fvar_local_decl(x));
            let decls = decls.collect::<MetaResult<Vec<LocalDecl>>>()?;
            Ok((decls, body, m.ctx().clone()))
        };
        let (decls, body, ctx) = self.ask(|m| match how {
            Telescope::Pi => m.forall_telescope(e.0.clone(), false, opened),
            Telescope::LambdaLet => {
                crate::meta::abstract_nested_proofs::lambda_let_telescope(m, e.0, opened)
            }
        })?;
        let mut binders = Vec::with_capacity(decls.len());
        for d in &decls {
            let (ty, value) = match d.view() {
                LocalDeclView::Cdecl { r#type, .. } => (r#type, None),
                LocalDeclView::Ldecl {
                    r#type,
                    value,
                    nondep,
                    ..
                } => (r#type, Some((value, nondep))),
            };
            binders.push(Bound {
                ty: self.terms.term(ty.clone()),
                value: value.map(|(v, nondep)| (self.terms.term(v.clone()), nondep)),
            });
        }
        let body = self.terms.term(body);
        let before = self.ctx.replace(ctx);
        let r = k(self, &binders, body);
        self.ctx = before;
        r
    }

    fn throw(&mut self, what: Throw<Term<'a>, &'a Name>) -> Exception {
        let term = |_: &mut (), e: Term<'a>| Some(e.0.clone());
        let what = what.map(&mut (), term, |_, n| n.clone());
        let what = what.expect("every term is one of Lean's");
        match self.ask(|m| crate::meta::arena::throw_meta::<std::convert::Infallible>(m, what)) {
            Err(e) => e,
        }
    }

    fn unfold_definition(&mut self, e: Term<'a>) -> MetaResult<Option<Term<'a>>> {
        let r = self.ask(|m| crate::meta::whnf::unfold_definition_q(m, e.0, false))?;
        Ok(r.map(|e| self.terms.term(e)))
    }

    fn is_type(&mut self, e: Term<'a>) -> MetaResult<bool> {
        self.ask(|m| crate::meta::infer_type::is_type(m, e.0))
    }

    fn is_proof(&mut self, e: Term<'a>) -> MetaResult<bool> {
        self.ask(|m| crate::meta::infer_type::is_proof(m, e.0))
    }

    fn is_class(&mut self, c: &'a Name) -> bool {
        crate::meta::imports::is_class(&self.m.env(), c)
    }

    fn is_reducible(&mut self, c: &'a Name) -> bool {
        use lean_types::lean::reducibility_attrs::ReducibilityStatus;
        let status = crate::env::reducibility_attrs::get_reducibility_status_core(&self.m.env(), c);
        status == ReducibilityStatus::Reducible
    }

    fn is_rec(&mut self, c: &'a Name) -> bool {
        crate::env::monad_env::is_rec_core(self.m.env(), c.clone())
    }

    fn matcher_discrs(&mut self, c: &'a Name, n: usize) -> Option<Range<usize>> {
        use crate::meta_match::match_::matcher_info as info;
        use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi as _;
        let i = info::get_matcher_info_core_q(&self.m.env(), c)?;
        let first = info::get_first_discr_pos(&i);
        (info::arity(&i) <= n)
            .then(|| first..first + i.num_discrs().to_small().expect("fewer than its arguments"))
    }

    fn is_annotation(&mut self, d: &'a KVMap, kind: NameLit) -> bool {
        let kind = slean_term::form::Form::known(self, kind);
        crate::data::vocab::expr3::is_annotation(d, kind)
    }

    fn is_read_only_or_synthetic_opaque(&mut self, m: Term<'a>) -> MetaResult<bool> {
        let ExprView::Mvar { mvar_id } = m.0.view() else {
            unreachable!("a metavariable")
        };
        self.ask(|m| crate::meta::meta_basic::mvar_id_is_read_only_or_synthetic_opaque(m, mvar_id))
    }

    fn is_def_eq_stuck_ex(&self) -> bool {
        // (the configuration of the context asked in)
        match &self.ctx {
            Some(ctx) => ctx.keyed_config().config().is_def_eq_stuck_ex(),
            None => self.m.config_ref().is_def_eq_stuck_ex(),
        }
    }

    fn throw_stuck(&mut self) -> Exception {
        match crate::meta::basic_misc::throw_is_def_eq_stuck::<std::convert::Infallible>() {
            Err(e) => e,
        }
    }

    fn leaves_out_key(&self, _: Term<'a>) -> bool {
        false
    }

    fn with_simple_reduction<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let derive = |ctx: &Context| {
            let cfg = crate::lean_globals::lean::meta::ac_lt::CONFIG.get();
            crate::core::rt::core_m::copy_of(ctx).with_keyed_config(cfg.clone())
        };
        let ctx = self.ask(|m| {
            derived_ctx::with_derived_ctx(m, derived_ctx::Site::AcLtConfig, derive, |m| {
                m.ctx().clone()
            })
        });
        let before = self.ctx.replace(ctx);
        let r = f(self);
        self.ctx = before;
        r
    }
}
