//! Lean's own terms, about which Lean's `Meta` is asked (spec 027 FR66): the object side of an algorithm
//! written once for both of slean's forms of a term, over [`MetaForm`].

use crate::core::rt::trace::{TraceM, TraceResultKind, add_trace, with_trace_node};
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _, TransparencyMode};
use crate::meta::derived_ctx;
use crate::meta::imports::MetaResult;

use lean_types::lean::meta::basic::Context;
use lean_types::lean::metavar_context::LocalInstance;
use lean_types::monad::CoreM;
use slean_base::names::NameLit;
use slean_leanobj::form::{Kept, Objects, Once, StructEq, Term, once};
use slean_meta_arena::form::{Bound, MetaForm, Param, Structure, Telescope, Traced, Values};
use slean_meta_arena::inst_testers::LibInst;
use slean_meta_arena::offset::{NAT_HEADS, NatHead};
use slean_meta_arena::{Throw, Transparency};
use slean_term::form::instantiate::Instantiate;
use slean_term::form::{Form as _, View};
use slean_term::{BinderInfo, Natural};
use std::ops::Range;

/// `Nat.pow b n`, as Lean's runtime computes it.
pub(crate) fn nat_pow(b: &Natural, n: &Natural) -> Natural {
    (&slean_rt::nat::pow(&b.into(), &n.into())).into()
}

/// `Nat.shiftLeft n s`, as Lean's runtime computes it.
pub(crate) fn nat_shift_left(n: &Natural, s: &Natural) -> Natural {
    (&slean_rt::nat::shiftl(&n.into(), &s.into())).into()
}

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

    /// The term `e`, which the algorithm has from elsewhere.
    pub fn keep(&mut self, e: Expr) -> Term<'a> {
        self.terms.term(e)
    }

    /// `f` in the algorithm's context.
    fn ask<T>(&mut self, f: impl FnOnce(&mut MetaM<'_>) -> T) -> T {
        match &self.ctx {
            None => f(self.m),
            Some(ctx) => self.m.with_meta_ctx(ctx, f),
        }
    }

    /// The context that questions are asked in.
    fn ctx(&mut self) -> Context {
        self.ask(|m| m.ctx().clone())
    }

    /// `f` with `ctx` as the algorithm's context; then the one before again.
    fn within<T>(&mut self, ctx: Context, f: impl FnOnce(&mut Self) -> T) -> T {
        let before = self.ctx.replace(ctx);
        let r = f(self);
        self.ctx = before;
        r
    }

    /// The declaration of the free variable `x`; an unknown one is Lean's exception.
    fn decl(&mut self, x: &Name) -> MetaResult<LocalDecl> {
        let x = FVarId::mk(x.clone());
        self.ask(|m| crate::meta::meta_basic::fvar_id_get_decl(m, &x))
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

impl<'a> Instantiate for MetaObjects<'a, '_, '_> {
    type Structural = StructEq<'a>;

    fn structural(&mut self, e: Term<'a>) -> StructEq<'a> {
        self.terms.structural(e)
    }

    fn instantiate_rev(&mut self, e: Term<'a>, xs: &[Term<'a>]) -> Term<'a> {
        self.terms.instantiate_rev(e, xs)
    }

    fn lift_loose_bvars(&mut self, e: Term<'a>, d: u32) -> Term<'a> {
        self.terms.lift_loose_bvars(e, d)
    }

    fn beta(&mut self, f: Term<'a>, args: &[Term<'a>]) -> Term<'a> {
        self.terms.beta(f, args)
    }

    fn lower_index(&mut self, i: &'a Nat, n: u32) -> &'a Nat {
        self.terms.lower_index(i, n)
    }

    fn allocated(&mut self, terms: u64, beside: u64) {
        self.terms.allocated(terms, beside);
    }
}

impl<'a> MetaForm for MetaObjects<'a, '_, '_> {
    type Instances = LArray<LocalInstance>;

    fn eqv(&mut self, a: Term<'a>, b: Term<'a>) -> bool {
        slean_leanobj::expr_eq::expr_eqv(a.0, b.0)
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
        self.terms.term(crate::data::vocab::expr2::head_beta(&e.0))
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

    fn consume_type_annotations(&mut self, e: Term<'a>) -> Term<'a> {
        Term(crate::data::vocab::expr2::consume_type_annotations_ref(e.0))
    }

    fn with_transparency<T>(&mut self, t: Transparency, f: impl FnOnce(&mut Self) -> T) -> T {
        let mode = crate::meta::arena::of_arena_transparency(t);
        let ctx = self.ask(|m| m.with_transparency(mode, |m| m.ctx().clone()));
        self.within(ctx, f)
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
        nat_pow(b, n)
    }

    fn nat_shift_left(&self, n: &Natural, s: &Natural) -> Natural {
        nat_shift_left(n, s)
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

    fn params(&mut self, f: Term<'a>, n: Option<usize>) -> MetaResult<Vec<Param>> {
        use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
        let n = n.map(lean_obj::Nat::small);
        let info = self.ask(|m| crate::meta::fun_info::get_fun_info(m, f.0, n))?;
        let params = info.param_info().iter().map(|p| Param {
            info: slean_leanobj::form::binder_info(p.binder_info()),
            is_instance: p.is_instance(),
            is_prop: p.is_prop(),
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

    fn free_vars(&mut self, e: Term<'a>) -> Vec<&'a Name> {
        let ids = crate::data::util::collect_fvars::fvar_ids(e.0);
        ids.into_iter()
            .map(|x| self.terms.name(x.name().clone()))
            .collect()
    }

    fn local_instances(&mut self) -> LArray<LocalInstance> {
        self.ask(|m| m.local_instances().clone())
    }

    fn with_instances<T>(
        &mut self,
        insts: Option<&LArray<LocalInstance>>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let insts = insts.cloned().unwrap_or_default();
        let ctx = crate::core::rt::core_m::copy_of(&self.ctx()).with_local_instances(insts);
        self.within(ctx, f)
    }

    fn declare(
        &mut self,
        n: &'a Name,
        ty: Term<'a>,
        value: Option<(Term<'a>, bool)>,
        info: BinderInfo,
    ) -> &'a Name {
        use crate::data::vocab::local_context::{mk_let_decl, mk_local_decl};
        let id = self.ask(|m| m.mk_fresh_fvar_id());
        let ctx = self.ctx();
        let (lctx, n, ty) = (ctx.lctx().clone(), n.clone(), ty.0.clone());
        let kind = lean_types::lean::local_context::LocalDeclKind::Default;
        let lctx = match value {
            Some((v, have)) => mk_let_decl(lctx, id.clone(), n, ty, v.0.clone(), have, kind),
            None => {
                let info = slean_leanobj::form::binder_info_obj(info);
                mk_local_decl(lctx, id.clone(), n, ty, info, kind)
            }
        };
        self.ctx = Some(crate::core::rt::core_m::copy_of(&ctx).with_lctx(lctx));
        self.terms.name(id.name().clone())
    }

    fn is_let_var(&mut self, x: &'a Name) -> MetaResult<bool> {
        Ok(crate::data::vocab::local_context::is_let(
            &self.decl(x)?,
            false,
        ))
    }

    fn lets_among(&mut self, m: Term<'a>, xs: &[Term<'a>]) -> MetaResult<Vec<bool>> {
        use crate::data::vocab::local_context::{get_fvar_bang, is_let};
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let d = self.ask(|q| q.get_mvar_decl(m.0.mvar_id()))?;
        let is_let_there = |x: &Term<'_>| is_let(&get_fvar_bang(d.lctx().clone(), x.0), false);
        Ok(xs.iter().map(is_let_there).collect())
    }

    fn delayed_assignment(&mut self, m: Term<'a>) -> Option<(Vec<Term<'a>>, Term<'a>)> {
        use crate::meta::meta_basic::mctx_delayed_assignment;
        use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
        let of = |q: &mut MetaM<'_>| {
            q.with_mctx_ref(|mctx| mctx_delayed_assignment(mctx, m.0.mvar_id()).cloned())
        };
        let d = self.ask(of)?;
        let vars = d.fvars().iter().map(|x| self.terms.term(x.clone()));
        let vars = vars.collect();
        let pending = self.terms.term(Expr::mvar(d.mvar_id_pending().clone()));
        Some((vars, pending))
    }

    fn zeta_delta(&mut self, x: &'a Name) -> bool {
        let x = FVarId::mk(x.clone());
        let unfolded = self.ask(|m| crate::meta::basic_misc::get_zeta_delta_fvar_ids(m));
        crate::meta::imports::fvar_id_set_contains(&unfolded, &x)
    }

    fn add_zeta_delta(&mut self, x: &'a Name) {
        let x = FVarId::mk(x.clone());
        self.ask(|m| crate::meta::basic_misc::add_zeta_delta_fvar_id(m, x));
    }

    fn assign_new_sort(&mut self, m: Term<'a>) -> MetaResult<Option<&'a Level>> {
        let ExprView::Mvar { mvar_id } = m.0.view() else {
            return Ok(None);
        };
        let u = self.ask(|m| {
            if crate::meta::meta_basic::mvar_id_is_read_only_or_synthetic_opaque(m, mvar_id)? {
                return Ok(None);
            }
            let u = m.mk_fresh_level_mvar()?;
            crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), Expr::sort(u.clone()))?;
            MetaResult::Ok(Some(u))
        })?;
        Ok(u.map(|u| self.terms.level(u)))
    }

    fn declared_type(&mut self, e: Term<'a>) -> MetaResult<Term<'a>> {
        self.term(|m| crate::meta::infer_type::declared_type(m, e.0))
    }

    fn instantiate_level(&mut self, u: &'a Level) -> &'a Level {
        let u = self.ask(|m| crate::meta::imports::instantiate_level_mvars(m, u.clone()));
        self.terms.level(u)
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
            let decls = xs
                .iter()
                .map(|x| Ok((x.clone(), m.get_fvar_local_decl(x)?)));
            let decls = decls.collect::<MetaResult<Vec<(Expr, LocalDecl)>>>()?;
            Ok((decls, body, m.ctx().clone()))
        };
        let (decls, body, ctx) = self.ask(|m| match how {
            Telescope::Pi => m.forall_telescope(e.0.clone(), false, opened),
            Telescope::LambdaLet => {
                crate::meta::abstract_nested_proofs::lambda_let_telescope(m, e.0, opened)
            }
        })?;
        let mut binders = Vec::with_capacity(decls.len());
        for (x, d) in decls {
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
                var: self.terms.term(x),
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

    fn mk_forall(&mut self, xs: &[Bound<Term<'a>>], e: Term<'a>) -> MetaResult<Term<'a>> {
        let xs = LArray::from_vec(xs.iter().map(|x| x.var.0.clone()).collect());
        let implicit = lean_types::lean::expr::BinderInfo::Implicit;
        self.term(|m| {
            let e = e.0.clone();
            crate::meta::binding::mk_forall_fvars(m, &xs, e, false, true, false, implicit)
        })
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
        let i = info::get_matcher_info_core_q(&self.m.env(), c)?;
        let first = info::get_first_discr_pos(&i).min(n);
        let end = info::get_first_alt_pos(&i).min(n);
        (info::arity(&i) <= n).then_some(first..end)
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

    fn structure(&mut self, c: &'a Name) -> MetaResult<Option<Structure<&'a Name>>> {
        use crate::meta::imports::environment_find_q;
        use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
        let env = self.ask(|m| m.env());
        let Some(info) = environment_find_q(&env, c) else {
            return Ok(None);
        };
        let ConstantInfoView::InductInfo { val } = info.view() else {
            return Ok(None);
        };
        let mut ctors = val.ctors().iter();
        let (Some(ctor), None) = (ctors.next(), ctors.next()) else {
            return Ok(None);
        };
        let ctor = self.terms.name(ctor.clone());
        let Some(ctor_info) = environment_find_q(&env, ctor) else {
            return Err(self.throw(Throw::UnknownConstant(ctor)));
        };
        let ConstantInfoView::CtorInfo { .. } = ctor_info.view() else {
            return Ok(None);
        };
        let count = |n: &Nat| n.to_u64().map_or(usize::MAX, |n| n as usize);
        Ok(Some(Structure {
            params: count(val.num_params()),
            indices: count(val.num_indices()),
            ctor,
        }))
    }

    fn mk_level_imax(&mut self, a: &'a Level, b: &'a Level) -> &'a Level {
        let u = crate::data::vocab::level::mk_level_imax_prime(a.clone(), b.clone());
        self.terms.level(u)
    }

    fn normalize_level(&mut self, u: &'a Level) -> &'a Level {
        self.terms.level(crate::data::vocab::level::normalize(u))
    }

    fn trace_node<T>(
        &mut self,
        what: Traced<'_, Term<'a>>,
        f: impl FnOnce(&mut Self) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let cls = trace_class(&what);
        let msg = |_: &mut Self, _: &MetaResult<T>| Ok(trace_message(&what));
        let kind = |r: &MetaResult<T>| match r {
            Ok(_) => TraceResultKind::Success,
            Err(_) => TraceResultKind::Error, // not a Lean exception: classifying, not catching
        };
        with_trace_node(self, cls, kind, msg, f, true, "")
    }

    fn trace(&mut self, what: Traced<'_, Term<'a>>) -> MetaResult<()> {
        let cls = trace_class(&what);
        if !crate::core::rt::trace::is_tracing_enabled_for(self.trace_core(), cls) {
            return Ok(());
        }
        add_trace(self, cls, trace_message(&what))
    }
}

names! {
    TR_LET_TO_HAVE_DEBUG = "Meta.letToHave.debug";
}

fn trace_class(what: &Traced<'_, Term<'_>>) -> &'static Name {
    match what {
        Traced::LetToHaveVisit { .. } | Traced::LetToHaveFinalize { .. } => {
            TR_LET_TO_HAVE_DEBUG.get()
        }
    }
}

fn trace_message(what: &Traced<'_, Term<'_>>) -> MessageData {
    use crate::core::rt::message::{indent_d, indent_expr, of_list};
    match *what {
        Traced::LetToHaveVisit { check, e } => {
            m!("visit (check := ", check.to_string(), ")", indent_expr(e.0))
        }
        Traced::LetToHaveFinalize { vars, body, ty } => {
            let vars = vars.iter().map(|x| m!(x.0.clone())).collect();
            let ty = ty.map_or_else(|| m!("<not-available>"), |ty| m!(ty.0.clone()));
            m!(
                "finalize ",
                of_list(List::from_vec(vars)),
                ",",
                indent_d(m!(body.0.clone(), " : ", ty))
            )
        }
    }
}

impl<'c> TraceM<'c> for MetaObjects<'_, '_, 'c> {
    fn trace_core(&self) -> &CoreM<'c> {
        self.m.inner()
    }

    fn trace_core_mut(&mut self) -> &mut CoreM<'c> {
        self.m.inner_mut()
    }

    fn add_message_context(&mut self, msg: MessageData) -> MetaResult<MessageData> {
        self.ask(|m| m.add_message_context(msg))
    }
}
