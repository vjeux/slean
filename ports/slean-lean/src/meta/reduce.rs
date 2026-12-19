//! Port of Lean v4.36.0's `src/Lean/Meta/Reduce.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `reduce` (`#reduce`), normalizing with `whnf` under binders and
//! in arguments, cached per expression.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use slean_leanobj::fx::FxHashMap;

type R<T> = MetaResult<T>;

crate::static_name! {
    N_NAT_SUCC = "Nat.succ";
}

/// An expression up to `BEq Expr` (`Expr.eqv`), hashed by `Expr.hash`: `MonadCacheT Expr Expr`'s key.
#[derive(Clone)]
struct EqvKey(Expr);

impl PartialEq for EqvKey {
    fn eq(&self, o: &Self) -> bool {
        self.0.as_obj().addr() == o.0.as_obj().addr()
            || slean_leanobj::expr_eq::expr_eqv(&self.0, &o.0)
    }
}
impl Eq for EqvKey {}
impl std::hash::Hash for EqvKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(lean_types::expr_data::ExprDataApi::hash(&self.0));
    }
}

struct Reducer {
    explicit_only: bool,
    skip_types: bool,
    skip_proofs: bool,
    cache: FxHashMap<EqvKey, Expr>,
}

impl Reducer {
    fn visit(&mut self, m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
        if let Some(r) = self.cache.get(&EqvKey(e.clone())) {
            return Ok(r.clone());
        }
        let r = m.with_inc_rec_depth(|m| self.visit_core(m, e))?;
        self.cache.insert(EqvKey(e.clone()), r.clone());
        Ok(r)
    }

    fn visit_core(&mut self, m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
        if self.skip_types && crate::meta::infer_type::is_type(m, e)? {
            return Ok(e.clone());
        }
        if self.skip_proofs && crate::meta::infer_type::is_proof(m, e)? {
            return Ok(e.clone());
        }
        let e = m.whnf(e.clone())?;
        match e.view() {
            ExprView::App { .. } => {
                let f = self.visit(m, e.get_app_fn())?;
                let nargs = e.get_app_num_args();
                let finfo = crate::meta::fun_info::get_fun_info_n_args(m, &f, nargs)?;
                let param_info = {
                    use lean_types::lean::meta::basic::FunInfoApi as _;
                    finfo.param_info().clone()
                };
                let mut args = e.get_app_args();
                for i in 0..args.len() {
                    let visit_it = match param_info.get(i) {
                        Some(info) => {
                            use lean_types::lean::meta::basic::ParamInfoApi as _;
                            !self.explicit_only || info.binder_info() == BinderInfo::Default
                        }
                        None => true,
                    };
                    if visit_it {
                        args[i] = self.visit(m, &args[i])?;
                    }
                }
                if f.const_name() == Some(N_NAT_SUCC.get()) && f.is_const() && args.len() == 1 {
                    if let ExprView::Lit { a0 } = args[0].view() {
                        if let lean_types::lean::expr::LiteralView::NatVal { val } = a0.view() {
                            return Ok(crate::data::vocab::expr::mk_raw_nat_lit(
                                val.add(&Nat::small(1)),
                            ));
                        }
                    }
                }
                Ok(args.into_iter().fold(f, Expr::app))
            }
            ExprView::Lam { .. } => crate::meta::imports::lambda_telescope_imp(
                m,
                e.clone(),
                true,
                false,
                true,
                false,
                None,
                false,
                |m, xs, b| {
                    let b = self.visit(m, &b)?;
                    let xs = LArray::from_vec(xs.to_vec());
                    if xs.is_empty() {
                        return Ok(b);
                    }
                    crate::meta::imports::mk_lambda_fvars(
                        m,
                        &xs,
                        b,
                        false,
                        true,
                        false,
                        true,
                        BinderInfo::Implicit,
                    )
                },
            ),
            ExprView::ForallE { .. } => m.forall_telescope(e.clone(), false, |m, xs, b| {
                let b = self.visit(m, &b)?;
                let xs = LArray::from_vec(xs.to_vec());
                if xs.is_empty() {
                    return Ok(b);
                }
                crate::meta::imports::mk_forall_fvars(
                    m,
                    &xs,
                    b,
                    false,
                    true,
                    true,
                    BinderInfo::Implicit,
                )
            }),
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let s = self.visit(m, r#struct)?;
                Ok(Expr::proj(type_name.clone(), idx.clone(), s))
            }
            _ => Ok(e.clone()),
        }
    }
}

/// `reduce e explicitOnly skipTypes skipProofs`.
pub fn reduce(
    m: &mut MetaM<'_>,
    e: &Expr,
    explicit_only: bool,
    skip_types: bool,
    skip_proofs: bool,
) -> R<Expr> {
    Reducer {
        explicit_only,
        skip_types,
        skip_proofs,
        cache: FxHashMap::default(),
    }
    .visit(m, e)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.reduce", boxed)]
    pub fn reduce(
        m: &mut MetaM<'_>,
        e: Expr,
        explicit_only: bool,
        skip_types: bool,
        skip_proofs: bool,
    ) -> R<Expr> {
        super::reduce(m, &e, explicit_only, skip_types, skip_proofs)
    }
    #[lean_obj::lean_export("Lean.Meta.reduceAll", boxed)]
    pub fn reduce_all(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::reduce(m, &e, false, false, false)
    }
}
