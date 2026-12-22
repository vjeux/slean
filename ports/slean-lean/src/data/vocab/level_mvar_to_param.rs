//! Lean/MetavarContext.lean, `LevelMVarToParam` and `levelMVarToParam`: unassigned universe
//! metavariables become fresh parameters `u_1, u_2, …` (skipping names already used), assigned
//! in the context, with an `ExprStructEq` cache over the traversal.

use super::expr::{get_app_args, get_app_fn, has_mvar, mk_app_n};
use super::expr2::head_beta;
use super::expr3::{update_forall_e_bang, update_lambda_e_bang, update_let_e_bang};
use super::mk_binding::StructCache;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelMVarId, LevelView};
use lean_types::lean::metavar_context::{
    MetavarContext, MetavarContextApi, UnivMVarParamResult, UnivMVarParamResultApi,
};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

struct M<'a> {
    prefix: &'a Name,
    already_used: &'a Closure,
    except: &'a Closure,
    mctx: MetavarContext,
    param_names: Vec<Name>,
    next_param_idx: Nat,
    cache: StructCache,
}
impl M<'_> {
    /// `mkParamName`: the first `prefix_i` (from `nextParamIdx`) not already used.
    fn mk_param_name(&mut self) -> Name {
        loop {
            let n = slean_init::core_data::init::meta::defs::name_append_index_after(
                self.prefix.clone(),
                self.next_param_idx.clone(),
            );
            self.next_param_idx = self.next_param_idx.add(&Nat::small(1));
            if self.already_used.apply1(n.clone().into_obj()).unbox() != Some(1) {
                self.param_names.push(n.clone());
                return n;
            }
        }
    }
    fn visit_level(&mut self, u: &Level) -> Level {
        match u.view() {
            LevelView::Succ { a0 } => {
                let v = self.visit_level(a0);
                crate::data::vocab::level::update_succ_bang_impl(u, v)
            }
            LevelView::Max { a0, a1 } => {
                let v1 = self.visit_level(a0);
                let v2 = self.visit_level(a1);
                crate::data::vocab::level::update_max_bang_impl(u, v1, v2)
            }
            LevelView::Imax { a0, a1 } => {
                let v1 = self.visit_level(a0);
                let v2 = self.visit_level(a1);
                crate::data::vocab::level::update_imax_bang_impl(u, v1, v2)
            }
            LevelView::Mvar { a0 } => match self.mctx.l_assignment().find(a0).cloned() {
                Some(v) => self.visit_level(&v),
                None => {
                    if self.except.apply1(a0.clone().into_obj()).unbox() == Some(1) {
                        u.clone()
                    } else {
                        let p = Level::param(self.mk_param_name());
                        self.assign_level(a0.clone(), p.clone());
                        p
                    }
                }
            },
            _ => u.clone(),
        }
    }
    /// `assignLevelMVar mvarId val`.
    fn assign_level(&mut self, m: LevelMVarId, v: Level) {
        const L_ASSIGNMENT: usize = 7;
        let mctx = std::mem::replace(&mut self.mctx, MetavarContext::from_obj(Obj::boxed(0)));
        let mut o = mctx.into_obj();
        let a = o.make_mut().expect("a constructor").take(L_ASSIGNMENT);
        let a = PersistentHashMap::<LevelMVarId, Level>::from_obj(a).insert(m, v);
        self.mctx = MetavarContext::from_obj(o).with_l_assignment(a);
    }
    fn main(&mut self, e: &Expr) -> Expr {
        if !has_mvar(e) {
            return e.clone();
        }
        if let Some(v) = self.cache.find(e) {
            return v;
        }
        let v = match e.view() {
            ExprView::Proj { r#struct, .. } => {
                let s = self.main(r#struct);
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(e.clone(), s)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.main(binder_type);
                let b = self.main(body);
                update_forall_e_bang(e.clone(), d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.main(binder_type);
                let b = self.main(body);
                update_lambda_e_bang(e.clone(), d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.main(r#type);
                let v = self.main(value);
                let b = self.main(body);
                update_let_e_bang(e.clone(), t, v, b)
            }
            ExprView::App { .. } => {
                let f = get_app_fn(e);
                let args: Vec<Expr> = get_app_args(e.clone()).iter().cloned().collect();
                self.visit_app(f, &args)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.main(expr);
                crate::data::vocab::expr_odb::more_entries::update_mdata_bang_impl(e.clone(), b)
            }
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().map(|u| self.visit_level(u)).collect();
                crate::data::vocab::expr_odb::more_entries::update_const_bang_impl(
                    e.clone(),
                    List::from_vec(us),
                )
            }
            ExprView::Sort { u } => {
                let u2 = self.visit_level(u);
                crate::data::vocab::expr_odb::more_entries::update_sort_bang_impl(e, u2)
            }
            ExprView::Mvar { .. } => self.visit_app(e.clone(), &[]),
            _ => e.clone(),
        };
        self.cache.insert(e.clone(), v.clone());
        v
    }
    fn visit_app(&mut self, f: Expr, args: &[Expr]) -> Expr {
        match f.view() {
            ExprView::Mvar { mvar_id } => match self.mctx.e_assignment().find(mvar_id).cloned() {
                Some(v) => head_beta(self.visit_app(v, args)),
                None => {
                    let args: Vec<Expr> = args.iter().map(|a| self.main(a)).collect();
                    mk_app_n(f, &LArray::from_vec(args))
                }
            },
            _ => {
                let f = self.main(&f);
                let args: Vec<Expr> = args.iter().map(|a| self.main(a)).collect();
                mk_app_n(f, &LArray::from_vec(args))
            }
        }
    }
}

/// `MetavarContext.levelMVarToParam mctx alreadyUsedPred except e paramNamePrefix nextParamIdx`.
#[lean_obj::lean_export("Lean.MetavarContext.levelMVarToParam")]
pub fn level_mvar_to_param(
    mctx: MetavarContext,
    already_used_pred: Obj,
    except: Obj,
    e: Expr,
    param_name_prefix: Name,
    next_param_idx: Nat,
) -> UnivMVarParamResult {
    let already_used = Closure::from_obj(already_used_pred);
    let except = Closure::from_obj(except);
    let mut m = M {
        prefix: &param_name_prefix,
        already_used: &already_used,
        except: &except,
        mctx,
        param_names: Vec::new(),
        next_param_idx,
        cache: StructCache::default(),
    };
    let e = m.main(&e);
    UnivMVarParamResult::mk(m.mctx, LArray::from_vec(m.param_names), m.next_param_idx, e)
}
