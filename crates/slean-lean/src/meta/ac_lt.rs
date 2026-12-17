//! Port of Lean v4.36.0's `src/Lean/Meta/ACLt.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: the AC total order on expressions `simp` uses for permutation
//! theorems (`acLt`, a lexicographic path order over `Expr.ctorWeight`).

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::Nat;
use lean_types::expr_data::ExprDataApi as _;

/// `ACLt.ReduceMode`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReduceMode {
    Reduce = 0,
    ReduceSimpleOnly = 1,
    None = 2,
}

impl ReduceMode {
    pub fn of_u8(m: u8) -> Self {
        match m {
            0 => ReduceMode::Reduce,
            1 => ReduceMode::ReduceSimpleOnly,
            _ => ReduceMode::None,
        }
    }
}

/// `e.getAppFn` and `e.getAppArgs`, borrowed from the spine (no array, no reference counts).
fn app_fn_args(e: &Expr) -> (&Expr, smallvec::SmallVec<[&Expr; 8]>) {
    let mut args = smallvec::SmallVec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg);
        f = r#fn;
    }
    args.reverse();
    (f, args)
}

/// `Expr.ctorWeight`.
pub fn ctor_weight(e: &Expr) -> u8 {
    match e.view() {
        ExprView::Bvar { .. } => 0,
        ExprView::Fvar { .. } => 1,
        ExprView::Mvar { .. } => 2,
        ExprView::Sort { .. } => 3,
        ExprView::Const { .. } => 4,
        ExprView::Lit { .. } => 5,
        ExprView::Mdata { .. } => 6,
        ExprView::Proj { .. } => 7,
        ExprView::App { .. } => 8,
        ExprView::Lam { .. } => 9,
        ExprView::ForallE { .. } => 10,
        ExprView::LetE { .. } => 11,
    }
}

struct Ac {
    mode: ReduceMode,
    /// `withConfigWithKey config`'s context for `ReduceSimpleOnly`, built at the first `reduce`:
    /// the reader context is the same for the whole `acLt` call, so every `reduce` would build an
    /// equal one.
    simple_ctx: std::cell::OnceCell<lean_types::lean::meta::basic::Context>,
    /// `getParamsInfo f n` by `f` (`==`) and `n` for this call: the transparency, the context and
    /// the metavariable context stay the same throughout, so `getFunInfoNArgs` would answer the
    /// same from the Meta cache.
    params: std::cell::RefCell<Vec<(Expr, usize, std::rc::Rc<Vec<bool>>)>>,
    /// `reduce e` by `e`'s address for this call, with `e` itself (held, so the address is not
    /// reused) and the heartbeats the reduction counted. The LPO comparison reduces the same
    /// subterms again and again (`allChildrenLt` compares each child of one side with the whole
    /// other side, `someChildGe` the reverse), and `DiscrTree.reduce` (`whnfCore` and reducible
    /// unfolding, with `deltaBetaDefinition`'s instantiation) answers the same throughout the call:
    /// the context, the environment and the metavariable context do not change. A hit charges the
    /// same heartbeats (spec 001 FR5). Physlib's Jensen operator inequality spent 1.5 s of 24 s
    /// in these reductions.
    reduced: std::cell::RefCell<slean_leanobj::fx::FxHashMap<usize, (Expr, Expr, u64)>>,
}

impl Ac {
    /// `reduce e`, memoized for this call (see [`Ac::reduced`]).
    fn reduce(&self, m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        if e.loose_bvar_range() > 0 || matches!(self.mode, ReduceMode::None) {
            return Ok(e);
        }
        if let Some((k, r, cost)) = self.reduced.borrow().get(&e.obj().addr())
            && k.ptr_eq(&e)
        {
            slean_leanobj::abi::add_heartbeats(*cost);
            return Ok(r.clone());
        }
        let h0 = slean_leanobj::abi::heartbeats();
        let r = self.reduce_uncached(m, e.clone())?;
        let cost = slean_leanobj::abi::heartbeats().saturating_sub(h0);
        self.reduced
            .borrow_mut()
            .insert(e.obj().addr(), (e, r.clone(), cost));
        Ok(r)
    }

    /// `reduce e`, without loose bound variables.
    fn reduce_uncached(&self, m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        match self.mode {
            ReduceMode::Reduce => crate::meta::discr_tree::main::reduce(m, e),
            ReduceMode::ReduceSimpleOnly => {
                use lean_types::lean::meta::basic::ContextApi as _;
                let ctx = match self.simple_ctx.get() {
                    Some(ctx) => {
                        // spec 001 FR5: Lean allocates this `Meta.Context` on every call
                        slean_leanobj::abi::add_heartbeats(1);
                        ctx.clone()
                    }
                    None => {
                        let cfg = crate::lean_globals::lean::meta::ac_lt::CONFIG.get().clone();
                        let ctx = crate::core::rt::core_m::copy_of(m.ctx()).with_keyed_config(cfg);
                        self.simple_ctx.get_or_init(|| ctx).clone()
                    }
                };
                m.with_ctx(&ctx, |m| crate::meta::discr_tree::main::reduce(m, e))
            }
            ReduceMode::None => Ok(e),
        }
    }

    /// `lt a b`.
    fn lt(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        if <Expr as lean_types::derive::BEq>::beq(a, b) {
            return Ok(false);
        }
        if let ExprView::Mdata { expr, .. } = a.view() {
            return self.lt(m, expr, b);
        }
        if let ExprView::Mdata { expr, .. } = b.view() {
            return self.lt(m, a, expr);
        }
        let a = self.reduce(m, a.clone())?;
        let b = self.reduce(m, b.clone())?;
        self.lpo(m, &a, &b)
    }

    /// `ltPair a₁ a₂ b₁ b₂`.
    fn lt_pair(
        &self,
        m: &mut MetaM<'_>,
        a1: &Expr,
        a2: &Expr,
        b1: &Expr,
        b2: &Expr,
    ) -> MetaResult<bool> {
        if self.lt(m, a1, b1)? {
            Ok(true)
        } else if self.lt(m, b1, a1)? {
            Ok(false)
        } else {
            self.lt(m, a2, b2)
        }
    }

    /// `getParamsInfo f numArgs`: whether each parameter is an instance.
    fn get_params_info(
        &self,
        m: &mut MetaM<'_>,
        f: &Expr,
        num_args: usize,
    ) -> MetaResult<std::rc::Rc<Vec<bool>>> {
        use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
        if f.loose_bvar_range() > 0 {
            return Ok(std::rc::Rc::new(Vec::new()));
        }
        let hit = self.params.borrow().iter().find_map(|(g, n, r)| {
            (*n == num_args
                && (g.obj().ptr_eq(f.obj()) || <Expr as lean_types::derive::BEq>::beq(g, f)))
            .then(|| r.clone())
        });
        if let Some(r) = hit {
            // spec 001 FR5: Lean's `getFunInfoNArgs` allocates its cache key on every call
            slean_leanobj::abi::add_heartbeats(1);
            return Ok(r);
        }
        let info = crate::meta::fun_info::exports::get_fun_info_n_args(
            m,
            f.clone(),
            Nat::small(num_args),
        )?;
        let r = std::rc::Rc::new(
            info.param_info()
                .iter()
                .map(|p| p.is_instance())
                .collect::<Vec<bool>>(),
        );
        self.params
            .borrow_mut()
            .push((f.clone(), num_args, r.clone()));
        Ok(r)
    }

    /// `ltApp a b`.
    fn lt_app(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        let (a_fn, a_args) = app_fn_args(a);
        let (b_fn, b_args) = app_fn_args(b);
        if self.lt(m, &a_fn, &b_fn)? {
            return Ok(true);
        }
        if self.lt(m, &b_fn, &a_fn)? {
            return Ok(false);
        }
        if a_args.len() < b_args.len() {
            return Ok(true);
        }
        if a_args.len() > b_args.len() {
            return Ok(false);
        }
        let infos = self.get_params_info(m, &a_fn, a_args.len())?;
        for (i, is_inst) in infos.iter().enumerate() {
            if !is_inst {
                if self.lt(m, &a_args[i], &b_args[i])? {
                    return Ok(true);
                } else if self.lt(m, &b_args[i], &a_args[i])? {
                    return Ok(false);
                }
            }
        }
        for i in infos.len()..a_args.len() {
            if self.lt(m, &a_args[i], &b_args[i])? {
                return Ok(true);
            } else if self.lt(m, &b_args[i], &a_args[i])? {
                return Ok(false);
            }
        }
        Ok(false)
    }

    fn fvar_index(&self, m: &mut MetaM<'_>, id: &FVarId) -> MetaResult<Nat> {
        use lean_types::lean::local_context::LocalDeclView;
        let d = crate::meta::meta_basic::exports::fvar_id_find_decl_q(m, id.clone())?;
        let d = d.get().cloned().expect("ACLt: a local declaration");
        Ok(match d.view() {
            LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                index.clone()
            }
            _ => unreachable!("LocalDecl: cdecl or ldecl"),
        })
    }

    /// `lexSameCtor a b`.
    fn lex_same_ctor(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        match (a.view(), b.view()) {
            (ExprView::Bvar { de_bruijn_index: i }, ExprView::Bvar { de_bruijn_index: j }) => {
                Ok(i < j)
            }
            (ExprView::Fvar { fvar_id: x }, ExprView::Fvar { fvar_id: y }) => {
                let (x, y) = (x.clone(), y.clone());
                Ok(self.fvar_index(m, &x)? < self.fvar_index(m, &y)?)
            }
            (ExprView::Mvar { mvar_id: x }, ExprView::Mvar { mvar_id: y }) => {
                Ok(crate::data::data::name::lt(x.name(), y.name()))
            }
            (ExprView::Sort { u }, ExprView::Sort { u: v }) => {
                Ok(crate::data::vocab::level::norm_lt(u, v))
            }
            (ExprView::Const { decl_name: n1, .. }, ExprView::Const { decl_name: n2, .. }) => {
                Ok(crate::data::data::name::lt(n1, n2))
            }
            (ExprView::Lit { a0: v1 }, ExprView::Lit { a0: v2 }) => {
                Ok(crate::data::vocab::expr_odb::entries::literal_lt(v1, v2))
            }
            (
                ExprView::Proj {
                    idx: i,
                    r#struct: e1,
                    ..
                },
                ExprView::Proj {
                    idx: j,
                    r#struct: e2,
                    ..
                },
            ) => {
                if i != j {
                    Ok(i < j)
                } else {
                    let (e1, e2) = (e1.clone(), e2.clone());
                    self.lt(m, &e1, &e2)
                }
            }
            (ExprView::App { .. }, _) => self.lt_app(m, a, b),
            (
                ExprView::Lam {
                    binder_type: d1,
                    body: e1,
                    ..
                },
                ExprView::Lam {
                    binder_type: d2,
                    body: e2,
                    ..
                },
            )
            | (
                ExprView::ForallE {
                    binder_type: d1,
                    body: e1,
                    ..
                },
                ExprView::ForallE {
                    binder_type: d2,
                    body: e2,
                    ..
                },
            ) => {
                let (d1, e1, d2, e2) = (d1.clone(), e1.clone(), d2.clone(), e2.clone());
                self.lt_pair(m, &d1, &e1, &d2, &e2)
            }
            (
                ExprView::LetE {
                    value: v1,
                    body: e1,
                    ..
                },
                ExprView::LetE {
                    value: v2,
                    body: e2,
                    ..
                },
            ) => {
                let (v1, e1, v2, e2) = (v1.clone(), e1.clone(), v2.clone(), e2.clone());
                self.lt_pair(m, &v1, &e1, &v2, &e2)
            }
            _ => unreachable!("lexSameCtor: the same constructor"),
        }
    }

    /// `allChildrenLt a b`.
    fn all_children_lt(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        match a.view() {
            ExprView::Proj { r#struct, .. } => {
                let e = r#struct.clone();
                self.lt(m, &e, b)
            }
            ExprView::App { .. } => {
                let (f, args) = app_fn_args(a);
                let infos = self.get_params_info(m, &f, args.len())?;
                for (i, is_inst) in infos.iter().enumerate() {
                    if !is_inst && !self.lt(m, &args[i], b)? {
                        return Ok(false);
                    }
                }
                for arg in args.iter().skip(infos.len()) {
                    if !self.lt(m, arg, b)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            ExprView::Lam {
                binder_type: d,
                body: e,
                ..
            }
            | ExprView::ForallE {
                binder_type: d,
                body: e,
                ..
            } => {
                let (d, e) = (d.clone(), e.clone());
                Ok(self.lt(m, &d, b)? && self.lt(m, &e, b)?)
            }
            ExprView::LetE {
                value: v, body: e, ..
            } => {
                let (v, e) = (v.clone(), e.clone());
                Ok(self.lt(m, &v, b)? && self.lt(m, &e, b)?)
            }
            _ => Ok(true),
        }
    }

    /// `someChildGe a b`.
    fn some_child_ge(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        Ok(!self.all_children_lt(m, a, b)?)
    }

    /// `lpo a b`.
    fn lpo(&self, m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
        m.check_system("Lean.Meta.acLt")?;
        if self.some_child_ge(m, b, a)? {
            return Ok(true);
        }
        if ctor_weight(a) > ctor_weight(b) {
            return Ok(false);
        }
        if !self.all_children_lt(m, a, b)? {
            return Ok(false);
        }
        if ctor_weight(a) < ctor_weight(b) {
            return Ok(true);
        }
        self.lex_same_ctor(m, a, b)
    }
}

/// `ACLt.main a b mode` (`acLt`).
pub fn ac_lt(m: &mut MetaM<'_>, a: &Expr, b: &Expr, mode: ReduceMode) -> MetaResult<bool> {
    Ac {
        mode,
        simple_ctx: std::cell::OnceCell::new(),
        params: std::cell::RefCell::new(Vec::new()),
        reduced: std::cell::RefCell::new(slean_leanobj::fx::FxHashMap::default()),
    }
    .lt(m, a, b)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Expr.ctorWeight", boxed)]
    pub fn ctor_weight(e: &Expr) -> u8 {
        super::ctor_weight(e)
    }
    use lean_types::lean::meta::ac_lt::ReduceMode as LeanReduceMode;
    #[lean_obj::lean_export("Lean.Meta.ACLt.main", boxed, repr(x2 = u8))]
    pub fn main(m: &mut MetaM<'_>, a: Expr, b: Expr, mode: LeanReduceMode) -> MetaResult<bool> {
        super::ac_lt(m, &a, &b, ReduceMode::of_u8(mode as u8))
    }
    #[lean_obj::lean_export("Lean.Meta.acLt", boxed, repr(x2 = u8))]
    pub fn ac_lt(m: &mut MetaM<'_>, a: Expr, b: Expr, mode: LeanReduceMode) -> MetaResult<bool> {
        super::ac_lt(m, &a, &b, ReduceMode::of_u8(mode as u8))
    }
}
