//! Port of Lean v4.36.0's `src/Lean/Meta/AbstractMVars.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `abstractMVars`, which replaces the metavariables of the
//! current depth in a term by bound variables (and their universe metavariables by
//! `_abstMVar.i` parameters), and `openAbstractMVarsResult`. `AbstractMVars.M`'s state never
//! reaches Lean code, so it is a Rust struct with Rust hash maps (only looked up, never iterated).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::metavar_context::{
    MetavarContext, MetavarContextApi as _, MetavarDeclApi as _,
};
use slean_leanobj::fx::FxHashMap;

crate::static_name! {
    N_ABST_MVAR = "_abstMVar";
    N_X = "x";
}

/// `AbstractMVars.State`.
struct State {
    ngen: NameGenerator,
    lctx: LocalContext,
    mctx: MetavarContext,
    next_param_idx: usize,
    param_names: Vec<Name>,
    fvars: Vec<Expr>,
    mvars: Vec<Expr>,
    lmap: FxHashMap<LevelMVarId, Level>,
    emap: FxHashMap<MVarId, Expr>,
    /// The insertions into `lmap`/`emap`, in order (to rebuild Lean's maps for the exports).
    lmap_log: Vec<(LevelMVarId, Level)>,
    emap_log: Vec<(MVarId, Expr)>,
    abstract_levels: bool,
}

impl State {
    /// `AbstractMVars.mkFreshId`.
    fn mk_fresh_id(&mut self) -> Name {
        let idx = self.ngen.idx().clone();
        let fresh = Name::num(self.ngen.name_prefix().clone(), idx.clone());
        let next = idx.add(&Nat::small(1));
        self.ngen = self.ngen.clone().with_idx(next);
        fresh
    }

    /// `instantiateMVars e` on the state's metavariable context.
    fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        if !e.has_mvar() {
            return e;
        }
        let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(
            self.mctx.clone(),
            e,
        );
        self.mctx = r.snd().clone();
        r.fst().clone()
    }

    fn depth(&self) -> Nat {
        self.mctx.depth().clone()
    }

    /// `abstractLevelMVars u`.
    fn abstract_level_mvars(&mut self, u: &Level) -> Level {
        if !self.abstract_levels || !u.has_mvar() {
            return u.clone();
        }
        match u.view() {
            LevelView::Zero | LevelView::Param { .. } => u.clone(),
            LevelView::Succ { a0 } => {
                let v = self.abstract_level_mvars(a0);
                u.update_succ(v)
            }
            LevelView::Max { a0, a1 } => {
                let v = self.abstract_level_mvars(a0);
                let w = self.abstract_level_mvars(a1);
                u.update_max(v, w)
            }
            LevelView::Imax { a0, a1 } => {
                let v = self.abstract_level_mvars(a0);
                let w = self.abstract_level_mvars(a1);
                u.update_imax(v, w)
            }
            LevelView::Mvar { a0 } => {
                let depth =
                    crate::data::vocab::metavar_context::get_level_depth(&self.mctx, a0.clone());
                if depth != self.depth() {
                    return u.clone();
                }
                if let Some(u) = self.lmap.get(a0) {
                    return u.clone();
                }
                let param_id =
                    Name::num(N_ABST_MVAR.get().clone(), Nat::small(self.next_param_idx));
                let p = Level::param(param_id.clone());
                self.next_param_idx += 1;
                self.lmap.insert(a0.clone(), p.clone());
                self.lmap_log.push((a0.clone(), p.clone()));
                self.param_names.push(param_id);
                p
            }
        }
    }

    /// `abstractExprMVars e`.
    fn abstract_expr_mvars(&mut self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        match e.view() {
            ExprView::Lit { .. } | ExprView::Bvar { .. } | ExprView::Fvar { .. } => e.clone(),
            ExprView::Sort { u } => {
                let u = self.abstract_level_mvars(u);
                e.update_sort(u)
            }
            ExprView::Const { us, .. } => {
                let us: Vec<Level> = us.iter().map(|u| self.abstract_level_mvars(u)).collect();
                e.update_const(List::from_vec(us))
            }
            ExprView::Proj { r#struct, .. } => {
                let s = self.abstract_expr_mvars(r#struct);
                e.update_proj(s)
            }
            ExprView::App { r#fn, arg } => {
                let f = self.abstract_expr_mvars(r#fn);
                let a = self.abstract_expr_mvars(arg);
                e.update_app(f, a)
            }
            ExprView::Mdata { expr: b, .. } => {
                let b = self.abstract_expr_mvars(b);
                e.update_mdata(b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let d = self.abstract_expr_mvars(binder_type);
                let b = self.abstract_expr_mvars(body);
                e.update_lambda(d, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = self.abstract_expr_mvars(binder_type);
                let b = self.abstract_expr_mvars(body);
                e.update_forall(d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = self.abstract_expr_mvars(r#type);
                let v = self.abstract_expr_mvars(value);
                let b = self.abstract_expr_mvars(body);
                e.update_let(t, v, b)
            }
            ExprView::Mvar { mvar_id } => {
                let decl =
                    crate::data::vocab::metavar_context::mctx_get_decl(&self.mctx, mvar_id.clone());
                if *decl.depth() != self.depth() {
                    return e.clone();
                }
                if let Some(x) = self.emap.get(mvar_id) {
                    return x.clone();
                }
                let ty = self.instantiate_mvars(decl.r#type().clone());
                let ty = self.abstract_expr_mvars(&ty);
                let fvar_id = FVarId::mk(self.mk_fresh_id());
                let fvar = Expr::fvar(fvar_id.clone());
                let user_name = if *decl.user_name() == Name::anonymous() {
                    slean_init::core_data::init::meta::defs::name_append_index_after(
                        N_X.get().clone(),
                        Nat::small(self.fvars.len()),
                    )
                } else {
                    decl.user_name().clone()
                };
                self.emap.insert(mvar_id.clone(), fvar.clone());
                self.emap_log.push((mvar_id.clone(), fvar.clone()));
                self.fvars.push(fvar.clone());
                self.mvars.push(e.clone());
                self.lctx = crate::data::vocab::local_context::mk_local_decl(
                    self.lctx.clone(),
                    fvar_id,
                    user_name,
                    ty,
                    lean_types::lean::expr::BinderInfo::from_repr(0),
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                );
                fvar
            }
        }
    }
}

type LeanState = lean_types::lean::meta::abstract_m_vars::State;

impl State {
    /// The Rust state of a Lean `AbstractMVars.State` (its maps copied for lookups).
    fn of_lean(s: &LeanState) -> State {
        use lean_types::lean::meta::abstract_m_vars::StateApi as _;
        let lmap = slean_init::core_data::lean_std::data::hash_map::basic::hash_map_to_list(
            ::lean_obj::retype_ref(
                crate::lean_globals::lean::level::INST_B_EQ_LEVEL_M_VAR_ID.get(),
            ),
            ::lean_obj::retype_ref(
                crate::lean_globals::lean::level::INST_HASHABLE_LEVEL_M_VAR_ID.get(),
            ),
            ::lean_obj::retype(s.lmap().clone()),
        )
        .iter()
        .map(|p| {
            (
                ::lean_obj::retype(p.fst().clone()),
                ::lean_obj::retype(p.snd().clone()),
            )
        })
        .collect();
        let emap = slean_init::core_data::lean_std::data::hash_map::basic::hash_map_to_list(
            ::lean_obj::retype_ref(crate::lean_globals::lean::expr::INST_B_EQ_M_VAR_ID.get()),
            ::lean_obj::retype_ref(crate::lean_globals::lean::expr::INST_HASHABLE_M_VAR_ID.get()),
            ::lean_obj::retype(s.emap().clone()),
        )
        .iter()
        .map(|p| {
            (
                ::lean_obj::retype(p.fst().clone()),
                ::lean_obj::retype(p.snd().clone()),
            )
        })
        .collect();
        State {
            ngen: s.ngen().clone(),
            lctx: s.lctx().clone(),
            mctx: s.mctx().clone(),
            next_param_idx: s.next_param_idx().to_small().unwrap_or(usize::MAX),
            param_names: s.param_names().iter().cloned().collect(),
            fvars: s.fvars().iter().cloned().collect(),
            mvars: s.mvars().iter().cloned().collect(),
            lmap,
            emap,
            lmap_log: Vec::new(),
            emap_log: Vec::new(),
            abstract_levels: s.abstract_levels(),
        }
    }

    /// Back to a Lean state: `orig`'s maps with this run's insertions applied in order (Lean's
    /// own `Std.HashMap.insert`, so the maps are laid out as Lean's would be).
    fn into_lean(self, orig: &LeanState) -> LeanState {
        use lean_types::lean::meta::abstract_m_vars::StateApi as _;
        let lmap = self
            .lmap_log
            .into_iter()
            .fold(orig.lmap().clone(), |m, (k, v)| {
                ::lean_obj::retype(
                    slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
                        ::lean_obj::retype(
                            crate::lean_globals::lean::level::INST_B_EQ_LEVEL_M_VAR_ID
                                .get()
                                .clone(),
                        ),
                        ::lean_obj::retype(
                            crate::lean_globals::lean::level::INST_HASHABLE_LEVEL_M_VAR_ID
                                .get()
                                .clone(),
                        ),
                        ::lean_obj::retype(m),
                        ::lean_obj::retype(k),
                        ::lean_obj::retype(v),
                    ),
                )
            });
        let emap = self
            .emap_log
            .into_iter()
            .fold(orig.emap().clone(), |m, (k, v)| {
                ::lean_obj::retype(
                    slean_init::core_data::lean_std::data::hash_map::basic::hash_map_insert(
                        ::lean_obj::retype(
                            crate::lean_globals::lean::expr::INST_B_EQ_M_VAR_ID
                                .get()
                                .clone(),
                        ),
                        ::lean_obj::retype(
                            crate::lean_globals::lean::expr::INST_HASHABLE_M_VAR_ID
                                .get()
                                .clone(),
                        ),
                        ::lean_obj::retype(m),
                        ::lean_obj::retype(k),
                        ::lean_obj::retype(v),
                    ),
                )
            });
        LeanState::mk(
            self.ngen,
            self.lctx,
            self.mctx,
            Nat::small(self.next_param_idx),
            LArray::from_vec(self.param_names),
            LArray::from_vec(self.fvars),
            LArray::from_vec(self.mvars),
            lmap,
            emap,
            self.abstract_levels,
        )
    }
}

/// `abstractMVars e levels`.
pub fn abstract_mvars(
    m: &mut MetaM<'_>,
    e: Expr,
    levels: bool,
) -> MetaResult<lean_types::lean::meta::basic::AbstractMVarsResult> {
    let e = m.instantiate_mvars(e);
    let ngen = m.inner().with_state(|s| s.ngen().clone());
    let mut s = State {
        ngen,
        lctx: m.lctx().clone(),
        mctx: m.mctx(),
        next_param_idx: 0,
        param_names: Vec::new(),
        fvars: Vec::new(),
        mvars: Vec::new(),
        lmap: FxHashMap::default(),
        emap: FxHashMap::default(),
        lmap_log: Vec::new(),
        emap_log: Vec::new(),
        abstract_levels: levels,
    };
    let e = s.abstract_expr_mvars(&e);
    let ngen = s.ngen.clone();
    m.inner_mut().state().update(|st| st.with_ngen(ngen));
    m.set_mctx(s.mctx.clone());
    let fvars = LArray::from_vec(s.fvars);
    let e = crate::data::vocab::local_context::binding_entries::mk_lambda(
        s.lctx, &fvars, &e, true, false,
    );
    Ok(lean_types::lean::meta::basic::AbstractMVarsResult::mk(
        LArray::from_vec(s.param_names),
        LArray::from_vec(s.mvars),
        e,
    ))
}

/// `openAbstractMVarsResult a`: fresh universe metavariables for the parameters, then
/// `lambdaMetaTelescope` over the abstracted metavariables.
pub fn open_abstract_mvars_result(
    m: &mut MetaM<'_>,
    a: &lean_types::lean::meta::basic::AbstractMVarsResult,
) -> MetaResult<
    lean_types::Prod<
        LArray<Expr>,
        lean_types::Prod<LArray<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>, Expr>,
    >,
> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let names = a.param_names().clone();
    let us: Vec<Level> = names
        .iter()
        .map(|_| crate::meta::meta_basic::mk_fresh_level_mvar(m))
        .collect();
    let e = crate::meta::level_params::exports::instantiate_level_params_array(
        a.expr(),
        names,
        LArray::from_vec(us),
    );
    let num = lean_types::Option::some(Nat::small(a.mvars().len()));
    crate::meta::meta_telescope::exports::lambda_meta_telescope(m, &e, &num)
}

/// The compiled entries.
pub mod exports {

    /// `AbstractMVars.abstractExprMVars e` at `StateM State`: the term and the final state.
    #[lean_obj::lean_export("Lean.Meta.AbstractMVars.abstractExprMVars")]
    pub fn abstract_expr_mvars_e(e: Expr, s: LeanState) -> lean_obj::Obj {
        let mut st = State::of_lean(&s);
        let r = st.abstract_expr_mvars(&e);
        lean_types::Prod::new(r, st.into_lean(&s)).into_obj()
    }
    /// `AbstractMVars.mkFreshId`: the name generator's current name, the generator advanced.
    #[lean_obj::lean_export("Lean.Meta.AbstractMVars.mkFreshId")]
    pub fn mk_fresh_id_e(s: LeanState) -> lean_obj::Obj {
        let mut st = State::of_lean(&s);
        let n = st.mk_fresh_id();
        lean_types::Prod::new(n, st.into_lean(&s)).into_obj()
    }
    /// `AbstractMVars.mkFreshFVarId`: `{ name := ← mkFreshId }`.
    #[lean_obj::lean_export("Lean.Meta.AbstractMVars.mkFreshFVarId")]
    pub fn mk_fresh_fvar_id_e(s: LeanState) -> lean_obj::Obj {
        let mut st = State::of_lean(&s);
        let n = st.mk_fresh_id();
        lean_types::Prod::new(FVarId::mk(n), st.into_lean(&s)).into_obj()
    }
    use super::*;

    /// `Lean.Meta.abstractMVars`.
    #[lean_obj::lean_export("Lean.Meta.abstractMVars", boxed)]
    pub fn abstract_mvars(
        m: &mut MetaM<'_>,
        e: Expr,
        levels: bool,
    ) -> MetaResult<lean_types::lean::meta::basic::AbstractMVarsResult> {
        super::abstract_mvars(m, e, levels)
    }

    /// `Lean.Meta.openAbstractMVarsResult`.
    #[lean_obj::lean_export("Lean.Meta.openAbstractMVarsResult", boxed)]
    pub fn open_abstract_mvars_result(
        m: &mut MetaM<'_>,
        a: lean_types::lean::meta::basic::AbstractMVarsResult,
    ) -> MetaResult<
        lean_types::Prod<
            LArray<Expr>,
            lean_types::Prod<LArray<lean_types::Boxed<lean_types::lean::expr::BinderInfo>>, Expr>,
        >,
    > {
        super::open_abstract_mvars_result(m, &a)
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lean_meta_abstractmvars_instmonadmctxm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn p_l_lean_meta_abstractmvars_instmonadmctxm_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Meta_AbstractMVars_instMonadMCtxM___lam__1" / 2;
        pap fn p_l_statet_bind_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.AbstractMVars.instMonadMCtxM", module = "Lean.Meta.AbstractMVars")] pub c_l_lean_meta_abstractmvars_instmonadmctxm "Lean.Meta.AbstractMVars.instMonadMCtxM" = {
        let v925_x_1 = obj(p_l_lean_meta_abstractmvars_instmonadmctxm_lam_1_0());
        let v924_x_1 = obj(p_l_lean_meta_abstractmvars_instmonadmctxm_lam_0_boxed_0());
        let v923_x_1 = c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11();
        let v924_x_2 = obj(p_l_statet_get_3(boxed(0), boxed(0), v923_x_1.clone()));
        let v924_x_3 = c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11();
        let v925_x_2 = obj(p_l_statet_bind_7(boxed(0), boxed(0), v924_x_3.clone(), boxed(0), boxed(0), v924_x_2.clone(), v924_x_1.clone()));
        ctor(0, [v925_x_2.clone(), v925_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_abstractmvars_instmonadmctxm_closed_11 "Lean.Meta.AbstractMVars.instMonadMCtxM._closed_11" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v922_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v922_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v922_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v922_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v933_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v933_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v922_x_5 = ctor(0, [v933_x_2.clone(), v933_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v922_x_5.clone(), v922_x_4.clone(), v922_x_3.clone(), v922_x_2.clone(), v922_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
}
