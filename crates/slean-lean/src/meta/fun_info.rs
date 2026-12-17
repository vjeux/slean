//! Port of Lean v4.36.0's `src/Lean/Meta/FunInfo.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: `getFunInfo`/`getFunInfoNArgs` answer from the `MetaM` cache
//! (`checkFunInfoCache`'s lookup) in Rust; a miss runs the compiled `getFunInfoAux`, which computes
//! the information (through `realizeValue` for constants) and caches it. The ported entries
//! (`exports`) run the analysis itself in Rust (`compute`), as the continuation of Lean's compiled
//! `checkFunInfoCache`.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_containers::PersistentHashMapExt as _;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::basic::{ParamInfo, ParamInfoApi as _};
use slean_leanobj::fx::FxHashSet;

type R<T> = MetaResult<T>;
use crate::core::rt::views::*;
use lean_types::lean::meta::basic::{
    CacheApi as _, ConfigWithKeyApi as _, ContextApi as _, FunInfo, FunInfoApi as _, InfoCacheKey,
    InfoCacheKeyApi as _, StateApi as _,
};

/// `getFunInfoAux fn maxArgs?`: the cache lookup of `checkFunInfoCache`, then the compiled body.
pub fn get_fun_info_aux(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    let key = InfoCacheKey::mk(
        m.context().keyed_config().key(),
        f.clone(),
        lean_types::Option::from_option(max_args.clone()),
    );
    let found = m.with_state(|s| s.cache().fun_info().find(&key).cloned());
    crate::meta::whnf_memo::log_lookup(
        crate::meta::imports::CACHE_FUN_INFO,
        key.as_obj(),
        found.as_ref().map(|i| i.as_obj()),
    );
    if let Some(info) = found {
        return Ok(info);
    }
    get_fun_info_aux_ported(m, f, max_args)
}

crate::static_name! {
    N_DECIDABLE = "Decidable";
}

/// `collectDeps fvars e`: the positions in `fvars` of the free variables of `e`, ascending.
fn collect_deps(fvars: &[Expr], e: &Expr) -> Vec<usize> {
    let mut deps = Vec::new();
    collect_deps_visit(fvars, e, &mut deps);
    deps.sort_unstable();
    deps
}

/// `collectDeps.visit fvars e deps`: positions appended in first-occurrence order (`f` before
/// `a`, the binder type before the body).
///
/// Lean's `visit` walks `e` as a tree, which is exponential in the sharing depth of a type that
/// is small as a DAG (chains of `letI`/`haveI`, lean4#16928). Lean master walks each subterm once
/// (lean4#17021); so does this, with the same result: a subterm met again can add no position,
/// since its first walk already appended every variable in it, so the order is the tree walk's.
/// The first `TREE_STEPS` nodes are walked without the visited set, which small types never fill.
fn collect_deps_visit(fvars: &[Expr], e: &Expr, deps: &mut Vec<usize>) {
    const TREE_STEPS: usize = 256;
    struct Walk<'a> {
        fvars: &'a [Expr],
        deps: &'a mut Vec<usize>,
        steps: usize,
        seen: FxHashSet<usize>,
    }
    impl Walk<'_> {
        /// Whether to walk the children of `e`, a node with free variables: not when the walk
        /// has met it before (counted only once the tree walk's budget is spent).
        fn first_visit(&mut self, e: &Expr) -> bool {
            if self.steps < TREE_STEPS {
                self.steps += 1;
                true
            } else {
                self.seen.insert(e.as_obj().addr())
            }
        }
        fn visit(&mut self, e: &Expr) {
            match e.view() {
                ExprView::App { r#fn, arg } => {
                    if e.has_fvar() && self.first_visit(e) {
                        self.visit(r#fn);
                        self.visit(arg);
                    }
                }
                ExprView::ForallE {
                    binder_type, body, ..
                }
                | ExprView::Lam {
                    binder_type, body, ..
                } => {
                    if e.has_fvar() && self.first_visit(e) {
                        self.visit(binder_type);
                        self.visit(body);
                    }
                }
                ExprView::LetE {
                    r#type,
                    value,
                    body,
                    ..
                } => {
                    if e.has_fvar() && self.first_visit(e) {
                        self.visit(r#type);
                        self.visit(value);
                        self.visit(body);
                    }
                }
                ExprView::Proj { r#struct, .. } => {
                    if e.has_fvar() && self.first_visit(e) {
                        self.visit(r#struct)
                    }
                }
                ExprView::Mdata { expr, .. } => {
                    if e.has_fvar() && self.first_visit(e) {
                        self.visit(expr)
                    }
                }
                ExprView::Fvar { .. } => {
                    if let Some(i) = self.fvars.iter().position(|x| x == e) {
                        if !self.deps.contains(&i) {
                            self.deps.push(i);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Walk {
        fvars,
        deps,
        steps: 0,
        seen: FxHashSet::default(),
    }
    .visit(e)
}

struct PInfo {
    binder_info: BinderInfo,
    has_fwd_deps: bool,
    back_deps: Vec<usize>,
    is_prop: bool,
    is_dec_inst: bool,
    is_instance: bool,
    higher_order_out_param: bool,
    depends_on_higher_order_out_param: bool,
}

/// `updateHasFwdDeps pinfo backDeps`.
fn update_has_fwd_deps(pinfo: &mut [PInfo], back_deps: &[usize]) {
    if back_deps.is_empty() {
        return;
    }
    for (i, info) in pinfo.iter_mut().enumerate() {
        if !info.has_fwd_deps && back_deps.contains(&i) {
            info.has_fwd_deps = true;
        }
    }
}

/// `(e.find? fun e => e.isFVar && set.contains e.fvarId!).isSome`.
fn mentions_fvar_in(e: &Expr, set: &FxHashSet<usize>, ids: &[Expr]) -> bool {
    let mut seen: FxHashSet<usize> = FxHashSet::default();
    let mut todo = vec![e.clone()];
    while let Some(s) = todo.pop() {
        if !seen.insert(s.as_obj().addr()) {
            continue;
        }
        match s.view() {
            ExprView::Fvar { .. } => {
                if ids.iter().any(|x| *x == s) {
                    return true;
                }
            }
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    let _ = set;
    false
}

/// The analysis `getFunInfoAux` caches.
fn compute(m: &mut MetaM<'_>, f: &Expr, max_args: Option<usize>) -> R<FunInfo> {
    let fn_type = m.infer_type(f.clone())?;
    let body = |m: &mut MetaM<'_>| {
        m.forall_telescope_reducing_aux(fn_type, max_args, false, false, |m, fvars, ty| {
            let mut param_info: Vec<PInfo> = Vec::with_capacity(fvars.len());
            // `higherOrderOutParams`, as the free variables themselves.
            let mut hoop: Vec<Expr> = Vec::new();
            for fvar in fvars {
                let decl = m.get_fvar_local_decl(fvar)?;
                let decl_type = crate::data::vocab::local_context::ty(&decl);
                let binder_info = BinderInfo::from_repr(crate::data::vocab::local_context::binder_info(&decl) as u8);
                let back_deps = collect_deps(fvars, &decl_type);
                let depends = !hoop.is_empty() && mentions_fvar_in(&decl_type, &FxHashSet::default(), &hoop);
                let class_name = m.is_class(decl_type.clone())?;
                let is_instance = class_name.is_some() && binder_info != BinderInfo::Default;
                update_has_fwd_deps(&mut param_info, &back_deps);
                let is_prop = crate::meta::infer_type::is_prop(m, &decl_type)?;
                let is_dec_inst = m.forall_telescope_reducing(decl_type.clone(), false, false, |_, _, t| {
                    Ok(matches!(t.get_app_fn().view(), ExprView::Const { decl_name, .. } if decl_name == N_DECIDABLE.get()))
                })?;
                param_info.push(PInfo {
                    binder_info,
                    has_fwd_deps: false,
                    back_deps,
                    is_prop,
                    is_dec_inst,
                    is_instance,
                    higher_order_out_param: false,
                    depends_on_higher_order_out_param: depends,
                });
                if is_instance {
                    let class_name = class_name.expect("an instance has a class");
                    if let Some(positions) = crate::env::class::get_out_param_positions_q(m.env(), &class_name).get() {
                        if !positions.is_empty() {
                            let args = decl_type.get_app_args();
                            for (i, arg) in args.iter().enumerate() {
                                if positions.iter().any(|p| p.to_u64() == Some(i as u64)) {
                                    if let Some(idx) = fvars.iter().position(|x| x == arg) {
                                        let t = m.infer_type(arg.clone())?;
                                        if m.whnf(t)?.is_forall() {
                                            if let Some(info) = param_info.get_mut(idx) {
                                                info.higher_order_out_param = true;
                                            }
                                            if !hoop.contains(arg) {
                                                hoop.push(arg.clone());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let result_deps = collect_deps(fvars, &ty);
            update_has_fwd_deps(&mut param_info, &result_deps);
            let pis: Vec<ParamInfo> = param_info
                .into_iter()
                .map(|p| {
                    ParamInfo::mk(
                        p.binder_info,
                        p.has_fwd_deps,
                        LArray::from_vec(p.back_deps.into_iter().map(Nat::small).collect()),
                        p.is_prop,
                        p.is_dec_inst,
                        p.is_instance,
                        p.higher_order_out_param,
                        p.depends_on_higher_order_out_param,
                    )
                })
                .collect();
            Ok(FunInfo::mk(
                LArray::from_vec(pis),
                LArray::from_vec(result_deps.into_iter().map(Nat::small).collect()),
            ))
        })
    };
    // `withAtLeastTransparency .default`.
    if crate::meta::imports::transparency_lt(m.transparency(), TransparencyMode::Default) {
        m.with_transparency(TransparencyMode::Default, body)
    } else {
        body(m)
    }
}

/// `getFunInfoAux fn maxArgs?` with the analysis in Rust: the cache lookup, then Lean's compiled
/// `checkFunInfoCache` with `compute` as its continuation.
pub fn get_fun_info_aux_ported(
    m: &mut MetaM<'_>,
    f: &Expr,
    max_args: Option<Nat>,
) -> MetaResult<FunInfo> {
    use lean_obj::closure::Closure;
    use lean_types::monad::MetaFamily;
    let key = InfoCacheKey::mk(
        m.context().keyed_config().key(),
        f.clone(),
        lean_types::Option::from_option(max_args.clone()),
    );
    let found = m.with_state(|s| s.cache().fun_info().find(&key).cloned());
    crate::meta::whnf_memo::log_lookup(
        crate::meta::imports::CACHE_FUN_INFO,
        key.as_obj(),
        found.as_ref().map(|i| i.as_obj()),
    );
    if let Some(info) = found {
        return Ok(info);
    }
    let ma = max_args
        .as_ref()
        .map(|n| n.to_u64().unwrap_or(u64::MAX) as usize);
    // The function is the closure's capture (spec 003 FR13).
    let k = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![f.clone().into_obj()],
        0,
        move |m, caps, _| match compute(m, Expr::cast_ref(&caps[0]), ma) {
            Ok(v) => Ok(v.into_obj()),
            Err(e) => Err(e.into_obj()),
        },
    );
    check_fun_info_cache(
        m,
        f,
        lean_types::Option::from_option(max_args),
        k.into_obj(),
    )
}

lean_obj::global! {
    /// `instBEqFunInfoEnvCacheKey` (private, FunInfo.lean:20, derived).
    pub static INST_BEQ_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instBEqFunInfoEnvCacheKey";
    /// `instHashableFunInfoEnvCacheKey` (private, derived).
    pub static INST_HASHABLE_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instHashableFunInfoEnvCacheKey";
    /// `instTypeNameFunInfoEnvCacheKey` (private, derived).
    pub static INST_TYPE_NAME_FUN_INFO_ENV_CACHE_KEY: Obj =
        "l___private_Lean_Meta_FunInfo_0__Lean_Meta_instTypeNameFunInfoEnvCacheKey";
    /// `instTypeNameFunInfo` (Meta/Basic.lean, derived).
    pub static INST_TYPE_NAME_FUN_INFO: Obj = "l_Lean_Meta_instTypeNameFunInfo";
}

/// `checkFunInfoCache fn maxArgs? k` (private, `@[inline]`, FunInfo.lean:22): the cached info
/// for `mkInfoCacheKey fn maxArgs?`, else `k`. For a constant without level metavariables, `k`
/// runs through `realizeValue c { c, ls, maxArgs? }` (shared with every thread that sees `c`).
/// The result is cached either way.
pub fn check_fun_info_cache(
    m: &mut MetaM<'_>,
    f: &Expr,
    max_args: lean_types::Option<Nat>,
    k: lean_obj::Obj,
) -> MetaResult<FunInfo> {
    use lean_obj::closure::Closure;
    let key = crate::meta::basic_state::mk_info_cache_key(m, f.clone(), max_args.clone());
    let found = m.with_state(|s| s.cache().fun_info().find(&key).cloned());
    crate::meta::whnf_memo::log_lookup(
        crate::meta::imports::CACHE_FUN_INFO,
        key.as_obj(),
        found.as_ref().map(|i| i.as_obj()),
    );
    if let Some(info) = found {
        return Ok(info);
    }
    let run_k = |m: &mut MetaM<'_>, k: &lean_obj::Obj| {
        Closure::cast_ref(k)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    };
    let finfo = match f.view() {
        ExprView::Const { decl_name, us } => {
            if us.iter().any(|l| l.has_mvar()) {
                run_k(m, &k)?
            } else {
                // `{ c, ls, maxArgs? : FunInfoEnvCacheKey }`.
                let env_key = lean_obj::Obj::new_ctor(
                    0,
                    [
                        decl_name.clone().into_obj(),
                        us.clone().into_obj(),
                        max_args.clone().into_obj(),
                    ],
                    0,
                )
                .finish();
                crate::meta::realize::realize_value(
                    m,
                    Value::from_obj(INST_BEQ_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                    Value::from_obj(INST_HASHABLE_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                    Value::from_obj(INST_TYPE_NAME_FUN_INFO_ENV_CACHE_KEY.get().clone()),
                    Value::from_obj(INST_TYPE_NAME_FUN_INFO.get().clone()),
                    decl_name.clone(),
                    env_key,
                    k,
                )?
            }
        }
        _ => run_k(m, &k)?,
    };
    let finfo = FunInfo::from_obj(finfo);
    let fi = finfo.clone();
    crate::meta::basic_state::modify_cache(m, |c| {
        let map = c.fun_info().clone().insert(key, fi);
        c.with_fun_info(map)
    });
    Ok(finfo)
}

/// `getFunInfo fn maxArgs?`.
pub fn get_fun_info(m: &mut MetaM<'_>, f: &Expr, max_args: Option<Nat>) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, max_args)
}

/// `getFunInfoNArgs fn nargs`.
pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: &Expr, nargs: usize) -> MetaResult<FunInfo> {
    get_fun_info_aux(m, f, Some(Nat::small(nargs)))
}

/// `FunInfo.getArity info`.
pub fn get_arity(info: &FunInfo) -> usize {
    info.param_info().len()
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    fn usizes(a: &LArray<Nat>) -> Vec<usize> {
        a.iter()
            .map(|n| n.to_u64().map_or(usize::MAX, |n| n as usize))
            .collect()
    }
    fn nats(v: Vec<usize>) -> LArray<Nat> {
        LArray::from_vec(v.into_iter().map(|i| Nat::from_u64(i as u64)).collect())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps", boxed)]
    pub fn collect_deps(fvars: &LArray<Expr>, e: &Expr) -> LArray<Nat> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        nats(super::collect_deps(&fvars, e))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps.visit", boxed)]
    pub fn collect_deps_visit(fvars: &LArray<Expr>, e: &Expr, deps: LArray<Nat>) -> LArray<Nat> {
        let fvars: Vec<Expr> = fvars.iter().cloned().collect();
        let mut d = usizes(&deps);
        super::collect_deps_visit(&fvars, e, &mut d);
        nats(d)
    }
    /// `updateHasFwdDeps pinfo backDeps`.
    #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.updateHasFwdDeps", boxed)]
    pub fn update_has_fwd_deps(
        pinfo: LArray<lean_types::lean::meta::basic::ParamInfo>,
        back_deps: &LArray<Nat>,
    ) -> LArray<lean_types::lean::meta::basic::ParamInfo> {
        use lean_types::lean::meta::basic::ParamInfoApi as _;
        if back_deps.is_empty() {
            return pinfo;
        }
        let back = usizes(back_deps);
        LArray::from_vec(
            pinfo
                .iter()
                .enumerate()
                .map(|(i, info)| {
                    if !info.has_fwd_deps() && back.contains(&i) {
                        info.clone().with_has_fwd_deps(true)
                    } else {
                        info.clone()
                    }
                })
                .collect(),
        )
    }
    #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.getFunInfoAux", boxed)]
    pub fn get_fun_info_aux(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, max_args.get().cloned())
    }
    #[lean_obj::lean_export("Lean.Meta.FunInfo.getArity", boxed)]
    pub fn get_arity(info: &FunInfo) -> Nat {
        Nat::from_u64(super::get_arity(info) as u64)
    }
    use super::*;

    pub fn get_fun_info(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, max_args.get().cloned())
    }
    pub fn get_fun_info_n_args(m: &mut MetaM<'_>, f: Expr, nargs: Nat) -> MetaResult<FunInfo> {
        super::get_fun_info_aux(m, &f, Some(nargs))
    }
    /// The ported `getFunInfo` (the analysis in Rust).
    #[lean_obj::lean_export("Lean.Meta.getFunInfo", boxed)]
    pub fn get_fun_info_ported(
        m: &mut MetaM<'_>,
        f: Expr,
        max_args: lean_types::Option<Nat>,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux_ported(m, &f, max_args.get().cloned())
    }
    /// The ported `getFunInfoNArgs` (the analysis in Rust).
    #[lean_obj::lean_export("Lean.Meta.getFunInfoNArgs", boxed)]
    pub fn get_fun_info_n_args_ported(
        m: &mut MetaM<'_>,
        f: Expr,
        nargs: Nat,
    ) -> MetaResult<FunInfo> {
        super::get_fun_info_aux_ported(m, &f, Some(nargs))
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65", module = "Lean.Meta.FunInfo")] pub c_private_lean_meta_funinfo_0_lean_meta_instimpl_lean_meta_funinfo_117766202_hygctx_hyg_65 "_private.Lean.Meta.FunInfo.0.Lean.Meta.instImpl._@.Lean.Meta.FunInfo.117766202._hygCtx._hyg.65" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Meta.FunInfo.0.Lean.Meta.FunInfoEnvCacheKey")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.FunInfo.0.Lean.Meta.instTypeNameFunInfoEnvCacheKey", module = "Lean.Meta.FunInfo")] pub c_private_lean_meta_funinfo_0_lean_meta_insttypenamefuninfoenvcachekey "_private.Lean.Meta.FunInfo.0.Lean.Meta.instTypeNameFunInfoEnvCacheKey" = { lean_obj::Value::into_obj(crate::data::names::printed_name("_private.Lean.Meta.FunInfo.0.Lean.Meta.FunInfoEnvCacheKey")) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fun_info/derived.rs"]
pub mod derived;
